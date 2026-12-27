import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2189392 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3227987) (lf 548899) (lf 548899)) (node (lf 35736342732825) (lf 17047388244) (lf 35736342732825) (lf 35736342732825)) (lf 103916399665309) (lf 1843297)) (node (node (lf 9887797121270329483268) (lf 3375485) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 30239724199971) (lf 1597507) (lf 68726792478765)) (node (node (lf 46731190509573) (lf 100066027552796) (lf 46731190509573) (lf 46731190509573)) (lf 97318390243469) (lf 7315628109) (lf 1711436586065690716)) (node (node (lf 32437673631771) (lf 116560447045686) (lf 32437673631771) (lf 32437673631771)) (lf 3959840787) (lf 119311441764505) (lf 3244321))) (node (node (node (lf 1409392645) (lf 3162463) (lf 1409392645) (lf 1409392645)) (lf 123705863954585) (lf 9298010295745849426076) (lf 876643)) (node (node (lf 1187975) (lf 1474567) (lf 1187975) (lf 1187975)) (lf 8486285992611741450374) (lf 117111747322053) (lf 7449927727)) (node (node (lf 7822230218758660702340) (lf 100066832859176) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 7449468971) (lf 1712335) (lf 3285391)) (node (node (lf 981871590655615122) (lf 17047175226) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015642742935) (lf 9150593986187843240136) (lf 3260715))) (node (node (node (lf 319495) (lf 3506533) (lf 319495) (lf 319495)) (lf 2886000675) (lf 106115691372703) (lf 1612349146651181094)) (node (node (lf 5436088337) (lf 14228185172) (lf 5436088337) (lf 5436088337)) (lf 8560081976655523119240) (lf 44535120453701) (lf 1007699)) (node (node (lf 100615985504407) (lf 105564659515436) (lf 100615985504407) (lf 100615985504407)) (lf 26941189365801) (lf 5839167571) (lf 3326221)) (node (node (lf 121506572181645) (lf 14362001475) (lf 121506572181645) (lf 121506572181645)) (lf 106115288703145) (lf 68725718605853) (lf 3211583))) (node (node (node (lf 92918464454789) (lf 3482023) (lf 92918464454789) (lf 92918464454789)) (lf 95119098552483) (lf 175926223028256) (lf 136355080093896)) (node (node (lf 1812111379) (lf 12080840728) (lf 1812111379) (lf 1812111379)) (lf 102266259726498) (lf 8560262142083443753096) (lf 3080313)) (node (node (lf 1261025489527685128) (lf 1474639) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 91880723694654925561987088) (lf 121510330671253) (lf 3227927)) (node (node (lf 6375596055) (lf 138551887888456) (lf 6375596055) (lf 6375596055)) (lf 11584834533905444192282) (lf 121510733455517) (lf 3342663)))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 1335429) (lf 1335429)) (node (lf 53330676293661) (lf 17047404630) (lf 53330676293661) (lf 53330676293661)) (lf 139100906021021) (lf 1585320401457348688)) (node (node (lf 112711552868493) (lf 3473789) (lf 112711552868493) (lf 112711552868493)) (lf 88859811120685952352403462) (lf 811075) (lf 8389501005)) (node (node (lf 99516071190675) (lf 13087506460) (lf 99516071190675) (lf 99516071190675)) (lf 8707709976289488486564) (lf 14832771277) (lf 2089198)) (node (node (lf 10404368998033204142098) (lf 17047142454) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103915996881045) (lf 136903762043081) (lf 3178789))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (lf 123705863938201) (lf 35738356244511) (lf 7315677253)) (node (node (lf 1433735) (lf 12482723847) (lf 1433735) (lf 1433735)) (lf 26940786663461) (lf 954873085387358340) (lf 139654017630414)) (node (node (lf 30238247673875) (lf 13087604776) (lf 30238247673875) (lf 30238247673875)) (lf 11879702699) (lf 53331750395977) (lf 3416479)) (node (node (lf 51129237069845) (lf 12885549120) (lf 51129237069845) (lf 51129237069845)) (lf 101167352037526) (lf 6241869851) (lf 3457325))) (node (node (node (lf 1368199) (lf 3457383) (lf 1368199) (lf 1368199)) (lf 11476967587) (lf 105015911309487) (lf 131407277777063)) (node (node (lf 10805715085) (lf 15033491552) (lf 10805715085) (lf 10805715085)) (lf 1400875) (lf 1477220814650114056) (lf 679987)) (node (node (lf 118209782210711) (lf 116559775957036) (lf 118209782210711) (lf 118209782210711)) (lf 3288719401) (lf 5839151123) (lf 3260687)) (node (node (lf 8117414157133615939724) (lf 15435874371) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 136901614280873) (lf 68725987057741) (lf 3375425))) (node (node (node (lf 110512261111941) (lf 3424627) (lf 110512261111941) (lf 110512261111941)) (lf 95119098552453) (lf 106115691421881) (lf 7449976939)) (node (node (lf 82814444134824463330082835) (lf 10201096216) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 59926403964965) (lf 12175328519692063703106) (lf 16712016057)) (node (node (lf 101715094462613) (lf 15033860192) (lf 101715094462613) (lf 101715094462613)) (lf 106114751766697) (lf 1540282755446358086) (lf 3424537)) (node (node (lf 12819112095) (lf 15033172047) (lf 12819112095) (lf 12819112095)) (lf 11585104749883086422042) (lf 139103322218701) (lf 3490121)))) (node (node (node (node (lf 1335443) (lf 3408215) (lf 1335443) (lf 1335443)) (node (lf 53330676293649) (lf 136354877866086) (lf 53330676293649) (lf 53330676293649)) (lf 106115557073053) (lf 1585320401323032608)) (node (node (lf 112711552966797) (lf 10200743943) (lf 112711552966797) (lf 112711552966797)) (lf 100617059377319) (lf 46734412161093) (lf 7315497005)) (node (node (lf 99516339658901) (lf 116558702215196) (lf 99516339658901) (lf 99516339658901)) (lf 8707709976289488437388) (lf 15906611405) (lf 17114710206)) (node (node (lf 120407194837147) (lf 109963645616186) (lf 120407194837147) (lf 120407194837147)) (lf 34638307581975) (lf 136904298930389) (lf 3309863))) (node (node (node (lf 10000375941) (lf 3440993) (lf 10000375941) (lf 10000375941)) (lf 106113677861009) (lf 34638576148511) (lf 195720318304324)) (node (node (lf 1187857) (lf 1597447) (lf 1187857) (lf 1187857)) (lf 1333091880732508196) (lf 98530627489893313900199942) (lf 7315529777)) (node (node (lf 30238650327059) (lf 123156577386536) (lf 30238650327059) (lf 30238650327059)) (lf 11745452199) (lf 5436416017) (lf 3547567)) (node (node (lf 10478164982626875818004) (lf 123158187999296) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 101717107974313) (lf 14832853147) (lf 3408183))) (node (node (node (lf 40134925950981) (lf 3244399) (lf 40134925950981) (lf 40134925950981)) (lf 24741763391523) (lf 140200551866527) (lf 130857454854310)) (node (node (lf 11879456905) (lf 16644104312) (lf 11879456905) (lf 11879456905)) (lf 10994736874783114616866) (lf 119310502125705) (lf 2039989)) (node (node (lf 1253401) (lf 138550008840236) (lf 1253401) (lf 1253401)) (lf 3288703017) (lf 46734814781461) (lf 3358995)) (node (node (lf 2214846491) (lf 16913031292) (lf 2214846491) (lf 2214846491)) (lf 136902151184537) (lf 51132995575837) (lf 3506497))) (node (node (node (lf 110512261243017) (lf 3408249) (lf 110512261243017) (lf 110512261243017)) (lf 810742502000967812) (lf 106115691389089) (lf 7181459499)) (node (node (lf 84672462880915) (lf 117657945423896) (lf 84672462880915) (lf 84672462880915)) (lf 11068532859376786292748) (lf 119860593524930) (lf 8389615675)) (node (node (lf 101715094446217) (lf 2080948) (lf 101715094446217) (lf 101715094446217)) (lf 864788446912544936) (lf 119311441649815) (lf 3195163)) (node (node (lf 1318945) (lf 16912449615) (lf 1318945) (lf 1318945)) (lf 104466222637210) (lf 139103053652125) (lf 3260747)))) (node (node (node (node (lf 1089541) (lf 3359067) (lf 1089541) (lf 1089541)) (node (lf 88521357631641) (lf 17047683192) (lf 88521357631641) (lf 88521357631641)) (lf 139100905971885) (lf 123709823778976)) (node (node (lf 253959) (lf 11274616839) (lf 253959) (lf 253959)) (lf 127005338427555) (lf 4899512325) (lf 15906472108)) (node (node (lf 117110136316053) (lf 138548935098396) (lf 117110136316053) (lf 117110136316053)) (lf 4228259887) (lf 663631) (lf 3219847)) (node (node (lf 102815008776339) (lf 117660227125306) (lf 102815008776339) (lf 102815008776339)) (lf 1396146124410372118) (lf 136904298930377) (lf 3424553))) (node (node (node (lf 7231862348606289805445) (lf 3375461) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8265006124671624773776) (lf 106115691405487) (lf 1892455)) (node (node (lf 2214731785) (lf 13422878792) (lf 2214731785) (lf 2214731785)) (lf 128104447402149) (lf 7896134315035445444742) (lf 1657385143260282928)) (node (node (lf 84023517546408279781031942) (lf 17047027752) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16040452263) (lf 114912724066449) (lf 3326217)) (node (node (lf 88521223397517) (lf 13422362691) (lf 88521223397517) (lf 88521223397517)) (lf 136902151184567) (lf 68725987057755) (lf 3359035))) (node (node (node (lf 40134926082057) (lf 3375473) (lf 40134926082057) (lf 40134926082057)) (lf 3020234789) (lf 9371810785588483047582) (lf 136904835915977)) (node (node (lf 14027202705) (lf 2080903) (lf 14027202705) (lf 14027202705)) (lf 102815948431523) (lf 7969930299079227113608) (lf 138555109834932)) (node (node (lf 18143619751945) (lf 12886376512) (lf 18143619751945) (lf 18143619751945)) (lf 35737416572945) (lf 1531270608053633044) (lf 3522835)) (node (node (lf 2080595991) (lf 116561655005256) (lf 2080595991) (lf 2080595991)) (lf 9150418326558640242840) (lf 105181121531399715726917660) (lf 3195205))) (node (node (node (lf 24740957921293) (lf 3506553) (lf 24740957921293) (lf 24740957921293)) (lf 56627600613411) (lf 869299194305118368) (lf 8389501035)) (node (node (lf 46731190509587) (lf 17046896664) (lf 46731190509587) (lf 46731190509587)) (lf 97318390292621) (lf 7315529805) (lf 68727732019293)) (node (node (lf 7969822186296669536392) (lf 13087719478) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3959873587) (lf 118761685827734) (lf 3391773)) (node (node (lf 35736342749209) (lf 117661971955796) (lf 35736342749209) (lf 35736342749209)) (lf 106115557187757) (lf 53332690001951) (lf 3178833))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375445) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 53328528777241) (lf 123159664394326) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021045) (lf 53332690051105)) (node (node (lf 95117487743109) (lf 3391869) (lf 95117487743109) (lf 95117487743109)) (lf 56628540137507) (lf 565315) (lf 1024109)) (node (node (lf 10182728842672787832836) (lf 102265050841116) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 130304007577765) (lf 7315496973) (lf 208915598770268)) (node (node (lf 32437539397651) (lf 123157516910646) (lf 32437539397651) (lf 32437539397651)) (lf 101716973625493) (lf 123709622509769) (lf 3277089))) (node (node (node (lf 2483134469) (lf 3211615) (lf 2483134469) (lf 2483134469)) (lf 123708011454623) (lf 1564735) (lf 811043)) (node (node (lf 1302673) (lf 1474695) (lf 1302673) (lf 1302673)) (lf 8486322024707362447494) (lf 117111478853765) (lf 61030076833839)) (node (node (lf 7822230220957683957892) (lf 102265856147496) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4228243495) (lf 1695943) (lf 3293443)) (node (node (lf 981886983952621714) (lf 12885450816) (lf 981886983952621714) (lf 981886983952621714)) (lf 855785096552431766) (lf 9150562459341049888920) (lf 3309867))) (node (node (node (lf 581639) (lf 3539301) (lf 581639) (lf 581639)) (lf 6644129827) (lf 140200686117047) (lf 1612345298024710182)) (node (node (lf 5436219409) (lf 14362001415) (lf 5436219409) (lf 5436219409)) (lf 8560118005452542083208) (lf 40136939708425) (lf 1007667)) (node (node (lf 118208171548823) (lf 11543273516) (lf 118208171548823) (lf 118208171548823)) (lf 35737416622125) (lf 6107603027) (lf 3162383)) (node (node (lf 121508719730837) (lf 14362894422) (lf 121508719730837) (lf 121508719730837)) (lf 106115288703129) (lf 53332555767885) (lf 3277119))) (node (node (node (lf 110510650499205) (lf 3539313) (lf 110510650499205) (lf 110510650499205)) (lf 99517145063587) (lf 1441187619047604256) (lf 136355080093864)) (node (node (lf 5570207763) (lf 100065759117336) (lf 5570207763) (lf 5570207763)) (lf 1417261) (lf 745549) (lf 3080313)) (node (node (lf 1261025489527668744) (lf 1695924) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 97318524526761) (lf 990910679573102740) (lf 3277079)) (node (node (lf 6375858207) (lf 17047289928) (lf 6375858207) (lf 6375858207)) (lf 11585104751532957909034) (lf 139103053766813) (lf 3408201)))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 1597573) (lf 1597573)) (node (lf 35736342700049) (lf 136354475212896) (lf 35736342700049) (lf 35736342700049)) (lf 106115557138605) (lf 12986944728738600452128)) (node (node (lf 95118293049477) (lf 3506557) (lf 95118293049477) (lf 95118293049477)) (lf 96218610196643) (lf 1614019) (lf 8389500973)) (node (node (lf 117108257235091) (lf 109961632350236) (lf 117108257235091) (lf 117108257235091)) (lf 8707655931444491223180) (lf 15906513101) (lf 17114710206)) (node (node (lf 10404369013426501148690) (lf 105565599039546) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12685058213) (lf 119311441666201) (lf 3227941))) (node (node (node (lf 10000343173) (lf 3342687) (lf 10000343173) (lf 10000343173)) (lf 106113677893777) (lf 35738356211759) (lf 7315677221)) (node (node (lf 1433759) (lf 12483354682) (lf 1433759) (lf 1433759)) (lf 22542605918217) (lf 954875284410613892) (lf 131407076245678)) (node (node (lf 47830433718291) (lf 109962437656616) (lf 47830433718291) (lf 47830433718291)) (lf 11879702695) (lf 6510223437) (lf 3449251)) (node (node (lf 18143888187405) (lf 13893107776) (lf 18143888187405) (lf 18143888187405)) (lf 855785096552431766) (lf 6376087579) (lf 3522861))) (node (node (node (lf 1630343) (lf 3441003) (lf 1630343) (lf 1630343)) (lf 11476983971) (lf 105015911309471) (lf 128108608413863)) (node (node (lf 11879456909) (lf 15435874311) (lf 11879456909) (lf 11879456909)) (lf 32438747504683) (lf 1477224663142154248) (lf 1666398938913718322)) (node (node (lf 6715326495144419672198) (lf 117659287601196) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4362477615) (lf 102157552558725185994768402) (lf 3293455)) (node (node (lf 8117414155484147122316) (lf 16643981379) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 136901614280857) (lf 53332555702301) (lf 3408193))) (node (node (node (lf 92919001391241) (lf 3539315) (lf 92919001391241) (lf 92919001391241)) (lf 99517145063557) (lf 106115691421873) (lf 7315742763)) (node (node (lf 10134659219) (lf 13087473688) (lf 10134659219) (lf 10134659219)) (lf 59926403915789) (lf 1679555) (lf 136904768684216)) (node (node (lf 119307280507029) (lf 15436513382) (lf 119307280507029) (lf 119307280507029)) (lf 97318390276241) (lf 1540282755446358038) (lf 3473689)) (node (node (lf 10671579287) (lf 15435874383) (lf 10671579287) (lf 10671579287)) (lf 94905178124557991190806554) (lf 123709890863261) (lf 3162443)))) (node (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (node (lf 87046200935750735069642768) (lf 138553901154406) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139101174472877) (lf 123709890961617)) (node (node (lf 918828892453707908) (lf 10201653272) (lf 918828892453707908) (lf 918828892453707908)) (lf 127005338443943) (lf 5167980613) (lf 68726792233005)) (node (node (lf 117108525703317) (lf 117658213859356) (lf 117108525703317) (lf 117108525703317)) (lf 1433647) (lf 14832738445) (lf 3162371)) (node (node (lf 102814874558611) (lf 12482895930) (lf 102814874558611) (lf 102814874558611)) (lf 11437260579116744491030) (lf 123709622493337) (lf 3326247))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (lf 123705863905425) (lf 11732417495893935505438) (lf 195720318304292)) (node (node (lf 1140957193) (lf 1105987) (lf 1140957193) (lf 1140957193)) (lf 1333088032240467976) (lf 98531217785703672605851654) (lf 202317522370640)) (node (node (lf 47832446984211) (lf 126455112319016) (lf 47832446984211) (lf 47832446984211)) (lf 12819226795) (lf 6510223377) (lf 3178761)) (node (node (lf 10478164982626875817996) (lf 136352327729216) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 101717107974297) (lf 14765744282) (lf 3424567))) (node (node (node (lf 22541666230281) (lf 3285391) (lf 22541666230281) (lf 22541666230281)) (lf 2751766563) (lf 140200551833775) (lf 127558852591782)) (node (node (lf 14026940553) (lf 16912449543) (lf 14026940553) (lf 14026940553)) (lf 10994736881380318601250) (lf 128107132035269) (lf 2072789)) (node (node (lf 18143619768341) (lf 17047060524) (lf 18143619768341) (lf 18143619768341)) (lf 35737416605713) (lf 51132995510293) (lf 3391763)) (node (node (lf 2214846487) (lf 2080835) (lf 2214846487) (lf 2214846487)) (lf 136901614182553) (lf 68725718556701) (lf 3522881))) (node (node (node (lf 7379454313395251101828) (lf 3424633) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1368103) (lf 106115557105825) (lf 109412288176133265261609002)) (node (node (lf 1220629) (lf 123155503644696) (lf 1220629) (lf 1220629)) (lf 11068532857727317475340) (lf 1679437) (lf 8255266875)) (node (node (lf 6789122479188201341064) (lf 102266795671606) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 864788446912544912) (lf 14497276102) (lf 3244315)) (node (node (lf 18144022470681) (lf 16913129596) (lf 18144022470681) (lf 18144022470681)) (lf 855787295844155546) (lf 9298167940976811344076) (lf 3293515)))) (node (node (node (node (lf 872488965) (lf 3391835) (lf 872488965) (lf 872488965)) (node (lf 106113677910173) (lf 17047715964) (lf 106113677910173) (lf 106113677910173)) (lf 139100905971869) (lf 123709555343520)) (node (node (lf 385031) (lf 11275395112) (lf 385031) (lf 385031)) (lf 127005875298467) (lf 5704884293) (lf 1957999)) (node (node (lf 99516339626117) (lf 17046929436) (lf 99516339626117) (lf 99516339626117)) (lf 7449485359) (lf 647239) (lf 3227907)) (node (node (lf 120409073901723) (lf 123157785346106) (lf 120409073901723) (lf 120409073901723)) (lf 1396149973036613654) (lf 123709622395033) (lf 3457321))) (node (node (node (lf 1105927) (lf 3391845) (lf 1105927) (lf 1105927)) (lf 1335331) (lf 106115691405471) (lf 61029808365607)) (node (node (lf 3288473609) (lf 1105999) (lf 3288473609) (lf 3288473609)) (lf 101716168319113) (lf 8486430125394151096454) (lf 202317522141232)) (node (node (lf 87421443301523) (lf 12081004588) (lf 87421443301523) (lf 87421443301523)) (lf 16040583343) (lf 123709085556881) (lf 3178765)) (node (node (lf 121506840682651) (lf 13423370312) (lf 121506840682651) (lf 121506840682651)) (lf 101717107875993) (lf 53332555816989) (lf 3391803))) (node (node (node (lf 79791760533807327459983364) (lf 3408241) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 2751766533) (lf 1581121) (lf 136904835915945)) (node (node (lf 7674638256168252833928) (lf 85772107743256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816082649251) (lf 8560226109437932765320) (lf 2039929)) (node (node (lf 10330320810210796666888) (lf 1474627) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4362477609) (lf 12544200348022960848916) (lf 3227925)) (node (node (lf 4228112411) (lf 117661166649416) (lf 4228112411) (lf 4228112411)) (lf 9150449853405433495704) (lf 123709890978005) (lf 3227973))) (node (node (node (lf 24740957888517) (lf 3539321) (lf 24740957888517) (lf 24740957888517)) (lf 30239724216359) (lf 869299194305052832) (lf 7315742765)) (node (node (lf 15944596496389) (lf 92369446043676) (lf 15944596496389) (lf 15944596496389)) (lf 103915460059301) (lf 6241755205) (lf 1711436586065690716)) (node (node (lf 7969822190145161576584) (lf 109963377180726) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3691405347) (lf 14430027926) (lf 3522845)) (node (node (lf 53328528793625) (lf 123159530176596) (lf 53328528793625) (lf 53328528793625)) (lf 106115557187741) (lf 105784551419033653416149022) (lf 3211601))))) (node (node (node (node (node (lf 1106053) (lf 3391829) (lf 1106053) (lf 1106053)) (node (lf 35736342732817) (lf 136353804124246) (lf 35736342732817) (lf 35736342732817)) (lf 103916399599773) (lf 53332689952801)) (node (node (lf 95118293082253) (lf 3416479) (lf 95118293082253) (lf 95118293082253)) (lf 56628540203047) (lf 581699) (lf 893005)) (node (node (lf 10182981046451145187332) (lf 105563585773596) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 130304007577741) (lf 100344827939109294114897932) (lf 16980484317)) (node (node (lf 50031738724379) (lf 136351656640566) (lf 50031738724379) (lf 50031738724379)) (lf 12416622757) (lf 136904298930391) (lf 3326241))) (node (node (node (lf 2483200005) (lf 3244383) (lf 2483200005) (lf 2483200005)) (lf 88521223381137) (lf 35738356244535) (lf 7181492323)) (node (node (lf 1433745) (lf 12214255623) (lf 1433745) (lf 1433745)) (lf 8486322024707295297670) (lf 954875284611965122) (lf 13503516619794991923246)) (node (node (lf 1237015) (lf 105564391079976) (lf 1237015) (lf 1237015)) (lf 7449468967) (lf 1958095) (lf 3326211)) (node (node (lf 1286173) (lf 13087801408) (lf 1286173) (lf 1286173)) (lf 104465954168998) (lf 1794139) (lf 3326251))) (node (node (node (lf 1122439) (lf 3359079) (lf 1122439) (lf 1122439)) (lf 87650737709102135901454371) (lf 140200686117039) (lf 1612349146650951718)) (node (node (lf 82209907429036952849055752) (lf 14362402902) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8560118009301034123400) (lf 44535120437257) (lf 811091)) (node (node (lf 118209782161559) (lf 13087637548) (lf 118209782161559) (lf 118209782161559)) (lf 3288719405) (lf 5704933395) (lf 3211535)) (node (node (lf 6936696433977169445004) (lf 15033172035) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136902151184565) (lf 68725987057749) (lf 3326271))) (node (node (node (lf 92919001325701) (lf 3359091) (lf 92919001325701) (lf 92919001325701)) (lf 99517413499043) (lf 1441187619047604256) (lf 128108541313192)) (node (node (lf 1812127763) (lf 102264782405656) (lf 1812127763) (lf 1812127763)) (lf 26941055131685) (lf 876623) (lf 3080313)) (node (node (lf 88520954929301) (lf 14228553812) (lf 88520954929301) (lf 88520954929301)) (lf 106114751783085) (lf 1761367) (lf 3326231)) (node (node (lf 10805829787) (lf 14228774996) (lf 10805829787) (lf 10805829787)) (lf 11585104751532957909018) (lf 123709890928845) (lf 3424585)))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 1204359) (lf 1204359)) (node (lf 53328528744465) (lf 138553498501216) (lf 53328528744465) (lf 53328528744465)) (lf 106115557138589) (lf 1585320401457348640)) (node (node (lf 112710479093893) (lf 3539325) (lf 112710479093893) (lf 112710479093893)) (lf 100616656707747) (lf 1630403) (lf 8389501005)) (node (node (lf 99516339626131) (lf 10469629980) (lf 99516339626131) (lf 99516339626131)) (lf 8707709976289488486540) (lf 14832738501) (lf 2089150)) (node (node (lf 87421711769747) (lf 12482797626) (lf 87421711769747) (lf 87421711769747)) (lf 846777897163456660) (lf 136903762043033) (lf 3309861))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (lf 123705863938193) (lf 35738356211743) (lf 6644342821)) (node (node (lf 1695903) (lf 12885426183) (lf 1695903) (lf 1695903)) (lf 26940786663433) (lf 1630279) (lf 139654017433774)) (node (node (lf 30238650343447) (lf 13892911144) (lf 30238650343447) (lf 30238650343447)) (lf 12819243183) (lf 6510223433) (lf 3482023)) (node (node (lf 51129505521685) (lf 116561118134336) (lf 51129505521685) (lf 51129505521685)) (lf 104465886920854) (lf 6107586587) (lf 3178801))) (node (node (node (lf 1122313) (lf 3162479) (lf 1122313) (lf 1122313)) (lf 93469629776035) (lf 140200551866551) (lf 131407143297191)) (node (node (lf 14026940557) (lf 15436144742) (lf 14026940557) (lf 14026940557)) (lf 32438613270563) (lf 1477224663142137864) (lf 2072825)) (node (node (lf 7895918115861830975622) (lf 123156845821996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737416605737) (lf 1744981) (lf 3326223)) (node (node (lf 8117414157133615890572) (lf 16644595832) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115288604825) (lf 68725987057693) (lf 3440961))) (node (node (node (lf 110511187435657) (lf 3252619) (lf 110511187435657) (lf 110511187435657)) (lf 99517413499013) (lf 106115691421857) (lf 7449960547)) (node (node (lf 10403094675) (lf 109961363914776) (lf 10403094675) (lf 10403094675)) (lf 11068262641749675245580) (lf 1794253) (lf 8389615723)) (node (node (lf 119307280507017) (lf 16644472952) (lf 119307280507017) (lf 119307280507017)) (lf 106114751766673) (lf 1540278906820018198) (lf 3490073)) (node (node (lf 12819095707) (lf 16643981391) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 139103322218653) (lf 3195211)))) (node (node (node (node (lf 1597603) (lf 3490135) (lf 1597603) (lf 1597603)) (node (lf 87046201075363972919820304) (lf 17047535718) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 139101174472861) (lf 123709823844560)) (node (node (lf 253969) (lf 10469212167) (lf 253969) (lf 253969)) (lf 127005875314855) (lf 5704851525) (lf 139104127393965)) (node (node (lf 99516071190661) (lf 123155772080156) (lf 99516071190661) (lf 99516071190661)) (lf 3288719403) (lf 15906480269) (lf 3187075)) (node (node (lf 120407060603027) (lf 13893058618) (lf 120407060603027) (lf 120407060603027)) (lf 1396149973036711974) (lf 136903762026697) (lf 3375401))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (lf 123708011454617) (lf 11732412989545260630046) (lf 195719646969892)) (node (node (lf 2214731789) (lf 1597575) (lf 2214731789) (lf 2214731789)) (lf 1333091880732508168) (lf 98531217821735768159698950) (lf 202317522370608)) (node (node (lf 47832447049751) (lf 136350717116456) (lf 47832447049751) (lf 47832447049751)) (lf 16040452267) (lf 101553310987325458780586000) (lf 3211529)) (node (node (lf 10478164982626875768844) (lf 138551351017536) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 106115288719529) (lf 1810525) (lf 3506487))) (node (node (node (lf 40133852274697) (lf 3309935) (lf 40133852274697) (lf 40133852274697)) (lf 3020202019) (lf 140200551833759) (lf 1071984270166769830)) (node (node (lf 11879587985) (lf 16912539772) (lf 11879587985) (lf 11879587985)) (lf 96218878664867) (lf 128107668906181) (lf 2072757)) (node (node (lf 13745439023113) (lf 12215287862) (lf 13745439023113) (lf 13745439023113)) (lf 4362477613) (lf 1531274456545771588) (lf 3424531)) (node (node (lf 4228128799) (lf 2080963) (lf 4228128799) (lf 4228128799)) (lf 9150449853405433594024) (lf 68725718491165) (lf 3547567))) (node (node (node (lf 7379454317793297612932) (lf 3449251) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 25841275035683) (lf 7121298999747529801888) (lf 1941613)) (node (node (lf 15944596496403) (lf 136349643374616) (lf 15944596496403) (lf 15944596496403)) (lf 11068532859376786243596) (lf 5436448837) (lf 8255135803)) (node (node (lf 7969714099905612644488) (lf 105565330604086) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 864788446912512144) (lf 14497276054) (lf 3277083)) (node (node (lf 35736342749213) (lf 2080847) (lf 35736342749213) (lf 35736342749213)) (lf 103366643761306) (lf 53332690034775) (lf 3342667)))) (node (node (node (node (lf 2483101701) (lf 3178845) (lf 2483101701) (lf 2483101701)) (lf 123705863954589) (lf 139100905906333) (lf 1013430876934635680)) (node (node (lf 385055) (lf 11543085063) (lf 385055) (lf 385055)) (lf 127005875364007) (lf 5704818693) (lf 7449960551)) (node (node (lf 117108525670533) (lf 94569274638376) (lf 117108525670533) (lf 117108525670533)) (lf 3154468903) (lf 778319) (lf 3252619)) (node (node (lf 120409073868947) (lf 136351925076026) (lf 120409073868947) (lf 120409073868947)) (lf 11437260579116744491030) (lf 136904298930329) (lf 3506473))) (node (node (node (lf 73735) (lf 3424613) (lf 73735) (lf 73735)) (lf 2617548835) (lf 140200686117051) (lf 61029808136231)) (node (node (lf 5435957257) (lf 1695879) (lf 5435957257) (lf 5435957257)) (lf 6789194545579406164104) (lf 8486466157489704943750) (lf 202317387923504)) (node (node (lf 100615582834835) (lf 100067101294636) (lf 100615582834835) (lf 100615582834835)) (lf 8781505959783715651750) (lf 123709085524113) (lf 3195149)) (node (node (lf 86322065875085) (lf 14227767363) (lf 86322065875085) (lf 86322065875085)) (lf 136901614297257) (lf 68725718605909) (lf 3440955))) (node (node (node (lf 79791760605864921497911300) (lf 3441009) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3020201989) (lf 35738356162593) (lf 128108608430249)) (node (node (lf 1204243) (lf 92369177608216) (lf 1204243) (lf 1204243)) (lf 95669055742114) (lf 8560262138234951729288) (lf 3080313)) (node (node (lf 1261025489527685140) (lf 1597620) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 3288670225) (lf 1531274456545656852) (lf 3277077)) (node (node (lf 6375596059) (lf 123158724870216) (lf 6375596059) (lf 6375596059)) (lf 1531963) (lf 139103322218715) (lf 3211591))) (node (node (node (lf 42334217805837) (lf 3187075) (lf 42334217805837) (lf 42334217805837)) (lf 56628003282983) (lf 869299194036617376) (lf 8389501035)) (node (node (lf 46731190542357) (lf 94568469331996) (lf 46731190542357) (lf 46731190542357)) (lf 130303739125925) (lf 7315497029) (lf 208915598884972)) (node (node (lf 7969822190145161560200) (lf 12214460470) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3691405331) (lf 123709622509781) (lf 3178785)) (node (node (lf 53330676293663) (lf 136353669906516) (lf 53330676293663) (lf 53330676293663)) (lf 139101174472891) (lf 12913153249393756454942) (lf 3244369))))) (node (node (node (node (node (lf 1204357) (lf 3424597) (lf 1204357) (lf 1204357)) (node (lf 53328528777233) (lf 138552827412566) (lf 53328528777233) (lf 53328528777233)) (lf 139100906021037) (lf 53332555735073)) (node (node (lf 112710479126669) (lf 3441021) (lf 112710479126669) (lf 112710479126669)) (lf 88859811084653856798556166) (lf 680003) (lf 892973)) (node (node (lf 86321931657363) (lf 10469531676) (lf 86321931657363) (lf 86321931657363)) (lf 6936768500368374268044) (lf 14027432133) (lf 139104060407996)) (node (node (lf 50031738707987) (lf 138550679928886) (lf 50031738707987) (lf 50031738707987)) (lf 12416622741) (lf 123709622509721) (lf 3359011))) (node (node (node (lf 4630683653) (lf 3277151) (lf 4630683653) (lf 4630683653)) (lf 106113677893785) (lf 35738356244527) (lf 6913024035)) (node (node (lf 1302663) (lf 12214919222) (lf 1302663) (lf 1302663)) (lf 1384489) (lf 918844288368394372) (lf 140203773452463)) (node (node (lf 17044108140563) (lf 11274838056) (lf 17044108140563) (lf 17044108140563)) (lf 7449600047) (lf 1712209) (lf 3350935)) (node (node (lf 51129505521691) (lf 109964048269376) (lf 51129505521691) (lf 51129505521691)) (lf 104465954168982) (lf 6376104027) (lf 3391789))) (node (node (node (lf 1237127) (lf 3408231) (lf 1237127) (lf 1237127)) (lf 11208532131) (lf 140200686117023) (lf 131407277777095)) (node (node (lf 9731940489) (lf 15033171975) (lf 9731940489) (lf 9731940489)) (lf 8560118009301034107016) (lf 1477224663142154308) (lf 811059)) (node (node (lf 118209782145171) (lf 109962706092076) (lf 118209782145171) (lf 118209782145171)) (lf 35737416622121) (lf 6107619411) (lf 3244303)) (node (node (lf 8117414157133615939732) (lf 15033983072) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101716973658265) (lf 53332555767837) (lf 3350935))) (node (node (node (lf 110511187370117) (lf 3391859) (lf 110511187370117) (lf 110511187370117)) (lf 99517413531813) (lf 175926222913568) (lf 136355079848104)) (node (node (lf 5570224147) (lf 105563317338136) (lf 5570224147) (lf 5570224147)) (lf 59926672416811) (lf 876635) (lf 16712016089)) (node (node (lf 84122774184073) (lf 14362771542) (lf 84122774184073) (lf 84122774184073)) (lf 106114751783081) (lf 52232641470535) (lf 3408153)) (node (node (lf 10805829783) (lf 14362001487) (lf 10805829783) (lf 10805829783)) (lf 11585104751532957843482) (lf 123709890928797) (lf 3457353)))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 53330676293657) (lf 17047486560) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472885) (lf 1585320401457250336)) (node (node (lf 112711552835717) (lf 3383707) (lf 112711552835717) (lf 112711552835717)) (lf 127004935774371) (lf 1613893) (lf 8389500973)) (node (node (lf 86321931657349) (lf 13892812828) (lf 86321931657349) (lf 86321931657349)) (lf 8707709974640019669132) (lf 15906480325) (lf 17114710206)) (node (node (lf 102815008792731) (lf 13087752250) (lf 102815008792731) (lf 102815008792731)) (lf 1499191) (lf 123709622493385) (lf 3227943))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (lf 123708011454621) (lf 34638576148527) (lf 7315431461)) (node (node (lf 927837191354318982) (lf 12886007872) (lf 927837191354318982) (lf 927837191354318982)) (lf 26940786647049) (lf 56630687899719) (lf 7449976913)) (node (node (lf 47832447000599) (lf 116559507521576) (lf 47832447000599) (lf 47832447000599)) (lf 16040468655) (lf 53331750363153) (lf 3514795)) (node (node (lf 51129237020685) (lf 117660629778496) (lf 51129237020685) (lf 51129237020685)) (lf 106115288719541) (lf 104576584825608357357961242) (lf 3359031))) (node (node (node (lf 22541666164741) (lf 3211631) (lf 22541666164741) (lf 22541666164741)) (lf 1351717) (lf 140200551866543) (lf 130857454854342)) (node (node (lf 10805715081) (lf 16643981319) (lf 10805715081) (lf 10805715081)) (lf 58827831877675) (lf 128107668906183) (lf 2040021)) (node (node (lf 7896026205551422750854) (lf 136350985551916) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 26941055115281) (lf 51132995625029) (lf 3490065)) (node (node (lf 1302559) (lf 16912449603) (lf 1302559) (lf 1302559)) (lf 136902151184553) (lf 68725718556749) (lf 3473729))) (node (node (node (lf 110512261177481) (lf 3375481) (lf 110512261177481) (lf 110512261177481)) (lf 774711505958748292) (lf 106115691389105) (lf 8255299691)) (node (node (lf 10403111059) (lf 116558433779736) (lf 10403111059) (lf 10403111059)) (lf 11068532859376786292772) (lf 1794243) (lf 8389615707)) (node (node (lf 88520954912905) (lf 16912908412) (lf 88520954912905) (lf 88520954912905)) (lf 106114751733905) (lf 12617996332616565440534) (lf 3522841)) (node (node (lf 12819095703) (lf 16644694136) (lf 12819095703) (lf 12819095703)) (lf 104466222637226) (lf 121510330736797) (lf 3244363)))) (node (node (node (node (lf 873787397950718084) (lf 3539287) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 87046201075363972919787536) (lf 138555109113976) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 103915996946589) (lf 123709823844512)) (node (node (lf 385041) (lf 10470088732) (lf 385041) (lf 385041)) (lf 100617059360931) (lf 46734143692805) (lf 16913375436)) (node (node (lf 117108257235077) (lf 136349911810076) (lf 117108257235077) (lf 117108257235077)) (lf 3288719399) (lf 8707854109071898083468) (lf 3195139)) (node (node (lf 120409073885339) (lf 116560715481146) (lf 120409073885339) (lf 120409073885339)) (lf 1396149973036711958) (lf 119311307448473) (lf 3408169))) (node (node (node (lf 13221798021) (lf 3539297) (lf 13221798021) (lf 13221798021)) (lf 123708011454609) (lf 106115691405495) (lf 195720318058532)) (node (node (lf 5435957261) (lf 13422362631) (lf 5435957261) (lf 5435957261)) (lf 1333091880732491784) (lf 127008023060679) (lf 1657385143260282928)) (node (node (lf 84023517438318590189256710) (lf 138549740404776) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12819226791) (lf 123709085556937) (lf 3227913)) (node (node (lf 88521223397525) (lf 17047224384) (lf 88521223397525) (lf 88521223397525)) (lf 106115288719513) (lf 53332555817045) (lf 3522871))) (node (node (node (lf 40134926016521) (lf 3342703) (lf 40134926016521) (lf 40134926016521)) (lf 24741763391493) (lf 7084410014100092207262) (lf 130857387475110)) (node (node (lf 14027071633) (lf 2080775) (lf 14027071633) (lf 14027071633)) (lf 102816082665643) (lf 128107668971721) (lf 1745077)) (node (node (lf 18143619768329) (lf 12483723322) (lf 18143619768329) (lf 18143619768329)) (lf 3288702993) (lf 1531274456545771540) (lf 3490067)) (node (node (lf 6375612447) (lf 13422420040) (lf 6375612447) (lf 6375612447)) (lf 9150449853405433594008) (lf 105180088500219139439820828) (lf 3178821))) (node (node (node (lf 1155085) (lf 3473785) (lf 1155085) (lf 1155085)) (lf 30239321546787) (lf 869299194305118384) (lf 893035)) (node (node (lf 46730922074131) (lf 138548666662936) (lf 46730922074131) (lf 46730922074131)) (lf 97318390292645) (lf 6241787981) (lf 2072701)) (node (node (lf 7969822190145161576596) (lf 12214362166) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 864788446778294416) (lf 118761685827734) (lf 3326235)) (node (node (lf 53328528793629) (lf 2080975) (lf 53328528793629) (lf 53328528793629)) (lf 106115557187765) (lf 53332690034719) (lf 3457357)))) (node (node (node (node (lf 4630585349) (lf 3277149) (lf 4630585349) (lf 4630585349)) (lf 106113677910169) (lf 9298023808194401632412) (lf 843875)) (node (node (lf 9961593105864873607174) (lf 11543830572) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 6715398561535624495238) (lf 97926090784102505085681668) (lf 7449960495)) (node (node (lf 117110136348821) (lf 12080971816) (lf 117110136348821) (lf 117110136348821)) (lf 4228243499) (lf 909391) (lf 3260675)) (node (node (lf 837756402579759250) (lf 138550948364346) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015777091735) (lf 136903761928345) (lf 3522857))) (node (node (node (lf 188423) (lf 3457381) (lf 188423) (lf 188423)) (lf 2885984291) (lf 106115691372719) (lf 1612349146651181126)) (node (node (lf 3288604689) (lf 14227767303) (lf 3288604689) (lf 3288604689)) (lf 8560118009301034123428) (lf 1646665) (lf 1007715)) (node (node (lf 118207768879251) (lf 102266124582956) (lf 118207768879251) (lf 118207768879251)) (lf 1450033) (lf 941365585509941392) (lf 3244301)) (node (node (lf 121506572230805) (lf 14228676692) (lf 121506572230805) (lf 121506572230805)) (lf 136901614297241) (lf 51133398294557) (lf 3522875))) (node (node (node (lf 84122371432581) (lf 3457393) (lf 84122371432581) (lf 84122371432581)) (lf 10773096719422698307588) (lf 175926223028272) (lf 136904835670185)) (node (node (lf 1543675923) (lf 94568200896536) (lf 1543675923) (lf 1543675923)) (lf 102266259734699) (lf 8560262142083443769480) (lf 3080313)) (node (node (lf 1261021641035644936) (lf 13423247432) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4362477585) (lf 121510599237829) (lf 3211543)) (node (node (lf 4228112407) (lf 136352864600136) (lf 4228112407) (lf 4228112407)) (lf 34638576115739) (lf 123709890977949) (lf 3227975))) (node (node (node (lf 9887797112474236461060) (lf 3219847) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 56628540153895) (lf 869298094524989600) (lf 7315742765)) (node (node (lf 46730922074117) (lf 12080873500) (lf 46730922074117) (lf 46730922074117)) (lf 130303739125901) (lf 5167947789) (lf 208915598884956)) (node (node (lf 1269787) (lf 13893025846) (lf 1269787) (lf 1269787)) (lf 3959840803) (lf 119311441764553) (lf 3211553)) (node (node (lf 18143888220177) (lf 138552693194836) (lf 18143888220177) (lf 18143888220177)) (lf 103916399665325) (lf 12913148743045081579550) (lf 3342673))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2876212835508bd 0x16ee2dd85f50c19 0x287e29585cb0c21 0x28862b586c9072d) (w 0x288e14286a10c81 0x1552512c12f0ad9 0x8740574a27892a 0xfb41864a29845a)) (q (w 0x21f43d64a2b880a 0x1ebc1cb47ad8e86 0x28be4428870945b 0x28ce36f8a319106) (w 0x4d41cb4a358dfa 0x28e637886fc946f 0x13a438d886d0fdd 0x29422b4a3b8006))) (q (q (w 0x22144024a3d8146 0x290639887d2947f 0x1c6a521c861107d 0x1c76001871b8e3a) (w 0x6c404081830e7e 0x21fc3a24a45836a 0x291e001809f0e2e 0x6c403d81830302)) (q (w 0x21d43e64a49836a 0x1184526c8731497 0x441374a4f8dc6 0x223c3d7426f800e) (w 0x2112528c7c90f5f 0x294e41c8845911e 0x96413f86330c82 0xf0423b4a558c3e)))) (q (q (q (w 0x29663d7886e94af 0x1f2c52dc8851105 0x83c23086ff14bb 0xc3412482e094bf) (w 0x13406d42498622 0x1cbe397880a94c3 0x1562531c58d13b5 0x1cc443d4a65891e)) (q (w 0x17343064a678dc6 0x27c393874c94d3 0xc423a6c7e10e4f 0x16d437d4a6b810a) (w 0x1d0c43e873294db 0x1b2a537c09f00ba 0x93c1634a7190ca 0x29d62e986fe94e7))) (q (q (w 0x219453bc88f1101 0x1c32432c6cb0dfe 0x22143b34a798886 0x17ac2ef84f094f7) (w 0x204e43a881294fb 0x119a3d9c8750f65 0x3bc0a54a7f8402 0x21144374a8183d6)) (q (w 0x21ca542c6411507 0x8243064a8790ea 0x1cc43db4a898b8e 0x2a2e09e83a68f6f) (w 0x20ba546ca5b10b5 0x18344418a8f910a 0x20ce41a88329523 0x29742334a938fa2))))) (q (q (q (q (w 0x2a5e211870c952b 0xe941d481ef0299 0x1d1443f87ec9533 0x1a7454dc09f09d2) (w 0x162c5024a9d8d42 0xf1c49a4a9f8b3e 0x1b5c4ff43cb8796 0xf1c4924aa18daa)) (q (w 0x214c3d04aa38786 0x22ac00b47a18eea 0x21d441e498f931e 0x23044f280ae907b) (w 0x167c2cb89fc93cb 0xf4c1e3896c954b 0x26fe4df8016954f 0x5e2554ca3f10e1))) (q (q (w 0x1b8a555c5970216 0x2abe3948aad90e2 0xf0415e4ab19076 0x1b8a559c36904ce) (w 0x2a3c4024ab59552 0x22143d34a8f8c22 0x1dc643f87708f4f 0x1f4a55bc5c70ab9)) (q (w 0x299e23287d394ce 0x184255cc5d30e05 0x156255dc729105e 0x1cac4184abd8a82) (w 0x141c255472b8c22 0x1c32283c4df09ba 0x10f41f84abf887a 0x2ade55a8ab69583)))) (q (q (q (w 0x216c561c8851075 0x2b1e35e8637158b 0x20ea564c367015d 0x21843d44a2f945e) (w 0x1cc43bd47a99112 0x2b2e14683a88ef7 0xcb4566c1e9015d 0x2b4641a888a959f)) (q (w 0x2b4e41f88611011 0x137221dc43b015d 0x5c56ac48b091a 0x2b66221870a95af) (w 0x222256dc61f0c69 0x1ea437e4add90c2 0x1b0437f47a985ea 0x2b8637886fe95bf))) (q (q (w 0x1f4c2334ae38ba6 0x294e529864295cb 0x2b9e43b8a4315b5 0x21da574c4b70aed) (w 0x1c345074aeb8e5a 0x2bbe14a82c295db 0x1de2578c455074d 0xccc0574779910a)) (q (w 0x2bd616c830895e7 0x2bde2cf865f0dd5 0x184257cc291015d 0x91c1634afb8b8a) (w 0x111c0574afd858a 0x2c0623c8aff888a 0x1c0a29bc5370c39 0xf4c57b4b038d1e)))))) (q (q (q (q (q (w 0x2c1622783ee95ef 0x2ba583c44d074d 0x7a45794b0986c6 0x794579c3f107ea) (w 0xb5c21c83ee9617 0x2c3e1b38476961b 0x5d221dc4390875 0xb641fa4b118452)) (q (w 0x2c5613082bc9627 0x2c5e2278451015d 0x88611081e915d9 0x1ca639488050ab1) (w 0xfc2224c44907dd 0x10941f24aed87fe 0x1fb42744b1986f2 0x2c6e25b857a8fdb))) (q (q (w 0x1bfa224c2d70891 0xb641f74b1d8d86 0x2c462cd8b10963f 0x201a590c3691629) (w 0x2c8e443880790ea 0x109437f8a5d08c5 0xcbc1624b258de2 0x15042b54b278672)) (q (w 0x2ec05c84649653 0xcec19a83ee9657 0x197425c4b2d8d5a 0x14cc35e4b2f897a) (w 0x1c5a599c35f1663 0x187c3194b3590fe 0x1c543f584e8966f 0x35419780ae8e2b)))) (q (q (q (w 0x2ce625b85728fd7 0x2cee03384a309b9 0x220259ec2950ca5 0x29dc3dc4b3f8f5e) (w 0x2d060a080ae94ef 0x28d25a1c0d5015d 0x214c3e14b458d06 0x27c21a87c38e92)) (q (w 0xdbc1e6847c968f 0x16c40d04b498462 0x10dc1f84b4b81da 0x203e447880e969b) (w 0xac25a7c27f0565 0x1afc37e4b5184fe 0x20ec4418b538c66 0xfc020839896ab))) (q (q (w 0x1bf452e845e96af 0x1a2c5acc6f1084a 0x9fc1ca4b5b86aa 0x2d7e0a283a896bb) (w 0x195a5b0c52d0995 0x1aec263869b095a 0x1c0435f863296c7 0x2d9e525876896cb)) (q (w 0x21e45b4c8350ed9 0x2db6372815d16d7 0x1643728b6b02bd 0x2dbe0f581a296d7) (w 0x2dc6198824b05c1 0x2dce13d842f0729 0x1c5c38c8745013e 0xde4094812d0006))))) (q (q (q (q (w 0x2dd604883108e33 0x1c8627487210fe1 0x95c15b47f1903e 0x2de614683a496ef) (w 0xe9a5bdc0f30399 0xe925bec1450776 0x5141d34b7f8846 0x2e0e1aa84669703)) (q (w 0x2af25c2c4950ab9 0xd6c2334b87892a 0x18d436285589713 0x2e362e38b849717) (w 0xada5b7c0ef16dd 0x125431b4b8f809a 0x2e4e0a285769723 0x1e5a5cac61f0c61))) (q (q (w 0x2e6631b8b979586 0x1daa53dca7b1009 0x2e2a5cdc79b10c2 0x118241dc8051076) (w 0x1fbc2744b9d8402 0x20ee557883a8fdf 0x1f92557c52d0c21 0x83c26684651496)) (q (w 0x292c3cc4b9f8a5a 0x21d43cc4a4b88ca 0x1b8c55485568f33 0x1b143194ba18a82) (w 0x57402987189747 0x8245724ba582c6 0x2ea614a83a4974f 0x1d0a16fc32905bd)))) (q (q (q (w 0xca604f87f910fa 0x1e6a396c72d0f35 0x1ecc5ae479b95d6 0x187c31f47b38f9a) (w 0x2eae1aa8ba695d7 0x2b923a2c745013d 0x1cc43b74bad86aa 0x1da643a87688e63)) (q (w 0x1db23b7c6830df9 0x20c45574baf95a2 0x20fe56e883e9763 0x80c3084add8df6) (w 0x2ed641f86309767 0x1eb404f4bb78dfa 0xd94057436186c2 0x12bc32147ad86da))) (q (q (w 0x2eee115843a9773 0x2a625dec12f072d 0x2a3435e4bbf851a 0xad25e1c6fd1783) (w 0x2c8c2ab4bc584e6 0x13325e4c701178f 0x12545ca4bcb8a5a 0x4b40948a46972b)) (q (w 0x2f3e3608556979b 0x1baa5e8c04d1789 0x29445de4bd38b32 0x2f562e2855694a3) (w 0x197c5ebc07109b9 0x2b4c3184bd98b3e 0x2f6e2a084950ab2 0x1c045eec83f0c65))))))) (q (q (q (q (q (q (w 0xe325efc6c30d8e 0x1cac4394be1881a 0xeb2395c52d0dca 0x28e44d04be38846) (w 0x2f9e36a8a1a97cb 0x25c25f4c35b15c9 0x2c8c37f4beb8dae 0x2b844d04bed97aa)) (q (w 0x2fc63788b4497df 0xea41d383371599 0x2fce29784ca959b 0x1db441a88790dc9) (w 0x2d564428b548edb 0x187c5a88b970c65 0x2fd65e786fe972f 0x13a25fbc6d71401))) (q (q (w 0xf041c647f58fea 0x1bc42e686fe97f3 0x2ff6368897097f7 0x220a5ffc5850ae9) (w 0x2aa42aa48839576 0x1cde43687369553 0x217255dc12902bd 0x57a600c87310ea)) (q (w 0x1b444ac4c03825e 0x301e2e28702980b 0x21cc43a88870d06 0x30144d98c098dc2) (w 0x21b43ed4c0b9362 0x21f438980028fb7 0x303636b89588e27 0x732605cc0b135a)))) (q (q (q (w 0x15a2607c085044a 0x71a2a3c5470bea 0xb641264c118326 0x98416c83069827) (w 0x305e24a883a982b 0x15ea60cc44d0e19 0x1bfa60dc0470096 0x28cc5704c1d9466)) (q (w 0x308602682b2983f 0x15b2611c52d0d79 0x28cc3814c258a82 0x1552614c68b184f) (w 0x2014615c6ff0d82 0x21c443a8885110e 0x2b443814c2d90e6 0x1ac06d480b9016))) (q (q (w 0x30be407886e95a3 0x5ea618caff0e19 0x11540574c33828a 0xdbc5644c3588a6) (w 0x30de2118b5c9593 0x30e6220843f015d 0x48a61dc1ef015d 0x4f40b941238066)) (q (w 0xe940a08af8987b 0x148c32a4af9874e 0x15042ab4c3f8a4a 0x310e09f85749883) (w 0x154636285510c69 0x1b82622c683184d 0x11ea554c5411552 0x311e57f80af06ca))))) (q (q (q (q (w 0x12aa624c3cd08fd 0x2140e244ab8916 0x16c62d883f09897 0x1d22626c24f0581) (w 0x1f0c04f474990a6 0xd241ae87c38866 0xda41ec8478989f 0x10f44fb843a98a3)) (q (w 0x22d445e8a7c98a7 0x22f60a18578916b 0x3156293869b0d75 0x1bea516c88f1459) (w 0x20145fa4c578d06 0x21c443a8885110e 0x29f2402c6e110e6 0x1df2439c97912fe))) (q (q (w 0x231253ec74310fa 0x29f404f45798af2 0x316634d86b294fb 0x1aec62dc69b0e21) (w 0x155262fc52d18bb 0x2afc48d4c618aa2 0x319621e870e98c7 0x5f2633ca330df5)) (q (w 0x2dbc0bb4c6980e2 0x23644fb8c3896df 0x1241d14c6b8886 0x2f1c37f43a3808e) (w 0x1444289830c978f 0x5260a483a698db 0x624001871b0ee5 0x1dce2e28c1e8e37)))) (q (q (q (w 0xfc2538c88f14e1 0xdac0574c6f8326 0x31ce2e98c1e98e3 0x1ee2567c0d5159d) (w 0x29641ca47b9911e 0x1efe3ea87be98eb 0x31de43b8a430c6d 0x319a63cc6f11469)) (q (w 0x1a6c3204c7b8b8a 0x31fe0b880da98fb 0xa640c0610579 0x2cd43af47178e2e) (w 0x1d2404f4b358006 0x2f5e25b8bd68e93 0x320e2a0812f0ad5 0x1902642c4b70c9d))) (q (q (w 0x315430c4c878c3e 0x322657f8c558e1e 0x2d2a540c0471501 0xcd416e41bf837e) (w 0x1d602280749697 0x12e225dc48d0975 0x123425e44b9891a 0x1ab629286ac897b)) (q (w 0x12a2354c5250d51 0x122c25344a98916 0x129624584a4894f 0xa7a152c0490549) (w 0x1494355429f8092 0xa8602482a08d57 0x52a151c0490545 0x11c0a7414b808e)))))) (q (q (q (q (q (w 0x536023814c829f 0x1ca290c5210a7d 0x14943f54073808a 0x1fae22687108a7f) (w 0x4e209bc03f026d 0x146429a4139807e 0x12c602184b08a6b 0x12d2259c0430965)) (q (w 0xf402d44b58086 0x17601e805c80b7 0x17f224fc483093d 0x14742fd45fd8a3a) (w 0x17fe28e85fe8bf7 0x152a352c51f0d49 0x104143454b890e 0xa260208288850f))) (q (q (w 0x2cea597c48d165d 0xf45374b3b8b2e 0x141e56a850694df 0x2cb2056c0ad1615) (w 0xfc5e64ad58a4a 0x2be61dd8af89617 0xa596c35b189d 0x1c7c00147258e4a)) (q (w 0xe39180028e3f 0x27a391c747013d 0x1d2c04f47438e86 0x3163a780c4813f) (w 0x3a23a3c75301d1 0x1d54074474b8eae 0x1d463a880e88e9f 0x912074c75901d1)))) (q (q (q (w 0x1fcc27442458f0e 0x14163fb850489d3 0x16ba2a5c8010a95 0x20642d747539036) (w 0x19ce42586728b5f 0x1b2a3aac8670d95 0x21ac365475790d2 0x1d4644787508d97)) (q (w 0x16ba122c88f0489 0x21843f345af911e 0x1e1e43088488eb3 0x14123f3c86110bd) (w 0x20d43f4450590c2 0x1fce41a88148fd3 0x1d2a062c8350189 0x22143dd474b906a))) (q (q (w 0x1d1e44287468f77 0x1d523a9c8850ea5 0x21d43f24755910a 0x1d3e43a874e8fcb) (w 0x1eaa3abc8750ead 0x1f543cf47ab8faa 0x3a63ea80e88f3f 0x21323eac87d1041)) (q (w 0x21f43a147f790fa 0x1cf643f873c8e87 0x1c5a3ecc87f0fb1 0x21fc3f6471790fe) (w 0x1f7e43687de8fdb 0x1d823adc86d0eb5 0x21b43c5476190da 0x1e3e436878e8f17))))) (q (q (q (q (w 0x1c7a2a5c86d0a95 0x20a4001471f90a6 0x27e414809e8007 0x1ce2274c82909d1) (w 0x1f1c3a047398f8e 0x1d963e387648e83 0x1e123bbc7c70eed 0x1f1c3c947858f8e)) (q (w 0x1e963e387a48f27 0x1c923e2c7c70f89 0x122c00b47258f8e 0x13ae27580168917) (w 0x5a240c481002d 0x13bc00b448d891a 0x1f1e458801689df 0x5a400c9bb002d))) (q (q (w 0x24a400b4815928a 0x206e4ea80169033 0x5a410c909002d 0x257400b48299386) (w 0x21264d28016906b 0x5a425c979002d 0x23ac00b484d939a 0x217e4e8801690a7)) (q (w 0x13c200bc9c7002d 0x2c27840138026 0x5600a84f08017 0x12ca258c4850961) (w 0x121425a44b3890a 0x12c628d84b0896b 0x12d2259c51b0965 0x148c25d44b58a36)))) (q (q (q (w 0x12e629184b88977 0x120225ec5230979 0x12c24644819166 0x13c601d87c6891b) (w 0x2002291c523165d 0x227c40a47c79172 0x205644d88189003 0x208240cc8d91035)) (q (w 0x2314414481b912e 0x20a646089be9043 0x212241ac8a31069 0x229c4254849915e) (w 0x2136468884c9097 0x217a429c89310a5 0x232400b485f91aa 0x2b605380ac802f))) (q (q (w 0x1c622d8c4050b61 0x4c4244719807e 0x26ac00589ab05b2 0x6760ce84ee90c3) (w 0x5f40b98581029d 0x175437687ee90cf 0x21a638186fd0b82 0x10ec057818f07e5)) (q (w 0x21b63118a7090d7 0x21aa43ac62114e1 0x21f61fc836506da 0xe243fc44d07dd) (w 0x20aa17fc2ff05fa 0x101453548858e4e 0xd2c33c8a9a911f 0x10140428306912f)))))))) (q (q (q (q (q (q (q (w 0x7ac077814e913f 0x173410481b09163 0x1b34368896e9183 0x23ae1aa86bc9193) (w 0x1d3628d874d0969 0x242613b82510565 0x1af2494c79910b9 0x9dc585494586a2)) (q (w 0x54009884c92bb 0x269654b8bbc92f3 0x25c24d5ca9712e1 0x9ec4ae49bb8e1a) (w 0x26fe02c8b6092bb 0x270e00a80131035 0x271e00a8013131d 0x68a4e6c34d08bd))) (q (q (w 0x27460e681c9021a 0x275600187a305a1 0x1332597c52b1535 0x46c0e64b61892e) (w 0x1641ad8b9e979b 0x313e3438b90973f 0xb42645c35b08bd 0x21323d0c1890f42)) (q (w 0x25b2646c11b021a 0x324650b8c8f8daa 0x2c41a4c939192 0x155a64ac0150026) (w 0x161430b4c978a8a 0xd3c03c82f49933 0x326e386895280f3 0x1d4264ec70d1235)))) (q (q (q (w 0xaca64fc5450252 0x14c5854ca1809e 0xada651c16302ba 0x181435e4ca580b2) (w 0x14c1068162994f 0x25e600589789953 0x2c0623f836d1601 0x1942655c6cd191d)) (q (w 0x2c4e34cad8cb2 0x32be24a8b8a938f 0x9fc658c61f0c85 0x1c8c3ef84b29967) (w 0x17f43ea877c996b 0x169c02981d7042a 0x155c0af815d1906 0x1ed451f8b690fe6))) (q (q (w 0x1df609785410f62 0x186265bc8c9142d 0x1a6c35a4cb98a4e 0x16dc2e187f49977) (w 0x32fe24a8634997b 0xd44343852d158d 0x33063f38cba958f 0x155a661c3370541)) (q (w 0x1ad2662c0fd0b8e 0x4c4254ac5958a 0x331e4bf80150016 0x1c22664c9ab08bd) (w 0x532665c6b50d36 0xe941d481ef01d6 0x333e12c8632999b 0x332264ac9631929))))) (q (q (q (q (w 0x2b0c3f14cc986b6 0x334e65d870a99a3 0x335601f803d02bd 0xeb24e1c00b1385) (w 0xea266bc273024a 0x11043d64cd98ae2 0x316a66dc47f08f2 0x316e22f86b50846)) (q (w 0x337605580a306e9 0x337e2a185b70aad 0x338633b86210c65 0x2862671c0ed0241) (w 0x102c4a84ce594f2 0x339e19f835108fe 0x316266dc41319b5 0x4c40a4c598cea))) (q (q (w 0x1fba674c00b002a 0x9b41c64ceb8d0a 0x24b64968ce899db 0x1fb2674c48f0071) (w 0x338431b8cef8936 0x29c4316855899e3 0x94c12d87170a8a 0x33846778b8a8c5b)) (q (w 0x127438b4cef8c5a 0x1b241bf83810ab2 0x15445384cef99de 0xdfc679c2530c46) (w 0xd7429980c499eb 0x122453840c580a6 0x29f410a4cf7890e 0x151459a813899f3)))) (q (q (q (w 0x83406241398a82 0x2cd666f8cee818b 0x3dc07f8cf50e2d 0x169c2ab4cfb966a) (w 0x82c2324cfd8a86 0x109c22f4cff86b2 0x10a42304d01868e 0x120c2ac4d0383f2)) (q (w 0x19c43f64d05890e 0x29c41f485bf0ba2 0x1ee42a281830aae 0x33f42d74d079a0a) (w 0x16be2a181850b7e 0x1762684c4f50c21 0x150455e855709f6 0x1d2440e88270bf6))) (q (q (w 0x15622fdccfd0e86 0x182240ec55709f6 0x2cd2685c52b0b86 0x21c4561886f1a0a) (w 0x21ec3988cd50e8a 0x20743f64b358dc2 0x2cd436086f31a1b 0x335466f8d050e8a)) (q (w 0x2cd6370887b0e62 0x183a687c3250d75 0x1192688c5190a3a 0xdfc4364d13884e) (w 0xac2436c7f50e4a 0x1aec35e83250c5e 0x18bc35a4d158692 0xd2419183270562)))))) (q (q (q (q (q (w 0x34661ad8a669a2f 0x207c3a4869f0e41 0x13d42ae45d98bb2 0x7e468c481f89ee) (w 0x147c35d4d1b8852 0x17dc3064d1d8a32 0xfc01e81609a3f 0x348e31386429a43)) (q (w 0x25da692c5b70c19 0xaca67bccf706f2 0x56415b4d2780b2 0xadc0ac84649a53) (w 0x1d1434f87ee9a57 0x214a696c7170e3a 0xad2697c10d0236 0x118200ec2b1003a))) (q (q (w 0x81c3084d318412 0x14c10581629a67 0x34de0ef8b6c9a6b 0x34e6086811b131d) (w 0xad269dc2530c65 0x9dc1bd839902aa 0xd441ad89409a7b 0x3506211870a9a7f)) (q (w 0x32ec10789711a32 0x1b9443b87e706b6 0x21dc3f38cca9977 0xf62665c6e512e2) (w 0xcfc23f847b0886 0x32ec4ac8ccb1a87 0x25a2665c9710db6 0x19d41ad86bd1972)))) (q (q (q (w 0x1a6c6a186b49a8b 0x332c6a289590e12 0x1b6c383867512e2 0x1b5437288770fce) (w 0xd6c1078ae49997 0x9645d18cc49a87 0x24ec343893b11fe 0x350c4ac8413082a)) (q (w 0x1b944388ac3147e 0x21ec5208cc89747 0x341c38b4cc98dca 0x90436386bf0ff6) (w 0x1e440f804f0a6a 0x329415882ef0c66 0xd4412c86bd056e 0x105449d88ff0d0e))) (q (q (w 0x2e8c66489590826 0x341436a8ccb12c2 0x1e7c3d5886f19aa 0x2b0c51f887b0e62) (w 0x1b9443b87e710e2 0x10546a189589747 0xf64065847e9993 0x332e3858ad915fe)) (q (w 0xcfc0428aff08f5 0x332c34d86b50d32 0x19d428a8cbb12b2 0x23fc6648707039a) (w 0x1b54451896312e2 0x1b9443b87e70db6 0x1a6c65c86b28a2b 0x19d46a289591996))))) (q (q (q (q (w 0x258c4518707039a 0x964694496392d2 0x256469f893b15ca 0x23fc4b18415083a) (w 0x3f428a86d512e2 0x1e7c36d8ba301e6 0x1b9443b87e710f6 0x108c38689f48a2b)) (q (w 0x14c0ff816292c7 0x2e8e1a782b683ff 0x2b9265cc6d512ad 0x145465c4cbb8402) (w 0x1b5447045159926 0x2bfa28ac5151973 0x2a844b24cc9810a 0x4c42f45158a2a))) (q (q (w 0x332e4f980150016 0x207c2ec8c971a59 0x1d122ecc6b50d7a 0x207e35a8cf1064a) (w 0x1fec3a285351a1d 0x341e40f86850fda 0x1af419283290a69 0xe0438e43298d6a)) (q (w 0x18ec13c8a711a1f 0x27c39188550d4a 0x61c3a34279864a 0x34ac38e81570702) (w 0x1d0c213827508ca 0x1aec29a87fd0ff2 0xadc027805304f2 0x138c1ad8ca50562)))) (q (q (q (w 0x156213ac6f509ce 0x1fd4392854501ee 0x9e634286770c5e 0x61c213832107d5) (w 0x1fe438e87430702 0x16402985350ffa 0x9d20c3c6f509c6 0x1d1e683863b8a86)) (q (w 0x341e1d78443074d 0x2e945b68987024a 0x151407b85570c0e 0x1ad435e852b1a5a) (w 0x1ebc4f889cf11a6 0x28fc43d873110de 0x1b9443b87e710e2 0x94c13c86bd0a66))) (q (q (w 0x27c44e788d304b6 0x21dc3f38871147e 0x110c1d24ba58dca 0x1d1413d8987075e) (w 0x14c40f86850fda 0x338415882b704e6 0x27c44e788d3174a 0x21c4561887b0f3e)) (q (w 0x207e37288770fce 0x338467886850fd9 0x4b46838986974b 0x10c41cb4cf1824a) (w 0x3fc67a871c9a53 0x1c8c3a28cef01ee 0x9f613e864099df 0x1ad459b8ce10d49))))))) (q (q (q (q (q (q (w 0x21541a8868704b2 0x2b0c43b87e7013e 0x29046808d1b10e2 0x21ec1a88ae50416) (w 0x33ec1944d2b8dca 0x14c35f849b0e8a 0xadc3198637064a 0x96435a8ca50562)) (q (w 0x1ad267dc3510d0e 0x9ec1cc4d458d3e 0x1c661bc87230e32 0x21bc1298d0f0c59) (w 0x1fd2316c871147e 0x18d437986f50936 0x1c74311825319ea 0x344a687c7270e46))) (q (q (w 0x2f8c1ed4d47841e 0x286a5f1c45b19fe 0x3f40f98b6d19e2 0x33fe4b7840d1232) (w 0x21bc677862d0c75 0x2b0c51f879f1482 0x350c43b87e710e2 0x34d468d87450e46)) (q (w 0x18b6372887b0e62 0x1bcc37a881d0fe9 0x96c13a463b8d82 0x18ec677862d0a86) (w 0x1e7c520886f0e4e 0x1f9c4388ac3147e 0x1cc469a8d1b10ee 0x9d66a186e510f6)))) (q (q (q (w 0xad22ecc2790bb1 0x18bc35a8329030e 0x138c2a185591a2a 0x61e1ad82530bb2) (w 0x61c67087470561 0x1e7c520886f0f72 0x1f9c4388ac3147e 0xd6c65d8d1b10ee)) (q (w 0x1b9443d87311a6a 0x156413d8138830f 0x329424a82b504a6 0x1e7c0c3805916d6) (w 0x1b944388a3f10f6 0xada09cc35b1a36 0x4e40c3c04f04b6 0x1b9443d879f04ea))) (q (q (w 0x34aa09ccd4306b6 0x4e213ac9f111a6 0x267c4f889cf11a6 0x351c687413991ee) (w 0x3fc07b835b018a 0x18b60f68c548bb3 0x9cc0928be30719 0xadc15a8161049e)) (q (w 0xc4c68780530416 0x273c469862d015e 0xd6c46a89f313e2 0x23dc07f80f701e6) (w 0x2142ec8a0d1436 0x73403b8cfb12a2 0x1b6c09c80f3038e 0x21e44f889cf11a6))))) (q (q (q (q (w 0x1cc43cf8a4110de 0x1f9c4388ac3147e 0x1b9443d896f10ee 0xd6c65d89191a36) (w 0x254209cc8f7133e 0x246409c841704ea 0x267c4b7835b1976 0x12c4321413991ee)) (q (w 0x145409c89fe84eb 0x207c4da41399926 0x21c451f8cdf1436 0x25722ecc96f0dca) (w 0xde41cb8395030e 0x11ec2118443130e 0x102c64480b106da 0x273c4698cfb12a2))) (q (q (w 0x1ebc46a89f313e2 0x110c1d78478830f 0x23dc0c389fe8c5b 0x17644b78a0d136a) (w 0x28fc43d879f10de 0x21dc3f388711586 0x27fc47b8a1b0dca 0x27842938b60830f)) (q (w 0x257430b85830c32 0x2ef41cb82ad140e 0x261c2118379072a 0x2cd41d7847b141a) (w 0x27c44e78ce70816 0x21c451f886f0f5e 0x26d437288790fd2 0x25441ae8349067e)))) (q (q (q (w 0x27fc0c3896f06a2 0xde41cb418791ee 0x18b45b6898703aa 0x1b9443787af19e2) (w 0x286c0c38cff12de 0x61e4ff88f7136a 0x2c40628c891419 0x234c69e871d0e32)) (q (w 0x23544f989f1139e 0x1e7c43787af10f2 0x1b9443b87e710f6 0x73403b80ff01ee) (w 0x1034316898701e6 0x3164b780fd1232 0xd4423d8cc912a1 0x176646a89f3067e))) (q (q (w 0x17640628cf11a51 0x734316898706f2 0x3f44b78919081a 0x1ebc50d818701e6) (w 0x23dc4ff86e510de 0x25741cb40c5936a 0x9dc1584187872a 0x13c5bb45d984a2)) (q (w 0x1d1e2ec871d0e33 0x31240fc81d1475 0x324c28a899f0272 0x4e634e863e818b) (w 0x145649b86d5123d 0x3cc53240c5818a 0x33546828a9a93e7 0x2cd63118d3a94cb)))))) (q (q (q (q (q (w 0x2d8628c851f0d65 0xfaa5abcb571149 0x15520ecc1df03b2 0xfaa5bbc4870906) (w 0x1bea5f1c1d503a2 0x32262e78c558d12 0x2454086811b002d 0x103420588fc9977)) (q (w 0x175e3f885d69993 0x1fc60fd812d02c1 0x119a673c33f0d69 0x33c61ac8cef8416) (w 0x33ee46389c51535 0x33fe46b89d31535 0x2e2a687c5430aa9 0x2b0c51f849d04b6))) (q (q (w 0x7e41938a9a9a2b 0x117c37686ef0b9e 0x33c437e870308ce 0x34ae14d86509a37) (w 0x34e44c7808b0399 0x296c51c80c49a73 0x2a6a69dc6e510e2 0x1c7269ec895120e)) (q (w 0xe926a1c7ef0c46 0x1a0c69d4d4784e6 0xd246a24d3b818a 0x352636286429a8b) (w 0x352e1bc812d1a51 0x18c25b9c37916e5 0x7441f24d4d8c42 0xc9418d82b083a3)))) (q (q (q (w 0xe042a287549a9f 0xdfc31187549aa3 0x46c08688289aa7 0x10a40e884609aab) (w 0x74c0f0860c83a3 0x356643d86e49aaf 0x73225ac4b50995 0x18846674d5b810a)) (q (w 0xd6c68d86b49abb 0x296c4c9898d1152 0x262c43b87e710e2 0x265c372887b1482) (w 0x1a0c69d80c511ca 0x30dc3524d1b818a 0x1af434d83490e1e 0x215430c85270d66))) (q (q (w 0x18b44cd84e912e6 0x1bbc4d085c50b9e 0x1bf438186c30dda 0x29aa316c993131a) (w 0x6346234a6b86da 0x71c11d80851a72 0x1fd44818725039a 0x9c07980fd01ee)) (q (w 0x268461685570d1a 0x1b0437686ef0df2 0x22a44ca88ab168a 0x18b451f8993131a) (w 0x21c452d88770fce 0x265c372886f0f5e 0x1be6345893e831b 0x21bc3d7862d031a))))) (q (q (q (q (w 0x21dc3f3887114b6 0x2fd20c6c9970dca 0x103448180fd0ba6 0x28fc0628d1b031a) (w 0x265c372887114b6 0x34ec4ab8d3b11ca 0x277425b8a02818b 0x18b64f48cfa831b)) (q (w 0x1552455c5c51839 0x15724c9c887100e 0x1fd24eec887100e 0x10bc3914a038b7a) (w 0x171452f4c378862 0xe34079855894bf 0x18dc318824f0d8a 0x25aa623c807107a))) (q (q (w 0x2a7267dc95f0cb2 0x1af435a85330a56 0x6040f981b0953b 0x19b63368a709a37) (w 0x34e6299820d15f5 0x202253fc35b14fd 0x104449d4d3b8eb2 0x1fcc3da4d5f91fe)) (q (w 0x2c062058b009ac3 0x16f46b1c9930dfd 0x1ddc3fa4d658a86 0xf9433581890eef) (w 0x1b142aa4d6787c6 0x35ae24a8d698c62 0x35b62ac8a7b02bd 0x2b8a6b7c68f199d)))) (q (q (q (w 0x277607e85d313ba 0x1fd4679825b0e49 0x19f436485450aa2 0x35ac6b285550d1a) (w 0x201c4408495170a 0x171437f8887107a 0x1bf454686b299e7 0x290c44486fc9ae3)) (q (w 0x20c63b488309ae7 0x1ad26bac27f0569 0x35041ca4d77951a 0x350613f86410d36) (w 0x1c0a6bcc40d1205 0x1f6439a4d7b952a 0xdf438b4d7d893e 0x1a1c5cb4d7f86f6))) (q (q (w 0xea26c0c25906a2 0x19fc6ae4d838766 0xe9c14e8b409abb 0x2d061db8c39074a) (w 0x361602780fb02c5 0x2dfa547ca8f1709 0x1cf43a24b7f84e6 0x6c40da81db0102)) (q (w 0x361e24784d88e7b 0x131a562cac50c61 0x16142b94d898d5e 0x363612582dc9b17) (w 0x35865de8d611905 0x18da198c3311b19 0x363624a8b8515a6 0x190c38b87dd0961))))))))) (q (q (q (q (q (q (q (q (w 0x1c2a6c7c5410a8a 0x1f9c3e743398672 0x364e0fe84609b23 0x1d5c4434d95885a) (w 0x25cc37889869b2f 0x26564ca89c69b33 0x5724e3c35b1949 0xec45df4d9b8406)) (q (w 0x36765118b0a977f 0x1ad26cfca97072d 0x29ec0ae4da19b22 0x1aaa53dc2010aae) (w 0x368e38687090676 0x8ac6d2c36f08fd 0x80c2e38a8e9b4f 0x1aaa547c52d01fa))) (q (q (w 0x36a63868709088a 0x1ad2332c6390cc9 0x1b240c34dab8d0e 0x2cbe2998b2e9b5b) (w 0x15a2675c67719d5 0x3ac0a74daf8a82 0x1cec03f4db182fa 0x2a4c3074db38e86)) (q (w 0x36d630286ba9527 0x11da286c50d0955 0xa6c1d64db78f5a 0x36ee36889569b73) (w 0x36f626c848f0c61 0x319a6dfc5f9168d 0x34ec2664c678d7e 0x29a61018a689a77)))) (q (q (q (w 0xbe01780370585 0x2fb2548ca910dfd 0x1bf25f6c5410b8a 0x225c54d8dc18dda) (w 0x19e46e04dc38696 0x37162da85569b83 0x371e31886bf0df5 0x1c0a6e4c65b1679)) (q (w 0x30e46db4bc19782 0x2f0261cc22b0436 0x1afc3184db786a2 0x1e1e3c388089b97) (w 0x37362fc85f51535 0x119a6e7c04d02f9 0x18da6e8c3590422 0x84454d4dd38d06))) (q (q (w 0x117c2338d950856 0x375e1ad82b09bab 0x1bfa6ecca3f0aa9 0x37762dc8ddb8dde) (w 0x2ed26efc5c91b85 0x131a5dac7030d8a 0x1c0a668c63119a2 0x1b0c37e4de18b72)) (q (w 0x3796211845e9bc7 0x57a6f3c0f50e39 0x3fc38b4de981ee 0x37b60af8deb81ee) (w 0x3092562c6831589 0x28ea6f7c12f095e 0x15b26f8c67d04a6 0x35fc3a24df38d92))))) (q (q (q (q (w 0x37de2e2860c9beb 0xaac0af4df9841e 0x9ec13b8a468557 0x1af43f3876a948f) (w 0x37ee106835d02c2 0x225a6fec8230bf9 0x37fe1af88978d12 0x2b7e2e28adf17a9)) (q (w 0x119a700ca5b147e 0x1bbc44b4e03841e 0x1bf244bc6ff0e06 0x377a702c6ed0d02) (w 0x225e21688970b72 0x1902441c8830e05 0x377e5ae827f0d8e 0x15a2703c1910b65))) (q (q (w 0x372c37e4e099a92 0x2ec05e86bc9c17 0x8ac10d80ae9c1b 0x384654386de9c1f) (w 0x384e18d83170c81 0x5e270ac78f0e45 0x5ea70bc17d03ce 0xb0270cc3bb0282)) (q (w 0xd7c2334e1b84e6 0xeec5774e1d840a 0x387e517863295df 0x388638987d7093d) (w 0x388e158879b0dc5 0x2aaa2e0c5c11bb5 0x5041d54ddb827a 0x350e3108d429c4b)))) (q (q (q (w 0x1b8a713c2730579 0x38ae3638e299c3e 0x1564716c6c50c61 0x38c65e786fa9c5f) (w 0x1c22155c2ab0731 0x161c0a54e338a4a 0x1234410857b0ae6 0x9320a5c013002a)) (q (w 0x2d0a199c333066e 0x243c4e141e583ca 0x134626884b8921f 0x31c24e1c5cd1521) (w 0xdac1384b43865a 0xb0c16280070022 0xea42b884d11532 0x7bc05786eb0096))) (q (q (w 0xcec61f804b0752 0x1b4459e83a50ca2 0xb0a138c65b052a 0x5f2268c2bf01a2) (w 0xb142cf8acf0246 0x4f40a2806b0972 0x7bc05784d104e2 0xea41d2804b0676)) (q (w 0x1b3c3688b3d0ca2 0x48e32d8295187e 0x3102138cc0b1369 0x192c25d45718ba6) (w 0x5dc015817a9533 0x30fe039817a9817 0x195a638c29b0751 0x53271ac651099e)))))) (q (q (q (q (q (w 0x1bcc1f2414d83d6 0x1d243ba8a9b0312 0x1b3c36889649c6f 0x38ee20b838c9c73) (w 0x2cda71eca5b15c5 0xcf47074e3f8d06 0x383c23a4e4188ea 0xd544a54e4387f6)) (q (w 0x143c2554e45935e 0x174c40585569c8f 0x2a3437d480b81fa 0x2a3634185c50d6a) (w 0xda41b782dd10d5 0xe94148828d1c86 0x532721c43707f6 0x2cfc37d414d81de))) (q (q (w 0x2cfe1bc86f1073a 0xb1a6a4cd490ad9 0xdac0308e4984d2 0x1a0c6b98e3e9c97) (w 0xa4422983a49c9b 0x80c2e688829c9f 0x11c02483a89ca3 0x296c2da87029ca7)) (q (w 0x28fc52d8c2a9cab 0x173410488829857 0x201c41e8d689107 0x36ea72bc701110e) (w 0x394272cc6f11832 0x1aac3844e518a5a 0x174c07e8bc89cb7 0x11147074e5d8a82)))) (q (q (q (w 0x19ca72fc47f08ee 0x395a339c69d059e 0x336425c4e61892a 0x33666e482950096) (w 0x37261d481ef0749 0x2ee2297c52f0999 0x296c3814e638c3e 0x399e07e8b8c9ccb)) (q (w 0x11dc23c83671c1d 0x34ee69d85549cd3 0x1ad225cc04b0971 0x15d21a2c687068a) (w 0x3202267c57b099e 0x10dc1d24c8184d2 0x39b624a85589cd7 0x39be06080bf0d71))) (q (q (w 0x36c28b81bb0341 0xbec17b82fd07e2 0x20c0038037005a 0x54009881885f7) (w 0x53c0bd42fd93ee 0x366a738c0a300d6 0x37643f14d9b825e 0x39ce37a8a709bb3)) (q (w 0x125432187870ab1 0x1e1e30f8541095e 0x1b2a53dc5d314f5 0x37d273acbbd0f6e) (w 0x4e26fac053009e 0x1c943f087f50962 0xbf209cc5430a8a 0x206217ec9f70016))))) (q (q (q (q (w 0x7340e3808b0326 0x36ec4ce4e77880a 0x12ee02584ba933b 0x148a25ec04b0979) (w 0x12454c45238096 0x25e64f789789533 0x35524f7c1111a5d 0x33246af4d2f823e)) (q (w 0x2b605180ac9aab 0x29aa3a6c0430e99 0xef40914a6b8822 0x32061b58c808247) (w 0x359264fc37d193d 0x394c5664d5f8dde 0x21ae1fd886a959b 0x33fa69ec90d1a79))) (q (q (w 0x445df4cff93ea 0x35962418e20977f 0x16ba6ddc3b51c85 0x121c6d645af8dea) (w 0x291e0208a469b5b 0x2cba6e6c51d1b99 0x104461c4b2f8a32 0x30e628e8dbe8823)) (q (w 0x30c26dfc03d1be9 0x147c6964c319c66 0x363e3628d8e9a5b 0x37ea54ecd1d1539) (w 0x14742fd4df58a66 0xca668e83288bf7 0x21b268ec35f1b85 0x2941bb486d8906)))) (q (q (q (w 0x12c32a437186e2 0x3dc64f43778092 0x2efe0078bbe8cab 0x29ea563c259158d) (w 0x121c6c74a7b81fa 0x363e0298df4993f 0xca26e1c0a50d55 0x1ac0b943298082)) (q (w 0x65c2d94df5879a 0x292e52582b49bf7 0x217a710c2611825 0x12d2719c26504da) (w 0x4bc58587dd0a62 0x58c0b080ff1bd6 0x9ec13b87690fca 0x119452587cd04fe))) (q (q (w 0x84a25ac35b00b2 0x2ac466747e594fa 0x17243814a7d8c3e 0x34461d4e438d1a) (w 0x11423f8479065a 0x39e60cb83f09877 0x38c273dc2d7060d 0x398273eca3f14b6)) (q (w 0x14c0b04e618d1e 0x22c1884e7f841a 0x1a3c12c87a89d03 0x3a162e2855c9d07) (w 0x38ba743c1970391 0x12545634e89892a 0x21ce4398618958f 0xfba21cc43907e5))))))) (q (q (q (q (q (q (w 0x3644394e8b887a 0x8bc72f847915fe 0x2f82439c8a712fe 0x18cc079897f849e) (w 0x1b744388ac31cfa 0x262272fc5c518ce 0x1a0c72f898310e6 0x1b444c286d5130e)) (q (w 0x397e36b898090e7 0x39f4438487390e6 0x3dc64b4e8d8dca 0x345607f8d14992f) (w 0x2c4e20281971625 0x725f9c05717e5 0x147c3a2871706b6 0x1a0c5cc8ca49d1f))) (q (q (w 0x239c4d389b5124a 0x32965618dd29733 0x32943cb89c712bd 0x2c7a652c91f11c2) (w 0x17bc00a4e91880a 0xcb443e84589d27 0x3a5e1ad8b969d2b 0x5274cc6950029)) (q (w 0x24400a4e9b9626 0x2c4c2028c151d3b 0x3a765898e9c9d3f 0x732750c4b90cad) (w 0x3a4c0e44ea39d26 0x24c2749cb13080a 0xd6c48f4ea586b6 0x36466c8845e9d4f)))) (q (q (q (w 0x247c4ac8d1912d9 0x3a7c5dd81f10846 0x3c36786d7159e 0x2b0c52d8b649777) (w 0x1b7c754c8711d3f 0x1b7c5178b369d57 0x28647558a131d5b 0xf640898c0f0b6a)) (q (w 0x10dc745843b08fe 0x322a757c4050da6 0x3ace4ac8eb18fa6 0x24ce7598ead1265) (w 0x284449a8e971309 0x25c422689331366 0x1eb475749338846 0x1a0c50b49339266))) (q (q (w 0x542f785169d2f 0x21c45618635091e 0x1a0c50986df0c3e 0x7b419680af01b2) (w 0x3a4c74b8675061a 0x2c4c16c8e9d1776 0x24cc3678405001e 0x7b400782d90d9e)) (q (w 0x3a743698bbb1d26 0x74c74749338dae 0x288c13f837d0736 0x1e7c4aa8b5d1bbe) (w 0x21ec22687af108a 0x187c4b88a6710de 0x256c4ac896b0dbe 0x117a6efc4231142))))) (q (q (q (q (w 0x377c4928e8f8fa6 0x2c44b68ddf8846 0xcfc196887d015e 0x8ec499824f060e) (w 0x7b400782d90d9e 0x3a742028bbb1d26 0x2d0c60a49338dae 0x2eec74981ed1266)) (q (w 0x24ce74e8405001e 0x19d45a1c24f0c65 0x2c225ddc30d060e 0x2c260078c1506d6) (w 0x24ce2028933163d 0xfbc757c4231d1d 0x101419f887d124a 0x3ad636b891e9d67))) (q (q (w 0x303a710c28f1c41 0x1bec47085b50226 0xe6c15a86c302ae 0x1ebc3cf8a5b072a) (w 0x299c437887b10e2 0x25b44aa89590dbe 0x3a4c0f680af12de 0xcfc43e8acf0cea)) (q (w 0xa6414d8307061e 0x3c16c8273048e 0x1b4c36786d7080a 0x24cc7108e9d1d6a) (w 0x25ba75bce910846 0x3aee3698eb98dae 0x123c2508ca51731 0x44c0df80150a2e)))) (q (q (q (w 0x3a8c0f6824d049e 0x322c5aa87ca8943 0x3642508eba96ab 0xcb474981ed015e) (w 0xcfc43e8303159e 0x1b5c202800f1626 0x3a447108e9d0da6 0xb644998eb7049a)) (q (w 0x26cc7458a188943 0x36a652c42316aa 0x149c0f8879f171e 0x217435e8a6710f6) (w 0x2564708835b0dc2 0x108c4b88e8b162e 0x93c1868675194a 0x1b3c7488eb7049a))) (q (q (w 0x388475a86d70942 0x3c16c8e9d1266 0x1b5c369896f080a 0x24ce74c8a1a8943) (w 0x3a7443e8b8f861a 0x10140078b1305b2 0x3a74499830e994b 0x24ce2028b1305b2)) (q (w 0x145c079848f1075 0x36400a85f1039a 0xfbc567832d06ea 0x9841278ca51436) (w 0xb6474e89330606 0x2804202800f1626 0xb6474e8b8f0942 0x2982499c4051626)))))) (q (q (q (q (q (w 0x93c35e82b70a4e 0x298618683070cea 0x2e3e15882730499 0x32964da8eb1126d) (w 0x99419f8eaf12b1 0x329474c830f061a 0x2c242118e8b1626 0x10141f78e9d08a2)) (q (w 0x2d7a499c93305b2 0x12545cf4ca5877e 0x23844af896512d2 0x2c4c2f88014973f) (w 0x1ab2749c4050e0e 0x3a4c4b7432f865e 0xb6474e830f04ca 0x108c58f46ad880a))) (q (q (w 0x3a8e36383949d27 0x1e5c3d78ac30c66 0x722757c2b10f2a 0x3a6465b4eb78a22) (w 0x1ab658986ad1266 0x39aa499cc6d0029 0x9944b84e998772 0x2e442da8adc9d7b)) (q (w 0x1a0c254895f0a2e 0x166429b44a992ca 0x1a6c54689690bd6 0x259425486590ca2) (w 0x1ad413d86a48953 0x213c3d7885d072a 0x18cc3f68839107a 0x1b0c35f86ef0dda)))) (q (q (q (w 0x2c5c27980d90952 0xfbc00a8423159e 0x256c4b089551d7a 0x12840048b13049e) (w 0x1014186833f0c72 0x99416c800f1d3a 0x2e62254c6ad0d06 0x145e4d689a7092a)) (q (w 0x145c29bce9316a9 0x195c32c84b9194a 0x98437b832f1a56 0x93c1868683067e) (w 0x21f425482d910fe 0xb6474e86ad061a 0x12a62508405001e 0x145e32c8ad50ca1))) (q (q (w 0x238434d8ca51d41 0x1e7c42e89c70d6a 0x257c5c88843107a 0x145c4ac89651d4e) (w 0xb64202887f1d32 0x14dc4db49c78cea 0x24a435a4a8d880a 0x134138835b056e)) (q (w 0x1ba434d817b0c2e 0x12e432b86530dce 0x1b9e12786f71162 0x26b44d885c51b19) (w 0x1b9c64c895f16aa 0x93c11281cd01e6 0x2e7c4ac46e78846 0x1b9c09081cd1452))))) (q (q (q (q (w 0x108c2278b171266 0x4454683ef07ea 0x12a418189c70cea 0x3c0048b1305b2) (w 0x93c1328261080a 0x1b9e74e84a10d5a 0x9c637b8b5504e1 0x9c451485990c39)) (q (w 0x93c35684230676 0x3c589801518da 0x142c58f82d9080a 0x1b9c32c8651002a) (w 0x2c4c25483030cea 0x31fc21d4271880a 0x25c2373c47b08fe 0x21f418382651d16))) (q (q (w 0xb6474e8405001e 0x36e40b483a48dd3 0x145c36c41698536 0x21fc35686f70942) (w 0xb6414d824d04ca 0x271c49c4517880a 0x9341278265061a 0x101416c887f0536)) (q (w 0x2b5469549299c42 0x3a7428b89290cce 0x101443f8e210942 0xcbc695451785b2) (w 0x145c43f8e210cce 0x24e2494c40505b2 0xc0c43f8e210952 0xb6428b829b049a)))) (q (q (q (w 0x1b62494c929080a 0x99428b83030952 0x128416c829b049a 0x32b2499c6ad0dee) (w 0x24cc7598935065e 0x21fc14d85171252 0x3884202800f05b2 0x91c3748270865f)) (q (w 0x166432c84e084e3 0xc3c12384a88a2f 0x12a674e82d9080a 0x34b232ccc750dc1) (w 0x2e6c0af49298b7a 0x2c7a499c059056a 0x1ba405280a308b2 0xdd24e3c405065e))) (q (q (w 0xdd6183824d0656 0xb6420289c71d7a 0x271e3748e211d3a 0x1fe43f68d450e85) (w 0x1af402c85350ff6 0x39f43f382b50b7a 0x21dc10781f90f3e 0x1b9468c887b10e2)) (q (w 0x1b444c247f986b6 0x3cc08888e30ff2 0x1a0c2798511039a 0x25dc4c088a512fa) (w 0x93406a8273002a 0xcbc4aa8265060e 0x2c4c74e84a10d5a 0x10141f78b170162)))))))) (q (q (q (q (q (q (q (w 0x35923fcc00f05b2 0x120c27a84c51252 0x18c401f81d30df6 0xe6c15a86c306fa) (w 0x9cc12d86591d46 0x1ad4181824d171e 0x296c3f38a610d7a 0x7c43d7879f1586)) (q (w 0x21bc43d887110ee 0xd6c11d86e114ce 0xe4a181c0b10d06 0x1c746bf805b0252) (w 0xf43fe87fb0e6e 0x1cdc3c082128727 0x19543a7805b03a6 0x55c1cd465986fa))) (q (q (w 0x1964389873300b6 0x14d435e885910ba 0x3a8c318854f0726 0xf452087b708ca) (w 0x1514094874a8cb3 0x1c746bf87b500b6 0x1ff43fd83930e6e 0x196443186bd0a6a)) (q (w 0x12746e94659807a 0x1e14109471384b6 0x14d469687ff0caa 0x1af435a803f03a6) (w 0x1e643d7885d0736 0x196452582b50f2a 0x173c341835b0e26 0x14d232cc5c50b7a)))) (q (q (q (w 0xad400e86bd0726 0x20f43d7879f10ba 0xd6c32c88391086 0xe4e2e285cf0d06) (w 0x272c4e285171371 0x3640e680f30726 0x91c18380d501a2 0x2c411d81a504e6)) (q (w 0x25b21c9c5c50b6a 0x34b2138c26504e2 0x21743cb86b51a2a 0x311c15a81d30252) (w 0xf6c02c8933096a 0x233c4f6811111ea 0x12541ad896d1396 0x167430e44b581e6))) (q (q (w 0x1b444b485178242 0x17141c981cd096a 0x442da85cf0b7a 0x2c4341823b0012) (w 0x6fc28b439384e6 0x520dfc0090022 0x6fc25ac1cd0a22 0x28fc5618d6a8a2f)) (q (w 0x25a429686bd10b6 0x2594341835b0a2e 0x136c32687088a2f 0xe4c28b895f19f6) (w 0x24723863912ca 0x34406a830302fe 0x1ba471086d101b2 0xfd422884a1065e))))) (q (q (q (q (w 0xc0c1388307049a 0x3a7458986ad0ff2 0xb6420283ef162e 0xad2138c00f138e) (w 0x1e5c232839b02ae 0x23d473e87cb0f62 0xe4c25a80f30222 0xfd4181817f13fa)) (q (w 0x391c4e382730ff2 0x9341ba80d501b2 0x3a741328307061e 0x10140048b1305b2) (w 0xcbc3748e210942 0x55e356868306b6 0xccc151887f1271 0x247a181c2d9049a))) (q (q (w 0x34b2181c30304ca 0x173c2de86b50052 0x2b0c73e87e71c5e 0x21dc0fc8655147e) (w 0x1b84533886f10e2 0xe4e368893486eb 0x3cc08888dd06ea 0x2264493817f0476)) (q (w 0x21f44ac4375925e 0x12d6202824f060e 0x36b4392881d1405 0x1ebc32a8a3f1cfa) (w 0x239c36f886f10e2 0x1b4407981111366 0x268c4d488ad071a 0x1bec36183948cb3)))) (q (q (q (w 0x21c42da87af14b6 0x44436f81cd10de 0x1d2e4ba89b307b6 0x25ac4aa8683172d) (w 0x25623a7c6ad067e 0x1d3c18686750a6e 0x101416c8e9d0d5a 0x190c73e88468a6f)) (q (w 0x257c2cf84d9095a 0x6fc4b485c50a2e 0x3cc0908ddf12da 0x2c5c0e680b101a2) (w 0x441f783f5159e 0xc1c66e835b0476 0x14447238675054e 0x3a6c127830f0a16))) (q (q (w 0x9fc25089650c3e 0x25ac35684b512aa 0x2c4c16c8e9d0a6e 0x25c4202800f0012) (w 0xcb472d8e94837f 0x9941838cdd07de 0x3c16c8e9d037e 0xc0a0dfc2a7080a)) (q (w 0x1014181432d982a 0x3ada181ce91037e 0x984584830f031e 0x3a441968acf0606) (w 0x3c16c8e9d037e 0x4820dfce9b080a 0x383c06d81cd02e2 0x44720833d10d6)))))) (q (q (q (q (q (w 0x142c63684a10012 0x9941238e9b061a 0x3a74007887d060e 0x4820b8c2d9080a) (w 0x10ec11581cd0dce 0x142c13286a902e2 0x3a2c186830718da 0x3a7400881bf10fa)) (q (w 0x1014007800905b2 0x5c2090ce9b0942 0x171473e4171886e 0x73430c80f3141e) (w 0x1b7c533887103e2 0x142c4db8a011432 0x1b4419f86750a22 0x25c41328307061e))) (q (q (w 0x1ab425086a902e2 0xb64090887f1d36 0x572090c4051d3a 0x3a4c090417183be) (w 0x6fe4e38121880a 0x73475183750c65 0x144413987af1586 0x21bc438833f159e)) (q (w 0x1b84183830f049a 0x247c341893504ca 0x2c421189251242 0x2c2c1cd4303801e) (w 0x19643d787e71a8a 0x96c437887711ce 0x1d2c75786df0222 0x2b3c2888273039a)))) (q (q (q (w 0x26a44d18975067e 0xc1c187824d135a 0x108c11d826502ae 0x2c5c18180b102fe) (w 0xcbc0df83ef07ea 0x3a6c0908e210dd2 0x3c16c8e9d0942 0x1b643568683080a)) (q (w 0xcb635684a10dee 0xcb44b681571365 0xfd458b83030846 0x1ba419781bf07de) (w 0x1ab474d81211c42 0x3c16c8e9d0942 0x3a4c1384157880a 0x9c63688156837f))) (q (q (w 0x12a413881bf12b1 0x55c09086e9080a 0x6fc368891e837f 0x4860908e2102ae) (w 0x39a20abc5c51af5 0x6fe1fd8da70876 0x9c6292870913ed 0xc0e1be81290731)) (q (w 0x1fb41a183530e89 0xcbe1a98a9a865b 0x187c2578a531729 0x125463b86e2867b) (w 0x10ee2c0857286eb 0x3a02250c26717f1 0x5142bd44a984d2 0x145e13f839a896b))))) (q (q (q (q (w 0x34c2292c2110e4d 0x4f41d44537884a 0x196631182448b03 0x1bea354c11117c1) (w 0x1b9e2aa86ad9646 0x16a374c4951ac5 0x37ac2fd474b8e6e 0x1d3e70a82888bf7)) (q (w 0xe623c2c68b0df9 0x17543814795948e 0x1c0a42cc6890ff3 0x12bc2b448638d12) (w 0x1bfc2d48d1c90d7 0x296c1f2845f03a2 0x97a43fc7b91482 0x1f823c6c0030f1a))) (q (q (w 0x14cc69948a58e4a 0x24ce24784da9253 0x117a4bec20f1759 0x336437549a9884a) (w 0x36416249c7877a 0x1ab45ea49f781a6 0x280e52186308d5b 0xc1c63680330399)) (q (w 0x9c45144a4b8122 0x2be13880ae9453 0x2b32529c27115e5 0x9c457c4a6184e2) (w 0x2b361388afe951b 0x30d256ac271162d 0x9c45674af384e2 0x561388014959f)))) (q (q (q (w 0x1eb243ec27110f9 0x9c400947ad84e2 0x2e138800a8027 0x2d0257cc27119b5) (w 0x9c45804aff84e2 0x2c261388e0e9603 0x36ea208c2710821 0x9c40a54b1384e2)) (q (w 0x79613881e48297 0x30ea564c2711591 0x9c40904b1784e2 0x6fe13881be8243) (w 0x9c630885a70bfd 0x11825a0ca250bfd 0x2a4c2304b55952e 0x5341f84a93841e))) (q (q (w 0x77c0b04b8f874e 0x2e6e6f283a49733 0x2ce2356c5c50d59 0x3cc0af4b398b06) (w 0x221c74b8700973f 0x30d620483f0982b 0x39aa61dc69b0fd5 0x2c4e1da8b130092)) (q (w 0x311e32b85230ca1 0x2e4a267c4cf0975 0x12ea325cca50c96 0x1bf263ac65b0cbe) (w 0x8940be4c779aee 0x326603680ae98ff 0x2ba63fc06d18fd 0xe941d3829d0282))))))) (q (q (q (q (q (q (w 0x5f2652ce5315e6 0x1f5439d4cad80be 0x394c5798a8c8fab 0x2bc5798148951b) (w 0x336e05c82b499b3 0x32041b58b151099 0x33763538c46962b 0xea2546c3bb1519)) (q (w 0x41c4264d2b8776 0x201c5d84d33821e 0x2c0a54bb18aae 0x16c62d88dfa8297) (w 0x117a6b1c225015d 0x2ba6bbc42b0696 0x5dc0be814300d6 0x369e00988529b1b))) (q (q (w 0x36b6118821f015d 0x2bc25eecbdd0df9 0x17145704af18282 0x1d3e020874e95c3) (w 0x2ba6dcc5f10015 0xfbc1f882d7031e 0x377e2118eb09b77 0x369e00580151b4d)) (q (w 0x383e2f880870399 0x2d262218b491519 0x213270ac1470ae9 0x2062720c26304d6) (w 0xd344a9826504da 0x2132723c24f056e 0x1ca729c109022a 0x7a40b98e5b805a)))) (q (q (q (w 0x1b4450c4e698146 0x28fc6308b849cd7 0x230a5c2c4951586 0x3a0601f8043184a) (w 0x20d265ac51b1969 0x320441a4e91821e 0x3a560928b289d27 0x119a74cc209149d)) (q (w 0x8244e14e9b869a 0xeb412583ee9387 0x64c62580ae9d3b 0x11464c4ea1801a) (w 0x3abe257890a9933 0x36e2759c0b90fc9 0x91c6c14db98bc6 0x330e6618d829d6f))) (q (q (w 0x2ca4617cc2f0dc1 0x358e10c8d629d7b 0x3afe035822502e5 0x3b0608481151041) (w 0x3b0e131826b1041 0x3b160878107002d 0x117c05f83430fc9 0x9ac00b4ec788c2)) (q (w 0x12543944ec984c6 0xd8c1b580ae8e53 0x190a765c261057a 0x1a0c732423d847a) (w 0x30c3074ecd90e2 0x5dc0678a609d9f 0x3b4e0a28ed182f2 0x25426b7c61f1add))))) (q (q (q (q (w 0xb241264ed587fe 0x3b6608b884c9daf 0x5e276dc04502f1 0x21da76ec109027a) (w 0x12545734edf8eb2 0x12544a34ae78dbe 0x3b8e24e86349dc3 0xe541cb8133148d)) (q (w 0x3b3e05f8ece9dcb 0x280e40486bf1405 0x18da773c0c10fc9 0x3ba624d8aa90a02) (w 0x3bae38f875d0205 0x387a452c8a50965 0x1041cd4e1f8d7e 0x7f42924eed807e))) (q (q (w 0xd6410284648a4b 0x3bc613f8e629ddf 0x16a779c3250729 0x96c7714ef5803a) (w 0x141c01b84dc9dc7 0x3be61a984649def 0x321a57ac26515e9 0x107449d4efb84fe)) (q (w 0x454676441b8836 0x33b60f681a0883b 0x4da77ec0670071 0x131a77fc5410a8a) (w 0xfd26ecc4951bb2 0x3822676c3ef19da 0xd8c73d4e09895e 0x3c0e06186109e03)))) (q (q (q (w 0x23aa782c21108ca 0xe32475c6870a5a 0x3cc1c64f0784ce 0x31fc70b80ae9e13) (w 0x293c48b4c7f8222 0x30943ee84b29e17 0x375e13f8dd69e1b 0x3c3e08481151031)) (q (w 0x2802788c6d512e1 0x283c7888a1b1812 0xcb46ea4beb97d6 0x38ee0888e3a865b) (w 0x28625c1c2091705 0x2fae5f58bfd97fa 0x1572196cd950659 0x178c7434f138936))) (q (q (w 0x150c2a281889d0f 0x3c5e3ed849e9e2b 0x29c24e3c65b138d 0x13c0b14f198a8a) (w 0xcbe702832e9e37 0x1ffa78ec52b1a59 0x9ac42947398e72 0x178c6fd4f1f84c6)) (q (w 0x3c8600d8db29bf7 0x2052516c6c31459 0x2474090810d0236 0xb241f54f2391f6) (w 0x3c9e19a82489e4b 0x217a794c2c905dd 0x10041c64f2b8236 0x3cbe0908c8c9e5b)))))) (q (q (q (q (q (w 0x245a78dc0ff1e35 0x245a798c94f1e5e 0xec449b4c8d991a 0x3cac48c4f33930e) (w 0x3cd610587449e57 0x9b41328a8b1099 0x13bc0d04f37929e 0xfc41f781410496)) (q (w 0x44408a83a7074a 0xe8e54583a3071a 0x247413682651029 0x98c13588009e73) (w 0x3b5279ccf3904ce 0x2cd416944038806 0x15140c54ed59aba 0x390449a45ad8b5a))) (q (q (w 0x3cf62de86fe9e77 0x21aa784c24f1e11 0x99c71d486b8a82 0x221c41e8b949e7f) (w 0x81477c4f418dfa 0x174424d85549df3 0x3d16131885e9e87 0x12543418d731ba5)) (q (w 0x9b4132884c9ae7 0x3a460838e909e8f 0x156a7a4c3551b55 0x6bc2aa4e2d9c5a) (w 0x201c41e8e2e9e97 0x1a0c24a86fd110e 0x3d3e2f581cc9e9b 0x5727a8ca5d14e9)))) (q (q (q (w 0x17ac0094baf975e 0x16415a4f538bbe 0x64c7a981c69eab 0x22c0c988349ea7) (w 0x3d5e09081cd038e 0x3d6624184890c61 0x3cae48c810d1e55 0x29d27adc1d70fc9)) (q (w 0x2ebe10080fd175e 0x14d27aec3ed0389 0x1a6239cc05b0e72 0x7e479a469985c6) (w 0x3dc07f8d429e6b 0x3d7e24a8e2f0c62 0xf261e983c911c1 0x21320cac19516dd))) (q (q (w 0x3aca5b7c1cd0116 0x335c0b04eb3807a 0xe8c5458f3899af 0x3884729838c9ec3) (w 0x3d8e13383c707fe 0x3c1a79fc3c71e7d 0x245c200894f1e62 0x3d3e0458f4e9ecb)) (q (w 0x25e27b3c1251849 0xb5c4268a291e9e 0x234473c83ef18de 0x154c0ae4a298242) (w 0x82c1af84649e9f 0x454084885e9ed3 0xf1c2018e21071a 0xe5a201c95104ce))))) (q (q (q (q (w 0x3cd40a98f6b9afe 0x119a7b6c4611aee 0xd6c15a4f6f840a 0xf402088991ee3) (w 0x3dd6362855a9ee7 0x1aa27bbc06b0579 0x102c25046a98786 0x3a460888e908943)) (q (w 0x21ca6fac2311be9 0xffc57a4873881a 0x3b761d98edc95eb 0x2a2a65ac0431969) (w 0x10247434a8b8766 0x2f5e2c58bd69d0f 0xe8a765c00f1d95 0x1b447b143a38766))) (q (q (w 0x3d4e2028f529ec7 0x19ca062c2a70189 0x48473b46738de6 0x16362c6864a9cef) (w 0x3a82325c1ef1cd1 0x12246a14e69880a 0x2ce0598f209a87 0x3b9a750c4051ead)) (q (w 0x10145144ee78a32 0xbee05182fa9453 0x3c86284850b0e0d 0x19ca5ebc65d17ad) (w 0xf405946738cf6 0x2ce27682fa807b 0x4e217dc343065d 0x2fc7ad41398a82)))) (q (q (q (w 0x2552197c46108be 0x1a147164f578daa 0x34cc5b74e2d8936 0x3d6e77386bc96df) (w 0x1a0c37485cf1ebd 0x91e12383a89ef3 0x18d27bdc3b11751 0xe8a7bec4830912)) (q (w 0xecc4a783ff1e6e 0x3dfe34686309e6f 0x215a7c0cf531e8d 0x10432147938f26) (w 0x9ac7a240418086 0x3d165bf82b08087 0x32b26b3c5011acd 0xdc2454cad822e))) (q (q (w 0x3e0e1ac8f6e806f 0x34ba76cc10b1db1 0x37cc5de4f858242 0x38ce71989509be7) (w 0x4bc3d7880f1be5 0x3e1e312863e9be7 0x253c48b8f311451 0x227e7ae889e9f13)) (q (w 0x3d762de8543178d 0x3e2e34986810fe9 0x23f27c6c0e502b9 0x24ea7c7c40107fe) (w 0x3e467c788ff080a 0x3e4e47d84171239 0x2f1c432837f1bd5 0x3e5620b8f06978f)))))))))) (q (q (q (q (q (w 0x2c2a31ec63d0735 0xe541cb82850506 0x2e061d98b809f2f 0x214a7ccc05b056d) (w 0x2aa27cdc00d000a 0x3e7624a8b87035a 0x259a687c5bd1a1d 0x24f27cfc96b096e)) (q (w 0x37c43184fa18242 0x37c66878d430c6a 0x18d27d1c2af02c1 0x3a8449d4fa59a86) (w 0x3e9e4ad8a9a9d43 0x2b9279ec6ef1e79 0x97c7be4fa986be 0x296c5618d1d0002))) (q (q (w 0x218a000c6e110e2 0x3fc00088638b9e 0x296c79e87430f12 0x34845f486e110e2) (w 0x2b94370887b0e62 0x1a0c31840019f52 0x1c0a7d5cd431efb 0x3cf47d586830aa6)) (q (w 0x3eb624d8c2a9f57 0x2b0c7d58faf8b9e 0x3dc370887114b6 0x6000809901fe) (w 0x23444a78dbb122d 0x1c826ddcf8f0da2 0x30ac5bb86ed09fa 0x3cf451f86ff0e06)))) (q (q (q (w 0x2c46dd4fab94b6 0x25e27d8c4230002 0x223c03082ff0a1e 0x48473c83ef109a) (w 0x245c1b58c6f070a 0x1b446dd8f65129e 0x1c3467f42ff9f1e 0x223e79e84231b82)) (q (w 0x223a6ddc70d11ad 0x2cb2447c8631f62 0x290439884671a42 0xe4c1ee888f111a) (w 0x108c00080f305fe 0x1b447c48a0a911f 0x2c741228a3a965b 0xab427e8f659e7a))) (q (q (w 0x5845bb82c9055e 0x1afc3768c2b07de 0x20dc398882d1522 0x296c2e28703147e) (w 0x29042338df7105e 0x78c5968df7106e 0xe4c447809903be 0x3dc07f800105fe)) (q (w 0x67c7842301e6 0x26679e88631a39 0x28fc52d8d211a0a 0x1b8443d88710e62) (w 0x33c20efc00115ca 0x77a156cd3516ce 0x3cc20efc0011a6e 0x299217fc2ff0da2))))) (q (q (q (q (w 0x1da479e8dc110c6 0x1f2c3e68a3f14b6 0xab6156835b08ce 0x20b67ae881d1535) (w 0x77c17f82ad0725 0x2a6a156c0010846 0x20de79e8dc110c6 0x2cb4700882f1bed)) (q (w 0x40ef82ad03c6 0x18bc7b240018846 0x2ddc27c86bf0dda 0x1bfc6158c970e06) (w 0x2cb42e286111e36 0xbfc1c98a5b147e 0x1f443b4883315ca 0x119c3e487cb0f9a))) (q (q (w 0x26c1918319063e 0x29ea000c4230002 0x1cf204dcbaf0d82 0x6d405d801b0a06) (w 0x2034398877b02c6 0x3f453a8703179e 0x77e04d803f0ba6 0x2ec00d84ff0e79)) (q (w 0x201c0b181b50aba 0x223444387310ef6 0xfc2e980fd03be 0x2f3c53a401b8136) (w 0x119c3e58a3f14b6 0x6e2e980fd0036 0x5fc01fcaed1935 0x77e2e987790362)))) (q (q (q (w 0x77a00dc01b0001 0xc6423341df81fa 0x40ef87cb0036 0x6e1aa80018846) (w 0x1a4c38141df95ca 0xbfe3868e6a855b 0x12143f685cf1f55 0x17f46128823104e)) (q (w 0x25c04a84348a07 0x173c3498d7a812b 0x1a6c3888a18886b 0x36cc05b86b90da2) (w 0xb2417882ef0046 0x327235ccdbb07de 0x10b435c473d8802 0x1cf43e787e70856))) (q (q (w 0x119c3e587a70846 0x223e36889ca8d73 0x1d043e2809500fd 0xf7435c888f0fea) (w 0xb2417882ef0046 0x1e9c211873d07de 0x1fb204ac4670f96 0x17f46128823090a)) (w 0x1ae62168c83025e 0x381421a868b0129 0x119c3e58a5b1e7a 0x25600081df0036))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,31074375827121371854469948193317847065),(1,14942159955973048942596),(5,14631403653),(9,14631403667),(10,14631403683),(11,1008895386771816544),(13,31074375827121371854469948193653391385),(14,1333091880732508165),(23,8560176560494236450949),(27,887299847174111366),(30,23576857594766550171230217),(31,855786745685557292),(32,196819494387719),(33,9297974257601974780028),(45,9740205143287027277828),(46,9740205152083120300036),(57,900812294115631236),(58,900812294652502148),(60,90673421170501635002310673),(74,31074375827121371854469948192512507929),(76,7707625160090007762328361745235974),(77,4612068860131788660758),(79,14942214005766452543494),(86,103366643687583),(87,95668115996806),(89,4219248810406530747288944932692101),(98,66498742336049359281397801),(116,130869245464505973024653331),(144,102815948365981),(145,1121523313090568348),(155,10256777031044749778962),(156,3991973603156920127684993695284996168216526852),(164,968378385838825631),(165,8302016730050466136150),(166,117658147291287),(167,963870386419851410),(171,37782916796572980434305056),(180,8523251546599267180693),(184,10330460425648139870228),(195,51509167028041400470556865141441429508),(198,8523404677778193956936),(202,4381461043699866340561761762181267),(206,8080516166485946712196),(223,7121285486748617646214),(232,96725650673923516201844767),(236,94905178111042243969409047),(242,797232802361991302),(255,10330361344806667583505),(272,88521357598816),(286,13208332681418425802787),(290,124825206662251983023669283),(291,828762947824410774),(292,71333560170801135491588236),(311,94569275629715),(312,871615572245220233130392420382),(314,108210888596570013224730662),(316,462802131569546217500775252635264709869572),(318,13208364209366475595817),(323,10847144907794660253730),(324,10847144912193109418018),(335,819750800968704162),(336,1035923583082487970),(337,1035927981531660455),(338,1035927981531652258),(341,6288240240178592523154040880807956),(342,1711436584052170797),(367,102266461061291),(381,517249968732870609721648218416342255255558),(382,17047437516),(383,12752167032),(385,1396146123604959251),(404,7464194158209324258287834796113936),(406,435579043897361967706576557386363226660870),(407,53171067177950769392573696896862978054),(408,11544125607),(409,105015105847459),(412,140200484659367),(414,3984960638517342969894),(418,202317521870893),(432,1582186420220897410657437207363590),(440,105564995944616),(442,544994934244581412),(443,130857454854279),(457,99517077585960),(465,57430913249740348370223257),(484,136901614182424),(485,833265447134494760),(513,623991602165811931402925473836),(520,58337460022478833164984454),(525,139100905775148),(526,6936804533563640979589),(540,7121289991997915218074),(541,118211795796121),(548,846779546565206189),(576,89070240825411),(581,887298196832829572),(582,109412279795844),(591,11953868503918762827780),(592,869294245496037524),(594,116561924391109),(595,112163609419908),(596,71333560125763489614766213),(597,116561924366468),(600,179226167279687),(601,179227241021511),(602,118210789040281),(604,14362935495),(605,15436677319),(606,15436792007),(615,1049465171444555926),(616,8560118005452542083217),(628,14942340130748496445506),(629,923326993851793540),(631,986377388634980484),(632,89070240825351),(641,4650170900942920376098715599311727151737454614),(642,128452353245149422426816524),(643,70125667485961969869062276),(646,121510263562372),(650,11275305000),(651,11437445230550092947478),(656,114912656949392),(657,128107467563177),(658,123616244075262640916799494),(663,12101501001654058754056),(666,12396644407632368042000),(667,11806353092076055748637),(671,1076457628526428294),(675,1540284404982276166),(677,14647120165776485146642),(680,1603328202158407701),(696,12544348967910376710164),(700,972886381230612566),(704,828762947891437715),(710,9187528014428556943513),(726,10404346509174138716187),(727,124834135071054884078067732),(728,986392784549552285),(733,12986944727088997072925),(736,208915598630941),(747,2150173130585465956269840052797468),(748,10920720216006859235363),(765,294108571749745129800387368931894763678937298791170054),(766,1576312652513886238),(767,1576312102422495262),(790,554629177676250378731163729936),(797,1010261835289819438783794733076),(798,93695846661227923003334678),(805,495233748711197223085636001940),(810,15237393441090730926099),(812,15237235807957752774691),(818,128106527785063),(822,15237560105068705497138),(825,15495746963707577983021),(844,15906471981),(850,1648378493627318318),(852,869294244891959449),(853,16040902830),(854,37783433354953238615048212),(860,3813571724624872616821694807997624374360727577),(869,1945622115810689074),(883,37783433354950489835978820),(884,4612235508165166907465),(892,837764097080401978),(905,1603350192525221893),(906,14352044320389790793794),(907,14499438098204019703812),(908,10920688689159931633669),(909,1825580282690812405835944039596036),(910,14647012050793696116740),(911,14794586003383372529668),(912,14794766178158820032578),(913,14610172612439680614406),(914,15089733908562725355524),(915,15089787958356128956422),(916,1878047779361202196),(917,544988887400390688),(918,3481897),(919,3514709),(920,3547417),(923,3252489),(924,237708971094869580593655521284),(928,3350797),(929,14351918195407746891782),(930,14462598659850004201478),(931,65968943047493840774076926791644233734),(932,14794640053176776130566),(933,14647039066893768007684),(934,3763523139640452431888),(935,252563344060155608334577418256),(936,124824616366432827151122451),(937,126035018123768025208995866),(938,1878068121400131634),(939,1896082519909613618),(940,3481929),(941,3252501),(944,3252503),(946,3350807),(948,3449113),(950,2302073),(951,25502392442),(952,3219739),(953,563016480385048635),(955,10441334576763365851202),(956,3416349),(957,3547421),(958,51675685662887813990250139063127580692),(962,208915598884909),(963,3800421139085892304916),(965,3252517),(966,163421384845592134983488684036),(967,3252519),(969,3006759),(970,421963096293697819982762478461981328277508),(972,3449129),(973,3088681),(975,3547433),(976,17614096474918247351157474233877225490),(978,3350827),(980,37783433354926297895436300),(981,3547437),(982,869292046472691846),(983,3383607),(985,11843273600171703156777),(987,3547447),(988,3383611),(989,3416379),(991,3547451),(993,193137991266184144307630505990),(995,900808995714924616),(1001,2629753),(1002,2875661),(1004,3219781),(1005,3252549),(1007,3252551),(1010,1947304454500553425822304321011718),(1011,3481969),(1012,3514697),(1013,140203705983159),(1014,14499618272979467206722),(1015,14610298737421724516418),(1016,10330613560679854186504),(1017,3514711),(1018,15053020595190753755202),(1019,3187055),(1020,1711436585125912605),(1024,774708206148550700),(1026,563016480049504276),(1027,3449173),(1029,4612172453921891262489),(1031,3383639),(1033,3449175),(1034,756693807639068712),(1036,139648849559684),(1037,729668911339962396),(1038,1531270608053706772),(1039,3791270978429319572411937470745838935930355716),(1040,963859390498111574),(1044,954852191243370580),(1046,31058303755932004228344631036379286846209551106054),(1048,2892057),(1049,3514721),(1050,98966919331972),(1051,7707625160090007762317915109588998),(1053,544982288719708180),(1054,3449189),(1055,3121509),(1058,3383655),(1060,864780198695960640),(1061,819744202422255670),(1062,1116981777828708472),(1065,729666712316706840),(1068,208915598516253),(1071,1134996176338190460),(1072,65893984305373307922112576),(1073,208915598581837),(1074,4612235511464171552818),(1075,4320608862524291282464005604655240),(1076,119697676230353639839383581),(1077,12618036868861838139465),(1078,4605269958905727660757503216924642522507034628),(1081,7121271974851029213238),(1082,1860053723494629426),(1086,58337570675921678262050950),(1087,39556538327808695674283825198311376573608136949766),(1089,4612172460518827106333),(1090,12949965645805820968966),(1099,517249968874847473924858459855352206852102),(1103,260006968978744334677815213729838498193548),(1106,252561531298705554139634515972),(1109,563017031751573589),(1112,117659959255191),(1114,123709890470023),(1118,972895730300870809),(1120,85838345315541998721253396),(1124,2039932),(1141,1657377994085769261),(1156,10920720214357323309064),(1159,119860458913820),(1172,1585320401322614801),(1174,119860459012136),(1177,8560226109437932273733),(1186,1657384041869320233),(1198,1582191373794258791633498526580740),(1201,647231),(1212,136354073247864),(1214,544988885588221977),(1215,7121271974299662712869),(1223,837758600931737658),(1225,1715922041267961924),(1226,119860459159610),(1230,12483231802),(1234,11438129791437348683801),(1236,1441187618846335024),(1237,1474623),(1245,1556660),(1247,12101501001654193168409),(1249,4612235510914549817373),(1251,1121523314231533737),(1254,1441187619047579689),(1256,4462669911486872444990746554245260),(1258,2150098839976533167854894152990724),(1262,4612068861783069401113),(1266,954858789118541908),(1271,815240603533221912),(1273,1531332185201221714),(1275,8560230603689764896913),(1281,187474987810884),(1294,1441187618846335021),(1295,1585320400316006429),(1296,103374594981762692249214998),(1297,1612345298024587311),(1298,12617964804669589348377),(1299,1531274456545771593),(1300,614086268573506955499283841144),(1301,584365431650461100515561529484),(1302,1860054270230323222),(1303,3088741),(1304,3121529),(1305,3121273),(1306,68727665008748),(1307,11437373172956055093279),(1308,208915598770235),(1309,2150158270771006118228631549427716),(1310,864796144299327633),(1311,3416405),(1312,3547457),(1313,3481957),(1314,25942680000359466078481550488527759928556655788036),(1315,1582191373794258791636246970105860),(1316,25942680003081725013854013281011702741382419578886),(1317,507612242114560930430376452229),(1318,3088705),(1319,66524816064544),(1320,11843201542577665228825),(1321,6936818033366131671174),(1322,4058770141604397555753),(1323,7121298999747328475305),(1324,3088695),(1325,3416445),(1326,3121473),(1327,37783433305407044301864985),(1328,828762947555868816),(1329,9187455939787927240776),(1330,3791507817615253956627998588333557120564887568),(1331,544971293200875552),(1332,12987070831177568067609),(1333,8707732492637753811089),(1334,1711489362825265260),(1335,193140408490553001469529890820),(1336,1860053722890649650),(1337,8560118009301033877541),(1339,3121467),(1340,17114341559),(1342,544994935452311593),(1343,1441187617638162457),(1344,100065961246871),(1345,3088743),(1346,1697917539571220518),(1347,3449209),(1348,12986944728738130567197),(1349,855784546662293651),(1350,1148518521636069520),(1351,436895897998303257),(1353,3579091732649453535257),(1354,209461327560736),(1355,2089023),(1356,128106528039079),(1357,2150158270771006118235229424582662),(1358,7464194160325719286939221154316294),(1359,977391630326628438),(1360,12147720276),(1361,833265447134036008),(1362,977391630326628436),(1363,101716168220792),(1364,544986138285875268),(1365,64382716314343088936083592),(1366,3407993),(1367,1585320401322975264),(1368,2924665),(1369,7121258459103539544200),(1370,2793593),(1371,4464548961735374250004),(1372,1711436585125978141),(1373,10330424393002091962376),(1374,1531271707766587412),(1375,17114341563),(1376,1148524020469555354),(1377,3416421),(1378,563010433138065456),(1379,436895897998434345),(1380,869292046204256390),(1381,828762948092846230),(1382,1148524020670529670),(1383,105015240040582),(1384,62870636635070971071570060),(1385,2924885),(1386,1148522920890466438),(1387,574469467638996418572978274436),(1388,140203706032311),(1389,195719982514212),(1390,1607853794636169308),(1391,14021056788618552188948),(1392,1711436584387780667),(1393,1711436583582261277),(1394,66524815949856),(1395,544992185465511972),(1396,1040450275608436886),(1397,196819964190790),(1399,70126220757662197494259848),(1400,1148519072331456665),(1401,1148522920622030982),(1402,8707705475438841536675),(1403,136902687924377),(1404,76471679362600695548346502),(1405,12987070831176964505632),(1406,8560118009301034098824),(1407,8523265057397478129798),(1408,77076142272406910624071814),(1409,208915598639149),(1410,1148521271623278762),(1411,1148520721666203798),(1412,869290396399935622),(1413,1582191373794443236556237485244420),(1414,869298094726308013),(1415,7121298999747529793705),(1416,68009493651589786521206920),(1417,869297544702009501),(1418,5030493195932348730587519055364216),(1419,7121289990347640987785),(1420,11585104753182225391642),(1421,127008023060630),(1422,208915598639155),(1423,855787295844180131),(1424,58337459977440638203617416),(1425,3121493),(1426,37782326356633139330547744),(1427,8818588603513530818696),(1428,1540282755446382614),(1429,1441187619047350281),(1431,262472608100405034160608231430),(1432,1657384043010195473),(1433,1657384043010334737),(1434,195720317837347),(1435,195720318345252),(1436,127008694264009),(1437,8560248627436069265541),(1438,1044962120432017577),(1439,309517654212954828891236909078),(1440,7099690140980264847603935612223513),(1441,195724143591522),(1442,8389607545),(1443,193137688850243785514731831302),(1444,1148524020133863577),(1445,131403183644834),(1446,869298094726373530),(1447,10920936392636995239944),(1448,10920936392637465042980),(1449,1711563579860025380),(1450,175938973736992),(1451,170436516528135),(1452,4612172442925231693872),(1453,562985691509088301),(1454,11437445230550093021225),(1455,968375087236694169),(1456,24696946767),(1457,911223009354391685495402299440),(1458,14021128846213328371748),(1460,3514649),(1461,4464440851152175808532),(1462,544953148775776276),(1463,41210530464962942217978345482055991416),(1464,12483649703),(1465,1396148323769245737),(1466,71334187369106840803901597),(1467,186923151433795),(1468,855785096552456355),(1469,8117414157133615824917),(1470,968378385771602073),(1471,101167351193639),(1472,968378385771700377),(1473,1441205211434950685),(1474,1878051627853226020),(1475,1531271707766628372),(1476,175926222856224),(1477,13135613051088314597396),(1478,12544222866020493402132),(1479,64684541958910217108775064),(1480,1603340846676647972),(1481,972895730301067417),(1482,1603340847884705865),(1483,3984960620922673635364),(1484,10330460425648139870216),(1485,11806744970122003750960),(1486,1441187619047448601),(1487,1261089810957910024),(1488,544986138285875220),(1489,10920675176161690656776),(1490,118790096264288498558189604),(1491,544988885588246557),(1492,1040435979876753577),(1493,544988885588221981),(1494,66524815925280),(1496,29319845709415373246562324),(1497,12986944727638283100185),(1498,563009333223907396),(1499,563017030879166532),(1500,13208332681419566948390),(1501,107601334714202364922921058),(1502,11437373172956055093273),(1503,7896030721796641939608),(1504,563009333223882800),(1505,563017030879019056),(1506,1333157302144147464),(1507,534944652461846039576572898083960323776518),(1508,37783433354950489835978772),(1509,1477234008990973960),(1510,66497856869815823421767813),(1512,1333157308116893737),(1513,1121523865665216696),(1514,12544348973407935283220),(1515,8523364146487770816665),(1516,9187383881097264046233),(1517,3984938120519206117396),(1518,563017030879166500),(1519,563009333223645220),(1520,7121271974300132548756),(1521,94905178111042243969425439),(1522,1711507508860788844),(1523,17047134332),(1524,66524815892512),(1525,2080992),(1526,4612235510914080219156),(1527,1711507508860788828),(1528,8389599291),(1529,12101501001654193168401),(1530,14021056788618216644628),(1531,17047134292),(1532,7121289988698977632404),(1533,1711436584387567645),(1534,2080888),(1535,136904298913942),(1536,3088753),(1537,10330568524683177787400),(1538,16711680064),(1539,1711436585126076501),(1540,68727597703253),(1541,7969822190145161576581),(1542,14295760960),(1543,66497856833785376866992273),(1544,66497856896837421186056339),(1545,842268249215500451),(1546,126946509335510648211046492),(1547,544982289055252500),(1548,17114292407),(1549,1761415),(1550,68727665008732),(1551,68727597662267),(1552,1333140808999944228),(1553,1657384043010400304),(1554,1540278907021344790),(1555,68727597793372),(1556,68727597662253),(1558,1697925785170124868),(1559,2809977),(1560,140200685731974),(1561,65289927187904618030112904),(1562,1139515171880018074),(1563,119686534117683002794442758),(1564,1967628966458137380985054450286598),(1565,140200283398255),(1566,55617339931263982684496008),(1567,4381495706021261492624337459609732),(1568,1531274456680013844),(1569,118761685459091),(1570,8389599324),(1571,1071983719269867686),(1572,7121289985950198530201),(1573,56825896815999337094086801),(1574,8560081976655522889765),(1575,1603328201487392804),(1576,41209982844859937989801820802660958360),(1577,869299743993495686),(1578,1711436586065559629),(1579,208915598884956),(1580,202326180470864),(1581,13578244930325969379376),(1582,1657464863356223536),(1583,13577952160615324262448),(1584,107606942146050018569912341),(1585,106115422715932),(1586,140203706032315),(1587,563016481123360860),(1588,65289410679062857581273236),(1589,106115691372688),(1590,8154384221869138354346),(1591,855787295844049043),(1592,1040432681274597526),(1593,563016479579529245),(1594,136904835653801),(1595,563017031013466160),(1596,68727597793339),(1597,4612235524109629136981),(1598,1612420065151172646),(1599,4381498181901819741783397713903750),(1600,6789181034780523896965),(1601,12617996332616766644249),(1602,1071984270166909129),(1603,196819964190758),(1604,1711436586065502285),(1605,175926223028265),(1606,9150400301162933714972),(1607,16980574328),(1608,16644014200),(1609,1015928),(1610,14631403700),(1611,1531274456545304595),(1612,905319193217540233),(1613,12752093228),(1615,7261357679448126950716917101412356),(1616,10920657160113913798661),(1617,381129212263185203158231723975436505612292),(1618,9408879910273145839760),(1619,13577290080342675685409),(1620,10330613552982870097937),(1621,2072696),(1622,65289853400915678338359429),(1623,13135613051088650141716),(1624,196819494158374),(1625,1612345296145539113),(1626,3763460089245669244944),(1627,16912449656),(1628,16979787800),(1629,8264956585624875040796),(1630,123314344747336099095494722),(1631,1603335349118509092),(1632,233662260805680),(1633,569510151031485099876788936854),(1634,12544222866021097381913),(1635,119860459126838),(1636,869298644078395420),(1637,138553096503420),(1638,7896035226495579521173),(1639,1603340847548833833),(1640,3984938116670110089284),(1641,1657464863356452912),(1642,153933305774087),(1643,84631817959952226292277256),(1644,77076953929147253422948486),(1645,10920688686960707117073),(1646,9408879926765283516582),(1647,1531277205727518740),(1648,23891632164),(1649,7822230220408129495172),(1650,136352395354232),(1651,202322018680940),(1652,6051198665896525602885),(1653,1783485381862867010),(1654,8043627195683057139858),(1655,1441187618107891729),(1657,2535603287145631859248677446295558),(1658,1022646071349058201455027314709),(1659,1860086709849972795),(1660,1947304459941199242945950717706246),(1661,1121524412400320584),(1662,1531276106215890964),(1663,76770700660638330011238416),(1664,1441187618846269481),(1665,1441187618846138393),(1666,186922681524244),(1667,1148524020133961878),(1668,12986944727638082101280),(1669,1585320401457291341),(1670,7971828805501675551770195547144212),(1671,1531292598890307652),(1672,193520556695584),(1673,11806208973588706746400),(1674,1878047776609345541),(1675,13578136741677311057961),(1676,544971293200818208),(1677,85837127659277656353087508),(1678,63140865323836744350787136037151031302),(1679,12986944727639021322271),(1680,153933775577095),(1681,1612345296145399843),(1682,12986944728738533384224),(1683,10920801276951391404057),(1684,11437247068317862322198),(1685,824251651682672790),(1686,18444864046566870888793636277804122116),(1687,815240603533221972),(1688,1441205211435089949),(1689,9150314730021503279224),(1692,12987070831176964055057),(1693,27808430166968156451012616),(1694,386269332112014665571836854288),(1695,105564659392553),(1696,886458769287655812822064316457),(1697,29924234800717893378031620),(1698,1657384043681275945),(1699,104465954168871),(1700,108211478892374323542409238),(1701,1396148323769114649),(1702,195720318378052),(1703,1333126515751460900),(1704,15385134050510079746067),(1705,1878068120326201379),(1706,106115556016156),(1707,1585320401322631191),(1708,3539065),(1709,66497856833787026402869393),(1710,195720250761257),(1711,68725584339012),(1712,28412966877252667945926681),(1713,783714856385847430),(1714,207996898847158477818741964804),(1715,28683330126454646216349121162268064532652305383442),(1716,13135613063734309331012),(1717,13135613063734309331017),(1718,25692699239097478362071048),(1719,1603350193733214249),(1720,563017031013466192),(1721,563017029335457828),(1722,10920936392637465042952),(1723,175926222970927),(1724,7121294495048188510236),(1725,4612172457769041264672),(1726,9777152703221035737092),(1727,14499438109751106387972),(1728,56628540186665),(1729,824258248752439446),(1730,10330361346456203501573),(1731,7969930299079226622021),(1732,12101564071840387219524),(1733,136904298913990),(1734,4381532844222661455497714086346886),(1735,3984933591626784358417),(1736,202864257908784),(1737,1441205211435089951),(1738,1441205211435032607),(1739,1715938534814793778),(1740,1135009372893569078),(1741,84628386433217747979804692),(1742,487301465229098890224713613853530280558596),(1743,1396256075908792342),(1744,176478999117872),(1745,2089190),(1746,7121289990348245041297),(1747,119860458881048),(1748,17114644673),(1749,202317521879085),(1750,869290396399902854),(1751,1540282755446382662),(1752,4381530368342877992108847482986632),(1754,13577299087541930426401),(1755,4612172457770047873065),(1756,139103053258885),(1758,881478597640200812752664363106),(1759,1582191373794627758048966672064521),(1760,25502392427),(1761,16040902801),(1762,1531345375045763092),(1763,14021128846213328371780),(1764,101167352037535),(1765,195721325019204),(1766,2150175607069896720337866078683142),(1767,7969822190145161560073),(1768,1441205211434917905),(1769,195721458909220),(1770,435579043897361967706576557386363226685446),(1771,10920936398135492943908),(1772,3394583760616230035526),(1773,64382716314359581811826824),(1774,208915598680155),(1775,105011481157673),(1776,1711436585126076507),(1777,208915598770227),(1778,175934678769712),(1779,982944339723124794798035222532),(1780,10330559500991047294984),(1781,118780098020886115820675078),(1782,7971680246349215079729945590693894),(1783,103366957998189880329822233),(1784,3969995450128375027600907176251991365756436484),(1785,15237402456538739040281),(1786,7121204404911619604625),(1788,106390084249006641368277017),(1789,139102919286941),(1790,1765463836863447070),(1791,2535571098588731946571302363709446),(1793,1441205211434975257),(1794,208915598762029),(1795,120960977199261),(1796,108211478892378172974243878),(1797,1711563579860025412),(1798,202317387407369),(1799,76472122102460217629507729),(1800,3448953),(1801,1612345298024538159),(1802,118761685704851),(1803,7969822189595405746312),(1804,65288746528717261757423752),(1805,8560081976655388672039),(1806,175926222757905),(1807,207266197110820),(1808,1040434329870999715),(1809,544961945942671396),(1810,7010591510957521100953),(1811,6789194545579271716903),(1812,66527702040612),(1813,66527701655588),(1814,13135613054937746481172),(1815,13135613063733839429652),(1816,114860497212369227316109332),(1817,9297974255401676275756),(1818,1071983719471456422),(1819,234970917046957106232311787439121556788302328103043078),(1820,2039892),(1821,6789217065776431997081),(1822,1878069769794969629),(1823,195721459195940),(1824,9150400305012298367096),(1825,208915598680141),(1826,963875884916981809),(1827,732937276724955180582960439304),(1828,70124486732196270763475077),(1829,8560118007651766509701),(1830,68727664861220),(1831,1148519072331587753),(1832,4612172460518357049369),(1833,9150400301163202388088),(1834,229263006474348),(1835,4612235516961729716292),(1836,1148554806459080827),(1837,900812295524974729),(1838,37783433354947741056475161),(1839,100067705520182),(1840,4612235508165166833709),(1841,1612345297286537254),(1842,229256563884124),(1843,12544222866020493402137),(1844,463042169349179571497212215443),(1845,17047134328),(1846,1531270608053674004),(1847,1657385143259897873),(1848,4381530368342878032642343640907921),(1849,15237452007680854417458),(1850,302086991478316143573624832025),(1851,76774906955189633609343124),(1852,986392784616775837),(1853,56826413396900891879309452),(1854,15385147566806989971476),(1855,10330613552982870114321),(1856,188030850342919),(1857,4612235483973226405900),(1858,12544348973407935168532),(1859,9335038892430503157900),(1860,13135613063733839470612),(1861,1148524020469555370),(1862,4612231013362102345748),(1863,66524816064560),(1864,89070979195029),(1865,455616342502237248586607902865),(1866,1540314091997552725),(1867,138555109081197),(1868,544988885588361245),(1869,1441187617906696224),(1870,7010609527556194721942),(1871,1878069771338743844),(1872,66497819971824076375359532),(1873,1396170314471628838),(1874,1008898681950707761),(1875,98967321321521),(1876,1697925786243924004),(1877,563016481123303460),(1878,66527702081572),(1879,7379400247656378327068),(1880,66524816064553),(1881,237708063293524588113074257929),(1882,14295564328),(1883,6752323573230899241110),(1884,16913178748),(1885,1745020),(1886,544987237797502998),(1887,55616823408919120069165201),(1888,7896021704150952878166),(1889,7896021708000048857174),(1890,8264871014483444801632),(1891,53171067135856878937199985573459329030),(1892,8264956589474239889504),(1893,55616971036922052972101768),(1894,25301065820),(1895,1585320401456996369),(1896,7969822202789545296020),(1897,7969961814929762885780),(1898,881503376929509999593130385449),(1899,91270472294443),(1900,9150544416351278243960),(1901,7969822186296669536391),(1902,7969817698090406273160),(1903,3088713),(1904,900814489178906668),(1905,1603335349118246917),(1906,421964591918609231565097876458729044574212),(1907,237708969987889299084955287558),(1908,13134626763870573273124),(1909,163418362088262686699541282820),(1910,170428463505415),(1911,11806208975237504278545),(1912,13208332675371313324073),(1913,11437481259347111985199),(1914,6004246896784072951436411433779209),(1915,70125667485961969869299848),(1916,11806208975237772714001),(1917,1612349146650828841),(1918,60755754297986471634763909),(1919,10256772556582583205911),(1920,56826413392396192471875724),(1921,12986944727636202749969),(1922,106397278479194287239577617),(1923,6936804533563641110676),(1924,846777897162416149),(1925,9150287657840096313372),(1926,118487348354595072906952726),(1927,1144013822027309205),(1928,2081021),(1929,1531274456545730580),(1930,10404346509172259651611),(1931,14647093138680357363716),(1932,15237560097920403259411),(1934,151101489627963000446242391476376390647812),(1935,6678482553739794333720),(1936,139102248345788),(1937,56523960545025250742829084),(1938,94906986175694842240581658),(1939,591806672338582572537205842060),(1940,11068816619138860818468),(1941,9297974253752610160668),(1942,6899911045415617929364),(1943,74960300713637227051262072),(1945,9297992278594801811496),(1946,118477608307068424572575750),(1947,614075690361886853051016216620),(1948,815242252061605928),(1949,9150400302811999830056),(1950,208915598630997),(1951,815246651652546713),(1952,4612235516962467913801),(1953,1531270608053706781),(1954,89467299877495053689888804),(1955,9150400307211321622648),(1956,202317522018349),(1957,102761830983068565259853837),(1958,563017029335457812),(1959,84628238850265655831371798),(1960,1445724208050642973),(1961,68008977214817165452148883),(1962,10920801280799883444249),(1963,16980033590),(1964,23891640387),(1965,61146678544042320883858389470298701830),(1966,563017029738209300),(1967,484618584875960322990447328218761765527558),(1968,3854123346672659976594626726690856),(1969,69822365980275053864099960),(1971,1540314091527774278),(1972,1441187619047415825),(1973,973114565064578500976355360772),(1974,435612938825829275540542696015010342158340),(1975,1441187618107924497),(1976,1333101226581344264),(1977,162738995732487),(1978,12544231877068844466196),(1979,55617081717386495296479377),(1980,3969995450129125506469523830563831782079406086),(1981,1040435979809628329),(1982,195721459155012),(1983,1603350193397932100),(1984,41210631874537498655249823196146466936),(1985,1441187617638162449),(1986,6899897530218219479124),(1987,1612349146919657542),(1989,123315045777652445849600045),(1990,10330320811310509621267),(1991,851283146057285660),(1992,103916398542876),(1993,6973684503756694421532),(1994,6789217065776767541396),(1995,51509674117993261889263145027350167556),(1996,6004246896784072951435311922151428),(1997,89070643503128),(1998,102763159171169219286147101),(1999,905332938588864598),(2000,6899902028320287932460),(2001,84626615338611193600483350),(2002,7220760671683923733223743137300484),(2003,3651096199149338152632301427752966),(2004,66524815818769),(2005,15386390569649993064526),(2006,1878069770264944717),(2007,229256563695693)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2189392,get4 s2189392 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2189392 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x400d868b1af5 0x1fa000c0950ba6 0x6e17882ef0046 0x2f32011c42305fd) (w 0xbf440c85eb0122 0x246c58f8e7918de 0x2dea04aca0f12a6 0x17ac0578a65010e)) (q (w 0x2d2c0a5800f09e6 0xab20a5c711066a 0x63c0a541df8b9e 0x100473c83f107de) (w 0x77c3168d3d19fe 0x28fc52d8f3d1c0a 0x1b8443d88710e62 0x7c4211838f0856))) (q (q (w 0x83c10581f90402 0x52e17180230002 0x10d63fa87410035 0x1fd43a0868b0035) (w 0x3cf470281df0037 0x21ec43887ab14b6 0xb2454b89d30dca 0x82c100842307de)) (q (w 0x13ce011800108ba 0x3cf470281df0869 0x21c418f87ab14b6 0x1b943458b4710f6) (w 0x13cc2008907112a 0x7e410083dd0296 0x8c000845d0416 0x1eac4bb801a8297)))) (q (q (q (w 0x77c7028f3d10f6 0x10d6370887114b6 0xb8c21a8e9d05b9 0x5442b2814d07de) (w 0x536105820107e2 0x53420089070035 0x1ae45a38313063e 0x3a0479e8e0503be)) (q (w 0x21c440787ab14b6 0x1594370886f10f6 0x8041ee84230296 0x1174107820b03f2) (w 0x25200dc0230002 0x83c00d8f8f152e 0x108c00081f10402 0xfbc19a87108003))) (q (q (w 0x256368884c8037 0x20a5cc2f1b5d 0x32341c6400192c6 0x24d479d8bbf0762) (w 0xb346f5882c829b 0xe3218fc6f1059e 0x53413383b1021a 0x53620b81a5126a)) (q (w 0x218c54d8d1d19dd 0x290452d8f3d1b82 0x279a1eec87b10e2 0xf7221ac51b1b5e) (w 0x1b944e989f511ae 0x2a5c4d084270852 0x28d2000c0010046 0x320c4b340238d1e))))) (q (q (q (q (w 0x3e9a279c881101e 0x1aaa316cb5712c2 0x3e441de8ba90892 0x1ae61aa8ea71276) (w 0x5c239ec65f17a5 0x1cf44e3417183aa 0x147421a473d877a 0x600089aa886b)) (q (w 0x28323d3c5c70361 0xac23e2c9190bd6 0x150c2ab482d84b2 0x258e1058fa8911f) (w 0x261a19ac3350d55 0x14cc30849ab884a 0x3f42e38ba094eb 0x1b8c5178e8894f7))) (q (q (w 0x80407e81b09523 0x24ce026893295db 0x2a5c596cf111435 0x3cf417d40018002) (w 0x293a5b3c45f03be 0x4b42ff4b7b841e 0x20cc1cb88271bf2 0x1f2c3e887af1f56)) (q (w 0x118436186ef0f92 0x1f4610785c514be 0x1f425d7c3551d1d 0x7e404c47d18002) (w 0x296c5e6c46108be 0x2f3e43d88711482 0x155a173c2e70f41 0xf940c48f150b52)))) (q (q (q (w 0x3cd439387710c76 0x4a40a983170416 0xe546a5846108be 0x1ee45208a3f072e) (w 0x21bc43d88710f5e 0x18ee1bc80010dc2 0x220422f8d030131 0xb9a3d0c0010f92)) (q (w 0x4a418e824109ca 0x18ec22f8f3d0dfa 0xe546a583e507c6 0x290452d8eed072e) (w 0x21c43d787b919ee 0xde4370886f10f6 0x17f2120c6f10002 0x1c9c6f5882b1eba))) (q (q (w 0xdec0fc83171e6a 0x2ef41cd846108be 0x220444687af1482 0x2942173c12f0002) (w 0x83c52f84610d86 0x29047b4431d8002 0xc74000888d05ce 0x17f418b888485cf)) (q (w 0x37cc641839b0a36 0x203c74087af025e 0x3cbc51444e58aca 0x208c6f58d0c8a37) (w 0x77433882430bfa 0x17ec79a42438b56 0xc5c0fc820b041e 0xe6c230845f06f6)))))) (q (q (q (q (q (w 0x1ebc5208a3f177a 0x3af4437887b10e2 0x17ee09780010dc2 0x13b42f5808713a1) (w 0x22160008b7a8ce3 0x253c4ce8b5b1309 0x274648b8401082e 0x24f2514cbaf127d)) (q (w 0x45148241175e 0x3e42514c401082e 0x240c5208a5b16ce 0x90443d887103f2) (w 0x225448686e51e16 0x45148901120e 0x18ec4cf424193a2 0x246450b89870802))) (q (q (w 0x90446989f1139e 0x6242de8bc68483 0xc7c1f183e70d8e 0x82c1a18f350ee2) (w 0x201c230845f1a06 0x223444387b91482 0x1bc400086fd1102 0xc7e3e989cc8313)) (q (w 0x1ebc52d8de31779 0x1a2c22f87c90f96 0x3a04121477186aa 0x28fc3f983e307ca) (w 0x1ed428e84890f76 0xe5c6b08e750f62 0x15042b2812f06f2 0x11341d242438de2)))) (q (q (q (w 0x146428e8a928913 0xc7618e80010fa2 0x13cc2fe86ef05cd 0x117c39380991056) (w 0x25a2173c0011aee 0xf72279c955063a 0x275c45b86e10696 0x11840fc845f13be)) (q (w 0x45e743dd8002 0x25a23e8c6e50a3b 0x396452f482b910a 0x20ac4b6800112d2) (w 0x24360f484569057 0x3c4a4e8c33b08ad 0x1b8450549d78b86 0x29467a884609453))) (q (q (w 0x62a52fc001149d 0x218c09681290eee 0x1de452d839715da 0x1bb437786f10f5e) (w 0x29443e487cb0d86 0x272c50b85d308c2 0x804000898513da 0x15ea0c5c20114be)) (q (w 0x28bc5ca44cf899e 0x1de611f83e28eef 0x1386270852309b1 0x28fc517c0fd0ae1) (w 0xc744b74a518ece 0x35ea549c95512d2 0xc744c24aed8d06 0x293c50b431d910a))))) (q (q (q (q (w 0xc76000820f063a 0x20e2541ca830dc5 0x2e547a08125145a 0x284425d89df0af6) (w 0x1b0c3b74a2d8da2 0x1f2c3d78a5b072e 0x12743184b5b8f92 0x221c3d7883d1ed6)) (q (w 0x7e479a80991102 0x2d6c230845f1aee 0x28b42c18575024a 0x3a5c4c28a110c3e) (w 0x446789ed1396 0x1472516c6d10daa 0x1b0c5b08f5916ae 0x2b0c3f38b450d06))) (q (q (w 0x21bc43888770f5e 0x28b65168b578dca 0x2b0c52d88631ebd 0x201c7174b67947e) (w 0x221c44481591486 0x7e43a688370992 0x1f8c2308d771ed2 0x12546af8b670f96)) (q (w 0x26144ef84c98002 0x233c4f689cb1d2e 0x28b431c8b3916ae 0x28b636886d50aca) (w 0x3a245098b3913c1 0x3db46bf8f970cea 0x3d4c42f80190952 0x3cd44a881211e56)))) (q (q (q (w 0x117c6bb833f06aa 0x1ebc5208a3f1586 0x246449b899f03e2 0x21bc43d88710482) (w 0x3ac431d896314be 0x27c44e786e10316 0x28b450b898711a6 0x12a636886d50002)) (q (w 0x27a446387d11419 0xc742548a0b138a 0x2f3218ec6d10daa 0x210c41e8a41110e) (w 0x3d3c38144a98002 0x1f2c3e68a5b0ed2 0xe3231dc00108c2 0xec420b8731173e))) (q (q (w 0x24d4537894f111a 0x322c1aa834b0132 0x27b4467800108be 0x26e04d89171396) (w 0x1f9c04c83290c85 0x1f2c3e7884514b6 0x7e4105809b0f92 0x2cdc1278b950c76)) (q (w 0x12a4318849d0936 0x187c46789ed1396 0x15cc2ba84ad024a 0xc745ca89df0b06) (w 0x12a436a8e970c02 0x1b4446789ed1396 0x1dbc5918f788133 0x357c31886bf0d8a))))))) (q (q (q (q (q (q (w 0x284459c89df092a 0x272c74b84a90132 0x1b4436a88cf13da 0x2d847ac8d1c8133) (w 0x117c79e868310c6 0x2b0c52d87e70082 0x21c443b88451482 0x1b840fc886f10f6)) (q (w 0x26e000861f14be 0x27ac46589c90fa1 0x18c424a83dc8c77 0x2d1434186bf1eb2) (w 0x21ec4388a411586 0x26c31d8b390dca 0x1c0a04cc6d10132 0x83c2e2846114ba))) (q (q (w 0xf760008e971416 0x27144f488c70fa1 0x1b5404c83dd110a 0xb6433840998da2) (w 0xc1c1888f2b0d2e 0x105c0428267071a 0xd5448c8a0d12a2 0x7c4100820f067e)) (q (w 0x28c520846108be 0x1b947278cd910f6 0x235475889371e66 0xc741c78099142e) (w 0x26600086d50da2 0x1a0c264431d92da 0x25844ad895512be 0x191c375839f1142)))) (q (q (q (w 0x2bc6e186391672 0x7bc02587090676 0x1c346c5858517fe 0xc7604c8565063a) (w 0x26418e882b09e5 0xc7436d86d8863b 0xc7604c854d0dee 0xc7404c88c912d9)) (q (w 0x1c1c2938c58873f 0x17b420d86190e12 0x83c1aa88ff12d2 0x118422f81f10402) (w 0x21ec43b8a410fce 0xc741cf896f0dca 0x2a4a04cc0010132 0x322c3c6431d9056))) (q (q (w 0xe041bf8a410312 0x1e843b78a71111a 0x62640580010de2 0x21419f8f81113d) (w 0x146c56a845f045a 0x253c4ce8b5b1e5e 0x9043b88243025e 0x180437b8001130a)) (q (w 0x245c04c8a0511a2 0x5344a742418da2 0x290422f8c8b06aa 0x2674378876f111a) (w 0x245c12082ff089a 0x281474b85411016 0x26400081510da2 0x7e4173414d8dee))))) (q (q (q (q (w 0x4bc5ad84611ed2 0x364435a42418002 0x1134385869b0d72 0x18c424e8189133a) (w 0x12a4000861f166e 0x25542a086831016 0x25844ad896d0482 0x26430089671142)) (q (w 0x1fac4ce4189829a 0x1bf435a86f10d36 0x1f2c3e78a5b0fce 0x1cf448f8ea71916) (w 0x9044aa818912d6 0x22844b0895b0d06 0x18040a6896712da 0xf720a6c0990002))) (q (q (w 0x53418e86f70da2 0x3d320a6cc930dee 0x6263418bdb0d7e 0x9063ef84b31849) (w 0x4ae6a187ef0256 0xb9e04c89c10a39 0xb9c27289770a39 0x10d4740845f1e7a)) (q (w 0x82c4078a4114b6 0x21bc43d887103f2 0x221400086e114be 0x281a105c14d0132) (w 0x17ea173c9670daa 0x27c44e789870316 0x297a0c5c6db11a6 0x256c4aa85fb0402)))) (q (q (q (w 0x62c36a88a112c2 0x53404c820b05ce 0x27043e882e68317 0x53404c88c313ce) (w 0x12cc2fe814a8417 0x1fbc3f687df1046 0x150440e8b871a0a 0xbfe3708871147e)) (q (w 0xbfc0a985031d79 0x296c21a8f3d1b82 0x21bc43881f9101e 0x221404d86e114be) (w 0x3ccc7ca89508137 0x117c7588355126e 0x3caa0fcc6d51232 0x24dc52081f9177e))) (q (q (w 0x297c758887b0402 0x40a886d50dc2 0x14f42d14001871e 0x17b457986190c2e) (w 0x1b6c2a681510e1a 0x23fc0f8896f1146 0x26c0008a5f0402 0x2640a6818b0416)) (q (w 0x221404d800112d2 0x62c0a680990416 0x26631c86aa8003 0x286a04dc00117f9) (w 0x274c4fa88d70fa2 0x4788809b0002 0x18413480388003 0x26e2da8e7c80c3)))))) (q (q (q (q (q (w 0x71a00dc44f0035 0xb720a6c1cb0192 0x64c63783f5089e 0x12c2bd88c48317) (w 0x1b8c52c8bbc8397 0x16dc2a98fa483f3 0x114c1d6420b8b86 0x21405742ff8522)) (q (w 0x43440c42498492 0xec4783431d8236 0x27f436b896c873f 0x44b243dd8002) (w 0xf7421ac6d10d9e 0x12a636b89fc87bb 0x1e12264c6d7125d 0x13dc2eb44e58de2))) (q (q (w 0x13de74b8b5889e7 0x2eba281c6f11339 0x252428dc70d0846 0x15ee1ee80010a3b) (w 0xd0e215834308bd 0x2e622fdc0e314e1 0xebc1d2463b83aa 0x1aae1198bea8ce3)) (q (w 0x21bc43d887f10e1 0x393235cc6f10dbe 0x1bc437c46d98de2 0x28c437cc6ff0e06) (w 0x387c51a473d8dba 0x105c6ad47698dca 0x1e161498cdc8ee3 0x24923d0c6670ca5)))) (q (q (q (w 0x11c76d47c984b2 0x1fae3478b528fa3 0x26d44a084e51315 0x21fe07a81629057) (w 0x2d1c24288271681 0x78c0618a9b0e92 0x344427c86c10dda 0x1c0c37f8a690c22)) (q (w 0x20cc6908bfb0b82 0x21e4407873114b6 0x1b94437887b10e2 0x17343e98e030632) (w 0x53c6fa44f9841e 0x3b2a018c0070062 0x173460e4885851a 0x20b61a8882c913f))) (q (q (w 0x15ac2b481351969 0x15a409988a49197 0x2e1a2b4c5411652 0x1fdc35248a595a6) (w 0x3ab23ebc49f0fae 0x3f46cd49638d0e 0x2c2416b843892d7 0x7d468e4439880a)) (q (w 0x25de2e0845f08c2 0x3b9a4e4c69d1f0d 0x279e35a86bd0d42 0xe541f182731dad) (w 0x1efe1bc87bf0f6e 0x27ae1f783350e15 0x27d651f8a5b17e9 0x1bea508c7db0ff9))))) (q (q (q (q (w 0x2a6a509c6ed0cfa 0x262a516c35d0692 0x20fc6b74a318de2 0x2976200890494b3) (w 0x25aa52fc0ed07e1 0x1edc1cc496b94a2 0x3dc10546cb8d96 0x2b0c51f8b85195e)) (q (w 0x352c3ca4a519a2a 0x37b43ee479586f2 0x78c65a84b300a6 0x2ef413b827f04f6) (w 0x21ec39887af0732 0x21bc407856d1906 0x582549c12f0a82 0x29c202ac055041a))) (q (q (w 0x9fc3654ad38de2 0xd7415a46cb8c3e 0xbd427f86369647 0x300435e44ff8d22) (w 0x2d061aa8b398dca 0x3dba5a3c6cf12d9 0x170442c8a9b1a3a 0x10b44bb4b579b82)) (q (w 0x2d866bb885916ae 0x30fa56ec68f15b9 0x8c46294b679816 0x35ba5bdc47f08ee) (w 0x1442654add95ba 0x2a6c3a285290e2e 0x173458144cb97e6 0x15de09f85769733)))) (q (q (q (w 0x4ae310861f0255 0x38140ef8f3d0fdd 0x1c432e82c2973f 0x2f1e6338632977f) (w 0xe6419381330995 0x1b1c31386251d46 0x2ee42a386450bf2 0x132e13f84af1c12)) (q (w 0x26d22a3c74b10a1 0x171461386458d06 0x1d2e4da8c0d135a 0x371a5e6c6c51ef9) (w 0x9643f54bcf8d06 0x13ca3f5ca5b1586 0x1c0c35e86ef0c0e 0x296c3458dc1146a))) (q (q (w 0x1b7c43b87e710e2 0x101421c81c889e7 0x2f6e1da8b7897a7 0x29de1f28a770df9) (w 0x3942d481a71acd 0x7442308a350dfe 0x290452d839707ca 0x21ec43887af0f72)) (q (w 0x1bc4212837910de 0xa347bb8a8c81cb 0x368c50a41a78776 0x4f466183a68b53) (w 0x2ab237fc3b30022 0x13e474c4a158fd6 0x2fce0848c3c89f3 0x1c725fac68f1c15)))))))) (q (q (q (q (q (q (q (w 0x171c5d94bfd893a 0x2ffe0fb860c9767 0x188c13b82cd0489 0x22964528c4e848b) (w 0x7ce09681f302b9 0x1c62016c02d01b5 0x1a2c4a2471986a2 0x1b845268a1c9857)) (q (w 0x30be2118396949b 0x296c43d8a4116c1 0x6e41864b6190e2 0x30f6584843905ae) (w 0x30d261fc3cd16f5 0x10dc5ed4c59831e 0x2f6e3458db6886f 0x314a646c6ef1eb9))) (q (q (w 0x327623f847906da 0x30ca0dbc1b70871 0x171c5ff4c338b16 0x1c41e682c697ff) (w 0x2dcc3a689be995f 0x2d92661cd4b1952 0x1af25b2c88b1082 0x5f266cc53306ba)) (q (w 0xeaa2afc55f0ac2 0x10b4773456197a2 0x1e4e3c986a497a3 0x2dec23c836f18a5) (w 0xb8266ec3cd07fa 0x1b5c4f24cef802a 0x236622188d899e3 0x229c0238d831145)))) (q (q (q (w 0x1b5c4514cf78092 0x44f2c9e519ff 0x2840078cf71f36 0xeb267bc0a9014e) (w 0x229c024804711b2 0x2d821d6ccf7115e 0x229e45988bb0076 0x340028be91091)) (q (w 0x3a443e883c71136 0x2840f88239001e 0x31042bc48af814e 0x3a4440d85c711b3) (w 0x28fc457817501e6 0x11402386e110e2 0x33fc41480170096 0x22be007800d000a))) (q (q (w 0x11c4388a3f11b1 0x206c2e386e10096 0x5ec3e8822701e6 0x11402388af0786) (w 0x1467f8829002e 0x1f46451800f001a 0x22be09681fb16d9 0x228c46cc6d511a9)) (q (w 0x29c05089e50b8a 0x1400680170152 0x2c744d249e5801e 0x296c3d786d511aa) (w 0x21bc40c88711146 0x1400683ad0dc2 0x27967cd89e5001e 0x206a3e8c00f0fa2))))) (q (q (q (q (w 0x10344c788d517f6 0x1400683f7081e 0x1f442bc498f801e 0x18c22bcc04b008e) (w 0x27923e8cead0052 0x306c46249e5801e 0x2d3a4f2c9e51837 0x7c45f44b4f80b2)) (q (w 0xacc05d805a99ef 0x1cdc38e82771c46 0x21ec3cf88b30076 0xaca681c3ad0dc2) (w 0x5ca05dce230176 0x11c4518e910786 0x34361138045001e 0x3baa688c6d51145))) (q (q (w 0xdf42ab8555004e 0x22cc01d86c906f6 0x3eac3ae4d35875a 0x54445d80df0206) (w 0x23542e289f511aa 0x34f64fa88d49a6f 0x20a437085c51859 0x344446a8d5b99fe)) (q (w 0x3c002800d002e 0x34dc0138d3c9ac3 0x54469a83971ac2 0x33fc41485c513ca) (w 0x21bc3d78d1111aa 0x5c3708871147e 0xeb40078005001a 0x346ad80169a6b)))) (q (q (q (w 0x3c0a69bc00f000a 0x13f46ea8a9b08ba 0x22ac79e87030dda 0x34d4215842d1a6e) (w 0x21e45208a5b1066 0x2124370887b10e2 0xeb445988bb0076 0x20a468888d50b8a)) (q (w 0x14006801719fe 0x279440d8d0d001e 0x1176007800d000a 0xec36a8b6111a9) (w 0x228c37088b31176 0x141d6845d1092 0x3ce2688c00f001a 0x1fbc3198d030d1e))) (q (q (w 0x31042fa80f91a86 0x13d424a849d0396 0x2354308860d1426 0xe3436a81f1049e) (w 0x22ec01d804702e6 0x171c0a880451166 0x358467f882908ba 0x21e44198ac3147e)) (q (w 0x34444c789e50786 0x5c370887114b6 0x72e0078005001a 0x23142c58b8d1171) (w 0x15e40e580f31882 0x20a422e85c713ca 0x1b844388a3f19fe 0x3c002800d002e)))))) (q (q (q (q (q (w 0x28bc46c41cb9146 0x11763708871147e 0x5cc079857111b1 0x8d402280470786) (w 0x117622e88930396 0x117440d88b50395 0x343708871147e 0x18f22bcc00f000a)) (q (w 0xddc38785a90846 0x149c34186b30d36 0x1400688190c32 0xeb409787af001e) (w 0x185c30c85a309ae 0x15b42bc86d511aa 0x8bc6868f9b025e 0x28fc3f3845d1036))) (q (q (w 0x21bc4388877101e 0x3c002800d0dc2 0x15340e583ad0db6 0x2c421bbc5410aca) (w 0x114007804713de 0x2d8440d445d9126 0x3c002800d08ba 0xeb445988bb0076)) (q (w 0x229c370403b8002 0x1e84466445d875a 0x211402580491de2 0x1b8401d88b910de) (w 0x8a40b983c71136 0x27bc02280470396 0xeb436d845d1036 0xddc42480011126)))) (q (q (q (w 0x23640078005001a 0x6b40b040059836 0x29c0028cf0801b 0x223a002c0a10152) (w 0x314423d400f8b7a 0x1600288a28077 0x228a022c3f71581 0x1600288d10da2)) (q (w 0x1ba4023ca030aa9 0x12ea024c4950b8a 0x18e4330404b8c72 0x29e31c86628143) (w 0x16a2054c6390979 0x194c2d441ad8c9e 0xdde32885a88397 0xa921d6c6570b51))) (q (q (w 0x18e415042a58c72 0xa8e31c82a28543 0x16a222ec65d0b51 0x191c2d444bb8cb6) (w 0xa5614a85a8897b 0x16a226bc6a70b51 0x12dc2d445798c92 0xa6e14d85a8896f)) (q (w 0x16a2147c28f0b51 0xa4c2d4463d8c9a 0xa7614e85a88527 0x16a214cc2990b51) (w 0x2d8c2d4464795d2 0x193659e85a88c93 0x16a20c6c18d0b51 0x2bbc2d4464f95fe))))) (q (q (q (q (w 0x194e64285a88ca3 0x16a232bc6391b51 0x38d42d441238246 0x197671085a88cb7) (w 0x16a2330cb1b0b51 0x5a42d44663938e 0x1a9e62385a882d3 0x16a23d0cbd70b51)) (q (w 0x32942d4458d8b1a 0x226e63885a89127 0x16a2451cba90b51 0x3d8c2d448a79ef6) (w 0x100e20185a89167 0x16a2267c639099d 0x18e44f548b5977e 0x16a63c285a89173))) (q (q (w 0x1bfa19ac6390669 0x1bc45f646398c72 0x1a0c5da80488dff 0x1ad2024c5c5092a) (w 0x1b5c41a478586a2 0x240245dc0011052 0x2ba462c9731f42 0xc4451582d70166)) (q (w 0x63c0dd87ad1496 0x101428485110116 0x12c469140b3800a 0x233612c83748377) (w 0x309a468c5cd184d 0x1405748d58b8a 0x23660028c52815f 0x14fa4c7c00514a5)))) (q (q (q (w 0x14566453f800a 0x27960028ad4938f 0x2b3a4f5c00515e5 0x1427549ef800a) (w 0x21f6002887c89d7 0x13ba501c00515ad 0x1424544ef800a 0x1eb600287ac8917)) (q (w 0x2be20cec0050339 0x143274a2b800a 0x294e0028b008c9f 0x1042560c0051611) (w 0x146184411800a 0x79600281e4959b 0x6fa564c0051591 0x146c641bf800a))) (q (q (w 0x2b560028dac959f 0x92256bc00518fd 0x145bd4249800a 0xde002803695d3) (w 0x10e2577c0051ac5 0x145e94439800a 0x2be60028c3c95e7 0x327257fc005187d)) (q (w 0x140db4b01800a 0x160028cdc836f 0xafc15e806f0141 0xb640908cec9613) (w 0xdbc5684b118022 0x2ba410f87ac9637 0x354057421f9602 0x79e23c832b03ce))))))) (q (q (q (q (q (q (w 0xcae40788451a91 0x30aa149c293015d 0xa5445a4b3d8a4e 0xeec4514b638776) (w 0x2bfe1fe8afe9147 0xfc21d5c2950755 0x7d42304b7b91b2 0x15fc3234b8d8852)) (q (w 0xd2c21584648aff 0x2ed61aa8a669753 0x9cc4078e951b05 0x2efe3718e2310de) (w 0x313a2bbc4b70aed 0x1b544b44bd384b2 0x174c7304a0d941a 0x306e11f878c97af))) (q (q (w 0x2bca5b3c14116cd 0x21f43d682f9031e 0x30f63f588709863 0x1bc45f58c191335) (w 0x28d45064beb941a 0x25a43688a0b17d6 0x2fae4a68a0d0d16 0x2a1c514c6d11451)) (q (w 0x3a2a61fc6fd110e 0x1eac4cd82ef0592 0x1b7c51a887b0de2 0x1aa4127868b06a2) (w 0x283c4a68a0d081a 0x311e4b486d11416 0x266c627c7d31351 0x1b445058beb1306)))) (q (q (q (w 0x31464a6834d12d2 0x2d4164825905d9 0x108c21687e507de 0x1eac4e68e9b0686) (w 0x1004514887b1482 0x311c4d8834d18a2 0x25344f488c7034a 0x2fac4c1893102a2)) (q (w 0x175415642ed92d2 0x1f9636b89fa855b 0x283438189cd8ba6 0x25344388a5b0d16) (w 0x25a41768915141a 0x25a43688a0b0dbe 0x28a63818a0c85db 0xe32574c3f715d1))) (q (q (w 0x273448a4b439686 0xf1c5618b430802 0x2834378899b0d7e 0x283451486fd155a) (w 0x282c51986d11416 0xbb64b482ed0da2 0x8a4e6c37915a5 0x1a3c17640238de2)) (q (w 0x22d2176c94d141a 0x30a44a64a29851e 0x24542e986d11416 0xbb408c89fb0222) (w 0x15ca176ca0d12d2 0x174c78b4a33896e 0x1c0c42c88690052 0x2b0c52d86310c66))))) (q (q (q (q (w 0x1b7c51a88710d7e 0x5fc32a898295a7 0x28ec4d88045086e 0xa427d89fb0af6) (w 0x18c431987030dae 0x1bc437686ef1336 0x231c51a8a0f0d7e 0xbb447989e9138a)) (q (w 0x21bc11d894d0d16 0x1b7c4388a5b1586 0x28344b486d11416 0x16f45d2884e886f) (w 0x35bc5e38d4f0d4a 0x1b5c4fd82591aba 0x1e7c56187e70d6a 0x1b7c43d887110ee))) (q (q (w 0x283434589e9138a 0xd444b486d11416 0x10de21b8931129a 0x15ee7648a151261) (w 0x1ad40c6869b0759 0x38ac42e82731526 0x96470888cd1c46 0x260c1a88d810dc2)) (q (w 0x2f845fc83af1262 0x231c00089b1081a 0x1a2c17688f3138a 0x25a43688a0b129a) (w 0x32ec4b487e5141a 0x63621b8969122a 0x3a3221bc6d712d1 0x27ec32ac0fd0ba6)))) (q (q (q (w 0x1a2c17688f3086e 0x25a43688a0b129a 0x38a20c6c18d141a 0x30fc50648c78d7e) (w 0x1140c9857a9263 0x202c4cd8a0f122a 0x1a2c49886c10de2 0x6345068a0b129a)) (q (w 0x44d889690da2 0x14d20c6c2ed11e6 0xbb627a849f1422 0x6364b4818d0fc9) (w 0x1d1c15a80530e45 0x421b89fa8af7 0xc2e5b8830a8e8f 0x25a23f2c06b1519))) (q (q (w 0x4f4583480b8da2 0x31124a6c3bb1263 0x27ec48a89838ba6 0x1b4436b8f3f1416) (w 0x28343a388f3031a 0x113445c474792d2 0x5344c781c6938b 0x11dc21e8a0e829b)) (q (w 0xda41fc89690782 0x1d1e3a389b1031a 0x27a61b4840b14ad 0x28343a38bf11335) (w 0x202e4058a0a8e8f 0x2f342ad47478e8e 0x290c7be4a11892a 0x2ba52bc8090d7e)))))) (q (q (q (q (q (w 0x28321b1c36b06c6 0x25a43688a0b17e2 0xbde17b887c92d3 0x86c56087ad1cf5) (w 0x2afc507487d87f2 0x1072505c9691336 0x31145064b438786 0x7340f88466979b)) (q (w 0x5c43d808b1482 0x303c4f28c6f0dc2 0x245409084051d8a 0x6345e685b50ba6) (w 0x28344b4899b141e 0x447987471d4a 0x202c4fd8a0b1362 0xfe410f4017886e))) (q (q (w 0x87e2118d18831b 0x184430680c31b99 0x1d1e2bc83a4886f 0x28ca2ccc599002d) (w 0x3b7c371480b8b12 0x2456708885c91e7 0x1aea4b4c4b70395 0x163c00b499b86b6)) (q (w 0x8be11780168b1f 0x5a2c8c591002d 0x167400b45858b0a 0x164e2c980168b3b) (w 0x5a2f6c5ed002d 0x8a400b422d845a 0x179e2f380168453 0x5a2f4c5e9002d)))) (q (q (q (w 0x179400b45eb8bd6 0x14f629e80168bcb 0x5a29dc53b002d 0x166c00b46138c26) (w 0x160e2c180168b37 0x5a2c3c587002d 0x8d400b457d8afa 0x176e2ed8016846b)) (q (w 0x5a2eec5dd002d 0x88c00b45df8bbe 0x87610e80168447 0x5a11bc237002d) (w 0x187400b42338466 0x185630a80168c3b 0x5a30bc617002d 0x186c00b46198c32))) (q (q (w 0x17ce30085f2802f 0x168211cc6010471 0x8c458d45a18c02 0x15de2c585768c03) (w 0x91230dc3b31ec1 0x1bc453b424584aa 0x27ee3418b649363 0x1872505c68315a5)) (q (w 0x2582506c59b046a 0x1b146684a0f8daa 0x1b444b04a779bb2 0x2b4e19d809892c3) (w 0x185630b80d70c29 0x1aca2b7c1250add 0x27c428f85190d06 0x25844f68915141e))))) (q (q (q (q (w 0x2b2403782bc8a33 0xa345bc8dc918d6 0x5a28fc3b104c6 0x2e4a4b0c53d046e) (w 0x171439e49ed8b0e 0x227e378889e8e7b 0x237e46f80011281 0x7046778e070491)) (q (w 0xc241888b7505aa 0x214c0908265082e 0x444000811b021a 0x27c636a88f68493) (w 0x23dc37887bf1ab1 0x99447184250daa 0xe1c1d247bf91ea 0x3140e0830f0496))) (q (q (w 0x117c233842303e2 0x48413284170fa6 0xcfc08d810d10a6 0x153447a88dd0492) (w 0x1b443df80010222 0x434429812111ca 0x70600081110236 0x26a4471845516f1)) (q (w 0xe1c3b7888d1482 0x23dc37881c106c6 0x23e4124833f0daa 0x434429812111ca) (w 0x70608880010236 0x1bc43688a3511e9 0x434429812111ca 0x19d408880010236)))) (q (q (q (w 0x237c00089f10382 0xa43c641c18222 0x2b0c59b8e2f1aa2 0x18ca124c61f147e) (w 0x26bc0958d510f1a 0x12744d3845d12d2 0x3c7178e891912 0x203c51f8ac314b6)) (q (w 0x22b436e886f10e2 0x146437882a71346 0x4844c5823b051e 0x4ae36889b3136a) (w 0x4ac36f824910e1 0xa9c11d89a3115a 0x26cc090898b0de2 0x3cc36a89b50da2))) (q (q (w 0x237c086811b1092 0x4ae08881c111ce 0x70409586d50c89 0x31404d88708257) (w 0x93204dc54d0dca 0x9cc1c8871b1e4a 0x14c0af82b50252 0x3c6518cf9017e)) (q (w 0x28fc68a8d4b16e6 0x1ebc3dc87310f3e 0x1b8c437887b10e2 0x1464378823b06f2) (w 0x2fc5e283a88493 0x14c0af8163024a 0x26a05fc79f0e62 0x214116830f0cea))))))))) (q (q (q (q (q (q (q (q (w 0x1c5c3a281cf015e 0xa6c14b861f1aa2 0x8ec4d188ad0496 0x3454090898b0de2) (w 0x1872125c51911ce 0x160c29e86c91b8a 0x16467c89a717c6 0x494116815f02ba)) (q (w 0xea416482d5015e 0x92c1268ccd1b92 0x1cc451f87bb0de2 0x25d4371887b017e) (w 0x268c090898b0492 0x3cc47381a5115a 0x16d464b424b8a32 0x160c29e871d0c3a))) (q (q (w 0x16410a89a70f02 0x494116815f02ba 0x33346e483a9015e 0x239c45681a501e6) (w 0x207a10ac23b1346 0x19047aa86a3193e 0xa6c30f8d511c26 0x274189821504e6)) (q (w 0x1cc43cf80bf0496 0x1b8c437887b108a 0x9244ba86f10476 0x22b44d181211316) (w 0x28fc0078d15034a 0x2ab428c80f311ce 0x26d436889b30e96 0x4ac49283870daa)))) (q (q (q (w 0x105c0e0884904ca 0x43408d811111be 0x11fc22087ac817f 0x236210ac41108f2) (w 0x14f426c4249810a 0xe1e11a86168497 0x29ba1c8c5191491 0x146458544118a32)) (q (w 0x191628c88688883 0x1c8a351c5191bfd 0x14643f7471b8a32 0x1e0628c895c8e47) (w 0x27a3a1c5190e85 0x14643a2409f8a32 0x1d2628c87488e8b 0x1fd2393c5190e4d))) (q (q (w 0x14643f647bb8a32 0x1c8628c87208f7f 0x13a238ac5190e29 0x146453244e98a32) (w 0x1fbe28c8ba48fdb 0x21b22ebc5190bad 0x146454d47f58a32 0x61e28c8186903f)) (q (w 0x30da434c51919f1 0x146413c486d8a32 0x257628c8cf284f3 0x1f0a4f8c5191b39) (w 0x146444b47c38a32 0x283e28c8dd4912f 0x3472523c519148d 0x146471b4a498a32))))) (q (q (q (q (w 0x29be28c8cbc94cb 0x36fa1b0c51906c1 0x146409c4a9b8a32 0x149628c85248273) (w 0x350a585c5191dc9 0x14647634b1b8a32 0xf628c803c96cb 0xbea196c5190659)) (q (w 0x146475942fb8a32 0xcbe28c832e96eb 0x3e925d2c5191f2d 0x146441b4bc58a32) (w 0x28ee28c8a3a906f 0x37c25e6c5191f15 0x14641054be18a32 0x1ae628c86b88417))) (q (q (w 0x2d5a4bbc51912ed 0x14645284b578a32 0x1e5628c879494a3 0x33aa516c5191459) (w 0x14645cf4be38a32 0x1d3e28c874e973f 0x13ca265c5190995 0x146407244f38a32)) (q (w 0x2d8628c8b6081cb 0x15ea505c5191415 0x2e443445198a32 0x15ee3ec849e8173) (w 0x1ad4279832716ad 0x21c443b8a5b0fce 0x13ce23381d50d16 0x1723ecc5270c31)))) (q (q (q (w 0x1f6c39148699afa 0x6c2607c49f17d7 0x2d9a0d8c18301ea 0x65c0a64b678146) (w 0x1dc61158770829b 0x1c4261bc59d0dd5 0xb0261fc36308a2 0xd3c22042c180de)) (q (w 0x3d5448482570682 0x311e13f8059169e 0x1c32628c68f1d59 0x2d843704c5393ca) (w 0x31c63418eaa98d7 0x31fe1118237015d 0x3682625cd2f1895 0x32161ad8c8b0d06))) (q (q (w 0x260264ec6d113f9 0x10f422689ad18d6 0x327455088bf137a 0x3ce418349bd8e1a) (w 0xd6c6258e6907da 0x118422f81f1067e 0x244409080851f0a 0x1b8443d8a41137a)) (q (w 0x113c4f2843d135a 0xb8c386842308a2 0x6324decc9d07fe 0x26f4500418d8786) (w 0x105c1d78214937b 0x13b62768696842b 0x3272625c0990e11 0x26f44cb86f1168a)))))) (q (q (q (q (q (w 0x3c9c18649bd9542 0x328e34d8c76861b 0x8dc3d689c708ed 0x1ecc6454ca58446) (w 0x364a3d9c379084a 0xecc71d4cbb8852 0x33364f5870c997b 0x21c452d84e51541)) (q (w 0x33464de89490dba 0xbb266ec24f0ed1 0x1af4706801f098a 0x9641a882b70c6e) (w 0x88c5644ceb8d0e 0x33b61e0847708f2 0x21743cf8ac319d5 0x1b7c708887b10e2))) (q (q (w 0x60c0c28a3a99d7 0x2b2411b847e99df 0x1342678c447138e 0x12fc65880a104e6) (w 0x93c12e82ed0982 0x1f9c59b86310d7a 0x21c443b88451586 0x2c436d868710de)) (q (w 0x5a176c6df0c3e 0x389c1ce44c18a4e 0x5ec0be81250712 0xe26211846d08d6) (w 0x14b4295801f0fad 0xadc6a78d5d0c6e 0x1e7c56186bd0d6a 0x33ac43d887110ba)))) (q (q (q (w 0x96434386e11c22 0x33b2235cd8106a2 0x1472236c3f7087a 0x2afc4d6451d937a) (w 0x2b4564451d8a3a 0x1f5e1e0847708f2 0x33444cb851d1401 0x19943a3451d993a)) (q (w 0x197c2cc86ea8e8f 0x185c2848016935b 0x2e960588ba4937b 0xd3436f879b16a1) (w 0x8a40be479b84b2 0x33462da8618993b 0x117a679c22d015d 0x1b7c43d8a4109e6))) (q (q (w 0x33e62c2857289e7 0x3df267fc4011821 0x26da633c68318ce 0x3cfc205891b18d6) (w 0x28644c489d311ae 0x21dc3f388ea9a07 0x28fc5618d689a1b 0x347612a8a3a9a23)) (q (w 0x150c2a281010aa2 0x28fc56185550aba 0x1b4436e8a189a47 0x3cfc5fa89529a5f) (w 0x125461685d31236 0x296c56186d71402 0x17443dd4d3590e2 0x3e42aa87250b7e))))) (q (q (q (q (w 0x35343628623004a 0x18c474485d18c6e 0x34d45f34d37892a 0x174c5f34d359a5e) (w 0x350e36b8a011a7b 0x3476348867f1a39 0x254c20c8d031435 0xe340bc81451a3a)) (q (w 0x404504824f0b16 0x150c2a280f30aa2 0x350c2aa855d0a82 0x28041e389d311ae) (w 0x340e03886d10dae 0x3cfc4a9868f17cd 0x246c5588d029a87 0x340e3688a191a86))) (q (q (w 0x35263688ab11431 0x352431885d11c5d 0x1b5c50089d311ae 0x174669a89e31a06) (w 0xcfc4c48c4f1341 0xb1c32889b70802 0x93c22e86a9071a 0xf1c31886370c3e)) (q (w 0x44403886d11432 0x340c2e8891b1562 0x34d44f186d11432 0x19462128a4e8ba3) (w 0x231c4d0824f1e59 0x1b5450d8c7b0de2 0x28041e381111a86 0x340e3688a190dae)))) (q (q (q (w 0x350e3688c451431 0x2804681891b0b8e 0x1aac5304d498dae 0x2f9a6adc1731ab3) (w 0x34d44f1859b1a92 0x30cc0a28d589a93 0x8ec2a28a3a9ab3 0x3cc787888f0aae)) (q (w 0x254a6b0c9d311ae 0x1aac34782390942 0x358470b817d0e06 0x1b744388a5b1426) (w 0x246c2e386d51436 0x1b4450c83c71a06 0x174424e849b00e2 0x278c6a486d71402))) (q (q (w 0x350c5f345d19a6a 0x32760888c9c9a07 0x327448d8d3d1a05 0x28041e38d490ba2) (w 0x34d44f180710dae 0x28fc4388d2e8ba3 0x14f46c345d18ba2 0x149c3578dbc9a07)) (q (w 0x18fc6c48b948d5f 0x21e44228ac30fd2 0x187c24a886f10e2 0x1a0c7174d35895e) (w 0x27d26a1cac3147e 0x23e407e89f58ba6 0x6fc5f24d498ba2 0x26dc1e08d491236))))))) (q (q (q (q (q (q (w 0x296c2e888f90002 0x2ab436a8a1b0d06 0x6fe5fb86d11432 0x25c22e8c00117ed) (w 0x2f960e2831d863a 0x3526114859b0c39 0x9dc2208de9148d 0xadc159834906ba)) (q (w 0x22bc3f64d638fe2 0x151407b881d19be 0x21c451f887b0e62 0x14c5914d678dca) (w 0x11046f687449647 0xad412983491ad3 0x345439887f11ac6 0x21ec3cf8b2310e2))) (q (q (w 0x18340f18a9a9ac7 0x56410583990736 0x22bc516415982aa 0x359c0ac8cdf13ae) (w 0x1ebc1a482af19c2 0x34545618a3f10de 0x2c8c43c883310e2 0x1b746b1887b0f3e)) (q (w 0x1af478e86b482b3 0x345c1cd427984f2 0x337c2db81550aaa 0x28fc38d82790a86) (w 0x1e7c59188770fce 0xc0c38e8d6310f6 0x388c129886f0f5e 0x1b744388d1502b2)))) (q (q (q (w 0x9e65ad8c8a82b3 0xac2591c25b1941 0x20625adc27b0692 0x484188808b18de) (w 0x64c05988189943 0x2be423d4d638242 0xbf217bc3f905ee 0x2f9257cc1971ac6)) (q (w 0xfe417b88d9010a 0xbde57c84390242 0x32841f982f917c9 0xfe417b8a6b11b2) (w 0xbde57c84390242 0x71217cc1210639 0xbf417c85b10492 0x2be421c82f70a22))) (q (q (w 0x9b44b8424987f2 0x6e40c9887d1032 0x9240908e770872 0x142c06d80ae8373) (w 0x292c015831105ae 0x64c0c788190066 0xae09080910392 0x65c579808516f5)) (q (w 0x6e40db802b05fa 0xae1fc82491862 0x28ea0dbc7f1148d 0x18c477181b98936) (w 0x284c59a86fb0d7e 0x12747ba8ee28493 0x9dc38b426d8202 0x35fc7b583950252))))) (q (q (q (q (w 0x9643438e2885ef 0x1f7c0dd42f98c3e 0x4bc096871b0882 0xbf635286b68377) (w 0xc764aa88731201 0x2e60ae80b902bd 0x18221f9c3591ae9 0x165c0be40c18182)) (q (w 0x304306443980e2 0xd9e1b38ad48183 0x2972304cd791315 0x23ba304c60907ee) (w 0x4bc75e48738dae 0x1524099856a90fb 0x292e2cd8c688a93 0x25a252ec5930c2d))) (q (q (w 0x8947344969851e 0x31bc4f2844f08a2 0x5a535c405020e 0x2be61198af38a7a) (w 0x2ba5bdc5b50c39 0x15ca5f2c2330442 0xa543534c318afa 0x281437f8a1698d3)) (q (w 0x27f237fcaa5133a 0x17343814ca19db2 0x1c42cd817a9ac7 0x1b7435f8a849acf) (w 0x35d60df8970950b 0x298c4ef4b499692 0x187c65f4a63953e 0x157e2af861c997f)))) (q (q (q (w 0xb0a6bcc0651c91 0x26426bec28d04c6 0x2c1c4858233113e 0x361e1dd8ebf02e6) (w 0x2a34244836b05bd 0x258c4a342df849a 0x986127826112c7 0x9843e3826912c5)) (q (w 0x4546744261849e 0x1a1c065895f0c62 0x258e30f894706e6 0x2b0c4b18af106c5) (w 0xb1c14886dd10e2 0x1b6c1dd80a10586 0x2d2413089e30fca 0xa3416f81a692c7))) (q (q (w 0x278c13089630f8e 0x1ac6c342618776 0xa440f689e3015e 0x27842c083a701e2) (w 0x4f41dd81090daa 0x183a130c26112be 0x1fbc39385250bee 0x1a8425887dd0fc2)) (q (w 0x2b0c41986410c86 0x21c443c824f108a 0x27e4163827310de 0x149c06c89f70dbe) (w 0x136c50285970b36 0x2a430f8bd909ba 0x1c425f89c11186 0x3b0c4b342df8162)))))) (q (q (q (q (q (w 0xb7c14a88b50b02 0x2a345a489af0776 0x12e432642df9412 0x27e40248c368c83) (w 0x193636686cf140e 0x1b7a3e3c11512cd 0x1ddc4fc49639a1a 0x8cc0be85930dbe)) (q (w 0x193450287c712c6 0x35f44b347c78d0e 0x2824546806b0776 0x5cc084896697b3) (w 0x258c4108233027a 0x2d244d783bb0f8e 0x2a344a5806b13b6 0x193450247c79412))) (q (q (w 0x276c1dd8bd90f8e 0x99c4b346418c82 0x19041b582c70c9b 0xeec16f8a8d00d6) (w 0x1b444b342df9412 0x1824b1ca050f8f 0x8cc52540618106 0x27e44cc86f118f6)) (q (w 0x2a341cf86d707fe 0xeec36a8a071412 0x221450386831d82 0x1c44b38af10daa) (w 0xb7c50483bb0142 0x20824edc9630db6 0x2a346e48c81110a 0x28241dd85810fca)))) (q (q (q (w 0x276e4ed82951043 0x1a9c34d8d911e91 0xa544518bd98846 0x276c722894b135e) (w 0x1cf417348a39692 0x13642cb859b13f2 0x259c76182bd01b2 0x276c2918a8d0912)) (q (w 0x1b6c45180a100e2 0x28242c082df12c6 0x16dc68f473d8776 0x1efc393852513f2) (w 0x1f743f085970b36 0x1a8425886af09ea 0x190c31886bd0d3a 0x2b0c41987e7190e))) (q (q (w 0x21c443c8877108a 0x187c4e088c310de 0x2c413986df097e 0x2840388a8d0e7a) (w 0x252c72286871146 0x28245a489af13b6 0x258c36d82df0a46 0x18608a806085bf)) (q (w 0x2eda39ec6d512cd 0x228e30f86830de2 0x123c461c99905ce 0x276e14a82df12c7) (w 0x20e44228c3b190d 0x101c50386830c62 0xb7c24789db138a 0x282414a861f04e6))))) (q (q (q (q (w 0x27ac71249c59296 0x271415e8c8106c6 0xeec3f280370916 0x27164a582df1412) (w 0xc2e28780890615 0x1c2538ddb0955 0x1c326830a800f 0x1604546806b06d6)) (q (w 0xeec4a589c51262 0x230a253c2df1412 0x123c50483bb1262 0x9d2255c29505be) (w 0x221c1738b9f0fbe 0x18c441c883d108a 0x12fc25189f90d0e 0x9cc253848f1382))) (q (q (w 0x12ac24582950c3e 0x1f1c050427585be 0xb8c13a864105cf 0xe9213ac295094e) (w 0xaf426a817d13de 0xd43f280370586 0x282413a85810916 0xb0c17382df0776)) (q (w 0x16043f282df006e 0xb0e1dd8a0904ea 0xcfc1618bd90749 0x16043f28037057a) (w 0x26bc1dd84a704ea 0xde16f8a091692 0x2d244d7835517b1 0x20844a583bb16f2)))) (q (q (q (w 0x258a13ac037051a 0xb7c01b828d0912 0xde13a83bb1412 0x2e4a13ac30b0949) (w 0xb7e14a82c38096 0x5ea173cb7d006d 0x1296035848b8466 0x5ec03882df16bd)) (q (w 0xb7e01b81450776 0x27bc01984cf058d 0x514769816f05ce 0xeec5af829505be) (w 0x310c2464033806e 0xdc1dd81451596 0xce01b8b930066 0x2d7a0b7c4b5006d))) (q (q (w 0x162c0b7804b052a 0xce1dd80370066 0xde1f086c307cd 0x25c414a82911895) (w 0x1afc1f2416f9a56 0x264c57042df8d8e 0x20cc6848a3a85cf 0x222c01380f90bea)) (q (w 0x2b841738bed1386 0xb9e2e385410412 0xf860c28181103d 0x26ea1f3c0491191) (w 0x2ca2253c97113d6 0x2ed440787e7194e 0x1a1c1aa886f10ee 0x108c49d84ab8dc2)))))))) (q (q (q (q (q (q (w 0x5041dd8b79110a 0x2594019896d024a 0x12d6253806b02de 0xcc09284230955) (w 0x3a4a255c93b02de 0x26ec1d084ab096a 0x4f41dd896d094e 0x257a255c96502de)) (q (w 0x12ac4b283e715ee 0x20d2255c6cf07cf 0xeec0358c81110a 0x2a3425ac141027a) (w 0x23ac050893b052a 0x1b7443b87e702de 0x133e4af84ab12da 0x69a26ac9eb0e21))) (q (q (w 0x128c56d8835049e 0x35406b84d9091e 0x24ea06ac59700e2 0x22141048423176a) (w 0x44c41a88ff16f2 0x2a3406a8439195a 0x133c038859708ba 0x148c36e88711586)) (q (w 0x50409e85650776 0x25b401983e702de 0xa344fb40d58956 0x165c59d84df106a) (w 0x24ea0d3c06b0776 0x398c13984b511d6 0x21143f381a712be 0x2a436e886f10ee)))) (q (q (q (w 0xf9c0b7813d0aca 0x69e255896d0066 0x1f9c7a4869b06ed 0x12d449d86e110ee) (w 0x25b40b781a7052a 0x13520d3c0d50956 0x2de441a8065164e 0x3540d380af13d6)) (q (w 0x5bc0a0813d0776 0x1efc6fe40d592e2 0x69e40e8cfd02df 0x8cc1f3ca8d12e1) (w 0x3542c983bb02fa 0x25c41dd8e4e8947 0x50411081768957 0x128c03584ab015e))) (q (q (w 0x88606a85930776 0x5ea251c06b07cd 0x164c1dd84a514c2 0x3d22255c4a301aa) (w 0x135634d84cf922a 0x159409186a712da 0x24ec14681130066 0x20d42558141110a)) (q (w 0xeec11081170216 0xcfc17641238946 0xa342a680d5058a 0x12ac0a088851276) (w 0x88408b810b106a 0x48c1f384a30776 0x45e29e80a08217 0x164c050855f09b1))))) (q (q (q (q (w 0x42c36d81170152 0x5941f38123168e 0xeec11084a30956 0x42e06a80330aca) (w 0x257c2cd853d09c1 0x48e035848f092a 0x3d2430f869b18d1 0x21dc56187e70c62)) (q (w 0x1a1c2b286e110e2 0x257c07981888443 0x1b344d6817d12de 0x8844b642c58b3a) (w 0x8cc03583bb058a 0x42c4b284a70246 0x24ec019856501aa 0x20c08b80da8247))) (q (q (w 0x12d441a82951c96 0x22141b18233027a 0x45e03583bb0146 0x5cc0798ab51cd9) (w 0x166c4b6895f022e 0x25942a083bb0b3a 0x8cc035810b0066 0x886253812301aa)) (q (w 0xa544d6878712bd 0x12d408b80f304e6 0x48c11084a502fa 0x2594253806b0466) (w 0xcc1dd80d50216 0x42e6668a1881ab 0x4241d381ed01e1 0x3dc208bc3b30282)))) (q (q (q (w 0x134371887b0f3e 0x69a091c59b02f6 0x12bc2a08daf0c4a 0x203c4228a3f1772) (w 0x21bc4388a0901e6 0x1cc36f858702e6 0x2409189e316ce 0x73c05180ab0542)) (q (w 0x7a449c89d30282 0x18ac6a8412384e6 0x28d46448be10566 0x2b0c52d84950de2) (w 0x21c450d879f147e 0x278c37186d510f6 0x302c0b9859b009a 0x226c40c8f0f0032))) (q (q (w 0x45c0a082730246 0x7a449c89d311ae 0xecc578844b1342 0x2f9a08bc1411b06) (w 0x112c4d081170ee6 0x5041d383b315e2 0xecc5788bf70766 0x45e1d98af11cd6)) (q (w 0x3c3a091c3b31da1 0x5061d9816b048e 0x21c45c285c517cd 0x5ca0f4ca190dca) (w 0xacc057804d0466 0x8861d48273053a 0x17f40eb81e308c1 0x2ca42d387bf1046)))))) (q (q (q (q (q (w 0x14043108221024a 0x28fc56185550c6a 0x15044078a410f3e 0x2824437887b10e2) (w 0x7a42c386e306ea 0x3cc57389d30766 0x286424a824f1076 0x32741898dcc8443)) (q (w 0x3e4355891b015e 0x188c3108a3b02fa 0x13402880570a02 0x391c2aa86350b4e) (w 0x1e7c51f8ac31652 0x21bc43d8871101e 0x4f42a086e306ea 0x3b4c0918a09024a))) (q (q (w 0x125441d80f30442 0x28644e988d70766 0x1fbc3ee4051849e 0x29c02bc9d30966) (w 0x30942fa84ad1dee 0x391c504804d1d7a 0x1534092813d028a 0x45c02889e3049e)) (q (w 0x21ec3cf886f101e 0x286437288711586 0x8e2110c9390da2 0x5e40bd81110d56) (w 0x13431c8e46848f 0x45c1d9845b048e 0x3c3c09142a19272 0x1e7c11082a11136)))) (q (q (q (w 0x28641d986e510f6 0x3adc78742218da2 0xe92162c1230543 0x1aac057829d043e) (w 0x35840be421f83e2 0x139c2df826d043e 0x246c053805709c6 0x12b40268c9d1dee)) (q (w 0x28fc5618c251c8e 0x21ec438880f0f3e 0x51450486e310de 0x8841628125027a) (w 0x93c50c854d0766 0x24e4368805113c6 0x9043914057822e 0x2efc0b985f5024a))) (q (q (w 0xecc1ad8ce1043e 0x2b0c774886f101e 0x93c4e986e510e2 0x5b414e83a8843f) (w 0xecc0a0821f1932 0x278c2c58a090b36 0x1341ad82b68283 0xecc1508d5a82db)) (q (w 0x1d0c334827c843f 0x16c39a87330f7e 0x2ec5bf8b2a8443 0x391c2fc85f50442) (w 0x87c092813d1d7a 0x187c59b8ee302da 0x1e7c5618ee90282 0x21ec43888451482))))) (q (q (q (q (w 0x162c50486e510de 0x1444f180570b36 0x45c1d98151049e 0x286449c89d311ae) (w 0x30e454440518da2 0x286c48d889f1a62 0xd644a986d51c76 0x15e46b834d068e)) (q (w 0x18843998ee300b5 0x5062fc8dcd0e86 0x2efc0a0832308bd 0x3ba471182b71ba2) (w 0x1e7c4e988d702a2 0x20cc02b88711586 0x1b9443d8a4110f2 0x278c2cd858b1412))) (q (q (w 0x246a0a0c38f0766 0x9644a98e3b174e 0x290441980570282 0x2824372887b10f2) (w 0xe3c4f1859b0b16 0x34c448d41418766 0x29044a98e3b02db 0x2e0443d82590846)) (q (w 0xecc2d086e503d2 0x28640a084bf0a9a 0x246c65e895283d3 0x1b5450d85d30fd6) (w 0x87e2a08a3f0aaa 0x161c3718a0910e2 0x28640a0849503d2 0x157469e891a8283)))) (q (q (q (w 0x282476980f30222 0x1b8c4388a3f043e 0x32620f4c3b3092a 0x2e045af8d59066e) (w 0x326424542218766 0x9061d08337015e 0x92c0bd84ad1ecd 0x92e0578c990466)) (q (w 0x206403380a709b9 0x12b41d2829d052e 0xecc092813d184a 0x123c1258ddf074e) (w 0x21bc438880f043e 0x278c1108a090dc6 0x50450c83b303d2 0x45c49c86d100a2))) (w 0xcf 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(1,14942159955973048942596),(2,9334921798840795529369),(3,61662485646274076492325000),(5,14631403653),(6,84628238598039886771691528),(7,1531292598890307604),(9,14631403667),(10,14631403683),(11,118761215754336),(13,140200350539951),(14,1333091880732508165),(17,68727597391917),(21,1144020420774961309),(22,62870636617056572025176197),(23,8560176560494236450949),(24,4340913555048982131126227610738821),(25,100616656592982),(27,1414164371814563866),(29,5030515483991691649145729809907864),(30,2804112281281264459785),(31,855786745685557292),(32,196819494387719),(33,9297974257601974780028),(34,1148524020402397338),(35,4538385481475545514052),(36,68725986992201),(37,13423403111),(40,628928854991698599073731485761),(42,10330613570575056158737),(43,2157993197170822215280705677944464062548824379398826631209),(45,9740205143287027277828),(46,9740205152083120300036),(48,59244043661687166954774661),(51,628928854991698592472836513857),(57,900812294115631236),(58,900812294652502148),(60,90673421170501635002310673),(74,815240602794885240),(76,16040444007),(77,3772924373035575396911426730008596),(79,1823983139865886726),(80,136355079848039),(84,14362927207),(86,103366643687583),(87,11678236816),(89,547231461933678811951114969221),(92,46524927122264234894378948426043916294),(93,10921017449733505187857),(95,7084364962158684577836),(96,1585320401457348625),(98,66498742336049359281397801),(106,824257699197952065),(114,113945870729669070262067255),(116,130869245464505973024653331),(133,136351723946104),(139,6752323574879898247233),(144,102815948365981),(145,7969817698090406297748),(149,58035117824051541931892780),(155,10256777031044749778962),(156,487301465229116226523973276949975228530692),(160,42208019441074076663523450813273350185),(164,968378385838825631),(165,544987237797503046),(166,8117553784117240504468),(167,963870386419851410),(171,37782916796572980434305056),(172,20106541040448162773566009369855991814),(180,7010586996361904955494),(182,11807060207247882199102),(183,32040076422541273087885342),(184,1261042532360593428),(195,6287710403957583072697317876432900),(196,562997787881971732),(197,77075957818472023870120083),(198,869297544567824537),(202,4381461043699866340561761762181267),(206,986391133604241540),(211,6896281737547621379736501791997972),(214,130857454583910),(216,85837127659278206108901395),(219,381132369179675190822198768482529533034500),(220,2150158272886368048137200671440900),(221,3991973598836543706267232717907113371662073860),(223,17047134377),(224,58035117770003944061804588),(229,127556637737062),(232,96725650673923516201844767),(236,94905178111042243969409047),(239,1711436583582408749),(242,97318457319579),(243,58337681405931764204232855),(244,42207370319786232048515362799292588073),(249,10330424396301230874644),(252,4464503913093844582425),(255,10330361344806667583505),(261,7220778007378277449372343489052676),(266,869295345544568989),(270,88521357631584),(271,69291161465468831722406522956355764265),(273,106113677910112),(276,88521223381088),(278,88521223315552),(279,106113677893728),(281,88520954880096),(282,106113677860960),(283,106113677795424),(284,7084274890716363227233),(286,13208332681418425802787),(288,4381498184017550647111335567106144),(289,309514027251132128707582812185),(290,124823767838736630331809827),(291,42207370342070060077228752820168097889),(292,517288350901207516534232715755248477683718),(293,465542171180979669192858370901897615433813),(304,60453043250254894217355336),(310,107606942146050016757915653),(311,94569275629715),(312,871615572245220233130392420382),(314,4300366071536327879531337111339153),(316,4611978786491718770710),(323,10847144907794660253730),(324,10847144912193109418018),(327,92919941062758),(329,761200156850913382),(330,100616656707686),(332,96218475946086),(333,100616522457190),(334,100617059360870),(335,819750800968704162),(337,819750800968704103),(338,819750800901554279),(341,6288240240178592523154040880807956),(342,1711436583045275677),(352,70125113921492577663877265),(353,7969961823725855907943),(367,1414184712981143578),(371,1393962650317459917625100991441478574825250822),(379,7971754517009027080008749750992900),(380,66527366062121),(381,63140865323836139518937934852383817734),(382,911234489611508778457467584558),(383,1148518522038853782),(385,1396146123604959251),(389,507614962566603457268829946001),(390,72242025431955880436670604),(398,869295895366516764),(399,544971293200850985),(404,7464194158209324258287834796113936),(405,15237474523479162535958),(406,53171270007002193249724695823788646406),(407,6490608786370463900501393728012294),(408,11544125607),(409,105015105847459),(410,16040419431),(412,140200484659367),(414,3984960638517342969894),(417,1441187618577834029),(418,202317521870893),(432,158471136067117589551607054342),(433,97318390276254),(435,869292046204280985),(440,105564995944616),(442,544994934244581412),(443,130857454321766),(451,990910678230573152),(452,3456909541808766084312813706835200330976124978),(456,3166831053069703132748883200831401373210902534),(457,99517077585960),(463,6936800029964013740180),(465,57430913249740348370223257),(469,7010591510957722353766),(470,130855172620390),(484,136901614182424),(485,833265447134494760),(494,8053596185),(496,2150123604822501389363800002658310),(505,89464310973525958196338696),(513,623978303760381189603921281068),(520,21762362033678585266511876),(525,139100905775148),(526,6936804533563640979589),(538,16710639641),(539,479135186863247045510128742782848100204550),(540,64382716314351885700243604),(541,118211795796121),(544,163424709612943488351884935172),(548,846779546565206189),(558,128106594902118),(565,544981738091552809),(566,9408708775136439115872),(576,89070240825411),(580,1148520721666203814),(582,109412279795844),(591,11953868503918762827780),(592,869294245496037524),(596,136351589531732),(600,179226167279687),(601,179227241021511),(603,118210990497894),(604,14362935495),(605,136904835407974),(606,131407277514854),(608,118757994004561),(612,99517077291048),(613,3992298951319565015356562028130795760417841158),(615,66527835988013),(616,8560118005452542083217),(618,131399760224301),(619,140203772993638),(626,208915598368813),(628,1824016129241743426),(629,112710814679172),(630,16913375451),(631,120407396073604),(632,89070240825351),(633,309521582926738688953276538886),(635,623996737812874251678750531632),(636,4612231007312975994905),(639,13135432902703831162916),(641,102262970998904),(642,128452353245149422426816524),(643,70125667485961969869062276),(646,121510263562372),(650,11275305000),(651,11437445230550092947478),(652,3300600133066815493287998084172159690492493830),(653,140195853246509),(654,14228562004),(655,7416460412976784285859),(656,114912656949392),(657,128107467563177),(658,15089873537195483340806),(663,12101501001654058754056),(666,12396644407632368042000),(667,11806353092076055748637),(669,114912723607648),(670,114912455172192),(671,131403519107230),(675,13540234422471194910724),(676,1540282755446136851),(677,14647120165776485146642),(680,1603328202158407701),(688,732917934022602877955570270249),(692,465523227511552005697698957750849952071684),(695,12618253041643951898694),(696,12544348967910376710164),(699,968384431072108646),(700,131407277252710),(701,14499519186090680950788),(702,119311441764448),(703,968391031363125350),(704,828762947891437715),(705,119311441666144),(706,136903762042976),(707,119311441272928),(710,9187528005630316191846),(711,119311307448416),(712,136903762026592),(713,119311307055200),(716,136903761928288),(717,119310501748832),(718,136903761535072),(720,9150562459341049888865),(724,1148535564469084262),(726,10404346509174138716187),(727,124834135071054884078067732),(728,986392784549552285),(733,12986944727088997072925),(736,208915598630941),(744,139650123964441),(747,262472305979671137239836409884),(748,10920720216006859235363),(749,121510733455456),(750,139103053766752),(751,121510732996704),(754,121510330736736),(755,121510330343520),(756,139103053652064),(757,121509793472608),(758,139103053258848),(761,9298154428528259072097),(765,15237560097918054211603),(767,1576312102422495262),(768,7674714822310257369228),(772,851279839670779932),(777,121510599204960),(778,120960775757920),(779,120960775880800),(780,120960239009888),(781,470474041341872933848129830952),(782,990910679237263456),(790,51511276680903808676752602952689238032),(796,6752323574879495544935),(797,1261042532360593416),(798,131404995551334),(802,14611532742963090702365),(803,972895730502123622),(804,911223006956026725537008877616),(805,495233748711197223085636001940),(807,869295343665283174),(808,544971292999606304),(809,1071984269093052518),(810,4612231013361632124953),(811,17114341479),(812,15237235807957752774691),(813,1071976021816033382),(814,842268249416818790),(816,118210990096486),(817,1121506270660337766),(818,128106527785063),(822,15237560105068705497138),(824,869299193969549478),(825,15495746963707577983021),(844,15906471981),(849,309517956370640773950334025734),(850,1648378493627318318),(851,1071974370401108070),(852,869294244891959449),(854,37783433354953238615048212),(855,881478597381932850835310264401),(860,2535600804917991700683680578420742),(869,36876037896850783366094870),(876,68726389432356),(883,37783433354950489835978820),(884,4612235508165166907465),(892,1711470124525920348),(895,41875712442137217608368354566840524820),(905,1603350192525221893),(906,1751958535203815490),(907,14499438098204019703812),(908,1333090231464960005),(909,1783450743219552262),(910,14647012050793696116740),(911,14794586003383372529668),(912,1806001730732261442),(913,1783483732595408962),(914,15089733908562725355524),(915,1841997538375368710),(916,1878047779361202196),(917,544988887400390688),(918,3481897),(919,3514709),(920,3547417),(923,3252489),(924,237708971094869580593655521284),(926,16980295766),(928,3350797),(929,1751925545827958790),(930,1765436344710070278),(931,72241914805536833268015272),(932,1805968741356404742),(933,1135012667334598720),(934,3763523139640452431888),(935,30829600855720030204313616),(936,124824616366432827151122451),(937,126035018123768025208995866),(938,1878068121400131634),(939,1896082519909613618),(940,3481929),(941,3252501),(944,3252503),(946,3350807),(948,68727597793316),(950,2302073),(951,25502392442),(952,66498041337263707342930065),(953,563016480385048635),(955,1697916440059486281),(956,94905178124557991190765603),(957,3547421),(958,51675685662887813990250139063127580692),(960,163424709428498565612926271492),(962,1657385143259996201),(965,3252517),(966,163421384845592134983488684036),(967,3252519),(969,1328622920084013102),(970,51508923621792879963710693824400588804),(972,3449129),(973,4464575972337149911081),(975,3547433),(976,7933005282983690838118),(978,3350827),(979,85837312243812533516058644),(980,37783433354926297895436300),(981,3547437),(982,106114751766686),(983,3383607),(985,463906499706937385),(987,3547447),(988,3383611),(989,1837526928123854914),(991,1769972933713297474),(993,19345137664821423367127046),(994,9298154421375527026716),(996,864783491727204389),(1000,13134626775416653496325),(1001,2629753),(1002,2875661),(1003,7121298999747731169449),(1004,120957017260113),(1005,3252549),(1007,3252551),(1010,1148518521636069513),(1011,3481969),(1012,3514697),(1013,229256563367977),(1014,462830544142487055252367311834356084015120),(1015,14500744172886779510820),(1016,10330613560679854186504),(1017,3514711),(1018,562166743030484333588488585902753862172676),(1019,3187055),(1020,1711436585125912605),(1024,774708206148550700),(1026,563016480049504276),(1027,3449173),(1029,136903627710566),(1031,3383639),(1033,3449175),(1034,756693807639068712),(1036,139648849559684),(1037,729668911339962396),(1039,262470491963644309505084358662),(1044,954852191243370580),(1045,14020660508690956517440),(1046,162730741145638),(1048,2892057),(1049,3514721),(1050,98966919331972),(1051,940872211924995721481855041542),(1053,544982288719708180),(1054,3449189),(1055,3121509),(1058,3383655),(1060,864780198695960640),(1061,819744202422255670),(1062,1116981777828708472),(1065,729666712316706840),(1068,208915598516253),(1071,1134996176338190460),(1072,65893984305373307922112576),(1073,208915598581837),(1074,4612235511464171552818),(1075,4320608862524291282464005604655240),(1076,207996898847158481117142654980),(1077,12618036868861838139465),(1078,14610105065593773359110),(1081,99516003549208),(1082,1860053723494629426),(1086,4464535452037144829977),(1087,10330320812410021240840),(1089,4612172460518827106333),(1095,1531274456948449300),(1097,9408668240538890272870),(1099,63140865341164277717481730080164151302),(1101,828762947690086502),(1103,563016480384835613),(1105,68726389506107),(1106,3210116314928983080980),(1107,855784546662424678),(1109,563017031751573589),(1111,4464548945240216772628),(1112,117659959255191),(1113,56523960567554251311480934),(1114,60755311598653848641806438),(1116,1148522371202113639),(1117,729663412841750553),(1118,972895730300870809),(1120,85838345315541998721253396),(1122,6715348961458999623708),(1123,67628086165540),(1124,2039932),(1125,6936836652629852366313405983080464),(1126,4464598501331611000873),(1128,563016481123344413),(1130,563016481123344469),(1132,106115691405456),(1135,864785696656367660),(1141,1657377994085769261),(1145,2695289),(1156,10920720214357323309064),(1158,7084410014100092207265),(1159,119860458913820),(1172,1585320401322614801),(1174,119860459012136),(1176,9408681751889541537939),(1177,8560226109437931724809),(1186,1657384041869320233),(1190,9408681751338846199955),(1198,309521885637894511319193034758),(1200,972888033383817312),(1204,8560257634633377931366),(1205,37782510923167361879220249),(1211,7708107968794513469805570184945670),(1212,136354073247864),(1214,544988885588221977),(1215,7121271974299662712869),(1217,68727597604893),(1223,846779545088639120),(1226,119860459159610),(1229,1657385141381111849),(1230,12483231802),(1234,11438129791437348683801),(1236,1441187618846335024),(1237,9297978736455878959163),(1238,1121506820483260512),(1240,4612172441275964211226),(1246,118761014427744),(1247,12101501001654193168409),(1251,140200686117008),(1252,196819762864198),(1254,15237573608719084118071),(1256,8818408463377465000094),(1258,2150098839976533167854894152990724),(1259,1531277205324800020),(1262,4612068861783069401113),(1266,140200551866512),(1267,61146678561387988617476065163821121542),(1268,869299193835266217),(1269,140200551833744),(1270,968382783817982048),(1272,59485042142220358439752192016859136004),(1273,1531332185201221714),(1274,1878069769794723860),(1277,235303877705764),(1281,70125667436400930001584260),(1285,563016478707171357),(1286,8117504251668567629920),(1287,53171270007002193249724695823788670982),(1288,107606942294672655704989716),(1289,208915598762076),(1290,68727597277225),(1294,1441187618846335021),(1295,1585320400316006429),(1296,103374594981762692249214998),(1297,1612345298024587311),(1298,12617964804669589348377),(1299,1531274456545771593),(1300,60755311598652749063069798),(1301,9334921797192467718304),(1302,262470491963644311155090112518),(1303,12544348967910376710169),(1304,864793391426134080),(1305,118761685852262),(1306,68727665008748),(1307,11437373172956055093279),(1308,208915598770235),(1309,262470491963644302907209203716),(1310,864796144299327633),(1311,3416405),(1312,3547457),(1313,3481957),(1314,25942680000359466078481550488527759928556655788036),(1315,163424709428498568361369796612),(1316,7707625161601091249870353375412230),(1317,60755311598650549368684640),(1318,544971292999606317),(1319,66524816064544),(1320,1032471312351408081869182541830),(1321,9408708773487171707040),(1322,4058770141604397555753),(1323,187475122151492),(1324,1715940184417476649),(1325,3416445),(1326,990909026748538976),(1327,855787295843983507),(1329,977365239832690760),(1330,28682973269609710580374689862505882422717125361670),(1331,544971293200875552),(1332,12987070831177568067609),(1333,9408681745840482754707),(1334,1711489362825265260),(1335,15053020599040051159106),(1336,1860053722890649650),(1337,8560118009301033877541),(1338,1585320401322639377),(1339,32644391713354503965687876),(1340,17114341559),(1341,4464548962836026728473),(1342,544994935452311593),(1343,1441187617638162457),(1344,100065961246871),(1345,2941049),(1346,554009282002870310),(1347,3449209),(1348,12986944728738130567197),(1349,855784546662293651),(1350,1148518521636069520),(1351,436895897998303257),(1352,12544330965056739680276),(1353,62641634081471247984404444384277504006),(1354,209461327560736),(1355,2089023),(1356,128106528039079),(1357,163424709797464981081071755273),(1358,7464194160325719286939221154316294),(1359,977391630326628438),(1360,12147720276),(1361,833265447134036008),(1362,977391630326628436),(1363,101716168220792),(1364,544986138285875268),(1365,64382716314343088936083592),(1366,3407993),(1367,1585320401322975264),(1368,2924665),(1369,7121258459103539544200),(1371,4464548961735374250004),(1372,1711436585125978141),(1373,10330424393002091962376),(1374,1531271707766587412),(1375,17114341563),(1376,106114550341789),(1377,3416421),(1378,563010433138065456),(1379,436895897998434345),(1380,106114751733918),(1381,828762948092846230),(1382,17114341520),(1383,534855083523274103454310801556),(1384,62870636635070971071570060),(1385,16040583271),(1386,106114550341785),(1387,534850852282936980198168666248),(1388,140203706032311),(1390,4612235514212950319145),(1391,14021056788618552188948),(1392,1711436584387780667),(1393,1711436583582261277),(1394,66524815949856),(1395,544992185465511972),(1396,7121285486749423108249),(1397,196819964190790),(1398,563000535318659104),(1399,95668317429913),(1400,1148519072331456665),(1401,972888031169224800),(1402,8707705475438841536675),(1403,136902687924377),(1404,972888030699462752),(1405,12987070831176964505632),(1406,8560118009301034098824),(1407,9334921798841265365145),(1408,7121289991998519222432),(1409,208915598639149),(1410,1148521271623278762),(1411,1148520721666203798),(1412,614073876567266002845262028903),(1413,51509349569727833335590680667038547972),(1414,869298094726308013),(1415,7121298999747529793705),(1416,981888085410554019),(1417,869297544702009501),(1418,5030493195932348730587519055364216),(1419,7121289990347640987785),(1420,11585104753182225391642),(1421,3652860692343604428804),(1422,208915598639155),(1423,855787295844180131),(1424,58337459977440638203617416),(1425,1333088032240377861),(1426,37782326356633139330547744),(1428,1540282755446382614),(1429,1441187619047350281),(1430,2080892),(1431,262472608100405034160608231430),(1432,1657384043010195473),(1433,1657384043010334737),(1434,195720317837347),(1435,195720318345252),(1436,66527701893168),(1438,1657439570226421801),(1439,309517654212954828891236909078),(1440,544994933908971565),(1441,7121289988699245977733),(1442,8389607545),(1444,106115154387097),(1445,131403183644834),(1446,869298094726373530),(1447,89464311009554755215458329),(1448,10920936392637465042980),(1449,1711563579860025380),(1450,175938973736992),(1451,7708107968794144530410048858595334),(1452,4612172442925231693872),(1453,1333095729425883172),(1454,11437445230550093021225),(1455,968375087236694169),(1456,113945870481970540329541638),(1457,7416415369282788204646),(1458,6490608777303409496357242902085638),(1460,3514649),(1461,4464440851152175808532),(1462,544953148775776276),(1463,41210530464962942217978345482055991416),(1464,12483649703),(1465,1396148323769245737),(1466,29015916919841163728584713),(1467,186923151433795),(1468,855785096552456355),(1469,972891879459520605),(1472,968378385771700377),(1473,1441205211434950685),(1474,1878051627853226020),(1475,1531271707766628372),(1476,175926222856224),(1477,13135613051088314597396),(1478,1441187618846138397),(1479,64684541958910217108775064),(1480,1603340846676647972),(1482,1603340847884705865),(1483,3984960620922673635364),(1484,1711436584387452957),(1485,11806744970122003750960),(1486,1441187619047448601),(1487,14611532742961547198509),(1488,544986138285875220),(1489,10920675176161690656776),(1490,6287906010875685696251216376569860),(1491,544988885588246557),(1492,1441187618577834016),(1493,544988885588221981),(1494,66524815925280),(1495,66524816064557),(1496,29319845709415373246562324),(1497,12986944723789992402969),(1501,107601334714202364922921058),(1502,11437373172956055093273),(1504,563009333223882800),(1505,563017030879019056),(1506,881440511606343448655537684484),(1507,13134644796962324054052),(1508,37783433354950489835978772),(1509,1477234008990973960),(1510,15053106174029839482925),(1511,1711563579859894340),(1512,15952378985548133978257422431836897286),(1513,1603328201487392809),(1514,12544348973407935283220),(1515,4612235504316070600733),(1517,563000536325267497),(1518,563017030879166500),(1519,563009333223645220),(1520,484618585220748904131680797555134530895876),(1521,217710617903170),(1522,95668317397088),(1523,17047134332),(1524,66524815892512),(1525,1463728159052103746),(1526,4612235510914080219156),(1527,1711507508860788828),(1528,8389599291),(1529,55617340025843423485517960),(1530,1711563579859697709),(1531,17047134292),(1532,7121289988698977632404),(1533,1711436584387567645),(1534,119989023854029136667492358),(1535,12986944728738130288669),(1536,3088753),(1537,10330568524683177787400),(1538,16711680064),(1539,1711436585126076501),(1540,68727597703253),(1542,14295760960),(1543,262470492258837264976979705860),(1544,66497856896837421186056339),(1545,842268249215500451),(1546,126946509335510648211046492),(1547,544982289055252500),(1548,17114292407),(1549,163421384956286111873895546884),(1550,68727665008732),(1551,68727597662267),(1552,1333140808999944228),(1553,1657384043010400304),(1554,1540278907021344790),(1555,68727597793372),(1556,68727597662253),(1557,1657393387718156329),(1558,1697925785170124868),(1559,1396220891536703510),(1560,118211795796064),(1561,64987179224166896868991112),(1562,1139515171880018074),(1563,1121523862913359968),(1565,140200283398255),(1566,207266330812457),(1567,9408911437119402385577),(1568,1531274456680013844),(1569,118761685459091),(1570,8389599324),(1571,6003848280394318659732448968122391),(1572,7121289985950198530201),(1573,17114185831),(1574,8560081976655522889765),(1575,544971292999606320),(1576,563016480787374116),(1577,17114292368),(1578,1711436586065559629),(1579,208915598884956),(1580,1139515171880034461),(1581,13578244930325969379376),(1582,1657464863356223536),(1583,13577952160615324262448),(1584,107606942146050018569912341),(1585,106115422715932),(1586,140203706032315),(1587,1603350194941558852),(1589,37783396272296312646639622),(1590,8154384221869138354346),(1591,855787295844049043),(1592,68727597662244),(1593,563016479579529245),(1594,136904835653801),(1595,563017031013466160),(1596,68727597793339),(1597,4612235524109629136981),(1598,1612420065151172646),(1599,106114550341728),(1601,12617996332616766644249),(1602,563010430923423785),(1603,196819964190758),(1604,1711436586065502285),(1605,175926223028265),(1606,68725584338964),(1607,16980574328),(1608,16644014200),(1609,1015928),(1610,14631403700),(1611,1531274456545304595),(1612,905319193217540233),(1613,12752093228),(1615,7261357679448126950716917101412356),(1616,9150314727822211350612),(1617,1076429038606450736),(1618,77076142290422958401003616),(1620,10330613552982870097937),(1621,2072696),(1623,70125113998057619821199513),(1624,196819494158374),(1625,1612345296145539113),(1626,3763460089245669244944),(1627,16912449656),(1628,16979787800),(1629,1441205211435065375),(1631,1603338097897578532),(1632,233662260805680),(1633,3657744209219053057344542623219901645623336980),(1634,12544222866021097381913),(1635,119860459126838),(1636,869298644078395420),(1637,138553096503420),(1639,1603340847548833833),(1640,114359947493469),(1641,1657464863356452912),(1642,153933305774087),(1643,84631817959952226292277256),(1644,1657384043010138129),(1645,10920688686960707117073),(1646,90718098890860),(1647,1531277205727518740),(1648,23891632164),(1649,7822230220408129495172),(1650,136352395354232),(1651,202322018680940),(1653,544988337107476521),(1654,7121298999747328417888),(1655,2150123604822501335320604474130436),(1656,77076142303935957044633696),(1657,783714856452989024),(1658,1022646071349058201455027314709),(1659,88518806741033),(1660,136903627685984),(1661,1121524412400320584),(1663,66497819976327676002730131),(1664,1441187618846269481),(1665,65289410742100056613847109),(1666,186922681524244),(1667,1148524020133961878),(1669,1585320401457291341),(1671,1531292598890307652),(1672,1878060424416108612),(1673,11806208973588706746400),(1674,1878047776609345541),(1675,13578136741677311057961),(1676,544971293200818208),(1677,85837127659277656353087508),(1678,269898131830327129139505577988),(1680,153933775577095),(1681,69288159443513386658564043142567534598),(1682,12986944728738533384224),(1683,10920801276951391404057),(1684,11437247068317862322198),(1686,18444864046566870888793636277804122116),(1687,25235013813),(1688,1441205211435089949),(1689,9150314730021503279224),(1690,1697913690206675017),(1691,881516070650737565234219950086),(1692,12987070831176964055057),(1693,27808430166968156451012616),(1695,105564659392553),(1696,886458769287655812822064316457),(1697,1878069769795043348),(1698,1657384043681275945),(1699,104465954168871),(1700,8117504251666151710816),(1701,1396148323769114649),(1702,195720318378052),(1703,1333126515751460900),(1704,15385134050510079746067),(1705,1878068120326201379),(1706,106115556016156),(1707,1585320401322631191),(1710,195720250761257),(1711,68725584339012),(1713,1711436585126076445),(1714,207996898847158477818741964804),(1715,60755311598650549368701024),(1716,3122220034766286970547095489505975606754459652),(1717,13135613063734309331017),(1718,25692699239097478362071048),(1719,1603350193733214249),(1720,563017031013466192),(1721,563017029335457828),(1722,2080937),(1723,175926222970927),(1724,70124486732196270763614341),(1725,4612172457769041264672),(1727,14499438109751106387972),(1728,56628540186665),(1729,824258248752439446),(1730,10330361346456203501573),(1735,3984933591626784358417),(1738,1441205211435032607),(1739,1715938534814793778),(1740,1135009372893569078),(1743,1396256075908792342),(1746,7121289990348245041297),(1747,119860458881048),(1749,202317521879085),(1752,4381530368342877992108847482986632),(1754,13577299087541930426401),(1756,139103053258885),(1760,25502392427),(1763,14021128846213328371780),(1765,195721325019204),(1766,2150175607069896720337866078683142),(1767,7969822190145161560073),(1768,1441205211434917905),(1769,195721458909220),(1771,10920936398135492943908),(1774,208915598680155),(1776,1711436585126076507),(1778,175934678769712),(1779,982944339723124794798035222532),(1781,118780098020886115820675078),(1783,103366957998189880329822233),(1786,7121204404911619604625),(1789,139102919286941),(1794,208915598762029),(1798,202317387407369),(1799,76472122102460217629507729),(1800,3448953),(1802,118761685704851),(1803,7969822189595405746312),(1804,65288746528717261757423752),(1805,8560081976655388672039),(1806,175926222757905),(1809,544961945942671396),(1811,6789194545579271716903),(1813,66527701655588),(1814,13135613054937746481172),(1816,114860497212369227316109332),(1817,9297974255401676275756),(1820,2039892),(1821,6789217065776431997081),(1822,1878069769794969629),(1823,195721459195940),(1824,9150400305012298367096),(1825,208915598680141),(1829,8560118007651766509701),(1830,68727664861220),(1832,4612172460518357049369),(1833,9150400301163202388088),(1834,229263006474348),(1835,4612235516961729716292),(1837,900812295524974729),(1838,37783433354947741056475161),(1839,100067705520182),(1840,4612235508165166833709),(1841,1612345297286537254),(1842,229256563884124),(1843,12544222866020493402137),(1845,17047134328),(1847,1657385143259897873),(1848,4381530368342878032642343640907921),(1849,15237452007680854417458),(1850,302086991478316143573624832025),(1851,76774906955189633609343124),(1852,986392784616775837),(1854,15385147566806989971476),(1855,10330613552982870114321),(1856,188030850342919),(1857,4612235483973226405900),(1858,12544348973407935168532),(1859,9335038892430503157900),(1860,13135613063733839470612),(1861,1148524020469555370),(1862,4612231013362102345748),(1863,66524816064560),(1864,89070979195029),(1867,138555109081197),(1871,1878069771338743844),(1872,66497819971824076375359532),(1873,1396170314471628838),(1875,98967321321521),(1876,1697925786243924004),(1878,66527702081572),(1879,7379400247656378327068),(1880,66524816064553),(1882,14295564328),(1884,16913178748),(1885,1745020),(1894,25301065820),(1895,1585320401456996369),(1897,7969961814929762885780),(1898,881503376929509999593130385449),(1902,7969817698090406273160),(1904,900814489178906668),(1905,1603335349118246917),(1907,237708969987889299084955287558),(1908,13134626763870573273124),(1910,170428463505415),(1911,11806208975237504278545),(1913,11437481259347111985199),(1914,6004246896784072951436411433779209),(1916,11806208975237772714001),(1917,1612349146650828841),(1918,60755754297986471634763909),(1919,10256772556582583205911),(1920,56826413392396192471875724),(1922,106397278479194287239577617),(1924,846777897162416149),(1926,118487348354595072906952726),(1927,1144013822027309205),(1929,1531274456545730580),(1932,15237560097920403259411),(1935,6678482553739794333720),(1936,139102248345788),(1937,56523960545025250742829084),(1940,11068816619138860818468),(1941,9297974253752610160668),(1947,614075690361886853051016216620),(1948,815242252061605928),(1950,208915598630997),(1951,815246651652546713),(1953,1531270608053706781),(1954,89467299877495053689888804),(1955,9150400307211321622648),(1956,202317522018349),(1957,102761830983068565259853837),(1962,10920801280799883444249),(1963,16980033590),(1964,23891640387),(1965,61146678544042320883858389470298701830),(1973,973114565064578500976355360772),(1977,162738995732487),(1982,195721459155012),(1983,1603350193397932100),(1985,1441187617638162449),(1990,10330320811310509621267),(1992,103916398542876),(1993,6973684503756694421532),(1996,6004246896784072951435311922151428),(1998,102763159171169219286147101),(1999,905332938588864598),(2001,84626615338611193600483350),(2006,1878069770264944717),(2007,229256563695693)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2189392 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29e1d98561048d 0x149c50d88831235 0x254c26c86d51c76 0xad412c862f009a) (w 0x1b9443d879f1c46 0x30942568d47091e 0x7a44f180a7024a 0x2e04504821f00ae)) (q (w 0x21c41d9845b071e 0x1e7c520886f101e 0x1b9443c883310f6 0x290402b845e814f) (w 0x1b9443c883310f6 0x3b4c088816c80af 0x29c21180571412 0x19c372887b1482))) (q (q (w 0xecc1c780510282 0x24e43688a19022e 0xecc2c38ed280a3 0x1460288bf680af) (w 0x441468b151519 0x134c03080d480cf 0xdac0418e4b15a2 0x2a341dd8b491366)) (q (w 0x3544d940a79432 0x1b5c13a41419692 0x50420e806107fe 0xeec5468b1506d6) (w 0x213413480651432 0x19a053c84d014e 0x19e50c83bb0fca 0x1ac0b9810901a9)))) (q (q (q (w 0xeec053813d151a 0x19c5a489b31432 0x1c15c830a814f 0xdac03584d909be) (w 0xeec2c082950152 0x1e32003c0330aca 0x404726886506fe 0x323c50b86ff0de2)) (q (w 0xb8c46789cb0c3e 0x15942c0829501ba 0x171c0198541133a 0xeec0358aab13fa) (w 0xbfc57789170466 0x29c06b8007027a 0x24d450c894d151a 0x5e40798bb0800f))) (q (q (w 0x27f42d085410b8e 0x2bbc48b806b03e2 0x8cc4ef813d05fe 0xeec50c80a7151a) (w 0x2fea0a0c0330aca 0x1b4c4238a1714b6 0x1c4ef81411cc6 0xa545778233122e)) (q (w 0xbfc546899d04e6 0xcc09e894d0b02 0x24d40538a190776 0x35e40508294800f) (w 0xeec0328269057a 0x29c1b58a8c814f 0x228c4ce40a79432 0x18450b83ff091e))))) (q (q (q (q (w 0x2a344b686d5083a 0x29c5b183bb1432 0x1c033884d04d2 0xd40be4007926a) (w 0x1862da8616806b 0x19e0528c4b1431 0x328a053c0491921 0x285c353899d0de2)) (q (w 0x15941dd86d50912 0x35414a8a190066 0x1c4a7868706aa 0x24d45a489b300ce) (w 0xf744d940078216 0x19e00388f519ca 0x42e2ee85e912f1 0x39e073812f0a95))) (q (q (w 0x5064a786d11275 0x34e20b6c209155d 0x1dba0f4cca91062 0x3e4449f821f8de2) (w 0x30b443885d314b6 0x1b544a88ee10dca 0xa6a110c1411276 0x45408488010586)) (q (w 0xecc02b8b5f0b0e 0xe340798b86848f 0x25447708dd284eb 0x2b0c13a824f0daa) (w 0x252c3718871147e 0x5044a383b3048e 0x25442e28b84848f 0x3a1213ac24f0daa)))) (q (q (q (w 0x1b5407989511dc2 0x21c451f8275071a 0x251c11082470dca 0x24ec46f83b30282) (w 0x91e37081408443 0x23f413ac9f51559 0x1b5407980bf12a2 0x237c1d98141071a)) (q (w 0x166c2e286f884fb 0x3b744a98951089a 0x3ce403886d51516 0x91c4388a5b123a) (w 0x2b5a150c8df04fa 0x2b8c57088fd0b36 0x1134229893f1932 0x1b544a8811714b6))) (q (q (w 0xa8415383b312a6 0x250446f824710e2 0x9cc69f82b08573 0x1e7c15082b9074a) (w 0x9f4127824710f6 0x166a123c8df0766 0x107c3788ad71156 0x113449f814112a2)) (q (w 0x2bc464d84531932 0x237c1d9824712a6 0x9f62cd8af8848f 0x91a120c59b0481) (w 0x88649d82210daa 0x2522123c45d12d1 0x88649d82210dae 0xa52150c6d71275)))))) (q (q (q (q (q (w 0x88215cc273190e 0x30c1b0422194f2 0x88611089528187 0x5f20f3c1e708ed) (w 0x294036824b13e6 0x30ca125c5410b36 0x2ff42ac42c39932 0xb16364837b06fa)) (q (w 0x254c1108d9f1279 0xbfe1be8f1885db 0x1b7c4388a5b1b81 0xc4c352430b8282) (w 0x12c464c86b51966 0x4c40998175145a 0x5fc0c780e9024a 0x24f444e8f91038e))) (q (q (w 0x24ec08889470442 0x215439187df11fa 0x24fa074c94309d2 0x28ec16280e91472) (w 0x153c2cd830b0e46 0x1c4c6a18b35128e 0x250c44e82291522 0x2b0c43d886f108a)) (q (w 0x3c43b87e714b6 0x17142e785b5147e 0x21c473e85d311fa 0x88449e891d0dbe) (w 0x254a007c6830282 0x237c117809b157e 0x17142e988fd001e 0x1a0c36f88711cfa)))) (q (q (q (w 0x3b82007c141123a 0x4ac1e385591496 0x8a437e893b0d82 0x21c447e8a3f14b6) (w 0x250446f86e116c2 0x88449e8943113a 0x26e0a0800f0d06 0x97a074ccdd0281)) (q (w 0x1c8c463849d0f16 0x370443186fd1a86 0x2004438823b14b6 0xe34086811b0dc2) (w 0xa9c4a188fd1992 0x26c1e08141191a 0x9d4341800f01d2 0x1aca007c93b0282))) (q (q (w 0x3a3204dc6b50186 0x504341800f0b8a 0x374c4bf88fc801f 0x296c38185530ba6) (w 0x1a0c36e88711586 0x3c07981410782 0x74435186fc8187 0x24fc1bc86f11352)) (q (w 0x250c44e8f911e7a 0x21bc3dc8221127a 0x21c452d887b1482 0x39467f893e81d3) (w 0x250c2da85c50452 0x3cc110893d0282 0x3940c586f881cb 0xe3479c826312a6))))) (q (q (q (q (w 0xa9c07988fd01d2 0x296c46f83c71282 0x25043708b6110e2 0x24f44a1889d0186) (w 0x30e00781410442 0xbb2072cc450281 0x1ebc007837d01be 0x88449e86e110de)) (q (w 0x1c4c5f040e98282 0x21c45618a3f01d2 0x22744a181410dc2 0x3942e7800f0aa6) (w 0x2f82007c0c3123a 0x30e36285451efe 0x39637686ef0e45 0x1a92007c00f1275))) (q (q (w 0x3a63188d4d0c3e 0x4ae359831b06c1 0x155c01380df0205 0x1d6c3b08eff0aaa) (w 0x47828d570e36 0x28d434486b88263 0x4ce378842506f2 0x58a0a0c1190ac5)) (q (w 0x62e24f8027003e 0x29d20e8cef50569 0x10b41cb42218422 0xa142158ea2858b) (w 0xa1642287af1446 0x28ea176c69b19cd 0x3734465430b9392 0xe541bd8568866f)))) (q (q (q (w 0x1ad435e83250c0a 0xcdc5d4842b0696 0x1504599849b093a 0x7f42168a6686b3) (w 0xea62158ef28743 0x207a1f3c66f0cd9 0x2b0c6e5441f83ea 0x1b7c3418871146a)) (q (w 0x1bbc2dc8c1c8897 0xe6405d81ba8917 0x1c5c6bf832704a6 0xc0c25887dd05ee) (w 0xbde13f8efb1966 0x128e2cd823502f9 0x252436a800f12a1 0x25844e3400f8542))) (q (q (w 0x12962c182a18e1a 0x12007c00f1275 0x291c1cc400586ce 0xe1e2cd838686cf) (w 0x15d2253c5f50ad1 0x19c4c244ab8afa 0x134e176847a896b 0x2cc226cca7d123d)) (q (w 0x874679435786ae 0x150c2df855489c3 0x12545bb8d2289cf 0x1406348867f147e) (w 0x15542a285431475 0x152e7ab89868a1f 0x1d122acc5b70aa9 0x183a2afc1fd0422))))))) (q (q (q (q (q (q (w 0x1efa2b0c6110b4e 0x1a1c318457587ce 0x187c37188711586 0x17f653c8d748b73) (w 0x11e423f84471591 0x190636a88fe8c57 0x19363208bf11231 0x187c24a849b0271)) (q (w 0x104e209800e8cdb 0x193448b86d111fd 0x2b542228b0e8c9b 0x38e2315c3cd0c56) (w 0x19be36d8c930092 0x3a344ca7912e1 0x31941fc869b14aa 0x327a351c43d1172))) (q (q (w 0x29c441e8b350e26 0x1bec4408887108a 0x1a8c4ab86f106f2 0x1a0c4b884a50b8a) (w 0x228436d8c931c72 0x255432f891f04fe 0x33ec4af861f0d12 0x211c6a044a58dd6)) (q (w 0x1bc41bc87550f62 0x1a8c4ce46a78c3e 0x1a0c2a089710d4e 0x247c36d8c931c72) (w 0x12944b386eb0cbe 0x25544af86eb19f6 0x378412444a58d12 0x28fc5618a5b192e)))) (q (q (q (w 0x37ac356465f8b8a 0x12cc361837b0fba 0x1ec44088a25134a 0x1a8e34185410cbe) (w 0x92637d86ef0491 0x38e44b386a30541 0x228446489711016 0x1a244aa895f12b6)) (q (w 0xf3c48f83d111c2 0x2afc4b842a1894a 0x195c4b844a5933a 0xfe458642a18542) (w 0x2bdc642891e8d13 0x238454b8c9312be 0x1c2434d8e390002 0x1b6c150895912e2))) (q (q (w 0x1a8e1048d7a8543 0x141c26e80d70069 0x27ac1d2403589be 0x13762e686a281af) (w 0x137e04087410f75 0x1872074c0e90d69 0x16d45f285078a4e 0x113c3818c230d7a)) (q (w 0x1f3c4ce8a5b0fce 0x3a9c6458b590f96 0x54415083c9123e 0xf2636d89710846) (w 0x1a8e2f485dd1929 0x1ba2353c66f0541 0x150424a855514ae 0x12f41e486ea8d57))))) (q (q (q (q (w 0x33e438687090096 0xf264b882a1097e 0x174c30b822911fd 0xf244b386ab0b6a) (w 0x1b6c71c8c930d06 0x12921e4c6a70542 0x18472b44a58de2 0x1a0c25282a1092a)) (q (w 0xf244ac866f046a 0x1b6c4aa8c931c72 0x1d1c56c40618542 0x12fc5a489710886) (w 0x1841df86eb0542 0x216c07987288793 0x149c06986bd02fa 0x150435585b50c3a))) (q (q (w 0x3a9c4b382330d06 0x324c150858d1126 0x3541df86eb1c72 0x12fc33286db12e2) (w 0x3541df86eb0542 0x19bc03083c912b2 0xfe400740618542 0xcfc1a8847b01a7)) (q (w 0xf262ce8060877f 0x25521fcc43512b1 0x1a0c611443594f2 0x12f632b83f8894b) (w 0x10f41cb837912ad 0x29e41fc458d8846 0x10f459f89568b3b 0x72c139870d0846)))) (q (q (q (w 0x1a0c2e2812f07f2 0x25544b288c919f6 0x16362c6870c8caf 0x1edc4aa812f07f2) (w 0x195c2568a25102e 0x150425e859d12aa 0x16542c4896512ce 0x133225ec66f12be)) (q (w 0x2f8442087e90fb2 0x15042aa85b50b9e 0x1b1c1b34589892a 0x13347be81d70a62) (w 0x1d64521856b02c2 0x2034404880f0e62 0x23fc11785891006 0x35b407f80f701fa))) (q (q (w 0x15044ad88a100b2 0x1632298c495025e 0x12f42c28967025e 0x173c58d456b87f2) (w 0x3df407f858981ee 0x2b0c5c385551a1e 0x163624a8541147e 0x23242c687b10ad5)) (q (w 0x257c2c889651142 0x12f42c289670b32 0x15e221ac3f9086a 0x2b643418273067a) (w 0x110c64986eb074a 0xa841fc86db0772 0x1634649433d886a 0x1b6c4508def1022)))))) (q (q (q (q (q (w 0xcf44aa84350542 0x12f63d885308773 0x19bc25d858d123e 0x1b6c45086eb1926) (w 0xee419e89550542 0x12f21dcc43507f2 0x232445080490b1a 0x25541dc83cf123e)) (q (w 0x10d415083f9067a 0x1a0c53b433d9c72 0x324c67c84ad092a 0x185400b85b50a4e) (w 0x259438689c7046e 0xa841fc86db0d9e 0x19bc19e8967086a 0x257a150c4350542))) (q (q (w 0x1841e4859f0cde 0x1552030c2a111c2 0x345406142a18186 0x13343f18a3f1586) (w 0xcf602c84951a76 0x28fc5618d150541 0x1844b842a1892a 0xee62e286fa80c3)) (q (w 0x1c421e4ca2b001d 0x172462a43f993ca 0x3dc0b880b8886b 0x32242e985bd1476) (w 0x13ca0b8ca5b1a2a 0x1844b6895b1142 0x290419644bb86aa 0x1a4c340887b0916)))) (q (q (q (w 0x39ba245c8d50dc2 0x10b4388881f0d36 0x38144318f3d0846 0x1f9c1a1845f08ce) (w 0x21c443b8a4114b6 0x12f61aa868b10f6 0x228425d89710dc2 0x1844b6895912b6)) (q (w 0x13ce6118f5a8977 0x1184233842d05f5 0x2f343fc87ba8a63 0x38145b287270b82) (w 0x28822b5c45f06a6 0x308a0ebc1d703a6 0x19ca2c2c6dd1802 0x1a2c35a45958c4a))) (q (q (w 0x332c2f6890e8b33 0x16742f487c48b3b 0x13ac27785f28b3b 0x6de73f81b689d7) (w 0x13be478800113f1 0x21322f6c59b0c2d 0x1b4403046259826 0x19962ef859c8caf)) (q (w 0x19be0978deb1e19 0x85e3a48783042d 0x25b2339c0d512a9 0x2582340c0610dca) (w 0xc6c35946938b06 0x1174268431b8d7a 0x14f42d144d1852a 0x1ab66788cec8d4f))))) (q (q (q (q (w 0xb0235cc4b70759 0x1a1c4a242c1849e 0x1bae1a88daa8dd3 0x3bea20cc419001d) (w 0x1c9c3ff46f99506 0x6740d046ff8a6a 0x9c6138860e8343 0x2592394c7370e35)) (q (w 0xf0c52947418a3a 0x5ec075817c8e8f 0x3bfc3b287ba81d7 0x296c10f47558a86) (w 0x33bc1f4475990e2 0x1d643878b2c8ecb 0x2d7421186f90d36 0x1e1e1bc886f0f5e))) (q (q (w 0x17242e280e70ae9 0x18442b088251046 0x302073c12f04e2 0x1d843a488250bfe) (w 0x337c2ab8eff0ec6 0x1e1c36f40c19742 0xc1e183800e8ac3 0xaf415f80710141)) (q (w 0x160028afe857f 0x3a16bc2d7001d 0x78c0b745759166 0x3f45d0432f865e) (w 0x8d42c386168ec3 0x1f1657a800e8f6f 0x23623e3c521002d 0xf1c57487d706de)))) (q (q (q (w 0x3dc55d47cf87ee 0x1c7431d871a8fb3 0x95c28b834f0682 0x2d3c6238f551212) (w 0x10ca1a0c27f00b2 0x190c2588c8303c6 0x1f7400086c706f2 0x1462219c3270f82)) (q (w 0xe640968441069e 0x95c38b83270866 0x4b6128827f0606 0xe6c321812f0961) (w 0x1c5c3ee812d1d46 0x9fc181825704a2 0xe646bf8432825b 0x353c02781bb0a2e))) (q (q (w 0xd0409682b30176 0x1cc4422880f0df2 0x1ebc181887b0f3e 0x13e13f86e310de) (w 0x2e8a05dc215001d 0x178c0a6412d80a6 0x155c3628cce829b 0x3a120ddca3f1586)) (q (w 0x171451f8ac318c2 0xba451c82d2842b 0x6360c6800e84a3 0x3a12bc40b001d) (w 0x101400742d3882e 0xd061b6800e85d3 0x3a133c267001d 0x994007434f86d6)))))))) (q (q (q (q (q (q (q (w 0x9a6134800e84cb 0x3a1b5c3ff001d 0xb8c210436d880e 0xc46188800e8737) (w 0x3a184c309001d 0x22400743ff8d2a 0x23e047800e8113 0x3a048c091001d)) (q (w 0xb8c16e430f861e 0xdce171837285bb 0x3a1b4c369001d 0x22c00742d985b2) (w 0x24e17180928117 0x3a1b2c365001d 0xc1400743018602 0xb5616a800e860b))) (q (q (w 0x3a041c083001d 0x2acc0074085810a 0x101e590800e880b 0x2d2a205c449001d) (w 0x31b4007441785c6 0x10ce3d6800e8843 0x34fa224c861001d 0x294c007451985c6)) (q (w 0xcc617183308d2b 0x3a1b8c2e306e1 0x39dc00747ad963e 0x1f965dd800e8f83) (w 0x3a250c4a1001d 0x38ec00741218242 0x1ffe7a3800e8ff3 0x3a400cb6f001d)))) (q (q (q (w 0x3c0400748039e7e 0xe7e1cf800e9017 0x9ba40bc2e31055 0x1a24007426f85c6) (w 0x2ce059800e85c7 0x3a344cb01001d 0x1974007403b8076 0x20764f4800e8cbb)) (q (w 0x3a1b1c363001d 0x2c4400745b18b62 0x20965a1800e9043 0x3a20ec41d001d) (w 0xc3400747718ee2 0x20ae535800e861b 0x3a015c02b001d 0x30fc0074831994a))) (q (q (w 0x21866bc800e908f 0x3a312c625001d 0x2fc482400f8e8e 0x1f6451d40bf95c6) (w 0x343c59a8d4d0b9e 0x2b0c1508d1516d2 0x1643cb879d147e 0x22ec4294747892a)) (q (w 0x22161ad8aec8f3b 0x22763e280cb061d 0x2e009800b0f39 0x22ce24e80ff1715) (w 0x1a1410586230a1d 0x338431b8b8b0c6a 0x143e024892a8417 0x238a336c49d0cd9))))) (q (q (q (q (w 0x22e64ba89810002 0x22ee1b582571315 0x8846708ba91b99 0x151407c85569187) (w 0xde46ab8d289193 0x236624a8be09197 0x2762005c0150015 0x27fa00ac8ed0002)) (q (w 0xb1246fc8f70002 0x1c9c5e64135826a 0x16762ee859c858b 0x2c8a0eec1dd0365) (w 0x3a7a17bc2f704fe 0x61a478c2590d1e 0x2440e648fd86f2 0x1a0c5ee490985a6))) (q (q (w 0x34cc6088800921f 0xcec5f248018242 0x247653c8900922b 0x2b5421f836508ed) (w 0xf261db84130792 0x240c304843d08f1 0x8d434a868b18f2 0x23fc320891908b6)) (q (w 0x1a2221fc657122e 0x13c48186091062 0x116c48388950f0e 0x10fc46d86e111fe) (w 0x95a027c657122e 0x11b4356890309ca 0x21c452d804f11f6 0x246432b89170dc2)))) (q (q (q (w 0x13e48e88ff0c82 0x1be4481869b18c9 0x1b9447d89010eb2 0x245c02783c1075e) (w 0x23fc32089190cae 0x19046048918809f 0x195c48b891b009e 0x1e341bd8a70809f)) (q (w 0xbfc3e882f70a9e 0x187c7568b950c62 0x1e7c43788450f5e 0x1b844388ac310f6) (w 0x107457881a085ef 0xecc01f8a8b0f5a 0x68622688ff1f22 0x45c5c0824116bd))) (q (q (w 0xafa120c3b30066 0x23ec79c8847078e 0x18fc139827f0d36 0x310c25884bd0c86) (w 0x173c35f80e50fbe 0x225438186fd1236 0x211425f8587120e 0x296c51c890310de)) (q (w 0x90448086e510e2 0x1a0c00088db0aca 0x195c48b804f120a 0x108c388891a8483) (w 0x90612088fe85ff 0x1a0c48587770db9 0x9061208657122e 0x7842e786ed02dd)))))) (q (q (q (q (q (w 0x309438186fd1e7a 0x21c44078a5b10d6 0x242c75786dd10de 0x195c48b8683120e) (w 0x9cc61d8a84887f 0x28e437e89030912 0x1a0c36e887114b6 0xecc48d8657122e)) (q (w 0x13c482800111b6 0x336c5f4446d91fe 0x9fc1d4874506b6 0x292457244898df2) (w 0x23ec1e38d6703e2 0x5bc59481250912 0x1b0c37681350f7e 0x1c0c37e8f3d0b9e))) (q (q (w 0x203c3cf8a5b087e 0x21bc43d88710f5e 0x244c23689010dc2 0x236c48388950482) (w 0x245c02789050002 0x302447f86830cae 0x2ba027c657122e 0x28fc437880f0496)) (q (w 0xecc5f9413590e2 0x13c32089188483 0x92e2fa8d24809f 0x84c02d84cb026d) (w 0x42328b2b03a6 0x1d7c39a837d0a2e 0xad45ae8d7f0efe 0x207a00ec27f003a)))) (q (q (q (w 0x1bdc2ce4137885a 0x1bd40dc8634856b 0x1bcc43a41b98d7e 0x11b62c58572887f) (w 0x5f2244c4a71475 0xe32253c11500ca 0x240a25ec81b0212 0x19e463d44cb957e)) (q (w 0x15dc50145178dda 0x153e22e8071048e 0x28fc5c88f091d11 0x139426545739586) (w 0x132e320891914b6 0x84c04b86a51cdd 0x13a40ea878310aa 0x117c23388d50e42))) (q (q (w 0xd5479e88631b82 0x132c48242138d16 0x13c483891b0426 0x21ec52086411232) (w 0x21dc3f3887114b6 0x132e32b89170dca 0x132c0008c631209 0x190448c84e51206)) (q (w 0x245c372887114b6 0x8d400744cb8cae 0x2afc3268902801f 0x3ac519814e8b3b) (w 0x2f94228806d02f6 0x1a6c00d871107f2 0x21dc3f3835b0d6a 0x15cc485859b009e))))) (q (q (q (q (w 0x21c432089190d06 0x6e00088db11fe 0x23ec133865d0979 0x1b94027841d0036) (w 0x23fc1b58657122e 0x236c32689030342 0x132c2ce89050002 0x14d405883f88037)) (q (w 0x1c742e787fd11b2 0x28fc48388950492 0x2b0c3898b3514b6 0x1ad434d86bd10e2) (w 0xd6c43b87e70d06 0x1c9a0bdc6411232 0x2c4232839703a6 0x1ebc44a83f905fe))) (q (q (w 0x1b9443d8a4110de 0x1a9442b8657122e 0xdf42a283a907ce 0x1a0c35a869b02f6) (w 0x21bc3d786411232 0x13c37288770fce 0x193448181a11202 0xd6c32b89170996)) (q (w 0x23fc00d83c711f6 0x1674482800111b6 0x24643418c071236 0x1b944388a5b0c82) (w 0x207a00dc657122e 0x2442027cddd1ba2 0x3a200dc01b0dae 0x21dc3f388711586)))) (q (q (q (w 0x5ee27d85d681d3 0x18c412e82551ac9 0x7840b041a18c66 0x6e00d88fe85ff) (w 0x116c1e68aa3123d 0x1a0c2e9824886fb 0x2cd43c9828887cf 0x2b0c4168d4f1aba)) (q (w 0x96443d88710f3e 0x12f637283f98d0e 0x3844756885d0d6a 0x132e12c868706a2) (w 0x1a0c05d8ab90035 0x1b9461e887114b6 0x11ac49c40bb9436 0x1a9424e854689f7))) (q (q (w 0x1a1c26786371c1a 0x9ec6ae82590002 0x1f9c1588b51056e 0x21c443b879f1586) (w 0x39ac25f86e110f6 0x447c80511312 0xd3412c86d71402 0x2f9a13dc1bf1272)) (q (w 0x26244e988d716c2 0x34bc00088f900a2 0x15160df86d71402 0x37840f88ba9165d) (w 0x35243e085170742 0x2684341800111f2 0x149c4e988d70266 0x20640458efc8a2f))))))) (q (q (q (q (q (q (w 0x924127848f01ba 0x145c2da8c711b8e 0x4cc35e89a10242 0x70436a8a1b0d06) (w 0x1f9c1ad85450036 0x21dc5208ac314b6 0x9ec697887b10e2 0x447c80511312)) (q (w 0x235c22d86d71402 0x39ac0df893913a6 0x296c0158bee8383 0x92673586e510e2) (w 0x274c1248a0b0035 0x16d47358a1b097e 0x24e405d8bf684f7 0x6a05dce6b037e))) (q (q (w 0x3145718517845e 0x1b944388a5b1342 0x39ac50081bf1272 0xf9e46483e68a8b) (w 0x1514015801b0ba6 0x235c47c86830cbe 0x296c5618a3f13a6 0x6fc49c86e510e2)) (q (w 0x6342a2ca011cd6 0x2fbc50d827b0dae 0x1b944388a5b0ba6 0x286c36b8a011cd6) (w 0x71c2cd81948a8f 0xac12482270b8a 0x3c3c40c85470036 0x151441283c31402)))) (q (q (q (w 0x95c50d827b0dae 0x65660f8e6a8057 0xb8c12682a31465 0x162c0ca89a105b2) (w 0x3cc2e985711412 0x994354838d0036 0x28042a283c30056 0x28fc05d827b0dae)) (q (w 0x6fc50d86e510e2 0x26dc36a82571cd6 0x128c58b81768057 0xf0c08880bb8b36) (w 0x5c20cac22f081a 0x2d6c62b81870882 0x31ec0ca88f9025a 0x26dc4e988d7093a))) (q (q (w 0x1cc443787af1312 0x357452d887b0f3e 0x1b1c12c8637166a 0x21c45618ccf0d7e) (w 0x1b5450d868f0dca 0x6fc49c8e6b0056 0x39ac0df84fa832b 0xac4c48195045f)) (q (w 0xe3c26541958382 0x39ac0df8939032a 0x3aa20cac1c10056 0x39ac34786e50ba6) (w 0x2f9c0df893904b2 0x70401581950036 0x24e411784ca832b 0x7040158e6b037e))))) (q (q (q (q (w 0x1a3c466402b832a 0x93c3548544832b 0x35ac31b801b0b6a 0x28fc4e988d71a6e) (w 0x125437288711586 0xac4f18e6b1402 0x1b5c50081950d06 0x24e450d802b13c6)) (q (w 0x30a0cace6b037e 0x171410a855504b6 0x319a061cac3147e 0xac4f184951586) (w 0x39ac50d86e510e2 0x44411487c08383 0x7042da85d30036 0x424a88f90186))) (q (q (w 0x21c43f5802b13c6 0x235c09989a10dca 0x24e450d8195136e 0x2fdc4e98e6b037e) (w 0x6542e889b68057 0x14401589888187 0x6544db80c311f2 0xae4b886d5037e)) (q (w 0x1461a8868b1845 0x932061c7ab1e51 0x179c00d419585aa 0x1c470c8134837f) (w 0x2c4c00d41c18b36 0x8be2c5854e842b 0x58a124c1210035 0x57a13dc20d1c1a)))) (q (q (q (w 0x3834208415f8822 0x2d5c216897685ab 0x1f344438d7710b2 0x44e089801a8947) (w 0x132e2da85cd0ac6 0x13ee1b4841308fd 0x151603580eb1ce1 0x15aa2a3c2290035)) (q (w 0xd0c2308b9d03ea 0x21ec4388a4114b6 0x114c19c80d68ad7 0x2bc14b80d68673) (w 0xa5e583802a81af 0x44462085c70035 0x140469b457181e6 0x6c2e98c288a03))) (q (q (w 0x604162459d926e 0xf9438082cb030a 0x1bc43de888707c6 0x95c2ce8392858b) (w 0x1676492840f081a 0xe4a13ac0fd04e9 0x146e2ce802b0a36 0xdac49b8c731245)) (q (w 0xe4c28d84191f26 0xab417d451b8992 0x296c21684670b82 0x21ec438856b1482) (w 0xcae257832a855b 0x12be46e80010991 0x3fc51d8255118d 0x38c464b8a131f5a)))))) (q (q (q (q (q (w 0x1a3c2e28c7b1bc2 0x226449386d7125e 0x1b844388a5b147e 0x3fe3688935126e) (w 0x24b440a80b31211 0x16c46378ac11e46 0xb64022843d034a 0x11628d8e8b05ae)) (q (w 0x296c51f80fd15bd 0x6c26486e110e2 0x1b4449a88dd008a 0x16d43b88acc808b) (w 0x47c37886830df6 0x1144918bfb0036 0x2494370887114b6 0x2ce3688935095e))) (q (q (w 0x1bc405988ab125d 0x12bc49280451246 0x237407f86d1126a 0x6a022c02b126e) (w 0x9a440540b3823e 0x24dc287892e81ff 0x12be3a589b2823f 0x143e4aa84bb12dd)) (q (w 0xc1a2b5cc530055 0xaa2cec36304d2 0x1c3401545b18e16 0x175e2c3861c8ba3) (w 0x25b22f3c1a50cc9 0x4497460980c2 0xb2c1f04635924a 0x16ba1f0c3e307ca)))) (q (q (q (w 0x19fc31943e581fa 0x12743fa45af8c42 0x8d4624463f8936 0x19361398c208c83) (w 0x19965f28587159d 0x140233cc25d1a39 0x932280ca3f1586 0xb3c51d467f851e)) (q (w 0x3e40d782f3059a 0x2af47a185550202 0x210c42087ab0e5e 0x6be2a084950c6e) (w 0x257a344c0fd12c9 0x2b0c4b2868b9d12 0x1a563718871147e 0x8a440046a98d12))) (q (q (w 0xfdc23c422985d2 0x237c4da42e98786 0x25bc5f889568d5b 0x8f6313823c8e17) (w 0xaa313ca970055 0x2dc418344d789ae 0x6a183c40506d2 0x179c00d45e18bc2)) (q (w 0x178e2f1801a8bcf 0x1c465078347103d 0x1a390c3790ead 0x20f4347859f199e) (w 0x3245b887e48e97 0x2bc64c824103ca 0x3c4545829d03da 0xe2c09e86390b02))))) (q (q (q (q (w 0x1c15383b30ffe 0x26cc1048b5483cb 0x1184213871a83db 0x2dc1ef81b28717) (w 0x7b205bc38b1dde 0xac570888d1482 0xe3400d825703db 0xecc3a581e50ff2)) (q (w 0x1c845ea898501e6 0x167c552859b0a82 0x2674378883d100e 0x1dec05b88828717) (w 0xb9c446867d1482 0x26cc2fc820915c2 0x49400d82571652 0x48c3fc838d0e3a))) (q (q (w 0x1d5c0f2837f0702 0x204c2a08ee30b8a 0xe2c4ce86f1107a 0x1c1d988cf1396) (w 0x79631c87fe816f 0xb9e036823302f9 0x2dc1738339015d 0x26cc08b861f0716)) (q (w 0x18e43ff838d06d6 0xecc00382a70056 0x323c50b86d713fa 0x2dc51389de816f) (w 0x1fe400d85d30a82 0x1c15386390ffe 0x285c36b89fd0766 0x298a05bc807191e)))) (q (q (q (w 0x2814769805712ba 0xecc00388cf1396 0x15c05b8c1480af 0xdac2e9899d0de2) (w 0x1ffc3fc838d0036 0x285c15383b30c72 0x1b5c4fe8007191e 0x95c0f2838c816f)) (q (w 0x1c15383b3016e 0xd04118847e816f 0x2dc1d9864f04ae 0xce60e6801a83cb) (w 0x3a5c72b85b50ba6 0x16841198241018e 0x48c44984bf092a 0x15c2b280b7027a))) (q (q (w 0x1ffc498899d0de2 0x27f401583b3071a 0x31e6478a170dae 0x221c3dc82df0715) (w 0x277c2cd8ae11102 0x26743788057018e 0x24c4091817f0846 0x1ffc09e80f11516)) (q (w 0x323c50b83b3071a 0x15e01586d713fa 0xb9a063c1ed13f9 0x3a5c72b41238b36) (w 0x31c09189df092a 0x6c4ce85d30de2 0x224c02b82d306d6 0x1b5c4fe81e50056))))))))) (q (q (q (q (q (q (q (q (w 0x2dc6478a170766 0x27f405389de80af 0xaa053c0570232 0x31e79b80b7889a) (w 0x291464f849b0ab5 0x20f45af826d04e6 0x2814422877b100e 0x220444688870162)) (q (w 0x82457080d717da 0x272c4d9802b022e 0x3cc15383b3119e 0x4644fe85d30476) (w 0x31c4ce86f10036 0x44472980a7097e 0x1c6478a1700ae 0x10cc0b28474814f))) (q (q (w 0xecc5788d070886 0x29c09ec02b04ae 0x2fb450240a780ae 0xecc053889b028a) (w 0x394c08c89fd01e6 0x31c4ce86f100ae 0x34b2053cc8f142e 0x38b41c081850302)) (q (w 0x20f41f1803704da 0x220444387b9100e 0xb241ad876f18ee 0x5a412684231d2e) (w 0x1c46789cb0536 0x1bc42e9823b01e6 0x340c4ef4145942e 0x5ac2a08b870ab6)))) (q (q (q (w 0x360c50280a902ce 0x27f407983b316be 0x27b450241658232 0x156a0b4c04b1882) (w 0xb0c64f80a91a06 0x5a425f859b00da 0x20f4136816504e6 0x22044438845100e)) (q (w 0x4644fe80f3119e 0x294088801b0476 0xecc72980d70466 0x2c40a28ae3000e) (w 0x26cc015811701ae 0x174c00382a70766 0x99400d811913fa 0x267402b81111ca6))) (q (q (w 0x29c6478a17018e 0x1eb2003c057027a 0x108c212899d06d6 0xb8c151824c80af) (w 0x2274057406d85b2 0x20841fa819b09da 0xdac16c86250532 0x99436a80090022)) (q (w 0x29e02b8c8a8023 0x28ca054c00f0055 0x2a45f68a0514c6 0x201c41e8a1113be) (w 0x174c74b8701110e 0x267437886d713fa 0x285c3fc801b0022 0x9941c680f30daa))))) (q (q (q (q (w 0x29c5148934818f 0x28444ef80c71366 0x1c4c2838d01e6 0x20f4403888d1482) (w 0x174c74b8701110e 0x267437886d713fa 0x6c36a8a170022 0x19fa063c2650ff2)) (q (w 0x29c1f189350592 0x31c12b89b300ae 0x220444687b91482 0x27f474b85d30e02) (w 0x1c4c283790dae 0x285c008899d0de2 0x9943fc801b0daa 0x385c104859a8023))) (q (q (w 0x218419f836308c6 0x35ca02bc06508ba 0x24d402b89df1836 0x2c641f18c8b0306) (w 0x220444687b91482 0x394c46789cb15c6 0x109437880190022 0x291a02bc007130a)) (q (w 0x7d410282b10e26 0x128c4428799107a 0x374415801b0ba6 0xdac1c6824f0ffe) (w 0x272c1ad8b59133a 0xac0038985119e 0x117416340659366 0x2bc355806b13be)))) (q (q (q (w 0x4ec50285a906c6 0x21340bf80f1027e 0xde421280571362 0x15d400d899d0ba6) (w 0x19449a880304ce 0xac36b89fd1d2e 0x394c00389851366 0x275202bc6f70022)) (q (w 0xde416f83e9085e 0x16ac2b780f080cb 0x1f84259806502fe 0x18dc50287250c7e) (w 0x203c41e85770e26 0x220444389df0f72 0x35cc36286230c42 0x233c4e5890f0ede))) (q (q (w 0x2672032c6f101ba 0x1b5c4fe8065031a 0x24d44268e97049e 0x95c2508825071a) (w 0x394c003898500ae 0x1f12008c6f70022 0x1b4410836909da 0x1f1442382a280af)) (q (w 0x13b4199809908b2 0x15c12683f50336 0x267416c88210f5a 0x18c40148139139a) (w 0x20f47168b371422 0x22044438845100e 0x3a5c2e9861f0e06 0xe3411d801b01e6)))))) (q (q (q (q (q (w 0x272c3ff884d0ff2 0x1c4c28011119e 0x285c20e86d713fa 0x140c1dc40578daa) (w 0xac4d9800f031a 0x20f43cf88871bae 0x99c71f89351086 0x4241c68e97049e)) (q (w 0x44003898500ae 0x1b5c4fe86d5142e 0x1ee43bc878c801f 0x26c401488810306) (w 0x1a0c4518e4d0ede 0x10941bc87b30de2 0xdac00d89b3133a 0x4400782d304ae))) (q (q (w 0x233c4e586d5142e 0x285a007c007130a 0xd6c36a801189ee 0x1c4c2899d0796) (w 0x15e00783c31366 0xc3c032c0cb13c9 0x1b616c87ad0f8a 0xfbc18780650611)) (q (w 0x3c4092827880cb 0x27941f68083109a 0xac03289b30846 0x21340ce8012814f) (w 0x25e2009c0830112 0x6640cd884d011e 0x29c01f8013015e 0x394c64983cb130a)))) (q (q (q (w 0xac03282d700da 0x4e003800f0786 0x16d42e982290035 0x334c015403f8b8a) (w 0x3994036c85b00cb 0x39943e58de5007e 0xcfc00783c31366 0xc4474b8c93007e)) (q (w 0xe1402b86d50026 0xd6c0084013801e 0xdac20c899d0023 0xf2c00389850026) (w 0x4e00783c31366 0xf2c00380111309 0x1e00783c31366 0x222452087e718b5))) (q (q (w 0xf2c1ad8703111a 0xfc00986751366 0xac50b8007133a 0x6a003c00f0786) (w 0x1b54003400f9cf2 0x1f2c22f40078952 0x2612008c34d0fd6 0xba009c9b316b2)) (q (w 0x385c01a854f0526 0x1c41e38a9f0f42 0x91c25b845d1ca6 0x3194015402f940a) (w 0xfe55f802a806b 0x28ca02bc62b0055 0x365c37e40898b2e 0x29e384802a811f))))) (q (q (q (q (w 0x19f46808cbb009d 0x137a027ca390d1a 0x31e2e08dc11c86 0x6a065c2d71609) (w 0x306401540d78802 0x4e6604874081e3 0x32c5778db91d41 0x4470810f0056)) (q (w 0x25ba09dc4090e82 0x1c3a09ec1391b72 0x8944f283ef082e 0x4ec004813d039a) (w 0x43c09c896f0812 0xac3a0800111c2 0x4ec0468c948277 0x25bc204810f029a))) (q (q (w 0x1d0400088e10272 0x25bc6fd8c94811b 0x21e05780870272 0xfbc63782db1069) (w 0x29401589e50277 0x279401540a58812 0x21c051818f186a 0x23409c896f014a)) (q (w 0x2bc4f28c58810f 0x1a743508b2e814b 0x4e4383896e827b 0x3e7c14783ac828b) (w 0x2a7434d8c4106e2 0x3d2435e860701b6 0xd545338c990742 0x19d42858a9112be)))) (q (q (q (w 0x3cc7488cdf028a 0x256c22d85f11c1e 0x28fc09c896f1142 0x1a0443b87e710e2) (w 0x1d0400088e115de 0x3a1c2048c950146 0x2384052808715de 0x2554211813912de)) (q (w 0x401585d1089a 0x20ac41a40878e82 0x113c09d40a58242 0x102401580a5010e) (w 0x4470813912de 0xaa043c08d0e82 0x25bc1b6808d8196 0x9a418840a58272))) (q (q (w 0x313446140cb8106 0x15dc26d89670c7a 0x1c1c06588350a1a 0x21ec52088a112b6) (w 0x184429388711586 0x28c64c8209143e 0x117432e88e10ad6 0x257c05287090132)) (q (w 0x4015836d02da 0x20cc09c896f1512 0x6c2e3868110f2 0x1672090c741010e) (w 0x16cc1f6819d0106 0x4841ff8705192a 0xcfc75380990cba 0x108c226846512aa))))))) (q (q (q (q (q (q (w 0x21ec520870d0e12 0x15ac05180a50412 0x21c00d802b06da 0x29609c896f0d02) (w 0x28e05183630195 0x32e1368a4703a1 0x21c00d8b830149 0x21e340887b1482)) (q (w 0x17fc35e84fd1551 0x20cc1ad8d0b0a56 0x138c43b87e710f2 0x34043a488270b86) (w 0x374404389571976 0x1d04340887b1482 0x38408140a59142 0x337c2aa8753004e))) (q (q (w 0x40e51f85430dea 0x19dc59a8a9d0e9d 0x317c0e88103103e 0x1d243ae8ac312b6) (w 0x40e45087430e66 0x29bc35d86690d79 0x181462e41218c0e 0x2e9c21181210206)) (q (w 0x3a9c5f48eb11352 0x37446808727014a 0x256c00089711976 0x1e7c52088711142) (w 0x1a0443b87e710f6 0x247c04389570e82 0x7f42148464814b 0x18bc0dc8a708207)))) (q (q (q (w 0x155401380df0c52 0x181c33b87550aae 0xea414086bb0d6a 0x2b0c51f88a112b6) (w 0xe5c43b87e710e2 0x21bc3d78379072a 0x21ec52084650206 0x3544aa84250d02)) (q (w 0x4c2013c00111c2 0x342c01385250242 0x21c451f88a112b6 0x21dc3f388791066) (w 0x1ebc1bc83970a6e 0x21ec520846510de 0x3544aa84250d02 0x3542013c00111c2))) (q (q (w 0x7f4532881f0de6 0x35432889548207 0x207a090c00111c2 0x4840fe81030c42) (w 0xd2c76781310b6e 0x22844ad8d0b004e 0x20cc4388a3f0f72 0x10941bc839710f2)) (q (w 0x255429b886f0f5e 0x447080a501aa 0x1d04340887b1482 0x10fa013c08712ae) (w 0x1d2440f87631dfe 0x170c301846506be 0x256c00081310b6e 0x21ec520886f1142))))) (q (q (q (q (w 0x21e44198871147e 0x36d2081c1e10d02 0x40c18b8ba90752 0x290429b88770fce) (w 0xde41ca839710f6 0x238406a8955084a 0x1a0443787af0002 0x21c4ab80a5004e)) (q (w 0x10941ca40278e82 0x3f410181b4810f 0x40e53c802a814b 0xebc33881e7074d) (w 0x390c6ee87108243 0x4ee04680ae8263 0x16c20a2c5db1995 0x17940a2414d8d36))) (q (q (w 0x37046ca8130828b 0x5961a38d128263 0x1bfa0b4c4e10035 0x18c435e81f50936) (w 0x1a1c1aa8bad172a 0x164c0a0416b8c3e 0x249c09989228283 0x60e49a89371132)) (q (w 0x1ffa003c6d1000d 0xfdc3eb41858da2 0x66e1e384a68333 0x186a0cec6d50805) (w 0xdfc12241b586d6 0x73600f88688373 0x15620b6c5c702d9 0x120c60741e18a86)))) (q (q (q (w 0x21e1bc808683cb 0xc2052c5c70149 0x7540eb40319692 0x79e7768f6a83af) (w 0x1f420f6c4d90c11 0x94416842298c3e 0x916000877c8467 0x69a05cccd50171)) (q (w 0x11a41c441a79a0a 0x4d65f28134849b 0xaa128c4430055 0x11540154265887a) (w 0x9e6229802a84d3 0xaa140c4450055 0x11440154293888e 0xae227802a8533))) (q (q (w 0x6a0c9c1930035 0x64400d418f831e 0x6f60de801a8323 0x6a0cbc1970035) (w 0x17bc00d42a38be2 0x246048801a8587 0x6a088c1110035 0x41c00d410d821a)) (q (w 0xb26206801a820f 0x6a16bc4150035 0x89c00d42db87f6 0x896112801a844f) (w 0x6a115c22b0035 0x46c00d41c38386 0x47608e801a8237 0x6a087c10f0035)))))) (q (q (q (q (q (w 0x21400d408b8116 0x86e10d801a810b 0x6a10cc2190035 0x17ac00d42df8bbe) (w 0x8b6116801a85cf 0x6a10ec21d0035 0xb4c00d43098836 0x71e0e3801a85a7)) (q (w 0x6a0e4c1c90035 0x6940cf401b838a 0x24e0d28092833f 0x8e20e2c1a50735) (w 0x8b44c741a5834a 0xc3e34d80a68473 0xd2e3f383178d66 0x185c30a821d015d))) (q (q (w 0xdc613485d086bf 0xe160538ad30ba1 0xe2608d810d1091 0xe6e2a08cb50ad9) (w 0x36a1d0c2df0b65 0x3fc057822d0a7a 0x208442480690116 0x63c0c9819706c6)) (q (w 0x8e40e440699f22 0xe84224809105ce 0x1a67c8806907ea 0x1bc29e808501b5) (w 0x8e663a8cf881ff 0xe8634d84230b61 0x1d021efc6d10c11 0x53435943e98da6)))) (q (q (q (w 0xfee05b85b087db 0x158a200c33f1c4d 0xce2201c113037e 0x10361c48409810a) (w 0x72220ac1250cc1 0x112c4d941c9810a 0x11fa20cc495180a 0x141220dc3cd044e)) (q (w 0x1a442e5807d0926 0x10760dd887080fb 0x5f40b98587029d 0xa4c14080ae829f) (w 0x145c164847e884f 0x24dc46689e08853 0x2a42221ca17087b 0x1b8c07e8871147e))) (q (q (w 0x111647b8a1713c2 0x2ab2223c37903f1 0x13d40f244498a02 0xfe442e86ea889b) (w 0x36a227c6df1c22 0xc42031c0630a72 0x20c2888509005a 0x1644798bca805b)) (q (w 0x256c09986088107 0x26ac4cf44519142 0x21b46f3839088a7 0x14a403e4455885e) (w 0x9dc12982b280fb 0x39fc02981290e3e 0x1db46c244598e92 0x105e20b85b088c3))))) (q (q (q (q (w 0x4fc50385f51651 0x92c503413f824a 0x5cc0bc81f10b16 0x20cc437880f027e) (w 0x424348832d10f2 0x10c1338ead0b5e 0x1c44e788d3049e 0x2b0c43d8a41078e)) (q (w 0x1b5c4ff86dd10e2 0x5e6088838c827f 0x1e9c2ab87750b59 0xd4c3bd8a3f0e92) (w 0x21ec438842d0856 0x1b84527865115ca 0x4444ff82090b8e 0x92e46980f30232))) (q (q (w 0xae2196c6d70e81 0x117c21183a5029a 0x2904437884506aa 0x3d121a9c6e110f6) (w 0x24dc1a6831f04b2 0x1b8443d879f06a6 0x35a18fca4d130e 0xe3418f899f1756)) (q (w 0x261c3cd8936863f 0xc7e18f83b3078e 0x261c51f85710065 0x27fc370824b10e2) (w 0xcfc747424b8232 0x2de40b38423057a 0x22f20b3cacb051a 0x22d44f0428d8b0e)))) (q (q (q (w 0x5ac343828f1522 0x28fc56187e71aee 0x21ec43888771482 0xd5457286df040a) (w 0x234c1258167130e 0x27fc08a885f01e6 0x4641e381090086 0x1a1c54841678222)) (q (w 0x3cc3718871147e 0x92e08c89ff13c2 0x180404985130c39 0xafc14580af0a7a) (w 0x359c12381431592 0x161c11a83c70db6 0x45442f81110496 0x59c4da81090086))) (q (q (w 0x34b433d86b28287 0x124424b81f71476 0x92e2e3872b0a5a 0x92c4f0866d048d) (w 0x337c2ab88c91252 0x211451f88330fce 0x21c443c8877140e 0x2adc3718ba110de)) (q (w 0x8ec4e788d30b8e 0xe1c5c389e08477 0x1b8c2da8871147e 0x8ec0a18a071742) (w 0x4644ff811101e6 0x26d4084811510be 0x9442d8410982ce 0x50e04280ae822b)))))))) (q (q (q (q (q (q (w 0xa647c8818f07e1 0x21ec5208a7e82cf 0x90414e8c98831f 0xe9211dc3b30b02) (w 0x35c05b83ef0662 0x92e13c83a4848f 0x207a145c0b7114d 0x296c10281f503be)) (q (w 0xab41a186ef0dda 0x1b843e98c1d10e2 0x109a0efc48b0ba6 0x8dc6d2429d86de) (w 0x11e41b28c7e855b 0xd04213433188ee 0x4821b2c47f06a7 0x109c23a412184a2))) (q (q (w 0x56e026815a88bf 0x14e0298a9b06cd 0x24616180910671 0x10cc057822b08f5) (w 0xd9e164808d02ce 0x396a05dc2350175 0x10bc65a40d181a2 0x5cc0928c25073a)) (q (w 0x2b242398273039e 0xde40388caf116a 0x14e0aa805288cb 0x11ea0aac4270ba1) (w 0x17743db4473884e 0x15e20980568923 0x2600482e10b39 0x1982170c265001d)))) (q (q (q (w 0x9a24bc5b31502 0x151c2f644a38da6 0x6fc30b44a7856a 0xed423a44d98b22) (w 0xd4c23c44df86d2 0xb416c84ea86a7 0x65c0c985f30842 0xb604283390036)) (q (w 0x4ee115821b0275 0x8640578f910119 0x10b42794219844a 0x494139832a844b) (w 0xa5e05b8297074a 0x2ba16cc96102a9 0xc945ba432b8532 0x20b415b86b503aa))) (q (q (w 0x1f2c3cb885b08ce 0x96434787eb0022 0x26cc49a8421869a 0x54430480070da2) (w 0x2340b3814289c3 0x16d44c581438672 0x296c51a87030de2 0x44434186e110e2)) (q (w 0x13842a3895905a6 0x166c28386e889c7 0x38444d385b510ba 0x13ae2a3841918e2) (w 0x164c201848f0895 0x13ac279c7410807 0x138449284e30f92 0x13ae24a844a89c7))))) (q (q (q (q (w 0x1a0c1ba44f592be 0x2340b380ae89ef 0x21427b899109fb 0x16d444383391472) (w 0xb4c3418c711c22 0x9cc1cc88c489ef 0x6b41bb808b091a 0xce406e80df0d36)) (q (w 0x16d446c86b50d8e 0x3df47ac8b951472 0x34447d787e71ee6 0x28fc5618a5b1a86) (w 0x21c443b87af0f3e 0x1254372886f10f6 0x1ca206ec68306b6 0xa1400e81d1085a))) (q (q (w 0x1a6c058837704fe 0x92435a829f015e 0x1fa43f3808d02ce 0x203c4228a410f3e) (w 0x21e443b89910f5e 0x1b845ac886f10f6 0x37445b89b912f6 0x93c12d838d0766)) (q (w 0x13d408882d309ee 0xd6c36d81510cce 0x141c35e401d8d06 0x31c470885b510ba) (w 0x325206ec68306b6 0x20d206fc2df05ce 0x255a13fc2490326 0x22c13f828598f2)))) (q (q (q (w 0x151c06f8339038e 0xa1206fc68309c2 0xa1214fc6831f22 0x43c08388350492) (w 0x1384341829f01be 0x1b0c61785b081bf 0x49419c85b50df6 0x32640578175010a)) (q (w 0x166c2a3808d02ce 0xfca083c11105a6 0x213c29a86a51c1a 0x1bbc1d487bf0ff6) (w 0x284c37d849b0d86 0x1af435a8f591b8e 0x149c5bd835b0d06 0x2b0c52d87e70d7a))) (q (q (w 0x21c443b87af0f3e 0xd6c370886f10f6 0x151c2cd84bf0d06 0xb7c1738cc6821f) (w 0x444169838d0766 0xdde16984fc853f 0xddc6cc85071785 0x43c14f8339010a)) (q (w 0x374127838d0766 0x166c06f811105a6 0x151c1ad8683003a 0x7627084e30dee) (w 0x188c38a878904bd 0x350c06ecd4d004a 0x249c3418b911efa 0x125451f8d0f1586)))))) (q (q (q (q (w 0x18dc06e863081bf 0x37a06ec4951d12 0x24ac37288711f5e 0xce206fc01d09c2) (w 0x18cc04286bf14da 0x21c45618a5b06ee 0x1b6c37b86e10306 0x8ec79c410f85a6)) (q (w 0x24841d98117071a 0xb4c0888ead021e 0x41c17680da821f 0x59c64c80850a7a) (w 0xddc3d78a5b0fce 0x21bc4388877011a 0xecc49086e10306 0xb4c087824f071a))) (q (q (w 0x1bdc2a3891f0222 0x7406f86830db6 0x138427984e309c2 0x37e3478768803b) (w 0x296c3f389e70425 0x21dc5d6842d1482 0x1b845d7887b10e2 0x93c1c683b31242)) (q (w 0x249c347835501be 0x247c28d81111132 0x138c270801d0842 0x296c5fa40df82a2) (w 0x125437288711586 0x247c06f832c820f 0x544271801d0842 0x37e60289b2803b)))) (q (q (q (w 0x45e2f385470c2d 0x2562109c01d1925 0xa7e4da823b8daa 0x16d425c85270bad) (w 0x9cc2aa81cb0c92 0x2b9c41d82b10aa2 0x3b9c32442ed892a 0x299c1cb827303a6)) (q (w 0xde45b980870ac2 0x2141bb899f08a6 0xecc4c385e70672 0x1f9c176824f071a) (w 0x1e7c51f8ac30fd2 0x21c443c88770f5e 0x1254372886f10f6 0x151c0a8866713c2))) (q (w 0x444469835b0db6 0x383439c42ed85a6 0x1e7c3f382b70d7a 0x127436f887b10ee) (w 0xea61ad86370936 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(1,14942159955973048942596),(2,1139516821147558041),(3,99516070953004),(4,465521676242143196477459046444),(5,119860458881089),(6,84628238598039886771691528),(7,986392784616775708),(8,562985691710332969),(9,614076294640067977311995519024),(10,954873082366459969),(11,118761215754336),(13,6936696432327499284508),(14,7084306413162894983196),(17,68727597391917),(19,954862085170012225),(21,12819325103),(22,343039854211750319701560014862951997866012),(23,5030562529037472184557732153311318),(24,529896673720650313291829190789),(25,100616656592982),(26,15973490875),(27,1414164371814563866),(29,5030515483991691649145728937426988),(30,2804112281281264459785),(31,1581243),(32,196819494387719),(33,9297974257601974780028),(34,9297974257051346149416),(35,4538385481475545514052),(36,68725986992201),(37,13423403111),(39,7708107968795288233056665784885254),(40,13577366641534864564265),(41,421961102228575351327588666221937813430276),(42,10330613570575056158737),(43,1139516819939467308),(45,9740205143287027277828),(46,9740205152083120300036),(48,2039988),(49,61964864639088881522802821),(50,202322891079728),(51,136351723749416),(52,497709931131907817395085213724),(54,228711170146352),(57,900812294115631236),(58,900812294652502148),(60,90673421170501635002310673),(62,15680169354153070796829),(65,4464548955138304581657),(66,79724055724060),(67,1396151622572630054),(68,968391031363149926),(69,77524495597596),(70,103366643802156),(71,4612235516962132344882),(72,64382863906313925277614108),(73,918811848412078109),(74,815240602794885240),(76,16040444007),(77,7464199113595816019699263619710982),(79,1823983139865886726),(80,136355079848039),(81,8707709972439318437932),(82,10478187529762070798348),(83,238),(84,869294244153262124),(86,103366643687583),(87,11678236816),(89,117110136283164),(91,12819325111),(92,5679312392854520861130242727788564),(93,60755643725625463200186464),(95,7707791073072111377418139315167276),(96,3925393959066943207005661994565780917119516678),(97,15975650542745601548324),(98,66498742336049359281397801),(99,7707625163716342400215495013933060),(101,17879270157834456367990641688560083815324570941699209740566544),(104,900817243528798345),(105,106115557187628),(106,824257699197952065),(107,103916399665180),(110,59157542099116250365035831021462192168),(111,12885884992),(114,1783494180170465346),(115,37728936114918501432308094380131968249271542816791),(116,13910493408418811215918),(117,7969822190145161552008),(120,1532087),(127,497705094764506066768378560540),(129,1581239),(131,563016479579643949),(132,623976489928857850098068955181),(133,1139547059998621792),(134,99515802738716),(135,18362132765106273165632636400865545199773534158876),(136,99516071190556),(137,117108257234972),(138,15973490871),(139,972861640473837596),(141,99515802624028),(142,117107988668444),(143,9298113886233054421032),(144,106115490046133),(145,7416419864085248745568),(149,61146678504433075440734688726076227590),(150,10920675176161690722321),(152,63144820480371001205200203910756827142),(153,37783396272296312915288070),(154,7646966128089480353562076350439509),(155,17614096549201299612075528565802795014),(156,116556622143585),(157,7121289991996974661660),(158,274853822140283216529620975622),(159,2810167512115074490781322764401623264588734519),(160,8117526766917120106592),(161,66497856896837420581224476),(162,1135028616427438176),(164,968378385838825631),(165,544987237797503046),(166,1556591),(167,3732414025609069881270933371551840),(170,1581200),(171,37782916796572980434305056),(172,20106541040448162773566009369855991814),(173,10330793692020162609172),(175,46524440299866092451272149403598716932),(178,11806208973588639588384),(179,102815007866908),(180,95668316930076),(181,4103821698726792836560752322075773265309204486),(182,12986944723789522935837),(183,32040076422541273087885342),(184,171557911574962067414304105834894147713805744045545397834211311622),(188,6936804533563036999708),(189,262472305979671137239366647836),(193,76171477058544091974262824),(194,815242252062228524),(195,6287710403957583072697317876432900),(196,562997787881971732),(197,802269773363694759718796132377),(198,869297544567660588),(199,1697892796398280729),(200,120407194820636),(201,102814740275228),(202,788221205262131244),(203,120409073868828),(204,869299194237984937),(205,7969808684294551576709),(206,56523960549531054762672172),(207,837756402512576541),(208,7220805243570262288940554772430854),(210,7084274890715557535773),(211,841831266790481125456115646484),(214,130857454583910),(215,147016938089578103909453283691927276068870),(216,85837127659278206108901395),(218,57430876338236701049978920),(219,381132369179675190822198768484728690507780),(220,15237276347501694492707),(221,126034501605922910708768788),(222,85222151528476),(223,121510329843740),(224,513179209902585804634870296739745712758869),(225,121508719665180),(226,9298010295745848385565),(227,8117414157133414563868),(228,66497856775236931906011164),(229,127556637737062),(230,25390246441303525526994953),(232,732940295017587030204640067600),(235,12618969110134265225247),(236,94905178111042243969409047),(238,85837238488361436203687948),(239,2535600807638074794812746991116294),(240,1531277205727518788),(242,32039855012065095822385156),(243,118788399055734680294965252),(244,37782510914135971355328529),(246,810740299152023597),(249,10330424396301230874644),(252,4464503913093844582425),(255,10330361344806667583505),(261,59157542071880057716248591840627965956),(265,7084306413162559438876),(266,869297544702009372),(267,237703832053155936910694285318),(268,842261651272335388),(269,106113677910044),(270,88521357131804),(271,25502392379),(272,1585320401322909713),(273,106113677910112),(274,4103484130642668477617452489894735628598444038),(275,106113677860892),(276,1603347995045978117),(277,106113677795356),(278,88520417607708),(279,7933005268139209949286),(281,940924499442613724076392620066),(282,106113677860960),(283,106113677795424),(284,1121524414749679712),(285,16980115520),(286,1612345296145391651),(288,6752323570481449033864),(289,309514027251132128707582812185),(290,6308067097520485065691612328435732),(291,6899911046516269490204),(292,102815276302364),(293,101167352111270),(294,421986028052827891151355782431221270110258),(296,12953575607),(299,106115557138476),(304,60453043250254894217355336),(306,12953575611),(307,99517145063468),(308,12819292319),(310,107606942146050016757915653),(311,92370050900013),(312,106398385283835412284178462),(314,563016479579283481),(316,12819292335),(317,111231506067669249169719313),(318,110511187435616),(319,6899893016721308876828),(320,12953575599),(322,837768495127011436),(323,10847144907794660253730),(324,10847144912193109418018),(325,842273747780313190),(326,968382782207369312),(327,92919941062758),(329,12953575583),(330,100616656707686),(331,124828490786256973323755593),(332,12819325087),(333,100616522457190),(334,106115691323561),(335,12885917760),(336,8458074317540998038282789642772486),(337,139103053651996),(338,819750800901554279),(341,6288240240178592523154040880807956),(342,7121289990348244918368),(346,139103052759068),(348,1612389283255345262),(351,614073876567266002845262094439),(352,70125113921492577663721509),(353,121510330736668),(354,571695147480755868290649956702293539815430),(356,106115557138460),(361,103915995889692),(362,911156512567707811502752866308),(363,139101174472732),(364,118760746262624),(365,106115557187612),(366,95668988559405),(367,121510732496924),(368,986394433884217372),(369,106115422871596),(371,121509792972828),(372,7121298999197572530329),(374,23020881108873924566208835529919468343092213784604),(379,1360510171722625007418377842642814912392536070),(380,66527366062121),(381,63140865323836139518937934852383817734),(382,911234489611508778457467584558),(383,10330604540836215726088),(384,97317853175852),(385,1396146123604959251),(386,130304007315500),(387,3914970575181272789438627425878060),(388,139100904849436),(389,59485042122416340679281586538239016964),(390,72242025431955880436400172),(391,111),(392,8707709976288884260908),(395,24696946768),(397,202317387923503),(398,869295895366516764),(399,343034702966404634278431992081175246544941),(404,7464194158209324258287834796113936),(405,105015911235728),(406,1482836),(407,3568263527441137181737739875197353055163187206),(408,7121298999747529146412),(409,105015105847459),(410,16040419431),(411,31240779576294896357594730546780128741950580981766),(412,8117414157133011845148),(414,2535529007116312787625710773805062),(416,106114751537196),(417,1441187618577834029),(418,202317521870893),(421,28522152016),(423,97318121644076),(425,7121289990348781912108),(427,1657384043010170897),(428,18481884202359038763593756037041113905766227863690558422048774),(431,990910676955037724),(432,158471136067117589551607054342),(433,97318121750572),(434,7121303503347157041196),(435,7121298999197571579932),(436,106114751733804),(437,103916399665196),(438,139100906020908),(440,1499295),(441,864788446912315437),(442,544994934244581412),(443,842272645784633372),(446,106115288473640),(450,103),(451,990902431893364832),(452,7084364964907463475228),(453,69955025058773307745790268020229947479),(456,3166831053069703132748883200831401373210902534),(457,99517077585960),(461,6936836650514158349961218486353936),(463,6936800029963745132588),(464,909375),(465,57430913249740348370223257),(468,59153100251414864037924389718958833688),(469,7010591510957722353766),(470,130855172620390),(476,14020088513050138386517),(479,7121298999196162334761),(484,1139516820878991404),(485,833265447134494760),(494,8053596185),(495,2039928),(496,3501383071578177821898116451357111458084290566),(498,124834135071054884078067737),(499,63145551179439412998107056495407636486),(500,2072660),(502,202322891079760),(508,13909344987214357307433),(509,15973441719),(511,139104127393836),(512,6789163017631221293095),(513,7859002094870854369308),(514,7121258456904314716204),(515,58337459959424590225145900),(516,66497856775233633371127836),(517,846779546565206060),(518,36557664572249252267682372903344898076),(520,21762362033678585266511876),(521,139101174472748),(522,118210989703191),(523,104465081581613),(524,864759853636722752),(525,7121289985950198472732),(526,113945243409776618961707028),(527,17614096549201299611998955276368740358),(531,12953575568),(532,7121271974300937355292),(537,106114751643692),(538,1711436586065600589),(539,479135186863247045510128742782848100204550),(540,64382716314351885700243604),(541,118211795796121),(542,623982232289476911655799136301),(543,1860045475479511090),(544,163424709612943488351884935172),(545,623996740580102067956178657325),(546,623996740580030010362140729373),(547,4464503913094113058841),(548,299609297937188454586931978246),(549,8389599300),(550,32039855012067844601454596),(551,544991633629093929),(552,810716656765984823),(553,9297996782744185086015),(554,212522434451436936734087828373704863760043704976457732),(556,4471702353152771740646971525840581986887974916),(558,128106594902118),(559,7121289990348714803344),(560,4464296731016566087685),(562,1152665258275415336419829411883173139515355403545350620906981715009552),(565,544981738091552809),(566,118210990489753),(569,869298093987987600),(576,89070240825411),(580,255924466289007790961476879868033769665324404220936196),(581,2535600811265553234440533334925318),(584,9335038907825880506464),(587,66499000721093322410754150),(591,11953868503918762827780),(592,869294245227429932),(593,1139509669892202561),(594,1657393388859236400),(595,1139521216911769628),(596,136351589531732),(597,118211795402848),(599,1135043458424905792),(600,179226167279687),(601,179227241021511),(602,136347495350312),(603,118210990497894),(604,14362935495),(605,864790092890693677),(606,4464612021475066880041),(608,118757994004561),(612,99517077291048),(613,65289853454955023696666717),(615,66527835988013),(616,60755311661705892692369510),(617,111229993817512311543562348),(618,131399760224301),(619,16040452198),(620,1121513415941816348),(622,4612172460517820334109),(623,58337681405931213911490604),(626,208915598368813),(627,1531273906789842973),(628,1824016129241743426),(629,68727597604937),(630,16913375451),(631,963886878691082305),(632,89070240825351),(636,4612231007312975994905),(637,9334921797191528087596),(638,846779543946887196),(639,13135432902703831162916),(640,1032469801194133577327213518854),(647,1135012671428919341),(650,11275305000),(651,106113677393948),(652,105556404969513),(653,103915996905512),(654,14228562004),(655,7416460412976784285859),(656,114912656949392),(657,128107467563177),(663,12101501001654058754056),(664,517282369375181913734801562681486497546246),(667,11806353092076055748637),(669,114912723607648),(670,114912455172192),(671,131403519107230),(674,534854781291855228594036088977),(675,88520954478620),(676,1540282755446136851),(677,12214829110),(687,14462684238689358585862),(688,544992183720534057),(692,465523227511552005697698957750849952071684),(693,1532048),(696,102765373077730825821937749),(697,126037453499358650741465161),(700,131407277252710),(701,14499519186090680950788),(702,119311441764448),(703,968391031363125350),(704,828762947891437715),(705,119311441666144),(706,544994935049887792),(707,119311441272928),(708,2535546340695083411080946099732484),(710,126035128772703420575588358),(711,119311307448416),(713,119311307055200),(714,1891570674280390701),(716,1657393389731446829),(717,119310501748832),(727,195720250761252),(728,1949886),(732,66527366250541),(733,12986944727088997072925),(736,208915598630941),(744,190),(748,10920720216006859235363),(749,121510733455456),(750,139103053766752),(752,121510733455388),(753,139103053766684),(755,121504357154844),(756,139103053652064),(765,15237560097918054211603),(766,12953510057),(767,1576312102422495262),(768,7674714822310257369228),(772,1474680),(777,121510599204960),(778,120960775757920),(779,120960775880800),(780,120960239009888),(787,63),(790,51511276680903808676752602952689238032),(794,954868685393428505),(797,1261042532360593416),(800,7121289985950198472800),(802,14611532742963090702365),(803,972895730502123622),(805,495233748711197223085636001940),(806,1333157308116836388),(807,869295343665283174),(809,1071984269093052518),(810,4612231013361632124953),(811,249),(812,15237235807957752774691),(813,1071976021816033382),(815,8458074322377144092642270899281926),(816,118210990096486),(817,1121506270660337766),(818,64986551989824697419333728),(822,886396201104507682766297776134),(823,465523227369570182782749799034548887134214),(824,869299193969549478),(825,810740851927425078),(828,32946549295694229631287302),(832,3080372),(836,954862078995406869),(837,107606942632491007813001236),(841,968384433756446816),(842,7822320306142491541524),(844,15906471981),(849,139103053447264),(850,1648378493627318318),(851,614083851607424051560550899808),(852,64080447947919290708238361),(853,563000536795357257),(854,1135023667216056444),(855,881478597381932850835310264401),(860,1071974922304405606),(869,36876037896850783366094870),(876,68726389432356),(883,37783433354950489835978820),(884,202315508588585),(885,202317521854505),(892,544996034964021289),(901,138550948823161),(905,1603350192525221893),(907,14499438098204019703812),(908,1333090231464960005),(909,1783450743219552262),(910,14647012050793696116740),(913,1783483732595408962),(917,544988887400390688),(918,3481897),(919,3514709),(920,3547417),(923,3252489),(926,16980295766),(928,1736788),(930,1765436344710070278),(931,49350124912136199093187683343814303750),(934,3763523139640452431888),(936,124824616366432827151122451),(941,3252501),(944,4464526444837889875993),(946,3501383071578177821897209424914972315098333188),(948,68727597793316),(953,563016480385048635),(957,3547421),(960,163424709428498565612926271492),(962,1657385143259996201),(965,3252517),(967,3252519),(970,51508923621792879963710693824400588804),(974,729666712316706881),(975,3547433),(976,7933005282983690838118),(978,3350827),(980,37783433354926297895436300),(981,3547437),(983,3383607),(988,3383611),(989,1837526928123854914),(991,1769972933713297474),(993,19345137664821423367127046),(995,7969912284128411254880),(996,864783491727204389),(999,869297544567791769),(1002,2875661),(1004,10330559517483923038216),(1005,3252549),(1007,3252551),(1010,107601334714200713641869356),(1011,3481969),(1012,3514697),(1013,229256563367977),(1014,462830544142487055252367311834356084015120),(1015,14500744172886779510820),(1016,10330613560679854186504),(1017,3514711),(1019,3187055),(1026,563016480049504276),(1027,3449173),(1031,3383639),(1034,756693807639068712),(1035,14020660508690955632685),(1038,869299193835233324),(1039,262470491963644309505084358662),(1040,981888085410471980),(1044,954852191243370580),(1046,162730741145638),(1049,3514721),(1050,98966919331972),(1051,940872211924995721481855041542),(1054,3449189),(1055,3121509),(1058,3383655),(1061,819744202422255670),(1062,1116981777828708472),(1065,729666712316706840),(1068,208915598516253),(1071,1134996176338190460),(1074,4612235511464171552818),(1075,4320608862524291282464005604655240),(1078,14610105065593773359110),(1081,99516003549208),(1086,4464535452037144829977),(1087,10330320812410021240840),(1090,563000535318601760),(1095,1531274456948449300),(1099,63140865341164277717481730080164151302),(1103,563016480384835613),(1105,68726389506107),(1106,3210116314928983080980),(1107,855784546662424678),(1109,563017031751573589),(1111,4464548945240216772628),(1112,117659959255191),(1113,13135613051086167023621),(1116,954868686333870134),(1117,851279839670779948),(1120,85838345315541998721253396),(1123,67628086165540),(1124,1531274456545337363),(1125,106396909544312812645834783),(1126,4464598501331611000873),(1128,563016481123344413),(1130,563016481123344469),(1141,1657377994085769261),(1144,1878069770264617001),(1150,6287710403957730669167905689698308),(1158,7084410014100092207265),(1159,68727664820260),(1162,1076465325107781728),(1172,1585320401322614801),(1177,8560226109437931724809),(1205,37782510923167361879220249),(1212,136354073247864),(1214,544988885588221977),(1217,68727597604893),(1226,119860459159610),(1229,1657385141381111849),(1230,12483231802),(1238,1121506820483260512),(1240,4612172441275964211226),(1246,118761014427744),(1247,12101501001654193168409),(1254,15237573608719084118071),(1256,8818408463377465000094),(1259,1531277205324800020),(1262,4612068861783069401113),(1272,59485042142220358439752192016859136004),(1277,235303877705764),(1285,563016478707171357),(1286,8117504251668567629920),(1288,107606942294672655704989716),(1289,208915598762076),(1290,68727597277225),(1294,1441187618846335021),(1295,1585320400316006429),(1297,1612345298024587311),(1302,262470491963644311155090112518),(1303,12544348967910376710169),(1304,864793391426134080),(1307,11437373172956055093279),(1308,208915598770235),(1309,262470491963644302907209203716),(1310,864796144299327633),(1311,3416405),(1312,3547457),(1313,3481957),(1315,163424709428498568361369796612),(1317,60755311598650549368684640),(1318,544971292999606317),(1319,66524816064544),(1320,1032471312351408081869182541830),(1324,1715940184417476649),(1325,3416445),(1326,990909026748538976),(1327,855787295843983507),(1329,977365239832690760),(1331,544971293200875552),(1332,12987070831177568067609),(1337,8560118009301033877541),(1341,4464548962836026728473),(1342,544994935452311593),(1347,3449209),(1348,12986944728738130567197),(1351,436895897998303257),(1352,12544330965056739680276),(1353,62641634081471247984404444384277504006),(1354,209461327560736),(1356,128106528039079),(1358,7464194160325719286939221154316294),(1360,12147720276),(1361,833265447134036008),(1363,101716168220792),(1366,3407993),(1367,1585320401322975264),(1368,2924665),(1371,4464548961735374250004),(1377,3416421),(1378,563010433138065456),(1379,436895897998434345),(1380,106114751733918),(1384,62870636635070971071570060),(1390,4612235514212950319145),(1391,14021056788618552188948),(1394,66524815949856),(1397,196819964190790),(1401,972888031169224800),(1403,136902687924377),(1405,12987070831176964505632),(1406,8560118009301034098824),(1409,208915598639149),(1412,614073876567266002845262028903),(1413,51509349569727833335590680667038547972),(1421,3652860692343604428804),(1422,208915598639155),(1425,1333088032240377861),(1426,37782326356633139330547744),(1428,1540282755446382614),(1434,195720317837347),(1435,195720318345252),(1436,66527701893168),(1438,1657439570226421801),(1440,544994933908971565),(1442,8389607545),(1444,106115154387097),(1446,869298094726373530),(1449,1711563579860025380),(1451,7708107968794144530410048858595334),(1456,113945870481970540329541638),(1457,7416415369282788204646),(1461,4464440851152175808532),(1462,544953148775776276),(1465,1396148323769245737),(1467,186923151433795),(1468,855785096552456355),(1472,968378385771700377),(1474,1878051627853226020),(1475,1531271707766628372),(1476,175926222856224),(1478,1441187618846138397),(1479,64684541958910217108775064),(1482,1603340847884705865),(1483,3984960620922673635364),(1484,1711436584387452957),(1485,11806744970122003750960),(1486,1441187619047448601),(1487,14611532742961547198509),(1490,6287906010875685696251216376569860),(1493,544988885588221981),(1494,66524815925280),(1495,66524816064557),(1497,12986944723789992402969),(1502,11437373172956055093273),(1504,563009333223882800),(1505,563017030879019056),(1506,881440511606343448655537684484),(1507,13134644796962324054052),(1508,37783433354950489835978772),(1511,1711563579859894340),(1512,15952378985548133978257422431836897286),(1513,1603328201487392809),(1515,4612235504316070600733),(1517,563000536325267497),(1519,563009333223645220),(1521,217710617903170),(1522,95668317397088),(1525,1463728159052103746),(1528,8389599291),(1530,1711563579859697709),(1532,7121289988698977632404),(1533,1711436584387567645),(1535,12986944728738130288669),(1537,10330568524683177787400),(1538,16711680064),(1539,1711436585126076501),(1540,68727597703253),(1542,14295760960),(1547,544982289055252500),(1555,68727597793372),(1557,1657393387718156329),(1560,118211795796064),(1563,1121523862913359968),(1568,1531274456680013844),(1569,118761685459091),(1570,8389599324),(1575,544971292999606320),(1576,563016480787374116),(1589,37783396272296312646639622),(1592,68727597662244),(1593,563016479579529245),(1595,563017031013466160),(1596,68727597793339),(1598,1612420065151172646),(1599,106114550341728),(1601,12617996332616766644249),(1603,196819964190758),(1605,175926223028265),(1606,68725584338964),(1607,16980574328),(1609,1015928),(1610,14631403700),(1611,1531274456545304595),(1612,905319193217540233),(1616,9150314727822211350612),(1620,10330613552982870097937),(1621,2072696),(1624,196819494158374),(1627,16912449656),(1628,16979787800),(1631,1603338097897578532),(1632,233662260805680),(1633,3657744209219053057344542623219901645623336980),(1634,12544222866021097381913),(1637,138553096503420),(1640,114359947493469),(1642,153933305774087),(1643,84631817959952226292277256),(1644,1657384043010138129),(1647,1531277205727518740),(1648,23891632164),(1649,7822230220408129495172),(1653,544988337107476521),(1658,1022646071349058201455027314709),(1659,88518806741033),(1671,1531292598890307652),(1672,1878060424416108612),(1674,1878047776609345541),(1675,13578136741677311057961),(1676,544971293200818208),(1677,85837127659277656353087508),(1680,153933775577095),(1683,10920801276951391404057),(1686,18444864046566870888793636277804122116),(1688,1441205211435089949),(1690,1697913690206675017),(1691,881516070650737565234219950086),(1698,1657384043681275945),(1701,1396148323769114649),(1702,195720318378052),(1703,1333126515751460900),(1705,1878068120326201379),(1706,106115556016156),(1707,1585320401322631191),(1710,195720250761257),(1711,68725584339012),(1713,1711436585126076445),(1714,207996898847158477818741964804),(1715,60755311598650549368701024),(1716,3122220034766286970547095489505975606754459652),(1719,1603350193733214249),(1720,563017031013466192),(1721,563017029335457828),(1723,175926222970927),(1728,56628540186665),(1730,10330361346456203501573),(1735,3984933591626784358417),(1740,1135009372893569078),(1747,119860458881048),(1752,4381530368342877992108847482986632),(1760,25502392427),(1763,14021128846213328371780),(1767,7969822190145161560073),(1768,1441205211434917905),(1769,195721458909220),(1776,1711436585126076507),(1781,118780098020886115820675078),(1786,7121204404911619604625),(1794,208915598762029),(1800,3448953),(1802,118761685704851),(1805,8560081976655388672039),(1806,175926222757905),(1809,544961945942671396),(1813,66527701655588),(1817,9297974255401676275756),(1822,1878069769794969629),(1823,195721459195940),(1824,9150400305012298367096),(1825,208915598680141),(1830,68727664861220),(1832,4612172460518357049369),(1833,9150400301163202388088),(1834,229263006474348),(1838,37783433354947741056475161),(1839,100067705520182),(1840,4612235508165166833709),(1841,1612345297286537254),(1842,229256563884124),(1843,12544222866020493402137),(1848,4381530368342878032642343640907921),(1849,15237452007680854417458),(1850,302086991478316143573624832025),(1854,15385147566806989971476),(1856,188030850342919),(1857,4612235483973226405900),(1863,66524816064560),(1867,138555109081197),(1871,1878069771338743844),(1873,1396170314471628838),(1875,98967321321521),(1878,66527702081572),(1882,14295564328),(1884,16913178748),(1885,1745020),(1894,25301065820),(1898,881503376929509999593130385449),(1907,237708969987889299084955287558),(1908,13134626763870573273124),(1916,11806208975237772714001),(1929,1531274456545730580),(1935,6678482553739794333720),(1936,139102248345788),(1941,9297974253752610160668),(1950,208915598630997),(1953,1531270608053706781),(1956,202317522018349),(1957,102761830983068565259853837),(1963,16980033590),(1964,23891640387),(1977,162738995732487),(1985,1441187617638162449),(1990,10330320811310509621267),(1992,103916398542876),(1996,6004246896784072951435311922151428),(1998,102763159171169219286147101),(1999,905332938588864598),(2001,84626615338611193600483350),(2007,229256563695693)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2189392 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38cc42f8195015d 0x21404580ef03d6 0x9cc19c81c702ea 0xadc15885e7009a) (w 0xb4c088835b0a8e 0x169c0b740ef8f3e 0x19a4342862f0aaa 0x266c35e85410ad2)) (q (w 0x74c3238ee7140e 0x15845338397024a 0x267c229837916e6 0x179c19c808506ee) (w 0x94c1c683b3130e 0x1f9c077824f04b6 0x21dc3d7880f147e 0x1b84437887b10e2))) (q (q (w 0xb4c17684bf0b36 0x25bc46989cf0222 0x3be1ad854702a2 0x19d430c85271671) (w 0x3bc15a83090e0e 0x84c14f854706b6 0x1b4c4b740ef803a 0x3aec077874082df)) (q (w 0x3be00e8515003a 0xea20bac6870879 0x5440ba84bf1562 0x25bc196868704b2) (w 0x3bc109801d136a 0xdd425389a682eb 0xc3c26741958d0e 0xfa412c819503a7)))) (q (q (q (w 0x1454077821302ea 0xf7c47a401d803a 0x5d606f80ef8002 0x65600e8609065a) (w 0xdda109c6830ed1 0xb4c0628249081a 0x1ad41548c8685db 0x9e42d8869b09ae)) (q (w 0x262c05f838d07b6 0x87411680af011a 0x16d4109824f05da 0x211452d87e71cca) (w 0x1b94437887110ee 0xb4c34186db0a9a 0x6544ac832d12b2 0x87611d89b5003a))) (q (q (w 0x2e16f82e70015 0xce4076811b0f39 0x8b400582490392 0x28e44728377010a) (w 0xb4c36f887114b6 0x32e4356868311c2 0x2382005c54d0002 0x47413f42798dae)) (q (w 0x8b40e482a98672 0x2340b380af010a 0x28e416fc9571f22 0x1a0c372887114b6) (w 0x2c3a086d7037e 0xbb600e8195043a 0x25ba187ccb911ed 0x1d0436982ed1542))))) (q (q (q (q (w 0x740ca821d0016 0x61c3c081708017 0x17641588d4f1aba 0x1e7c5618d15025a) (w 0x21c41fc87af0e62 0x231c715886f10f6 0x1a3c7568c710dca 0x964708885d0b32)) (q (w 0x14644ac832d02e3 0x65400589a3115a 0x87614f801d11ce 0x133c23581ed07f1) (w 0x1b5c00086810d0e 0x285418780010e82 0x87400e800b032a 0x65675a86348017))) (q (q (w 0x74005821d91ba 0x185c48a85d08017 0xcac2e8401d814e 0x262c45d827d011a) (w 0x106463987c9134e 0x174c4ac80df18e2 0x256436b87410016 0xcae07e880485db)) (q (w 0xcb41d4c27501bd 0x2c4ac82ed11ce 0x25c05e82fc85db 0x25e39a884f00b6) (w 0x1c5c2df80f9111d 0x2cd400f80970fde 0x1f9c15b8d5d0c6e 0x21dc3cf8a3f1586)))) (q (q (q (w 0xdd453e887b10e2 0xbf634382590dc6 0x256417686d51369 0x12540238e6085db) (w 0x189c74740478d1e 0xbb43048ea7065b 0xfce351801c87b7 0xac427f8bd30651)) (q (w 0x1e5c42d87ab107a 0x8140fa888d110e 0x174c4428b0311e2 0x816347834d04b2) (w 0x1a206c541008d 0xbb40058983040a 0x2292102c3db0e82 0x108624a85411e96))) (q (q (w 0xcec35b8be50981 0x161c05385d10d36 0x217417a8421140a 0x210441e87ab0e5e) (w 0x1a1c12c8bd31086 0x166c085801c8843 0x285c1a6842113be 0x1d04176800b000e)) (q (w 0x42e10283db0da2 0xcb2102c6d513c1 0xbb4085832d86b6 0xc3c4c181748217) (w 0x2c3a0810b0002 0x3b54177410b85da 0xecc3d5883d0026 0x5f43d1888d110e)))))) (q (q (q (q (q (w 0xc8c026809f16ae 0x20b415b81f103ea 0x1f2c3cb8e1d08ce 0x233c12c80110fd6) (w 0x1b4408c80071396 0x164c1ad86830c12 0x4e08582ed0016 0x21644ad8d17083d)) (q (w 0x112c6458b891ee6 0x3e0c43b87e70f3e 0x37042e0887b1482 0x27e36f887114b6) (w 0x4e17680130016 0x5d62ea868d184d 0xf6e0fa842d149d 0x4e08586d70025))) (q (q (w 0x42a1d0c3a10d69 0x42c36b801302de 0x27e04f86088027 0x27c187818f0d01) (w 0xbb408580130dae 0x2fc447240138016 0x249c2758a0a813f 0x16d40a0891e8217)) (q (w 0x1a0c2258c27091e 0x24d4005810b0e82 0x4c28a80130cae 0x292a005c013043a) (w 0xa9c2a381111546 0x187c33781a68027 0x27346a98d4b087e 0x28fc40787af06f2)))) (q (q (q (w 0x135c1af410b8a82 0x26bc17b8583014e 0x16d406f89a3115a 0x504085887c8283) (w 0x268c45680691316 0x37c4d3801311ce 0x1d044d380131172 0x2fc124898a8217)) (q (w 0x28c408540bf8712 0x399405f839f00d2 0x1b94437887114b6 0x1a0c4d3895905a6) (w 0x1d0406f800b0832 0x444551838c80d3 0x343c2e780dc817f 0x125451f8ac31a22))) (q (q (w 0x37c4d18a0a8217 0x1a63a080690832 0x7e20a0c2910495 0x1b5c034418f8c4e) (w 0x2562034c29f12b2 0x4e20c89a70026 0x4c2e984491415 0x1a406f89a3115a)) (q (w 0x2b0c69b40138016 0x87636e8871147e 0x243422b81ef1acd 0x7be05385d10676) (w 0x4e3a08013053d 0x174c5eb86c1008d 0x66c146853e808f 0x8bc25b8653058e))))) (q (q (q (q (w 0x92e038859b08ba 0xcec4868a3d0f8d 0x7405385d10bd2 0x34d436e42ed8b0e) (w 0x256436b801285ef 0x18c412e85888027 0x343c1ba8a911a22 0x2b0c51f84950d1e)) (q (w 0x22b414f86e310e2 0x8b4579438981be 0x15ac63c898a8833 0x106606f85830832) (w 0x8b429e8cd10df5 0xa640fc80af0d86 0x296c2e884230056 0x1b7c63c88711316))) (q (q (w 0x10644d7868f01be 0xe244d389b50d1e 0x4c47389750e82 0x28ea20cc6d500d2) (w 0x1bec24e82550dde 0x325c6888bc71426 0x296c5618a3f0d1e 0x10644ac441f9f5e)) (q (w 0xe244d189b51416 0x4c47380df0e82 0xe26606823b00d2 0x205a0c7c379031d) (w 0x21c41d88a5b048e 0x1a400586e512b2 0x522034c0df0712 0x8ec034414984d2)))) (q (q (q (w 0xa7c1d488e680d3 0x303403480130e82 0x1a61e98c368027 0x2b42134c0070c11) (w 0xd8c05780850a7a 0x3e442a38167011a 0x28e44ab810b12be 0x21c45618a5b1eb2)) (q (w 0xa7e34182a70dbe 0xf1c0bcc2d302f1 0x3e4427e438984ce 0x260c1c4829e8753) (w 0xf4e1c4896e853f 0xe164cf83850339 0x139c33b8137149d 0x3d0c24a821d1f3a))) (q (q (w 0x38742a08871147e 0x1b8443d8a411aee 0x4d414c85d0826f 0x21a09ac36b011a) (w 0x21e4cf8c4f0802 0x4dc1028071026a 0x1ebc4b78267078e 0x273c46986e110de)) (q (w 0xa7c503898707a6 0x1c030413584d2 0x35214cc2a700ce 0xa644c1829f8712) (w 0xcc1dd81c087a7 0x8fc01b41c197ca 0x28ec4cf8423178a 0x229c07c81010352))))))) (q (q (q (q (q (q (w 0x139c2aa8677033a 0x125469b8d35170e 0x3540a081c1040a 0x1ee451f8ac31e86) (w 0xeec370886f10e2 0x234c01982990a82 0x4d41e9829f139e 0xd3c07f40378e82)) (q (w 0x239400a8377045a 0x1a0c10f810b11c2 0x21c452d88e9054e 0x31ac000830f0dc2) (w 0x23a418788e301de 0x3fe3a080011122 0x228c41c82971339 0x543318495172a))) (q (q (w 0x19c1de8683135a 0x406000830f054e 0x296c51c80f111c9 0x4370868310e2) (w 0xc3c27780ff0202 0xde3a08001006e 0x3112034c23900d1 0x3c62a386170b6a)) (q (w 0x309a080c3c70495 0x161c078810b8ba6 0xdc13487410d06 0x293c0fa874481e3) (w 0x1a143df8e1d1aee 0x125410e84e70cee 0x273c4388a3f1482 0xcc4c386e110f6)))) (q (q (q (w 0x21a09ac8d30aca 0x2784038827d0ad6 0x99c1e38627026a 0x21bc3d7811712de) (w 0xcc4c385870dc2 0x1d0413480f10aca 0x21e0058013006e 0x2382078c0ef0e81)) (q (w 0x260c18741178002 0x68c0e441358002 0x214c6d3824905ce 0xc4408d810d09da) (w 0xb4c0b48085073e 0x5041b180af026a 0x45c13383b10292 0x2c01b80f101fe))) (q (q (w 0x21c00987410002 0x71c0c98e40806f 0x2c6a043c0d7071a 0x35cc04780e104ba) (w 0xde437884251362 0x16d42e78087133a 0x125420681891abe 0x151c0888a4b13be)) (q (w 0x150436888cf0d1e 0x166c6d88d66810f 0x1abc5e0408f80e2 0xa3c291861f190e) (w 0xdcc15e82c704e6 0x394c7388e410156 0x1a3c52580eb011e 0x2ae038859b0da2))))) (q (q (q (q (w 0x22243f3814d1e91 0x7c423184231606 0x2114520883d0156 0x2204446888713be) (w 0x21c2e98b030d56 0x2a9c3688a05130a 0x4c00583550c12 0x195c0334087996e)) (q (w 0x21e00582a7010e 0x2ae5a0842b17a1 0x25ec45b8baf15ca 0x151c0888a4b020e) (w 0xd5428783c71306 0x2642075c68f0002 0x70437882610516 0xeec0a086e1168a))) (q (q (w 0x2c075810701aa 0x3c604380eb8026 0x8742b980d7133d 0x273c4698687149a) (w 0x2eb207fc6e310e2 0x3fc4f08a4b03e2 0x261c28783c70212 0xa5426a83ac81ff)) (q (w 0x12fc24a84b90b72 0x27840e086dc822f 0x3fc1dd8141022e 0x4c005808701e2) (w 0x31dc35f8ac4810f 0x1994199884c81e3 0x151c08880ff8336 0x3fa08bce410b0e)))) (q (q (q (w 0x118c50881f101e6 0x221c5208807107a 0x45c2e98b03111a 0x108c1aa8e410b0e) (w 0x3fc0a680f081ff 0x1a3c621806906aa 0x292a078c587092a 0xca207fc5470222)) (q (w 0x190c2318ef903ea 0x1abc2d884ad0846 0x18c47a4849b0d36 0x2114520883d0fce) (w 0x220444688871112 0x1a3c1aa8b031782 0x3fc08bc5d30c3e 0x3c44ef802f00e2))) (q (q (w 0x4c50b8609154e 0x161c005856500d2 0x1a63a08037010e 0x2eb45d7821d0449) (w 0x1f9c000868706aa 0x199418986e310ee 0x234c28783c70212 0x15940198987139e)) (q (w 0x35dc70e816a81e3 0x2b0c3f380ff0202 0x21dc1e380431482 0x1b84287887b10e2) (w 0x234c4c380f113c2 0xcc621806901d6 0x2c04385650b0e 0x1a601b87410026)))))) (q (q (q (q (q (w 0x314417882550465 0xbec41b84b3016a 0xcbc0eb87a30296 0x3cf429884e90fbe) (w 0x3ebc1a18b9f1b82 0x203c52087ab14b6 0x21bc43d88710f5e 0x23a447181df0dc2)) (q (w 0xc3c083868f1122 0x35c5c740878002 0x260c37888e5016e 0x13bc04383b1168a) (w 0xc3c00580ef11c2 0x1a43a080370002 0x2ac5d640878026 0x1a3c0008baf18d6))) (q (q (w 0xc3c44888e911c6 0x8c47240ab8002 0x41878247016b 0x2bc268806f022e) (w 0x38540a081491e3e 0x21c2c180ab0762 0x23840778107002a 0x2c01b8069061e)) (q (w 0x5600987410002 0x64405389d10ba1 0x32e201bc5b3032e 0x3252034c00104d2) (w 0xad438383ff006e 0x257a01bc3090712 0x131a043c6f7040a 0x2b942428f590d62)))) (q (q (q (w 0x28fc24a8f9d026e 0x21e43f488711586 0x166c1f940ab8dba 0x203c74080ab010e) (w 0x1a439e86dd10de 0x1d0400080151972 0x32e401b86d50026 0x4c3a080150002)) (q (w 0xde00a8f570016 0x1b5441080a31069 0x310c176852106da 0x5c00e85e90bba) (w 0x29c2e8833b17ca 0x2bac7cf40878b0e 0x7bc14683c7095a 0x21c13e856b015e))) (q (q (w 0x21143f386b30cea 0x1a6c2b2886f10ee 0xcec5f280170a4e 0x1b842c380a70ba2) (w 0x1a40008cb9006e 0x2c00a80130e82 0xdc36a80d4806f 0x4c3a080011972)) (q (w 0x5201bc00b002a 0x74c00940159956 0x182200ac015006e 0x1a600a80378dae) (w 0x52043c6d10969 0x31aa051c0690806 0x28c034895b1142 0x52051c96f0026))))) (q (q (q (q (w 0x28c33940ab8dae 0x9e4009800b0156 0x114416f40a3802a 0x2d82075c1bf0dae) (w 0x3ac1008d2112b6 0x1b8436b887b0e62 0x112c2418a0a81d7 0x3d640bd8bf481df)) (q (w 0x1bbc5818e051586 0x3c63478a5b0dfa 0x1a407586d70975 0x3ae05180150026) (w 0x2ae07580ab12dd 0xfc4042822d0551 0x255c05b8f910752 0x1a044388a5b1472))) (q (q (w 0x1b5c34181bf12aa 0x21c2055c0ab002a 0x542a6868101e2 0x2ae00a86d70156) (w 0x97c359823d0d49 0x1e2c42a84c50986 0x13a401480ef0c76 0x112c5ab864516a6)) (q (w 0x22844ad868310b2 0x2b0c398886f108a 0x17046e088770fce 0x2e7418c887114b6) (w 0x1a0443d8a4108ce 0x2eb436b82a70402 0x5400580ab0402 0x3ae400980690146)))) (q (q (q (w 0x2e00a86d3002a 0x1e368800711e9 0x160c16c40138c12 0x1f8c26084cc802b) (w 0x168c02c84950b1a 0x2814467815113be 0x28e132836680d3 0x91431187f30cdd)) (q (w 0x1b2c5de8e750f6a 0x12fc3138541025e 0x281403488cf1396 0x1a649a800b0a2e) (w 0x185c29385b50679 0x640c340ab802e 0xa8406d87b100ea 0x2c40a885b50c26))) (q (q (w 0x68c27683108033 0xce40e4810d0706 0x10cc04284290032 0x145c2118293084e) (w 0x2c051851d1aaa 0x145c4ef80ab0ba2 0x26741bc88cf1396 0x4c005851d0146)) (q (w 0x18243688935142e 0xde43788069002a 0x147450b80a3133a 0x4c00586090da2) (w 0x1b4409089848033 0x2c6aa80190c12 0x2c28b84d88033 0x2c28b8a5c80d3)))))))) (q (q (q (q (q (q (q (w 0xd9401d4075837e 0x1b5c034807507b2 0xee00585171aaa 0x6600580190206) (w 0x9bc32580d1029d 0xe3421480bb08f2 0xb2428b81110786 0x1d1c1a882b680d3)) (q (w 0x233c4e589df00b2 0x2ae50b868f04b2 0x1cbc33781a71905 0x210440781b9087e) (w 0x2ee1bc85411072 0x154c3378e9f1021 0x207c396812c81a3 0x2f2405c85bd0ed6))) (q (q (w 0x18dc59a849b01a2 0x10bc21880bb0b5e 0xfc4ce86f10486 0x233c4e5845b1b02) (w 0x4bc50b868f04b2 0x5428e8a050a82 0x1a447a80ab097e 0x182428e86d1126a)) (q (w 0x6600c800b071e 0x2ae18e83c51309 0x6430482c90242 0x248200cc0370016) (w 0x40c4c340b98206 0x34613282e88177 0x85c38e80f90721 0x6e4218886d085e)))) (q (q (q (w 0xa6c729812281d7 0x3ac4c286710c9e 0x12541f089df0846 0x9b42d786370936) (w 0x1eac403883d00f2 0x223444387b90ef6 0x1bc43808add1102 0xf0c5ef80d1133a)) (q (w 0x23d412c868f046a 0x272c005845b000e 0x277a03cc5d3119e 0x20f45028a11002a) (w 0x39743808887100e 0x1bc44fe80fd0ba6 0x3ae63f847a802b 0xfc4ce8e970029))) (q (q (w 0x27f430480790016 0x641ef8935142e 0x4bc0068c02802b 0x5601b8014801b) (w 0xfba00cc2570241 0x28dc585403787ee 0x1c4c4ab896706f2 0x2b0c7ac886f0f5e)) (q (w 0x1e634186df10e2 0x1e42da858706bd 0x11fc1ec89651cca 0x109c14084330162) (w 0x1b6c21182650526 0x1b7c4388d550a2e 0x19203cc683071e 0x1e423d8065867e))))) (q (q (q (q (w 0x1b7c34188770fce 0x5448f8d550a2e 0x1e6005838f0076 0x10a4077c3c3013d) (w 0x3c601f82930866 0x355407880ef0661 0x540058079007e 0x1d0471e895680f3)) (q (w 0x994077c6df10e2 0xd042b540f18016 0xcc41ec823508f6 0xe3c36d80ef01a6) (w 0x5403c800b01e2 0xefc26086bc80f3 0xcc41ec82350b26 0x28e44ab826501a6))) (q (q (w 0x21c443b8a5b0fce 0xe3c36d86df0d06 0x1e400a800b01df 0x2a404f4079923e) (w 0x540058079007e 0xc3c054896e80f3 0x164c0a28616813f 0x27a07cc9ff01e3)) (q (w 0xa1203cc00b00f2 0x994347838f00d2 0x31e4472409f8016 0x2c3478265013e) (w 0x217459e8a0c813f 0x9646388e110b6a 0x2c3a088cd12be 0xe3c03480750d1e)))) (q (q (q (w 0x25a034c00b002a 0x1fbc15b8d5d0e26 0x16f442e879f1586 0x31c4708887b10e2) (w 0x2e5c12c868f0dbe 0x2384164847b067e 0x96434788ef119a 0x1a413c88e90a2e)) (q (w 0x1e400a800b013e 0x9642e98c7080d3 0x1e400a806919d6 0x3445f8892280d3) (w 0x1a446e8235123e 0x3e2034c0150016 0x1a1c2f383870886 0x2c00a82350db6))) (q (q (w 0x234c17e89fe80eb 0xd441878075139e 0x54034893700f2 0xc3c005823501e2) (w 0x40c4aa406980d2 0x11ea03ac00b0152 0x238203cc5171aaa 0x2c03a88e30032)) (q (w 0x36645a2407580d2 0x2c1328251012f 0x1b204fc01500d2 0x27c34783510fd6) (w 0x1a400580b900ea 0x1a600580690176 0x99401d8e550189 0x1a0c0058427046e)))))) (q (q (q (q (q (w 0x14242ed89948077 0x1b611b80170c2e 0x264402c800d1889 0x1b42be858f1332) (w 0xec51c82750a3a 0x21ec438873114b6 0x99434181510dbe 0x1c2c04b800b084e)) (q (w 0x54034800b04ca 0x16c46608876801b 0x2c03c833f0dca 0xcfc26b80ea8077) (w 0x16c434d86b50df2 0x3bc43b82570fce 0x25a036c6830dbe 0x9d43a0806d007e))) (q (q (w 0x1a4005800d0076 0x3aa006c683002a 0x28e44ab80d30816 0x21dc52d87e700ca) (w 0x94400c86e510e2 0x540058683001a 0x11ec12b83d8801b 0xb8c63f403b88fa)) (q (w 0x31e4491403b8076 0x1b6005868304ca 0x19401d8a391245 0x21c443b8a5b0fce) (w 0x1a0c0a886db0dbe 0x34005806d0206 0x11aa006c069002a 0x2634454897302e2)))) (q (q (q (w 0xd4422d826504a2 0x1a3c70888871472 0x2174375869b0b62 0x1a400a800b1c22) (w 0xfc491403b801a 0x1b7c4388a5b1472 0x3401d800b0d1e 0x12ac4ff400d802a)) (q (w 0xe5c12d88b3024a 0x1ebc51f8ac3030e 0x7e44378871140e 0x267c05883790dc6) (w 0x273c2118265084e 0x24dc00589870ba2 0x40c0348015001a 0xf342a2400d8016))) (q (q (w 0xee2148608802b 0x101a01fc2931592 0x46461881c51532 0x284465089fd15fa) (w 0x1c044438807107a 0x3cc74b85b50386 0xa042c386650c2a 0xf34132899d0de2)) (q (w 0xa4c564864100d6 0xf7c213827d13be 0x2a034c00b001a 0x1a3c12b403f807e) (w 0xfc2e986090dce 0x164c4fe8541092a 0x277c0348a05002a 0x23d41e6864104fa))))) (q (q (q (q (w 0x2b2415383df00ce 0x109c11b800d0526 0x2c132899d0de2 0x1a61e08608807f) (w 0xf8c1678f1307c1 0x1c0440388810f72 0x1bc407e85d3058a 0x95c254868f06f2)) (q (w 0x1a4156803b0c12 0xf7c25a88cf1396 0xfc058899d054e 0x99414984271592) (w 0x1744006800b0846 0x11dc111853e8077 0x1a3c142403f88f2 0x8dc2c9801480d3))) (q (q (w 0x42c28e80b500db 0x7e44cc40758d1e 0x2d1436186f11b32 0x1d615681c500ea) (w 0xc4203cc527062d 0x36c17382bb0d2e 0x1f9c03c80850c32 0x2b2434186df10ee)) (q (w 0x109c6aa82ad046e 0x2c006803b0526 0x1a61e0806880f3 0x2b2403484290e15) (w 0xa4c132803b00f2 0x1c2a03cc00b001a 0x95c38540978782 0x222204bc097055a)))) (q (q (q (w 0x16d429387030696 0x3204fc615002e 0x109c132803b012e 0x1a403a40978016) (w 0x195402388ec80eb 0x161c2c1857d0a3a 0xab40e28075013e 0x108c01d800d00d2)) (q (w 0x109c11b825104ca 0x1e404b868f0016 0xf044b7403b8ba2 0x11e01d800b001a) (w 0xa4c564842912dd 0x1d601d896e80d3 0x186401885130125 0xb1a018c2370c02))) (q (q (w 0x6bc12782bd0af2 0xbdc0538ccb0b4a 0x281c4e788d30d0e 0x27844ff80310a76) (w 0xc3c035808f00da 0x8dc2118a0703f2 0x261c132899f06f2 0x1a465b82931592)) (q (w 0x1b621382ad04ae 0x1ec42da850113fd 0x93430b86d713c2 0x234c035858704fa) (w 0x95c11b8987139e 0x111433c8c1680f3 0x1b6c4e788d313c2 0x1a4c47b89ff01fa))))))) (q (q (q (q (q (q (w 0x4a425589ff07ca 0x1ebc51f8397024a 0x23dc371886f10e2 0x1d412b806d00f2) (w 0x267c156837900d2 0x261c2118265084e 0x2c006803b196e 0x2c08185d1008e)) (q (w 0x2c1e18608801b 0x1b5436683d88077 0x72a01dc00d0076 0xe54139891f0df2) (w 0x1b8c1bc886f0f5e 0x29c34d80478972 0x334382830c80d3 0x161c053801d002e))) (q (q (w 0x9f4333895500d2 0x109c132842312ae 0x1b6c234846f08e2 0x2c1e1800d0076) (w 0x1a66c0837c803b 0x1b630c8f210d31 0x6b434d804712ad 0xf0c132842300d2)) (q (w 0xec36d8667003a 0x2c213827d0972 0x7600583c312aa 0x12442c389bd1929) (w 0x11c41e1801d008f 0xf6200ec00d0016 0xec36d801d0daa 0x2c08185d1001a)))) (q (q (q (w 0x18543538618803b 0x1a61e086a28077 0xf3c21384710076 0xee2e886d3079a) (w 0x1d60e48ce30671 0x1d434486950c11 0x19d42c180cd0012 0x1a438386150c32)) (q (w 0xa4c213828108e2 0x1b4c01d85d104ca 0xf3465c83c10826 0x26006800b003a) (w 0xee4aa844712cd 0x741e086a30019 0xec4ab401d8016 0x1b438340698c12))) (q (q (w 0x340048471003a 0x1742004c5d10016 0x26005800908d2 0xbf200ec2b50c31) (w 0x1d0448f895b1142 0x1b60058341067e 0x5c2c186870d51 0x1b4c304806d0076)) (q (w 0xd044ab82510846 0x2423f80d9003a 0x341328427046e 0xfc2d840178016) (w 0x7436a8016803b 0x5e004800d0016 0x5c01dc40f0c11 0xbf201fc00b001a))))) (q (q (q (q (w 0x1d044ad88a106a2 0x247c20782d70826 0x23f2036c6d3081e 0x247c4ad89550e32) (w 0x21bc43d87af0f3e 0x2c401f806d0dc6 0x104c2118251084e 0x5c1fe840f12ae)) (q (w 0x5e2e8800d0016 0x7615684270039 0x8d400a86130061 0x3b46fa403f9692) (w 0x32542d9819f1162 0x13ec01f80310a76 0x2d2400282d7046a 0x103c21382931972))) (q (q (w 0x340048017003a 0x7420780470016 0x2400b8cb9046a 0xc62e8800d0016) (w 0x257a01dc03b0039 0x22843a0821d0d26 0x109c01d806912b6 0xff416b840f0846)) (q (w 0x174400e84130d0e 0x2400b81030062 0x34369800b001a 0x2e01386088013) (w 0x12ba006c00912b2 0xf417a4017980a 0x20b415b87ab0646 0x1e5c44681fd0a56)))) (q (q (q (w 0x2c0c44284dd17b6 0x1a1c2e287eb0022 0x78c68c401184b2 0xc9440f855f0c1a) (w 0x3943df873703a2 0xee46f082210d6a 0x1f9c7b98b771426 0x28fc52d8faf1066)) (q (w 0x21c443c88770f3e 0x1a0c00386e510f6 0xd6c2e280110092 0x441968a168023) (w 0x7600b86d10e82 0xe400d81931029 0x123c0b38c99010a 0x344404683770492))) (q (q (w 0x21c40888183049e 0x1b842458c6b021e 0x248449a851b0b8a 0x47c49b868311ba) (w 0x1d0400e89271132 0x2400680170da2 0x7600b8008801b 0x182400886d1142d)) (q (w 0xc600e87410012 0x1602008c011004d 0x93c71982410c9a 0xdac1d140398766) (w 0x19ac21b403b816e 0x2cd41bf86591dd2 0x1c5c503827304a6 0x37443a28b81074a)))))) (q (q (q (q (q (w 0x2e340b2842308ce 0x232401d899f1a62 0x5e42e3820904da 0x1e7c520886f0072) (w 0x21c45618a3f10f6 0x234c37288791066 0x2e6a01cc3b3139e 0xd3412c82b104e6)) (q (w 0x4435683b30072 0x1b9443d8a410f3e 0x1d040048031004e 0x6d2018c00d003a) (w 0x1dcc4914039816e 0x1a3c46a40398072 0x19c01380398072 0xc449b88dd0cae))) (q (q (w 0x3400e87410012 0xc634d86ea801b 0xee0578c9901b5 0xf61a6868f02ad) (w 0xdac1bb80ad0349 0xf40088012807f 0x340f887410012 0x33dc50b4011803a)) (q (w 0x74008800b0da2 0x1822008c00d0012 0x2c004403d8272 0x11e01e89368017) (w 0x2c4698889715c9 0x296c491803f0432 0x21ec43887731482 0x1b4449a848b0dc2)))) (q (q (q (w 0x7c43a08921008e 0x2449b8899124e 0xf4004403f924a 0xe4033403d926e) (w 0x237401f803d0da2 0x1d040068011126e 0x4c4425400d8012 0x219c02f84f10902)) (q (w 0x2c4042801b0326 0x21ec52081670752 0x1fac7c8824914b6 0x44c30486df10e2) (w 0xf6c215862c8023 0x5d46e885c1163a 0x17344aa8d311426 0x21ec520886f0f5e))) (q (q (w 0x182436f887114b6 0x1fac10c80108073 0xe430486df10e2 0x255422889568023) (w 0xe400888e08073 0x4630486db07aa 0xfc404881971929 0x44c05b8f910432)) (q (w 0x6cc01080c68073 0xd1c40f81db1182 0x284c2338dd11c86 0x17341048d310b82) (w 0xe402789568043 0x29043bd8a5b0042 0x2854372887b10e2 0x24304895b1142))))) (q (q (q (q (w 0x34004801111c2 0x3ae400686d7003a 0x3436b891f001a 0x18845f5818a801b) (w 0x2f1c31b86330b92 0x3784561887b0e62 0x46372887114b6 0x1844509844d1b8d)) (q (w 0xe8468c40219bc2 0x1b9443b87e706b6 0x241ee8683041e 0x2a8201cc00d003a) (w 0x26d401ec96f0002 0x349a01cc039001a 0x65201fc05919ae 0x50a006c00d0072))) (q (q (w 0x8ec00640398432 0x291c2fb8bfe808f 0xadc15983490512 0x28ec3c8873500b6) (w 0x3ab459a80030e2e 0x20cc494887b0f3e 0x126c6708b8510f2 0x171c13688c90416)) (q (w 0x1b944388a3f1586 0x9dc68b83948007 0x1504244833706f6 0x1e7c437880f0f5e) (w 0x1b9443b87e710f6 0x7745ff404f8936 0x32a02dc5c703ee 0x20402d871b0692)))) (q (q (q (w 0x1dec10e8d110936 0x9b4464887b0f3e 0x24a44388ac3147e 0x171c37288791066) (w 0x7845f1405b8e7e 0x1c7439a805b0c5e 0x3a02dc2530e2e 0x2c023400f816e)) (q (w 0xfa400686d50a9a 0x1b54013400b801a 0x11e2968316801b 0x7ec02fc12b0d79) (w 0x794010852b041a 0x371c5e38a130052 0xe2014c6831bc2 0x25e201ccf910226))) (q (q (w 0x23543a040678bc2 0xb0c2f08c9480d3 0x19cc09989570072 0xe61c4895b1142) (w 0xe4036c5cd1889 0x4e201cc68300d2 0x2c009803904f2 0x285a01cc01d0012)) (q (w 0x1d6003803900c2 0xdc415c8363057d 0x2d8c2dd85f9027a 0xe1429b89870066) (w 0x5b4544861113c2 0x21e44228a411066 0x234c36e886f10f6 0x171c10486db139e))))))))) (q (q (q (q (q (q (q (q (w 0x9c1e3826702f2 0x23dc0058075003a 0x3ae43a080090072 0x1bc53940278072) (w 0x11c4af801108ba 0x2c22019c95b0d06 0xcc71f82a5049e 0x544005800907ae)) (q (w 0x117416040338db6 0x2644af8011052a 0xd8c01983fb008e 0x3e440b383a9011a) (w 0x1f9c51c89570492 0x21c443b8ac314b6 0x13e436b868112b6 0x83c005868307ba))) (q (q (w 0x2401380010e82 0x9c00e803d003a 0x355c2fc8b28803b 0xce11d801c804f) (w 0x288c45783611539 0x34442e180dc8073 0x28fc24a81e11586 0x240068012807b)) (q (w 0x74369801d0066 0x3400083e8801b 0xfb2006c033003a 0x30c1fa40138a5a) (w 0x2546038193111a 0x761c6824f1926 0x5fc0f880770035 0x1bc44d88b250f52)))) (q (q (q (w 0xde43688a170b8a 0x98c00e899d084a 0x241c6824f04d6 0x4443a083550d0e) (w 0x182400582a70796 0xa1a00dc00d01be 0xe2c1ce878f0c3e 0xb3453181250e36)) (q (w 0xf8c0be81730596 0x7c410881fd00e2 0x2c944ef87af0f72 0x1243788881110e) (w 0x285c4678a390b8a 0x267421283790da2 0xf2c088801b01ae 0x1a1c004800b054e))) (q (q (w 0x182406f800d06aa 0x1b4447a401b8e82 0x1d04000801b003b 0x182436b860901be) (w 0x2c1538609010e 0xfd401582dc8003 0x3904131819307e2 0xa9c1e58111071a)) (q (w 0xae06a850e8037 0x281a019c68700d1 0x16bc31b822f06b2 0xe34127826b027e) (w 0x1a1c50e899f01ae 0x273c46983c70222 0x2904437880f0f5e 0x27844388ac310f6))))) (q (q (q (q (w 0x1b7443b87e711d6 0x2cdc14a858080df 0x10e1e3824f0086 0x261c021831f16c5) (w 0x1f9c47589e100de 0x1b7443888771586 0x44434387410066 0x5c01586d70056)) (q (w 0x24000800d0016 0x171420f8aac8017 0x1b5c4d188ad0e82 0x344da88e712b2) (w 0x5e00580010012 0x1a2015c97d11c1 0xae01586870dae 0x5c015897d11ed))) (q (q (w 0x400680090016 0x2005ccab0003 0x1b5400580090946 0x436a89590002) (w 0x2e457815e8003 0x1cd43a2805d0fe1 0x27c400bc00b1bd6 0x10446b4402b9446)) (q (w 0x5e22080168067 0x340048bab0c11 0x1a636a80438002 0x1b4450b8a951ac5) (w 0x1a402180010412 0x341aa80090d0e 0x45d5800c8087 0xe6a021c0090086)))) (q (q (q (w 0xbd41798125062a 0x7c410381ab02e6 0x17fc05e860a80d3 0x1be39a882300ba) (w 0x331203ac68f11a1 0x73443f40778cda 0x287c1ab80770342 0x2b0c41987e70c62)) (q (w 0x9544228731147e 0x21ec438887910ee 0x80c36f8ead10de 0x2c6a03bc61f0d0e) (w 0x9c31980690b76 0x26d2034c0f30b8e 0x34004823b00ea 0x602180df0002))) (q (q (w 0x32fc31882eb0149 0x2034404877b1486 0x3630f8e67092a 0x106a021c12502b5) (w 0xf3416b8479053a 0x93c36c4079844e 0xb2400d80bf133a 0x2bdc22d8a170c12)) (q (w 0x10e200dc079054e 0x30244b240878226 0x93c756408d92de 0x24e164808f817e) (w 0x1e400d8087011a 0xa9c22d82270d0e 0xcd42d8401b879a 0x27344ce8265006e)))))) (q (q (q (q (q (w 0x95436b89fd0cda 0x211441e8b370c62 0x285c5cc8881110e 0x272c4678609191e) (w 0x2bdc5a4861f130a 0x1a1c00480010036 0x126c7398a3a810f 0x34442ca866d1192)) (q (w 0x95412e8845147e 0x3ab44378871150e 0x1a1c30f85c70dbe 0x2592046c95b1142) (w 0x25541bc808d0da6 0x6c00289571692 0x23600480870002 0x565a482310029))) (q (q (w 0x23404ac07512dd 0x2404380010036 0x17dc258830a811b 0x1f743a28bff004e) (w 0x232424d89290e2e 0x28fc68888331446 0x273c4c3880f108a 0x21e412a825d11a6)) (q (w 0x3ab403a886f10e2 0x1a1c30f85c70dbe 0x12fc5a4851d004f 0x400d808d0daa) (w 0x23436b80870012 0x21e16b84788037 0x23600d868703d9 0x1a6c01a40978daa)))) (q (q (q (w 0x217451c86eb133a 0x285c71f883d110e 0x6c49a8259012e 0x1a1c000808d0da2) (w 0x422d808e8133 0x23428d80990d0e 0x25c49b80750036 0x29f400480990036)) (q (w 0x260200dc6870132 0x25ec4c386cf0092 0x1ac0aa408d896a 0x93c35e833f058e) (w 0x3ab43f3891f06fa 0x1b8c296887705f2 0x2434380a112be 0x182436d801b0002))) (q (q (w 0x277a04bc6d500d7 0xa7423f40998da2 0xf0c11382c908f2 0x1f44678764813f) (w 0xb9434e84870f72 0x2224367825504ba 0x2f0c6b888651102 0x2e642e6851d1c9a)) (q (w 0x27c64980490de2 0x187c3e7899d06f2 0x23404c852d0d0e 0x6c03580971692) (w 0x1ac1c980090002 0x23636b89d880fb 0x24e000845b0125 0x6c04980270119))))) (q (q (q (q (w 0x45a4809700d6 0x9e004807d0d0e 0x23622d82c9017d 0x1d44ff843b140d) (w 0xafc1398e63011a 0x1f9c5ca86bd067e 0x21dc12788451586 0x14b4756886f10e2)) (q (w 0x2434380270dba 0x1ac1e1801b0096 0x1f436d80970002 0x1a3c03a808e804f) (w 0x1f401389370a36 0x1ac000845b0012 0x21740284027812e 0x277c50b8d6f107a))) (q (q (w 0x25c01386d105f2 0x6e004801b00d6 0x1b4c3a08b950055 0x2cdc1ab822904aa) (w 0x1cc456187e70d0e 0x21ec4388877108a 0x17f44aa86e310de 0x22844ad88e1123e)) (q (w 0x1c5c03740278c3e 0x6c01380088097 0x182417c80010c12 0x187c024802a804f) (w 0x5842e481cc8057 0x79c3a240518042 0x386c658406b8f86 0x13425f84c30142)))) (q (q (q (w 0x7ec3f88ac900a2 0x27c4015806b039e 0x1b6c000845b1446 0x14630f86310012) (w 0x1f9c1ab821512aa 0x1cc45618a5b1066 0x255c48f87af108a 0x21ec438887910ee)) (q (w 0x96412a825d10de 0x1d43408023049e 0x23844b7868f18a2 0x182401388a112b6) (w 0x9e00d80010012 0x8ac213406b8daa 0xb2403ec47708fe 0x26741328198811b))) (q (q (w 0x109c10d8478811f 0xf04046836f1592 0x24e1c9808d8592 0x1c5c4d881810e89) (w 0x288c0d8835708aa 0x1dec3f3825504ba 0x22344448e4d108a 0x173437883791102)) (q (w 0x233c50b84b51732 0x80c343861f1396 0x23c049801d0da2 0x3604055401d8726) (w 0x1ac00e82c90242 0x24000801b004e 0x324c52c8b98811f 0x9c035801d011e))))))) (q (q (q (q (q (q (w 0x7600480010036 0xca047c5c5083d 0x147c2a58a23115e 0x3cac4ff857313c2) (w 0x2fe41ab80f30166 0x97442287310fce 0x21c443b824f04aa 0x1b7c756886f10f6)) (q (w 0x23dc4e789370782 0xb24343861f11a6 0x26646a8872812f 0x1ebc01580510991) (w 0x20cc52d887b0e62 0x21bc422804110f2 0x21c45618f590c3e 0xae00480990dbe))) (q (q (w 0xc740598215132d 0xb241e08bf911aa 0x26646a84c880a3 0x1f9c1ab802b00a2) (w 0x21dc127825504ba 0x25c36f8c510046 0x6c013806b0d0e 0x8e004801d0002)) (q (w 0x273c03b800d1541 0x8c03688d311ee 0x1ac013801b0012 0x3600e82f9003a) (w 0x6e1e683d11269 0x56044801502a9 0x76213821b010d 0x1832011c4d30069)))) (q (q (q (w 0xe5c0ea855303c6 0x2e22080330016 0xd1419283271d45 0x18cc45986230016) (w 0xd5c71583750c6e 0x12244b3400b8d0e 0xc9434f86530606 0xc6c1a2852b0d36)) (q (w 0x22844af845d002e 0x1a1c1ab891f12b6 0x2c12a825d008e 0x28fc56188330fce) (w 0x21dc3d7880f0e62 0x21bc43d887110f2 0x40c47089550dc2 0x256c450891f00f2))) (q (q (w 0x5e36987410d0e 0x1b141d683371f3d 0xfe46a7852b04e6 0x20b46ae86330d36) (w 0x2b0c3c286e906ae 0x21c442e880f0f3e 0x1b94708886f10f6 0x964343895b1142)) (q (w 0x1d0400b8ac712be 0x3400080090da6 0x19423a40178c12 0x13944ab826505b6) (w 0x21c443b8a5b0fce 0x1a3c113837d0dbe 0x2f1c3038010804f 0xae37288711586))))) (q (q (q (q (w 0x1efc0fd831b0e89 0x16bc008802b086a 0x296c6f08ac3118e 0x1a3c43b87e706ae) (w 0xce3728871011e 0x112c6e08e4303c9 0x296c6f0803304ba 0x1b94438808f0d1e)) (q (w 0x13944ab82650026 0x21c443b8a5b0fce 0x228401388e10dca 0x25bc000868f12b6) (w 0x9e0048609002e 0x17143c2846b0979 0x1a3c7088c7110ba 0x25bc013803384b2))) (q (q (w 0x18240068009002e 0x1a412a8488802f 0x259c2a08c41087e 0x123c24e849b0f42) (w 0x22842e388c91a22 0x28fc407837912b6 0x9e4af80711586 0x9c4b285970029)) (q (w 0x2d244aa868712be 0x1f9c023800512ae 0x21e443b87ab1066 0x1b7c437887b10e2) (w 0x16343891f06fa 0x58c2938f9f1265 0x3f45d98a7b1a22 0x1cc443882030b8e)))) (q (q (q (w 0x1b9443c883310f6 0x4bc2bf8966802b 0x188c38b4027824a 0x3d402e81a10e6a) (w 0x1cc45b6816101f6 0x1b944388ac310f6 0x9441da83aa80a3 0x144092802712aa)) (q (w 0x257c22e801512ca 0x1f9c50f8357008e 0x80c43c88771066 0x1a1c00288e10dca) (w 0x182400680010012 0x247c00b895b1142 0x5c3048009012a 0xc34481ba800b))) (q (q (w 0x11ac438854d0b8e 0x1a6c08a89550dc2 0x1a1c708885d0f0a 0x1412c895b1142) (w 0x5c30480010012 0x200ac6d5000b 0xf8200bc0050126 0x3d0c21f8337085e)) (q (w 0x277c01785411252 0x14006854d0092 0x1bc42e688cf1396 0x220440787b906f2) (w 0x222c4198887100e 0x267425480091732 0x1b443e784b5142e 0x140008393002a)))))) (q (q (q (q (q (w 0x10c26d402f802e 0x281424784b70cc2 0x2bec517855d0a4e 0x277c10185cd01fa) (w 0x20cc22e84a91ca2 0x222c4ef8731100e 0x2e64728888d110e 0x1a1c3688a1711ea)) (q (w 0x2400b802f0726 0x5e00a8005001a 0x12017c251114d 0x2fe2021c001011a) (w 0x267c034824f08ca 0x1c422e88d30782 0x98c20b404793c2 0x99401b83f717f2))) (q (q (w 0x281c2b88c41008e 0x127424d89290f42 0x20cc46489e1091e 0x28fc56185011a22) (w 0x21e43d7880f0f56 0x1b74437887b10e2 0x273c46986870b8e 0x1d4550802f130e)) (q (w 0x1400b80150012 0x11e0218001001a 0x58c12a825d0095 0x23240058cdf115e) (w 0x80c2e380fd0ec2 0x21ec398886f0f5e 0x20cc4388ac3147e 0x1b8443b87e710f2)))) (q (q (q (w 0x4bc2bf8a068017 0x2c4ff8051024a 0x287c4e788d3097e 0xd5c10188791066) (w 0x1a1c37088770fce 0x27845478aa08017 0xbc47b89870016 0x14004804700ea)) (q (w 0x5c0218001001a 0x1a3c04c400b802a 0x140058015126e 0x1cea005c0170012) (w 0xb2c03f86a50fee 0x1eac41e82ef0e26 0x3a0c44688870c42 0x267437884e5121e))) (q (q (w 0x1bac018852b006a 0x23c442d8c2b06ae 0x34000851d0b8a 0xd443438259000a) (w 0x1b5c0048c930016 0x33147cc4017800a 0x21443ed8737093e 0xc8403d86c50d4a)) (q (w 0xbd43198ce10c6e 0x1eac41e86eb05de 0x14b4299852b0e5e 0x2234443879710b6) (w 0x2e643f58bc113f6 0x2464980170b9a 0xd443438259001a 0x196c6e740178016))))) (q (q (q (q (w 0x1f9c13982b70062 0x21ec43b8e230f3e 0xf0c11381110dc2 0x964002800d0002) (w 0xbe00b800b06a2 0x9cc01886b9140d 0x38ac711885d1526 0x23dc4c386e11c22)) (q (w 0x96446989cf13fe 0xc625f83510d0e 0x54018838f089d 0x5c005800d005e) (w 0x2a8456389e0805f 0x24005802f0daa 0xbe00286d7000a 0x1a1c12c81510005))) (q (q (w 0x1b92001c9cf11a6 0xc47b80fd083a 0x1a1c00a89ff0b8e 0xbc00480170016) (w 0xc36b80048007 0x2400b800b0066 0x1e448f4003801a 0x2143f240058002)) (q (w 0x29c2e88335084e 0x21c4561861f1aaa 0xc48f83690dc6 0x63c4b3400b8002) (w 0xb844af8957092e 0xffc4708c95007a 0x355438386751eb2 0x255437188711586)))) (q (q (q (w 0xa8c2f18c94801b 0x2594081800d002b 0xc00480050016 0xd44ab40058002) (w 0x437c85610d36 0xf2400289550017 0x11ca006c0010006 0x1c1c19c8085060a)) (q (w 0x149c01d40179aaa 0xa4c0de86b30866 0x17442d9869b09ae 0x3cc64a868b014e) (w 0x1c1c00b867507fe 0x411380031aaa 0x21c45618a3f002a 0x259436f88770fce))) (q (q (w 0x74219400d801a 0x566aa807d0682 0x3400a810307b1 0xc0008005054e) (w 0x2e9421340058db6 0x144b7400d8846 0x15c48f40058c12 0x11b200ac0010006)) (q (w 0x257c02789671f3e 0x22845c28ce10416 0x2324561826d12b6 0x171c4948871147e) (w 0x16c4b288791066 0x2b0c13688c90016 0x171c3718871147e 0x22844ad896512aa)))))))) (w 0x5441e48609002a 0xc00080050012 0x17 0x0)))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,192),(1,45),(2,116560313155612),(3,99513855737880),(4,96),(5,1139527266038128764),(6,6288024879717190201355301552332804),(7,986391685038006300),(8,20771641873125720402388376912658694169),(9,1657429123725533257),(12,106115154485292),(13,869296443176714280),(16,517288355505356591360459169331264799113220),(17,111228296703545631803965548),(19,64382716296300646503751703),(20,2329668624930986936037745067981825340439544456405240193030),(21,20771641873125720402428912609853210649),(22,343039854211750319701560014862951997866012),(27,869299194237984938),(28,151404397634729769715102506426318320856654219799844136782353530886),(31,6004286546533622527253508587257881),(32,196819494387719),(34,9297974257051346149416),(36,68725986992201),(41,421961102228575351327588666221937813430276),(42,10330613570575056158737),(47,7464194153373178131866360851070982),(48,2039988),(49,61964864639088881522802821),(51,9150580473189266030620),(55,4371425192603382470528399758525478740399562756),(57,900812294115631236),(62,869298094524989468),(65,4464548955138304581657),(66,79724055724060),(69,77524495597596),(72,64382863906313925277614108),(77,7464199113595816019699263619710982),(81,869297544566767644),(82,10478187529762070798348),(87,11678236816),(89,117110136283164),(96,3925393959066943207005661994565780917119516678),(115,37728936114918501432308094380131968249271542816791),(116,13910493408418811215918),(129,1581239),(134,99515802738716),(136,99516071190556),(137,117108257234972),(141,99515802624028),(142,117107988668444),(157,7121289991996974661660),(172,20106541040448162773566009369855991814),(183,14295662716),(188,6789217060827890548764),(194,815242252062228524),(195,6287710403957583072697317876432900),(198,869297544567660588),(214,130857454583910),(219,381132369179675190822198768484728690507780),(227,8117414157133414563868),(236,94905178111042243969409047),(242,32039855012065095822385156),(244,37782510914135971355328529),(249,10330424396301230874644),(255,10330361344806667583505),(265,8389599268),(269,106113677910044),(275,106113677860892),(276,1603347995045978117),(277,106113677795356),(292,102815276302364),(296,12953575607),(299,106115557138476),(306,12953575611),(307,99517145063468),(310,107606942146050016757915653),(312,106398385283835412284178462),(314,563016479579283481),(317,111231506067669249169719313),(319,6899893016721308876828),(327,92919941062758),(329,12953575583),(341,6288240240178592523154040880807956),(362,911156512567707811502752866308),(383,10330604540836215726088),(384,97317853175852),(387,3914970575181272789438627425878060),(397,202317387923503),(398,869295895366516764),(405,4612231004565539102745),(410,16040419431),(412,8117414157133011845148),(416,106114751537196),(425,7121289990348781912108),(432,158471136067117589551607054342),(436,106114751733804),(443,842272645784633372),(457,99517077585960),(468,102814001233948),(476,14020088513050138386517),(499,63145551179439412998107056495407636486),(502,202322891079760),(514,7121258456904314716204),(516,66497856775233633371127836),(522,118210989703191),(531,12953575568),(537,106114751643692),(538,1711436586065600589),(543,1860045475479511090),(544,163424709612943488351884935172),(556,4471702353152771740646971525840581986887974916),(559,7121289990348714803344),(560,4464296731016566087685),(592,869294245227429932),(594,1657393388859236400),(596,136351589531732),(613,65289853454955023696666717),(623,58337681405931213911490604),(654,14228562004),(663,12101501001654058754056),(676,1540282755446136851),(688,544992183720534057),(701,14499519186090680950788),(706,544994935049887792),(728,1949886),(744,190),(765,15237560097918054211603),(767,1576312102422495262),(772,1474680),(815,8458074322377144092642270899281926),(816,118210990096486),(824,869299193969549478),(836,954862078995406869),(905,1603350192525221893),(907,14499438098204019703812),(909,1783450743219552262),(910,14647012050793696116740),(913,1783483732595408962),(917,544988887400390688),(919,3514709),(920,3547417),(930,1765436344710070278),(934,3763523139640452431888),(936,124824616366432827151122451),(941,3252501),(944,4464526444837889875993),(957,3547421),(970,51508923621792879963710693824400588804),(975,3547433),(978,3350827),(983,3383607),(988,3383611),(989,1837526928123854914),(991,1769972933713297474),(1002,2875661),(1004,10330559517483923038216),(1011,3481969),(1012,3514697),(1014,462830544142487055252367311834356084015120),(1015,14500744172886779510820),(1031,3383639),(1038,869299193835233324),(1039,262470491963644309505084358662),(1044,954852191243370580),(1049,3514721),(1050,98966919331972),(1054,3449189),(1055,3121509),(1058,3383655),(1081,99516003549208),(1103,563016480384835613),(1109,563017031751573589),(1111,4464548945240216772628),(1123,67628086165540),(1124,1531274456545337363),(1125,106396909544312812645834783),(1130,563016481123344469),(1172,1585320401322614801),(1205,37782510923167361879220249),(1230,12483231802),(1247,12101501001654193168409),(1259,1531277205324800020),(1262,4612068861783069401113),(1277,235303877705764),(1289,208915598762076),(1295,1585320400316006429),(1297,1612345298024587311),(1302,262470491963644311155090112518),(1303,12544348967910376710169),(1308,208915598770235),(1309,262470491963644302907209203716),(1311,3416405),(1315,163424709428498568361369796612),(1320,1032471312351408081869182541830),(1325,3416445),(1327,855787295843983507),(1332,12987070831177568067609),(1353,62641634081471247984404444384277504006),(1360,12147720276),(1367,1585320401322975264),(1371,4464548961735374250004),(1377,3416421),(1391,14021056788618552188948),(1421,3652860692343604428804),(1425,1333088032240377861),(1434,195720317837347),(1446,869298094726373530),(1461,4464440851152175808532),(1462,544953148775776276),(1465,1396148323769245737),(1467,186923151433795),(1468,855785096552456355),(1507,13134644796962324054052),(1511,1711563579859894340),(1528,8389599291),(1533,1711436584387567645),(1537,10330568524683177787400),(1555,68727597793372),(1570,8389599324),(1592,68727597662244),(1598,1612420065151172646),(1606,68725584338964),(1610,14631403700),(1611,1531274456545304595),(1620,10330613552982870097937),(1633,3657744209219053057344542623219901645623336980),(1634,12544222866021097381913),(1642,153933305774087),(1644,1657384043010138129),(1647,1531277205727518740),(1648,23891632164),(1658,1022646071349058201455027314709),(1674,1878047776609345541),(1677,85837127659277656353087508),(1683,10920801276951391404057),(1686,18444864046566870888793636277804122116),(1698,1657384043681275945),(1701,1396148323769114649),(1702,195720318378052),(1706,106115556016156),(1714,207996898847158477818741964804),(1730,10330361346456203501573),(1735,3984933591626784358417),(1769,195721458909220),(1776,1711436585126076507),(1838,37783433354947741056475161),(1839,100067705520182),(1842,229256563884124),(1843,12544222866020493402137),(1854,15385147566806989971476),(1894,25301065820),(1964,23891640387),(1990,10330320811310509621267),(2001,84626615338611193600483350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2189392 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1c5c2d8828318f9 0x7c364806f001a 0x33140f98ab719be 0x80c3b081631cce) (w 0x232447089550d12 0x28fc419804116ee 0x21e43d788450e62 0x1b8c437887b10e2)) (q (w 0x257a006c5c70c3e 0x399c0ae8967082a 0x238434482030ec2 0x21ec4388731147e) (w 0x171c000800d0dc6 0x259400081030012 0x7cc5238158801b 0x2554344801583fe))) (q (q (w 0x232413688a111c2 0x1cc451f8ac316ee 0x34371887b10e2 0x408180090b8e) (w 0x259430480050016 0x9c2002c16f12de 0x9445bc400b8a66 0x3240678306801b)) (q (w 0x207423f8265084e 0x99c1b483c104ae 0x1b540008937002f 0xd4a00ec003000a) (w 0x1fba00fc07d044e 0x3041298cf50dea 0x1c6c3a283990e3a 0x232449488cb148e)))) (q (q (q (w 0x2dcc00f85c704da 0x1ebc51f8ac31066 0x1b8c437887110f2 0x6344c3899f06f2) (w 0x273c46982570032 0x23dc36b89ff0786 0x400486d1142e 0xc00286d5003a)) (q (w 0x14bc2208794805f 0x294402c82530fb2 0xc668a8b73092a 0x1fb422082ab19c1) (w 0xce65489d719be 0x6dc52381530015 0x209c01980f700a6 0x56422c8a9304ee))) (q (q (w 0x1e7c3988d150062 0x21c45618a3f10f6 0xde443c88330fd2 0x21bc3d78d4b16e6) (w 0x1b4450b8aa10dba 0x28c4cf88d3139e 0x3f464b80148017 0x28fc4e788d30b8e)) (q (w 0x21ec3988d8510e2 0x5655082030dba 0xb61a0822b0059 0x1b4450b80150015) (w 0x2c00c89868017 0x1436a801d005e 0x1600180010012 0x6c46e83cf11e9))))) (q (q (q (q (w 0x1f41b488dc8017 0x2c00acd55003e 0x9946aa80228017 0x1f9c3418a391246) (w 0x1b7c438887714b6 0xc00083cd044e 0x355409d401b800a 0x2c00d88e0803b)) (q (w 0x11d2005c0010006 0x6e6aa8265003a 0xc000800b0029 0x173462286088017) (w 0x2e00280090016 0x171419c811312c9 0x7643a840158b6a 0x3a408282d1145a))) (q (q (w 0x1eec427875b0f4a 0x1b1458d87bf0e46 0x21bc3dc86311a9a 0x7e4388ac3166a) (w 0x132c2cb801312bd 0xde45b9801f091e 0x5fc13f89570de2 0x22c0898427038e)) (q (w 0x172400a8965010a 0x96c62285b50b8a 0x25543418de10426 0x355411388a112b6) (w 0x296c43787af0006 0x1b7c43b87e710e2 0x18240048001076e 0xf9a009c0050016)))) (q (q (q (w 0x14ac1f6401f8b9a 0x28b2011c4bf03ca 0x1614395849303ee 0x7e00f802312be) (w 0x31c45e78de104b6 0x994450895b0d06 0x173444f8a1312ae 0x2b0c52d87e70026)) (q (w 0x1b7c4388877147e 0x182400480050002 0xea2009c8e10016 0x1ca00dc01b0682) (w 0x7ac0bb81730b2e 0x109c0e384750866 0x2594042808b0226 0x35542da85c5002a))) (q (q (w 0x561538c45044e 0x3784509801f179d 0x28fc5618a5b0fce 0x228436f887110ee) (w 0x31c412d868312b6 0x2fc44ab82650b9a 0x182400988e1002a 0xc00080090016)) (q (w 0x10cc03e400b800a 0x11da009cd550526 0x4c23c821b0866 0xc6c40f40139aaa) (w 0x440158ce1041a 0x378443b87e71586 0x1a0c372887114b6 0x834303805e802b)))))) (q (q (q (q (q (w 0x26c34e81e4803f 0x187c51182290c62 0x10bc01282d48047 0x9c1cb8b6d02c2) (w 0x256c4af80150046 0x2b0c43d8731108a 0x259421a83791bc2 0x1bc437d801f1156)) (q (w 0x1ebc6a5887114b6 0x21dc3f3895510de 0x228430486830dca 0x39c02a83608047) (w 0x1614296831b0d66 0x352c37d801f0046 0x256c45086f106f2 0x1cc443787af0d06))) (q (q (w 0x20cc4388a5b10f6 0x1b9443b87e710f2 0x7a011c9550c12 0x22c13f401f83f6) (w 0x20d2012c339038e 0x740128a5f023a 0x35542da85c512ca 0x255c766824904ca)) (q (w 0x1824372845b0046 0x2bc14883a4803b 0xed426f821b0456 0x247c6aa801d04a2) (w 0x400180050016 0x38c21f401d8012 0x96c155881f148e 0x9c00a8d8f0732)))) (q (q (q (w 0xde45b98d4b086a 0x21bc3d786f10ac2 0x296c6f0887b0e62 0x1b94438865f12ca) (w 0x1824450895b0d06 0x255a011c95f12aa 0x54403083d90036 0x159c2a4401b854e)) (q (w 0x1acc3a6843f1a5a 0x26fc1ae8a2d0932 0x10d42c280830a5a 0xde45b98d4b0046) (w 0x255400d86f10ac2 0x1fa4437880f0f5e 0x2cd443b87e710f2 0x21c452d8de11586))) (q (q (w 0x22844ad86830dca 0x15ec6a6401b8c12 0xc6c011c81f0e8a 0x3e32012c20d0c0e) (w 0xc9c1c083eb01c2 0x351435a8a3b0642 0x96c01280230692 0x1cc443787b9002a)) (q (w 0x2b0c59a865f10f6 0x21dc3f38cd91bc2 0x1a0c37886fb086a 0x56372887114b6) (w 0x1af430782af05fd 0x3e8c074402383f6 0x28ec0f2884f024e 0x2cd443d87310f7e))))) (q (q (q (q (w 0x96c04e88711586 0x49c2fd8b6c804b 0x18846a68d650702 0x7ec008825b004a) (w 0x21bc3788435002a 0x37845618b350cbe 0x1a0c372887114b6 0x21411580628023)) (q (w 0xea464a827f0682 0x444ab800f169a 0x22844ad8d5512be 0x6b2007c01b0c12) (w 0x256c4508a2d0d3a 0xfa008c69b095a 0x1cc434181fb0046 0x21e4419887b0f3e))) (q (q (w 0x14b437288770fce 0x124c33386b30022 0x20c29684a5137e 0x6c128800f097e) (w 0x296c3f487e71bc2 0x1b94438887910ee 0x4341801d054e 0x182400580610006)) (q (w 0xa2007c009000a 0x296c41987e70656 0x21c443c88771586 0x80c2e686e50e56) (w 0xc000845b0023 0x3c304800b1142 0x8200dc0050012 0x296c41986830e56)))) (q (q (q (w 0x1b9443888791586 0x80c00d846104ea 0x2c304800f0b9a 0x117a005c0050012) (w 0x2f1a007c0850602 0xce42da86fb107e 0x89c12788c7001e 0x95c1e1811102f2)) (q (w 0x1a0c6138006801f 0x6c2e288728037 0x1c0008683001e 0x2400280030016) (w 0xc00d800a800f 0x1400480070b9a 0x17fc3ea8080800f 0x12743bd8d1b014a))) (q (q (w 0x27746468e5d111a 0x20bc53486f117f6 0xe4a007c5c51cfa 0x4001800b002e) (w 0x6e1e08044802f 0x1014147861f0071 0xc740b1827b009a 0x43408d8829001a)) (q (w 0x24bc00f84a101e6 0x1b5c766845b117e 0x296c3f38f591bc2 0x21dc42287311586) (w 0x1b7c437887b10e2 0x5c001868311aa 0x2c00381510036 0x2400080050dee))))))) (q (q (q (q (q (w 0x116c45f8010801b 0x5c00686d704ea 0xc00580050012 0x1022006c0070002) (w 0x61a008c42708e2 0x221c3d8883d0e26 0x1a0c2e283b91cca 0x19a00bc3790de2)) (q (w 0x27f405980110122 0x109c23880b1002e 0x4c4e582570846 0x644c280a3133a) (w 0x1c00685d10da2 0xc002800b0002 0xb41bb40118012 0x16c419a86608027))) (q (q (w 0x3c4ce8265006e 0x20bc0ae8a1f024a 0x197c4ef8a050ece 0x3f4024896b03d2) (w 0x1a0c36888cf1396 0x3400084a90406 0x14001800b0da2 0x3e00480070022)) (q (w 0x27f432f876702b9 0x233c4e580f30dae 0xe9c09286830da2 0x281200bc251075e) (w 0x27ec0a3872f145e 0xe344fe824f030a 0xebc1d380170dae 0x80c007898504a2)))) (q (q (q (w 0x1400480110b9a 0xc00582570da2 0x3e00680070002 0x5402c8c031985) (w 0x20a412489970ac2 0x46c4578cd515be 0x1ebc07980b3021a 0x28fc43d873110de)) (q (w 0x3d6443c87e914b6 0x1b944388ac30d06 0x1bc41dc851c8023 0x1b944388a5b0d06) (w 0x662e28e64802f 0x1bdc00b8013132d 0x21c4341801904ae 0x4636b80110dca))) (q (q (w 0x2dac5b681fb0029 0xe9c1248125132e 0x26044148251075e 0x2cc086811b19aa) (w 0x3d6443d873101e6 0x21c434180191586 0x792009c0110dca 0x2c8c6e98ce11a4e)) (q (w 0xe3413985c9049e 0x9441d786710e06 0x3784561887b0f3e 0x1b944388a5b0d06) (w 0x6400880131cbe 0xc00582570d06 0x1437288710002 0x1c004800f001a))))) (q (q (w 0x9d455780208003 0x173410184610d06 0x2b0c52d88330002 0x3c372887110f2) (w 0x240028007001a 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h44 h50 h52 h56 h58 h59 h63 h64 h111 h117 h120 h122 h123 h125 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2189392 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3701,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z770,(R Z4139 u63 63),Z770,Z770⟩,Z1532,Z2435⟩,⟨⟨(R Z270 u5 5),Z3873,(R Z270 u5 5),(R Z270 u5 5)⟩,Z928,Z1659,Z2762⟩,⟨⟨Z458,Z3963,Z458,Z458⟩,Z1114,(R u37 Z1913 37),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z602,Z4041,Z602,Z602⟩,(R u57 Z1254 57),Z2253,Z3471⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3750,(R u1 Z40 1),(R u1 Z40 1)⟩,Z791,Z1551,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u71 Z319 71),(R Z3903 u26 26),(R u71 Z319 71),(R u71 Z319 71)⟩,Z966,Z1749,(R u56 Z2813 56)⟩,⟨⟨Z490,Z3982,Z490,Z490⟩,(R u7 Z1145 7),(R u101 (R u71 Z1988 71) 101),Z3324⟩,⟨⟨(R Z647 u69 69),(R Z4064 u63 63),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1384,Z2270,Z3522⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3782,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u1 Z823 1),Z1585,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u7 Z343 7),Z3922,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1019,Z1819,(R u57 Z2924 57)⟩,⟨⟨Z525,Z4002,Z525,Z525⟩,Z1183,(R u57 Z2067 57),Z3380⟩,⟨⟨Z696,Z4087,Z696,Z696⟩,Z1431,Z2339,Z3608⟩⟩,⟨⟨⟨Z179,Z3830,Z179,Z179⟩,Z891,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z2694 u114 114) u120 120)⟩,⟨⟨(R u1 Z392 1),(R Z3942 u26 26),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1075 u69 69) u117 117),Z1870,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4023 u26 26),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1203,Z2161,Z3425⟩,⟨⟨(R u7 Z723 7),Z4112,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1468 u30 30),Z2362,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z774,(R Z4146 u63 63),Z774,Z774⟩,Z1536,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z289,Z3877,Z289,Z289⟩,Z943,(R u37 (R u1 Z1678 1) 37),(R u56 Z2767 56)⟩,⟨⟨Z469,Z3967,Z469,Z469⟩,Z1124,(R u101 Z1933 101),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R Z621 u5 5),(R Z4049 u63 63),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1331,Z2257,Z3488⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,Z797,Z1556,(R u50 Z2547 50)⟩,⟨⟨(R u71 Z328 71),Z3907,(R u71 Z328 71),(R u71 Z328 71)⟩,Z971,(R Z1762 u114 114),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨Z496,Z3986,Z496,Z496⟩,(R u71 Z1158 71),Z2022,Z3331⟩,⟨⟨Z659,Z4068,Z659,Z659⟩,(R (R Z1391 u89 89) u123 123),(R u37 Z2285 37),Z3531⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3789,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u65 Z843 65),Z1590,Z2627⟩,⟨⟨(R u71 Z362 71),Z3926,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1023,(R (R Z1842 u44 44) u52 52),(R u57 Z2928 57)⟩,⟨⟨Z538,Z4008,Z538,Z538⟩,(R u56 Z1189 56),(R u57 Z2080 57),Z3386⟩,⟨⟨Z702,Z4093,Z702,Z702⟩,Z1435,Z2343,Z3614⟩⟩,⟨⟨⟨Z183,Z3837,Z183,Z183⟩,Z902,Z1633,(R u37 Z2703 37)⟩,⟨⟨Z410,Z3946,Z410,Z410⟩,Z1083,(R u37 (R Z1888 u5 5) 37),(R u122 Z3093 122)⟩,⟨⟨Z575,(R Z4027 u26 26),Z575,Z575⟩,Z1219,(R (R Z2191 u44 44) u59 59),Z3434⟩,⟨⟨(R u71 Z739 71),Z4118,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1472 u30 30),Z2369,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3718,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z778,Z4159,Z778,Z778⟩,Z1540,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z293,Z3895,Z293,Z293⟩,Z948,Z1723,(R u50 Z2772 50)⟩,⟨⟨Z478,Z3971,Z478,Z478⟩,Z1128,(R u101 Z1939 101),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z629,Z4053,Z629,Z629⟩,Z1358,Z2261,Z3505⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R u65 Z66 65),(R u65 Z66 65)⟩,Z801,Z1565,(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨Z334,Z3912,Z334,Z334⟩,(R (R Z992 u28 28) u52 52),Z1787,(R u56 Z2875 56)⟩,⟨⟨Z505,Z3992,Z505,Z505⟩,(R u71 Z1167 71),(R u56 Z2030 56),Z3339⟩,⟨⟨(R Z675 u30 30),Z4072,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1422,(R u101 Z2311 101),Z3574⟩⟩,⟨⟨⟨Z157,Z3821,Z157,Z157⟩,Z865,Z1595,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z366 71),Z3934,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1046 u5 5),Z1853,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z546,Z4015,Z546,Z546⟩,(R u56 Z1195 56),Z2126,Z3401⟩,⟨⟨(R u7 Z707 7),Z4100,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1439,Z2347,Z3618⟩⟩,⟨⟨⟨Z187,Z3859,Z187,Z187⟩,(R Z915 u114 114),Z1638,(R u37 Z2719 37)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3952,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R Z1100 u30 30),(R (R u101 (R Z1904 u69 69) 101) u117 117),(R u57 Z3112 57)⟩,⟨⟨Z586,(R (R Z4033 u26 26) u63 63),Z586,Z586⟩,(R Z1230 u120 120),Z2205,Z3443⟩,⟨⟨Z758,Z4128,Z758,Z758⟩,(R (R Z1496 u89 89) u125 125),Z2375,Z3666⟩⟩⟩,⟨⟨⟨⟨Z35,Z3733,Z35,Z35⟩,⟨Z785,(R Z4166 u63 63),Z785,Z785⟩,Z1544,(R (R Z2485 u111 111) u128 128)⟩,⟨⟨(R u7 Z311 7),Z3899,(R u7 Z311 7),(R u7 Z311 7)⟩,Z956,(R u50 Z1728 50),(R (R (R Z2802 u114 114) u117 117) u120 120)⟩,⟨⟨Z482,Z3978,Z482,Z482⟩,(R u7 Z1137 7),(R u37 (R u7 Z1962 7) 37),Z3320⟩,⟨⟨Z637,Z4057,Z637,Z637⟩,(R (R Z1365 u28 28) u59 59),Z2266,Z3510⟩⟩,⟨⟨⟨Z87,Z3775,Z87,Z87⟩,Z808,Z1581,Z2594⟩,⟨⟨(R u7 Z339 7),Z3916,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1000,Z1813,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z519,(R Z3998 u63 63),Z519,Z519⟩,(R u71 Z1174 71),Z2050,Z3359⟩,⟨⟨Z680,Z4079,Z680,Z680⟩,Z1427,Z2332,Z3589⟩⟩,⟨⟨⟨Z161,Z3826,Z161,Z161⟩,(R u50 Z877 50),Z1604,Z2681⟩,⟨⟨(R u71 Z370 71),(R Z3938 u63 63),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1054,Z1866,(R u122 (R Z2998 u114 114) 122)⟩,⟨⟨Z557,(R Z4019 u26 26),Z557,Z557⟩,Z1199,(R (R Z2141 u44 44) u58 58),Z3410⟩,⟨⟨(R u7 Z716 7),Z4105,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1444,Z2353,Z3633⟩⟩,⟨⟨⟨Z261,Z3863,Z261,Z261⟩,Z921,(R Z1655 u128 128),(R u56 Z2755 56)⟩,⟨⟨Z447,(R Z3959 u63 63),Z447,Z447⟩,Z1105,(R u37 Z1908 37),Z3166⟩,⟨⟨Z596,Z4037,Z596,Z596⟩,(R u57 Z1248 57),(R (R Z2221 u111 111) u123 123),Z3452⟩,⟨⟨Z764,Z4132,Z764,Z764⟩,Z1528,Z2389,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3707,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z771,Z4140,Z771,Z771⟩,Z1533,Z2439⟩,⟨⟨Z285,Z3874,Z285,Z285⟩,Z932,(R u37 (R u1 Z1666 1) 37),(R u56 (R u50 Z2764 50) 56)⟩,⟨⟨(R Z461 u26 26),Z3964,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1115,(R u37 Z1915 37),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z605,Z4043,Z605,Z605⟩,Z1328,Z2254,Z3472⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3752,(R u1 Z41 1),(R u1 Z41 1)⟩,Z794,Z1553,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u71 Z320 71),(R Z3904 u26 26),(R u71 Z320 71),(R u71 Z320 71)⟩,Z968,Z1753,Z2819⟩,⟨⟨Z491,Z3983,Z491,Z491⟩,(R u7 Z1146 7),(R u101 (R u71 Z1997 71) 101),Z3325⟩,⟨⟨(R Z651 u69 69),Z4065,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1388 u89 89),Z2273,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3783,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u1 Z830 1),Z1586,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u7 Z344 7),Z3923,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1020,Z1822,(R u57 Z2925 57)⟩,⟨⟨Z526,Z4003,Z526,Z526⟩,Z1184,(R u57 Z2070 57),Z3382⟩,⟨⟨Z697,Z4088,Z697,Z697⟩,Z1432,Z2340,Z3610⟩⟩,⟨⟨⟨Z180,Z3832,Z180,Z180⟩,Z892,(R (R Z1630 u30 30) u64 64),(R (R Z2695 u114 114) u120 120)⟩,⟨⟨(R u1 Z396 1),Z3943,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1076,(R u37 Z1875 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4024 u26 26),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1209,(R Z2165 u105 105),Z3427⟩,⟨⟨(R u7 Z725 7),(R Z4113 u63 63),(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1469 u30 30),Z2365,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z775,Z4150,Z775,Z775⟩,Z1537,(R Z2457 u44 44)⟩,⟨⟨Z290,Z3878,Z290,Z290⟩,Z944,(R u101 (R u65 Z1692 65) 101),(R u56 Z2768 56)⟩,⟨⟨Z470,Z3968,Z470,Z470⟩,Z1125,(R u101 Z1934 101),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z625 u5 5),Z4050,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u122 Z1332 122),Z2258,Z3491⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3757,(R u65 Z63 65),(R u65 Z63 65)⟩,Z798,Z1558,(R u50 Z2548 50)⟩,⟨⟨(R u71 Z330 71),Z3908,(R u71 Z330 71),(R u71 Z330 71)⟩,Z973,(R Z1763 u114 114),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z497,Z3987,Z497,Z497⟩,(R u71 Z1161 71),(R u56 Z2025 56),Z3333⟩,⟨⟨Z663,Z4069,Z663,Z663⟩,(R Z1392 u123 123),(R u37 Z2291 37),Z3534⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3805,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u65 Z849 65),Z1591,Z2630⟩,⟨⟨(R u71 Z363 71),Z3929,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1025,(R (R Z1843 u44 44) u52 52),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z540,Z4009,Z540,Z540⟩,(R u56 Z1191 56),Z2086,Z3388⟩,⟨⟨Z703,Z4097,Z703,Z703⟩,Z1436,Z2344,Z3615⟩⟩,⟨⟨⟨Z184,Z3841,Z184,Z184⟩,Z904,Z1634,(R u37 Z2710 37)⟩,⟨⟨(R u65 Z415 65),Z3947,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1095,(R u101 Z1890 101),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z576,(R Z4029 u26 26),Z576,Z576⟩,Z1220,(R (R Z2193 u44 44) u59 59),Z3436⟩,⟨⟨(R u71 Z742 71),Z4122,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1473,Z2370,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z780,Z4160,Z780,Z780⟩,Z1541,Z2472⟩,⟨⟨(R Z298 u69 69),Z3896,(R Z298 u69 69),(R Z298 u69 69)⟩,Z950,(R u50 Z1724 50),Z2773⟩,⟨⟨Z479,Z3972,Z479,Z479⟩,Z1129,(R u101 Z1940 101),Z3317⟩,⟨⟨Z631,Z4054,Z631,Z631⟩,(R Z1362 u28 28),Z2262,Z3506⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,Z802,(R Z1577 u63 63),(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨(R u7 Z335 7),Z3913,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z994 u28 28) u52 52),Z1788,(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z509,Z3994,Z509,Z509⟩,(R u71 Z1169 71),(R u56 Z2031 56),Z3351⟩,⟨⟨(R Z676 u30 30),Z4076,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1423,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3575⟩⟩,⟨⟨⟨Z158,Z3823,Z158,Z158⟩,(R u50 Z868 50),Z1597,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z367 71),Z3935,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1049 u5 5),Z1856,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z547,(R Z4016 u63 63),Z547,Z547⟩,Z1196,Z2135,Z3403⟩,⟨⟨(R u7 Z710 7),(R Z4101 u63 63),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1440,Z2348,Z3619⟩⟩,⟨⟨⟨Z190,Z3860,Z190,Z190⟩,Z917,Z1646,Z2722⟩,⟨⟨Z440,Z3953,Z440,Z440⟩,(R Z1101 u30 30),Z1905,(R u57 Z3123 57)⟩,⟨⟨Z593,Z4034,Z593,Z593⟩,(R Z1232 u120 120),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3445⟩,⟨⟨Z759,Z4129,Z759,Z759⟩,(R Z1497 u125 125),Z2376,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3735,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z787,(R Z4167 u63 63),Z787,Z787⟩,Z1545,(R (R Z2486 u111 111) u128 128)⟩,⟨⟨(R u7 Z312 7),Z3900,(R u7 Z312 7),(R u7 Z312 7)⟩,Z958,(R u50 Z1729 50),Z2806⟩,⟨⟨Z483,(R Z3979 u63 63),Z483,Z483⟩,(R u7 Z1139 7),(R u37 (R u7 Z1971 7) 37),Z3321⟩,⟨⟨Z641,Z4058,Z641,Z641⟩,(R (R Z1366 u28 28) u59 59),Z2267,Z3512⟩⟩,⟨⟨⟨Z88,Z3776,Z88,Z88⟩,Z811,Z1582,Z2607⟩,⟨⟨(R u7 Z340 7),Z3919,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1010,Z1814,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z520,(R Z3999 u26 26),Z520,Z520⟩,(R u71 Z1175 71),Z2052,Z3372⟩,⟨⟨Z682,Z4080,Z682,Z682⟩,Z1428,Z2333,Z3591⟩⟩,⟨⟨⟨Z163,Z3827,Z163,Z163⟩,(R u50 Z880 50),Z1606,Z2682⟩,⟨⟨Z386,Z3939,Z386,Z386⟩,Z1060,Z1867,Z3052⟩,⟨⟨(R Z568 u44 44),(R Z4020 u26 26),(R Z568 u44 44),(R Z568 u44 44)⟩,(R u56 Z1200 56),(R Z2142 u58 58),Z3415⟩,⟨⟨(R u7 Z719 7),Z4106,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1445,Z2356,Z3635⟩⟩,⟨⟨⟨Z264,Z3864,Z264,Z264⟩,Z922,(R Z1656 u128 128),(R u56 Z2757 56)⟩,⟨⟨Z451,Z3960,Z451,Z451⟩,Z1107,(R u37 Z1910 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z597,Z4038,Z597,Z597⟩,(R u57 Z1250 57),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3458⟩,⟨⟨Z765,Z4133,Z765,Z765⟩,Z1529,Z2404,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z772,Z4144,Z772,Z772⟩,Z1534,Z2444⟩,⟨⟨Z287,Z3875,Z287,Z287⟩,Z935,(R u37 (R u1 Z1672 1) 37),(R u56 (R u50 Z2765 50) 56)⟩,⟨⟨(R Z466 u26 26),Z3965,(R Z466 u26 26),(R Z466 u26 26)⟩,Z1118,Z1931,(R u122 Z3201 122)⟩,⟨⟨Z609,Z4047,Z609,Z609⟩,(R u122 Z1329 122),Z2255,Z3475⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3753,(R u1 Z43 1),(R u1 Z43 1)⟩,Z795,Z1554,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z321 71),Z3905,(R u71 Z321 71),(R u71 Z321 71)⟩,Z969,(R Z1759 u114 114),(R Z2832 u63 63)⟩,⟨⟨Z493,Z3984,Z493,Z493⟩,(R u7 Z1148 7),(R u101 (R u71 Z2000 71) 101),Z3327⟩,⟨⟨Z652,Z4066,Z652,Z652⟩,(R (R Z1389 u89 89) u123 123),Z2276,Z3525⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3784,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z833,Z1588,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z360,Z3924,Z360,Z360⟩,Z1021,Z1831,(R u57 Z2926 57)⟩,⟨⟨Z529,Z4004,Z529,Z529⟩,(R u56 Z1186 56),(R u57 Z2074 57),Z3384⟩,⟨⟨Z699,Z4089,Z699,Z699⟩,Z1433,Z2341,Z3612⟩⟩,⟨⟨⟨Z181,Z3833,Z181,Z181⟩,Z895,(R (R Z1631 u28 28) u64 64),(R (R Z2696 u114 114) u120 120)⟩,⟨⟨(R u1 Z398 1),Z3944,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1077,(R u37 Z1880 37),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z573,(R Z4025 u26 26),Z573,Z573⟩,Z1210,Z2170,Z3430⟩,⟨⟨(R u71 Z733 71),Z4115,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1470 u30 30),Z2366,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z776,Z4151,Z776,Z776⟩,Z1538,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z291,Z3879,Z291,Z291⟩,Z945,(R u101 (R u65 Z1698 65) 101),(R u50 Z2770 50)⟩,⟨⟨Z472,Z3969,Z472,Z472⟩,Z1126,(R u101 Z1936 101),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z626,Z4051,Z626,Z626⟩,(R Z1335 u89 89),Z2259,Z3495⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,Z799,Z1559,(R u50 Z2551 50)⟩,⟨⟨(R u71 Z331 71),Z3909,(R u71 Z331 71),(R u71 Z331 71)⟩,Z976,Z1765,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z499,Z3989,Z499,Z499⟩,(R u71 Z1163 71),(R u56 Z2028 56),Z3335⟩,⟨⟨Z665,Z4070,Z665,Z665⟩,(R (R Z1393 u89 89) u123 123),(R u37 Z2294 37),Z3545⟩⟩,⟨⟨⟨Z141,Z3818,Z141,Z141⟩,(R (R Z859 u89 89) u113 113),Z1592,Z2639⟩,⟨⟨(R u71 Z364 71),Z3930,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1028,(R (R Z1844 u44 44) u52 52),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z541,Z4010,Z541,Z541⟩,Z1193,Z2117,Z3390⟩,⟨⟨Z704,Z4098,Z704,Z704⟩,Z1437,Z2345,Z3616⟩⟩,⟨⟨⟨Z185,Z3854,Z185,Z185⟩,Z907,Z1635,(R u37 Z2712 37)⟩,⟨⟨(R u65 Z418 65),Z3948,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1097 u30 30),(R u101 Z1891 101),(R u57 Z3110 57)⟩,⟨⟨Z581,(R Z4031 u26 26),Z581,Z581⟩,Z1222,(R (R Z2194 u44 44) u59 59),Z3437⟩,⟨⟨(R u71 Z745 71),Z4126,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1487,Z2371,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3722,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z782,(R Z4161 u63 63),Z782,Z782⟩,Z1542,(R (R Z2482 u111 111) u128 128)⟩,⟨⟨(R u7 Z304 7),Z3897,(R u7 Z304 7),(R u7 Z304 7)⟩,Z952,(R u50 Z1726 50),Z2799⟩,⟨⟨Z480,Z3973,Z480,Z480⟩,(R u7 Z1132 7),(R u101 Z1941 101),Z3318⟩,⟨⟨Z632,Z4055,Z632,Z632⟩,(R (R Z1363 u28 28) u59 59),Z2263,Z3508⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,Z803,(R Z1579 u63 63),(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨(R u7 Z336 7),Z3914,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z995 u28 28) u52 52),Z1791,(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z512,Z3996,Z512,Z512⟩,(R u71 Z1171 71),Z2033,Z3352⟩,⟨⟨(R Z678 u30 30),Z4077,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1425,Z2329,Z3578⟩⟩,⟨⟨⟨Z159,Z3824,Z159,Z159⟩,(R u50 Z871 50),Z1598,(R Z2645 u123 123)⟩,⟨⟨(R u71 Z368 71),Z3936,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1050,Z1858,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z548,(R Z4017 u26 26),Z548,Z548⟩,(R u56 Z1197 56),(R (R Z2138 u44 44) u58 58),Z3405⟩,⟨⟨(R u7 Z713 7),(R Z4102 u63 63),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1442,Z2349,Z3620⟩⟩,⟨⟨⟨Z191,Z3861,Z191,Z191⟩,Z918,Z1653,Z2753⟩,⟨⟨Z441,Z3957,Z441,Z441⟩,(R Z1102 u30 30),(R u37 Z1906 37),(R u57 Z3124 57)⟩,⟨⟨Z594,Z4035,Z594,Z594⟩,(R Z1233 u120 120),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3446⟩,⟨⟨Z761,(R Z4130 u63 63),Z761,Z761⟩,(R (R Z1498 u89 89) u125 125),Z2383,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3742,(R u1 Z38 1),(R u1 Z38 1)⟩,Z788,Z1546,(R Z2487 u128 128)⟩,⟨⟨(R u7 Z314 7),Z3901,(R u7 Z314 7),(R u7 Z314 7)⟩,Z961,(R u50 Z1732 50),(R u56 Z2807 56)⟩,⟨⟨Z484,Z3980,Z484,Z484⟩,(R u7 Z1141 7),(R u37 (R u7 Z1973 7) 37),Z3322⟩,⟨⟨Z644,Z4062,Z644,Z644⟩,(R Z1367 u59 59),Z2268,Z3514⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3778,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u1 Z814 1),Z1583,Z2613⟩,⟨⟨(R u7 Z341 7),Z3920,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1017,Z1817,(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z522,Z4000,Z522,Z522⟩,Z1177,Z2055,Z3373⟩,⟨⟨Z683,Z4085,Z683,Z683⟩,Z1429,Z2335,Z3593⟩⟩,⟨⟨⟨Z164,Z3828,Z164,Z164⟩,(R u50 Z883 50),Z1614,Z2683⟩,⟨⟨Z387,Z3940,Z387,Z387⟩,(R (R Z1072 u69 69) u117 117),Z1868,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4021 u26 26),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u56 Z1201 56),(R (R Z2143 u44 44) u58 58),Z3417⟩,⟨⟨(R u7 Z720 7),Z4107,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1447,Z2358,Z3644⟩⟩,⟨⟨⟨Z267,Z3866,Z267,Z267⟩,Z924,(R Z1657 u128 128),(R u50 Z2758 50)⟩,⟨⟨Z453,Z3961,Z453,Z453⟩,Z1109,(R u37 Z1911 37),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z598,Z4039,Z598,Z598⟩,(R u57 Z1251 57),Z2250,Z3469⟩,⟨⟨Z768,Z4137,Z768,Z768⟩,Z1530,(R Z2406 u63 63),Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z773,Z4145,Z773,Z773⟩,Z1535,Z2450⟩,⟨⟨Z288,Z3876,Z288,Z288⟩,Z940,(R u37 (R u1 Z1677 1) 37),(R u56 (R u50 Z2766 50) 56)⟩,⟨⟨Z467,Z3966,Z467,Z467⟩,Z1123,(R u101 Z1932 101),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z618,Z4048,Z618,Z618⟩,(R u122 Z1330 122),Z2256,Z3477⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3754,(R u1 Z44 1),(R u1 Z44 1)⟩,Z796,Z1555,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z327 71),Z3906,(R u71 Z327 71),(R u71 Z327 71)⟩,Z970,(R Z1761 u114 114),Z2850⟩,⟨⟨Z494,Z3985,Z494,Z494⟩,(R u7 Z1149 7),Z2011,Z3328⟩,⟨⟨Z656,Z4067,Z656,Z656⟩,(R (R Z1390 u89 89) u123 123),(R u37 Z2278 37),Z3528⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3786,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u65 Z840 65),Z1589,Z2626⟩,⟨⟨(R u71 Z361 71),Z3925,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1022,(R (R Z1839 u44 44) u52 52),(R u57 Z2927 57)⟩,⟨⟨Z535,Z4005,Z535,Z535⟩,Z1187,(R u57 Z2076 57),Z3385⟩,⟨⟨Z701,Z4090,Z701,Z701⟩,Z1434,Z2342,Z3613⟩⟩,⟨⟨⟨Z182,Z3835,Z182,Z182⟩,Z901,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z2699 u114 114) u120 120)⟩,⟨⟨(R u1 Z402 1),Z3945,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1080,(R u37 Z1885 37),(R u122 Z3092 122)⟩,⟨⟨Z574,(R Z4026 u26 26),Z574,Z574⟩,Z1213,Z2181,Z3433⟩,⟨⟨(R u71 Z736 71),Z4116,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1471 u30 30),Z2368,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z777,(R Z4152 u63 63),Z777,Z777⟩,Z1539,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z292,Z3881,Z292,Z292⟩,Z947,Z1712,(R u50 Z2771 50)⟩,⟨⟨Z477,Z3970,Z477,Z477⟩,Z1127,(R u101 Z1937 101),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z628,Z4052,Z628,Z628⟩,Z1341,Z2260,Z3501⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,Z800,Z1564,(R u50 Z2560 50)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3910,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z982,Z1773,(R u56 Z2862 56)⟩,⟨⟨Z503,Z3990,Z503,Z503⟩,(R u71 Z1165 71),Z2029,Z3337⟩,⟨⟨Z670,Z4071,Z670,Z670⟩,Z1421,Z2299,Z3572⟩⟩,⟨⟨⟨Z155,Z3820,Z155,Z155⟩,Z864,Z1594,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z365 71),Z3933,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1032,Z1852,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z545,Z4014,Z545,Z545⟩,Z1194,Z2122,Z3397⟩,⟨⟨Z705,Z4099,Z705,Z705⟩,Z1438,Z2346,Z3617⟩⟩,⟨⟨⟨Z186,Z3858,Z186,Z186⟩,(R Z913 u114 114),Z1637,(R u37 Z2714 37)⟩,⟨⟨(R u65 Z424 65),Z3951,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1098 u30 30),(R u101 Z1898 101),(R u57 Z3111 57)⟩,⟨⟨Z583,(R Z4032 u26 26),Z583,Z583⟩,Z1225,(R Z2196 u59 59),Z3439⟩,⟨⟨(R u71 Z748 71),Z4127,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1495 u89 89) u125 125),Z2373,Z3665⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3724,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z783,Z4165,Z783,Z783⟩,Z1543,(R (R Z2484 u111 111) u128 128)⟩,⟨⟨(R u7 Z305 7),Z3898,(R u7 Z305 7),(R u7 Z305 7)⟩,Z954,Z1727,(R (R (R Z2800 u114 114) u117 117) u120 120)⟩,⟨⟨Z481,Z3977,Z481,Z481⟩,(R u7 Z1135 7),Z1957,Z3319⟩,⟨⟨Z635,Z4056,Z635,Z635⟩,(R (R Z1364 u28 28) u59 59),Z2264,Z3509⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,(R u65 Z71 65),(R u65 Z71 65)⟩,Z804,Z1580,(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨(R u7 Z338 7),Z3915,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z996 u28 28) u52 52),Z1799,(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨Z515,Z3997,Z515,Z515⟩,(R u71 Z1172 71),Z2048,Z3353⟩,⟨⟨Z679,(R Z4078 u63 63),Z679,Z679⟩,Z1426,Z2330,Z3579⟩⟩,⟨⟨⟨Z160,Z3825,Z160,Z160⟩,Z876,Z1600,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z369 71),(R Z3937 u63 63),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1051,Z1861,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z551,(R Z4018 u26 26),Z551,Z551⟩,(R u56 Z1198 56),(R (R Z2140 u44 44) u58 58),Z3408⟩,⟨⟨(R u7 Z714 7),Z4103,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1443,Z2351,Z3632⟩⟩,⟨⟨⟨Z247,Z3862,Z247,Z247⟩,Z919,(R Z1654 u128 128),(R u56 (R u50 Z2754 50) 56)⟩,⟨⟨Z444,Z3958,Z444,Z444⟩,Z1103,(R u37 Z1907 37),Z3158⟩,⟨⟨Z595,Z4036,Z595,Z595⟩,(R Z1234 u120 120),(R (R Z2220 u105 105) u123 123),Z3449⟩,⟨⟨Z762,(R Z4131 u63 63),Z762,Z762⟩,Z1527,Z2386,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3746,(R u1 Z39 1),(R u1 Z39 1)⟩,Z790,Z1550,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3902,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z964,Z1734,(R u56 Z2810 56)⟩,⟨⟨Z485,(R Z3981 u26 26),Z485,Z485⟩,(R u7 Z1143 7),(R u37 (R u7 Z1974 7) 37),Z3323⟩,⟨⟨(R Z646 u69 69),Z4063,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1373,Z2269,Z3515⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3780,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u1 Z817 1),Z1584,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u7 Z342 7),Z3921,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1018,Z1818,(R u57 Z2923 57)⟩,⟨⟨Z523,Z4001,Z523,Z523⟩,Z1182,(R Z2060 u120 120),Z3375⟩,⟨⟨Z685,Z4086,Z685,Z685⟩,Z1430,Z2336,Z3596⟩⟩,⟨⟨⟨Z178,Z3829,Z178,Z178⟩,(R Z885 u26 26),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2693⟩,⟨⟨(R u1 Z389 1),Z3941,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1073 u69 69) u117 117),Z1869,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4022 u26 26),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u56 Z1202 56),Z2154,Z3424⟩,⟨⟨(R u7 Z722 7),Z4111,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1459,Z2359,Z3645⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3868,(R Z269 u5 5),(R Z269 u5 5)⟩,Z926,(R Z1658 u128 128),(R u50 Z2760 50)⟩,⟨⟨Z455,(R Z3962 u26 26),Z455,Z455⟩,Z1112,(R u37 Z1912 37),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z599,Z4040,Z599,Z599⟩,(R u57 Z1253 57),Z2251,Z3470⟩,⟨⟨Z769,Z4138,Z769,Z769⟩,Z1531,(R Z2408 u63 63),Z3696⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
