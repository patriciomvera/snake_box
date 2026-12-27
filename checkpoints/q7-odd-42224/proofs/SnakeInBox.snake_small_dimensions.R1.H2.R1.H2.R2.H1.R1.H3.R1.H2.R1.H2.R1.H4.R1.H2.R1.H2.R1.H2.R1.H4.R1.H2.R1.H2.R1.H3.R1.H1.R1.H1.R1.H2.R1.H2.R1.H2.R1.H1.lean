import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2170816 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 132507057627309) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123705863938193) (lf 3350935) (lf 123705863938193) (lf 123705863938193)) (node (lf 132504104607889) (lf 14228455508) (lf 132504104607889) (lf 132504104607889)) (node (lf 1513254010252525584) (lf 2081008) (lf 1513254010252525584) (lf 1513254010252525584))) (node (node (lf 95118293049477) (lf 2072789) (lf 95118293049477) (lf 95118293049477)) (node (lf 810740302977712260) (lf 3408225) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 106115557187765) (lf 13893009460) (lf 106115557187765) (lf 106115557187765)) (lf 6376087579)) (node (node (lf 46730922074131) (lf 141304358772929) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053944579064422562) (lf 3539325) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 140200686117039) (lf 15033172035) (lf 140200686117039) (lf 140200686117039)) (lf 1826911)) (node (node (lf 10478164982626875817996) (lf 3244303) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 16040452267) (lf 2080792) (lf 16040452267) (lf 16040452267)) (node (lf 1925339) (lf 1966159) (lf 1925339) (lf 1925339)) (lf 15973802182))) (node (node (node (lf 1409359877) (lf 140203907735787) (lf 1409359877) (lf 1409359877)) (node (lf 11208532131) (lf 3547567) (lf 11208532131) (lf 11208532131)) (node (lf 846777897163456660) (lf 16912810108) (lf 846777897163456660) (lf 846777897163456660)) (lf 132506252353737)) (node (node (lf 13825851536) (lf 25502392428) (lf 13825851536) (lf 13825851536)) (node (lf 11745435815) (lf 3211631) (lf 11745435815) (lf 11745435815)) (node (lf 106115557138605) (lf 16107601972) (lf 106115557138605) (lf 106115557138605)) (lf 1810525)) (node (node (lf 46732801155093) (lf 3252619) (lf 46732801155093) (lf 46732801155093)) (node (lf 11068532857727317475340) (lf 11543085063) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1581121) (lf 1966147) (lf 1581121) (lf 1581121)) (lf 17114587355)) (node (node (lf 8117414155484147122316) (lf 3522841) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97318524526761) (lf 116558702215196) (lf 97318524526761) (lf 97318524526761)) (node (lf 7315628109) (lf 123159530176596) (lf 7315628109) (lf 7315628109)) (lf 130857387475110))) (node (node (node (lf 319495) (lf 140203773452463) (lf 319495) (lf 319495)) (node (lf 3557072931) (lf 3178833) (lf 3557072931) (lf 3557072931)) (node (lf 12416622761) (lf 116559775957036) (lf 12416622761) (lf 12416622761)) (lf 186923151433796)) (node (node (lf 10805715085) (lf 140754603065534) (lf 10805715085) (lf 10805715085)) (node (lf 828759099802173604) (lf 3449251) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 139101174472861) (lf 123157785346106) (lf 139101174472861) (lf 139101174472861)) (lf 53332555767837)) (node (node (lf 1261025489527668744) (lf 3449251) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 8707709976289488486540) (lf 1884167) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9445602264933595545760) (lf 1884360) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1585320401323032608)) (node (node (lf 1318945) (lf 3522861) (lf 1318945) (lf 1318945)) (node (lf 132504104607919) (lf 17046929436) (lf 132504104607919) (lf 132504104607919)) (node (lf 15906611405) (lf 17047388244) (lf 15906611405) (lf 15906611405)) (lf 130857723322538))) (node (node (node (lf 24740957888517) (lf 1153054011731837104) (lf 24740957888517) (lf 24740957888517)) (node (lf 99517413499043) (lf 3490139) (lf 99517413499043) (lf 99517413499043)) (node (lf 172627285327898) (lf 17047060524) (lf 172627285327898) (lf 172627285327898)) (lf 14899937478)) (node (node (lf 11879587985) (lf 141304359002337) (lf 11879587985) (lf 11879587985)) (node (lf 102815948431523) (lf 3391869) (lf 102815948431523) (lf 102815948431523)) (node (lf 35738356244527) (lf 123158187999296) (lf 35738356244527) (lf 35738356244527)) (lf 123709890978005)) (node (node (lf 32437673631771) (lf 3227913) (lf 32437673631771) (lf 32437673631771)) (node (lf 11879702695) (lf 14227767320) (lf 11879702695) (lf 11879702695)) (node (lf 15503794375) (lf 14228774996) (lf 15503794375) (lf 15503794375)) (lf 9445746397716005126304)) (node (node (lf 53328528777241) (lf 3424565) (lf 53328528777241) (lf 53328528777241)) (node (lf 132504104607917) (lf 12886278208) (lf 132504104607917) (lf 132504104607917)) (node (lf 1712335) (lf 1966310) (lf 1712335) (lf 1712335)) (lf 8389500973)))) (node (node (node (node (lf 1597573) (lf 1135037413930401964) (lf 1597573) (lf 1597573)) (node (lf 123708011454609) (lf 3408193) (lf 123708011454609) (lf 123708011454609)) (node (lf 1482805) (lf 15033761888) (lf 1482805) (lf 1482805)) (node (lf 132506252353741) (lf 17047715964) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 112711552966797) (lf 2072757) (lf 112711552966797) (lf 112711552966797)) (node (lf 161631296610310) (lf 3490145) (lf 161631296610310) (lf 161631296610310)) (node (lf 103916399665325) (lf 116560312827956) (lf 103916399665325) (lf 103916399665325)) (lf 1558297154291458074)) (node (node (lf 29139004497941) (lf 3187075) (lf 29139004497941) (lf 29139004497941)) (node (lf 1417261) (lf 3383707) (lf 1417261) (lf 1417261)) (node (lf 12819325103) (lf 15033983072) (lf 12819325103) (lf 12819325103)) (lf 1576312102422429726)) (node (node (lf 10478164982626875768844) (lf 3260687) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12819226791) (lf 11275567132) (lf 12819226791) (lf 12819226791)) (node (lf 1053962173398220994) (lf 1966287) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 15973802150))) (node (node (node (lf 10000343173) (lf 140203907735783) (lf 10000343173) (lf 10000343173)) (node (lf 11476967587) (lf 3162443) (lf 11476967587) (lf 11476967587)) (node (lf 1564839) (lf 2080936) (lf 1564839) (lf 1564839)) (lf 123709085524113)) (node (node (lf 1187857) (lf 25502392412) (lf 1187857) (lf 1187857)) (node (lf 15503532199) (lf 3244399) (lf 15503532199) (lf 15503532199)) (node (lf 106115557138589) (lf 138550545711156) (lf 106115557138589) (lf 106115557138589)) (lf 68725987057755)) (node (node (lf 99516339626117) (lf 3260675) (lf 99516339626117) (lf 99516339626117)) (node (lf 130303739125925) (lf 12482723847) (lf 130303739125925) (lf 130303739125925)) (node (lf 175926223028256) (lf 2080835) (lf 175926223028256) (lf 175926223028256)) (lf 1843297)) (node (node (lf 8117414157133615890572) (lf 3522845) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106114751783085) (lf 123155772080156) (lf 106114751783085) (lf 106114751783085)) (node (lf 15906513101) (lf 15436775508) (lf 15906513101) (lf 15906513101)) (lf 1630363545496281130))) (node (node (node (lf 1188959098322862084) (lf 8855513644349823500462) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3557138469) (lf 3391829) (lf 3557138469) (lf 3557138469)) (node (lf 12953526441) (lf 123156845821996) (lf 12953526441) (lf 12953526441)) (lf 186923151433748)) (node (node (lf 14026940557) (lf 140754602934462) (lf 14026940557) (lf 14026940557)) (node (lf 828759099802173576) (lf 3187075) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 103915996946589) (lf 16107651130) (lf 103915996946589) (lf 103915996946589)) (lf 68725987057693)) (node (node (lf 153933775577108) (lf 3514795) (lf 153933775577108) (lf 153933775577108)) (node (lf 8707709976289488437388) (lf 1376280) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1614019) (lf 1966280) (lf 1614019) (lf 1614019)) (lf 9445746397716005191888)) (node (node (lf 18144022470681) (lf 3178801) (lf 18144022470681) (lf 18144022470681)) (node (lf 97318390276241) (lf 11544100908) (lf 97318390276241) (lf 97318390276241)) (node (lf 663631) (lf 15436873824) (lf 663631) (lf 663631)) (lf 1941613))) (node (node (node (lf 9887797112474236461060) (lf 9445818464107209818288) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 99517413531813) (lf 3244383) (lf 99517413531813) (lf 99517413531813)) (node (lf 104466222637226) (lf 105565196386356) (lf 104466222637226) (lf 104466222637226)) (lf 15101272277)) (node (node (lf 14027071633) (lf 141304359002305) (lf 14027071633) (lf 14027071633)) (node (lf 129204227498147) (lf 3416479) (lf 129204227498147) (lf 129204227498147)) (node (lf 35738356244511) (lf 15436611648) (lf 35738356244511) (lf 35738356244511)) (lf 123709890977949)) (node (node (lf 120409073885339) (lf 3178765) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819243183) (lf 15033171992) (lf 12819243183) (lf 12819243183)) (node (lf 1035941177416278210) (lf 15033172047) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 9445746397715736690848)) (node (node (lf 53330676293661) (lf 3506485) (lf 53330676293661) (lf 53330676293661)) (node (lf 132503030833297) (lf 1597608) (lf 132503030833297) (lf 132503030833297)) (node (lf 1695943) (lf 16913318012) (lf 1695943) (lf 1695943)) (lf 68726792233005)))) (node (node (node (node (lf 1597603) (lf 201218077605934) (lf 1597603) (lf 1597603)) (node (lf 1335331) (lf 3440961) (lf 1335331) (lf 1335331)) (node (lf 20669964324) (lf 1884328) (lf 20669964324) (lf 20669964324)) (lf 123709085556881)) (node (node (lf 253969) (lf 1745077) (lf 253969) (lf 253969)) (node (lf 11342766243) (lf 3514795) (lf 11342766243) (lf 11342766243)) (node (lf 103916399665309) (lf 123157382692916) (lf 103916399665309) (lf 103916399665309)) (lf 14832853147)) (node (node (lf 46731190542357) (lf 3195139) (lf 46731190542357) (lf 46731190542357)) (node (lf 26941055131661) (lf 10469212167) (lf 26941055131661) (lf 26941055131661)) (node (lf 17114325179) (lf 1884227) (lf 17114325179) (lf 17114325179)) (lf 140202833862875)) (node (node (lf 6936696433977169445004) (lf 3408153) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35737416605713) (lf 94568469331996) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436448837) (lf 2080847) (lf 5436448837) (lf 5436448837)) (lf 15503769766))) (node (node (node (lf 7231862348606289805445) (lf 140203907735727) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 93469629776035) (lf 3244363) (lf 93469629776035) (lf 93469629776035)) (node (lf 12752191654) (lf 98967589650476) (lf 12752191654) (lf 12752191654)) (lf 132506252353681)) (node (node (lf 3288473609) (lf 140203773386943) (lf 3288473609) (lf 3288473609)) (node (lf 15503515811) (lf 3285391) (lf 15503515811) (lf 15503515811)) (node (lf 139101174472885) (lf 17047126068) (lf 139101174472885) (lf 139101174472885)) (lf 68725718605909)) (node (node (lf 117110136348821) (lf 3293443) (lf 117110136348821) (lf 117110136348821)) (node (lf 130303739125901) (lf 1597447) (lf 130303739125901) (lf 130303739125901)) (node (lf 175926222913568) (lf 2080963) (lf 175926222913568) (lf 175926222913568)) (lf 1585320401457348640)) (node (node (lf 4228112411) (lf 3424547) (lf 4228112411) (lf 4228112411)) (node (lf 132503030849709) (lf 15436316700) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832738501) (lf 16107864148) (lf 14832738501) (lf 14832738501)) (lf 16040960235))) (node (node (node (lf 110512261177481) (lf 9372026984762097385646) (lf 110512261177481) (lf 110512261177481)) (node (lf 95119098552483) (lf 3424597) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115288703145) (lf 15436447788) (lf 106115288703145) (lf 106115288703145)) (lf 186922681532436)) (node (node (lf 10805715081) (lf 140203706269886) (lf 10805715081) (lf 10805715081)) (node (lf 1400875) (lf 3219847) (lf 1400875) (lf 1400875)) (node (lf 9298023808194401632412) (lf 13423345728) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 68725718556749)) (node (node (lf 153933775577096) (lf 3547567) (lf 153933775577096) (lf 153933775577096)) (node (lf 1433647) (lf 11543085080) (lf 1433647) (lf 1433647)) (node (lf 1630403) (lf 16913072252) (lf 1630403) (lf 1630403)) (lf 8302034753247350751392)) (node (node (lf 35736342749209) (lf 3309873) (lf 35736342749209) (lf 35736342749209)) (node (lf 132503030833321) (lf 12080971828) (lf 132503030833321) (lf 132503030833321)) (node (lf 778319) (lf 16107962464) (lf 778319) (lf 778319)) (lf 8389501035))) (node (node (node (lf 95118293082253) (lf 1153054011731607728) (lf 95118293082253) (lf 95118293082253)) (node (lf 99517145063557) (lf 3277151) (lf 99517145063557) (lf 99517145063557)) (node (lf 104466222637210) (lf 13087703092) (lf 104466222637210) (lf 104466222637210)) (lf 14564368585)) (node (node (lf 1220629) (lf 141304358904033) (lf 1220629) (lf 1220629)) (node (lf 129205167038635) (lf 3441021) (lf 129205167038635) (lf 129205167038635)) (node (lf 1432179320012783646) (lf 16107700288) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 123709890863261)) (node (node (lf 14631010459) (lf 3195149) (lf 14631010459) (lf 14631010459)) (node (lf 16040468655) (lf 1884184) (lf 16040468655) (lf 16040468655)) (node (lf 972891882211819716) (lf 1884239) (lf 972891882211819716) (lf 972891882211819716)) (lf 892997)) (node (node (lf 35736342700049) (lf 3359035) (lf 35736342700049) (lf 35736342700049)) (node (lf 132504104607913) (lf 1638568) (lf 132504104607913) (lf 132504104607913)) (node (lf 1827023) (lf 2080998) (lf 1827023) (lf 1827023)) (lf 132507057873069)))) (node (node (node (node (lf 13020446852) (lf 132507192090855) (lf 13020446852) (lf 13020446852)) (node (lf 1306066984232058915) (lf 3522881) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 20669964308) (lf 1966248) (lf 20669964308) (lf 20669964308)) (lf 132505178579089)) (node (node (lf 9961593105864873607174) (lf 2072701) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 127004935774371) (lf 3359083) (lf 127004935774371) (lf 127004935774371)) (node (lf 103916399599773) (lf 15436513332) (lf 103916399599773) (lf 103916399599773)) (lf 14967070875)) (node (node (lf 29138736029701) (lf 3227907) (lf 29138736029701) (lf 29138736029701)) (node (lf 59926672416805) (lf 1376263) (lf 59926672416805) (lf 59926672416805)) (node (lf 17114325167) (lf 1884355) (lf 17114325167) (lf 17114325167)) (lf 17114603743)) (node (node (lf 8117414157133615939732) (lf 3490073) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1369121227842879504) (lf 13423050780) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5167947789) (lf 2080975) (lf 5167947789) (lf 5167947789)) (lf 130857387475110))) (node (node (node (lf 73735) (lf 140203773485287) (lf 73735) (lf 73735)) (node (lf 3020202019) (lf 3342667) (lf 3020202019) (lf 3020202019)) (node (lf 12953526453) (lf 105564659515436) (lf 12953526453) (lf 12953526453)) (lf 1744981)) (node (node (lf 5436219409) (lf 140754603065566) (lf 5436219409) (lf 5436219409)) (node (lf 6789194545579406164104) (lf 3252619) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115557073053) (lf 12482895930) (lf 106115557073053) (lf 106115557073053)) (lf 68725987057749)) (node (node (lf 116558702747780) (lf 3416479) (lf 116558702747780) (lf 116558702747780)) (node (lf 6936768500368374268044) (lf 15033171975) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9445602264933595545776) (lf 15034024032) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1585320401457250336)) (node (node (lf 6375858207) (lf 3326247) (lf 6375858207) (lf 6375858207)) (node (lf 132503030849705) (lf 16107405340) (lf 132503030849705) (lf 132503030849705)) (node (lf 15906480325) (lf 138552693194836) (lf 15906480325) (lf 15906480325)) (lf 16040943787))) (node (node (node (lf 24740957921293) (lf 1153054011731837136) (lf 24740957921293) (lf 24740957921293)) (node (lf 99517145063587) (lf 3490133) (lf 99517145063587) (lf 99517145063587)) (node (lf 1531963) (lf 16107536428) (lf 1531963) (lf 1531963)) (lf 990910679573102740)) (node (node (lf 11879456905) (lf 141304359002353) (lf 11879456905) (lf 11879456905)) (node (lf 102816082665643) (lf 3375485) (lf 102816082665643) (lf 102816082665643)) (node (lf 1564735) (lf 116561118134336) (lf 1564735) (lf 1564735)) (lf 68725718556701)) (node (node (lf 1261025489527668744) (lf 3211529) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 4228259887) (lf 1638424) (lf 4228259887) (lf 4228259887)) (node (lf 117111478853765) (lf 2080968) (lf 117111478853765) (lf 117111478853765)) (lf 9445746397716005191840)) (node (node (lf 35736342732825) (lf 3326257) (lf 35736342732825) (lf 35736342732825)) (node (lf 106114751766673) (lf 12483625018) (lf 106114751766673) (lf 106114751766673)) (node (lf 909391) (lf 17047486560) (lf 909391) (lf 909391)) (lf 68726792478765))) (node (node (node (lf 112711552868493) (lf 1153054011597390000) (lf 112711552868493) (lf 112711552868493)) (node (lf 99517413499013) (lf 3318163) (lf 99517413499013) (lf 99517413499013)) (node (lf 103366643761306) (lf 13423247412) (lf 103366643761306) (lf 103366643761306)) (lf 15101272265)) (node (node (lf 29138736029715) (lf 141304358904001) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053937981860438178) (lf 3506557) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 17114341567) (lf 14228676692) (lf 17114341567) (lf 17114341567)) (lf 9298167940976811344076)) (node (node (lf 10478164982626875818004) (lf 3162383) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12819226795) (lf 1966104) (lf 12819226795) (lf 12819226795)) (node (lf 12175328519692063703106) (lf 1884367) (lf 12175328519692063703106) (lf 12175328519692063703106)) (lf 892965)) (node (node (lf 53330676293657) (lf 3277119) (lf 53330676293657) (lf 53330676293657)) (node (lf 132503030800529) (lf 1695912) (lf 132503030800529) (lf 132503030800529)) (node (lf 1958095) (lf 16913399932) (lf 1958095) (lf 1958095)) (lf 139104396091597)))))
set_option maxRecDepth 524288 in
private def p2170816 : Prog := (q (q (ReplayFast.packedGroup 6 0xb6000802783e2056c055813f015900060f8815b00020cec055811f06790006083810106e60d4403f835d068a0b44016803d008e00fc0428251020a02440ef800102f2091c114827f04ea0a7416082bf050e0a8c0a580d7004e024c0d58025005e073a080c1f102a6082c080815a820f05a4083815b03e202ac08f4169820e054e1028352820f08841bd4085833a0af411582a70352091c0cb808502a500b603f810704f609441338285057a0ad40a58229045607d406b816903f206ac0af8261005a039a102c39902b507c60ad837d03d302ac0f2835682ff0dec1b9804305d905f6002800304ed055e107839c82a7055c0a9417b833e0a2a0adc30b060a0c1c10583ab05f9050e0798231041a00a206ec0dd0739050609b8232823f082c0f1408d873609ec13383b080af023402b410b811a0eba077c08d01dd000e0468002800b02340024039811a00e2079c08d055d03c6046814081db023407640e9811a03c206fc08d0745036e04681428053023401440b9811a0e12056c113021902860888108812b04dc1d6408d82f605f40bf836706be08d408581e880af049c05c820500ae023404a409986da0ca416f80f306e90236076820101a1015e0938057017208140028363014203440f880ed01b6023404c40a180ae00140fe8095824e081406f8306811b02e4056809501190266144815a812b025404c80a081bf03a414840a1860e02e4093811b040a015c07680a10172025414c80df0051028606882010141015e093805b023d00b6016805682d708740b58218859b016c08e402782e6009a026c04d05990d661b3800306b10e3e05b811a86b30d9c002827081e706bc079434f813a001a153c1f5054d05160a28230869b05141d242798152051c08641cd835e08aa071c1b304d1037e06f80e30119010e0d9804304f1009e06b81d1039a00bc0378026868f08dc1d040938126039a103c20b0685045607e81150161079e10381e282b305640f340dd827e054406e814e8687071c11e822e864303d410c431d80fe0ae60d781cc854f08ac114816903560a32134c2b9045507b611582a7057d03ee02281b704d20e4a077c0ff01dd01ce07d818703d9017e176804b04ed016602c807300bd0bfe0d7838e85f705641a742cd80960cfa104c209045d075e0e381d683eb07d411442c385d6012c00341d7833e075a15ac07f02990ac603f814a853f0d6414f41d983060762044c08902190ab603d814a801f003c02a41cf8386073a0b9c17302ea073a137c2ff0006001413741c9839208ba14fc003053d0a9e133805285030c84002800305010a96025806a853f001419f4299824e007406740cd824e0e42065c0cd01960032144c1450235058e1ac80b9017a000c19f40a181a2033c0fe8005000602820a1c127028505560bd8154800b00140b140038006058a003c343000d0a0618e800684ef0d1c0034271869a001a137c2fb000d09b6166800682a7054c0034261850209da12ec28104dd000614f800082f30ab40bc4245856a0912126c2b504b9092e1448270810f0ac404341a3854a068a0f5c2c3054e07aa0d1c2990345021e1368086804f09840134001849a00020bcc24b000105760bc815c840b049c1d3417785fe0e52051c1770409004600880a2838705d40e14013801e004a10ac145046903760bf80dc842705fc109415b82fe08520aac15502b502fe07080be84c7098c013439b8092041a122c245000109f6161827c807300e41cd4195845207740ca43638172046a07cc23d074903de134822a81d703e407580f706c600a21ddc127077302f408d40f3809209e2074c0e901e600a21dbc037001903b607d80ed00510ea611f820b04310e5e107823084c70ab4131421f82e206fa0f6c201043505760ae821d043e05c40f68162872b0bec1cb82e282bb054c0aa815c8567090409f83a4815f042c05742af828e00a20bcc17f02f2087213cc10704f20ea41154295828a08ca05fc1ef017d0a4604a80b9019d0966157825883c3082c0f04193820e0e540c9428f836608aa0afc28f02bd09ce095810884d30a540c9425f84e6009a12ac25504d106060c0802705220acc12f43b5822202ac086428d851a057a1d9c07702950ec6024807f00a50aee0248194814b02940864267854a099a13fc07f057608a209ec027027a098c156827e875f00e401443ad80e2052a077c0ef00510b9e17382ee873305641cc42e785ce0bc4176820b075705640f041018156078a078c10101e200a2145c1590331037601c80dd0051090e121828b02bd094e129822887530ac415e43a7803a050a14ac2bd05270ac414a4143805202dc0a1811a849f0534141824f052606521d2c1c70465047e05c811e874704741d1811e8283050401443a381be00a21d0c20b04610e7e0fc8228873b04fc118439b81b600a2135c25504d507960ac81e4867f0cfc003438d844608941b742bb871a0532151c2a505450ae60e682b905760a821ccc0ab03c90e5e0de81bb02c50e56060827a872706dc1154391803a034a14bc0930209094e12882bc8183094c14b408b81a6034404580c0871f01fc0a5822b071b0a0c1c5c2bb057109260c681d8848f00041248246850f0954143438985760a4a1c3c00102be091c157828c84a3094413c427384be0acc1394385810200a2059c0ab0165) (q (ReplayFast.packedGroup 6 0x1460128230807f00bc01f404f82a203640854009823e0022011c0230011012e1da8008804f009c0044043872e0022020c157001100fe0ac8008807b0eac004403787520022018c0a7001100be0558008805b078c0044025841600260048001064d0026016810f005e00240448277013a0c12004c305005a043c017810300120294018802500bd00c6016810f02060024139802505d900be016813f06f90096112836b01f60b72007c00f004a0ab2016c02d044a0daa016c33b00060b72007c02d0186009415a80d7036601fc147804905820afc0ba806f04aa0a8c00781d1005e0232016c025056a035c0d9807f005a03941478049056e0b040ba806f04fa0954135800f04c604f414e81c3034204640628060805b04dc021830d00570c541da82f2804b0a0c1c5828e8017043c086400580060c44002802506d20004191800300160dba012c23d00060db2002c003000a00760008322800b000c1b78311000a0da4005c00b003a08a2002c003000a0db2005c00305820a1c1588137018100160018149022209e40e38029041203fc1a68005026a01ec084804f001602bc1d240058102001412481bb053d00760fc836e802301a401880668007000c0f8400986f6088c19340038012000c006c0010651000e000800300120cac11b801d028607fc0c383270416085a004c22300060dfc111800306f6082c0084003801200340018374801b00240e3837902f60d4a004c00900060dcc17d81e08013024411e8343041a071c103802905da02e400680088027004c0284023805203cc1088230803b0c9c10581c905ea0a0405581e680130024104817c801b06ec124400380060bfa004c1bd03b1000e00480030706088c00680098002002200dc08b003a00a2008c09506f500260088223026e0024194401180060cac001813706120ed41bd4009868e0c9a001c00900060036000832c801300040018009031e02640018009064a06bc03f813704d20704193820b046900260008003065204dc07c400781da086a002c0b9037a0922001c137005604dc00181390276001401181cd00fe06bc00382c1057a0afc134825505260a8c0ba800f032207440b2802f0301001607c803d06f1000e00182cb065e0014198807f000e035c004802500220732003c2b5000e0a0a004c1af00fe04f40498283054200b415a4005800604dc1d2823d0665000e0018137000a0d6c03f81730542001e1c581cc800b0d941d2823d06c1000e09b800900e201dc03f80050166046c00d8137001201c403b807f000a01f403a8117000604f406a807100ee01fc0c782e70166089c16680f706c6036c00e803f0586001c035809f043e003401b80cc807f02cc08d80bd038e0e9410a823d042600f61da8306800702cc08d82c9058a0b3c1b180bd01b60b34136801d0096000a002c00900fe01dc09b808f026e0014015c37d076a0c2a002c00900fe01dc03882e7026e0014011c373076a0c0a002c2cd0236030c0e383a5046a08f407081ef017e001401481bd030a07540cf835280370ddc18c82f106c602f4166835904e206f401182a480130244004401185820afc12a82a3001e00fc15c40098056002406b8010801300ac0048011829a0a0c1c5839e801300ac08b813701ca0e7c15b82c1057a0afc12a824b05260a8c00782e7027a0494036806f01de0154029831d001201040718011036a07ec0c88167007a0192008c11b016a006c0fb80c7015a0e1c043825d0021006e08d80b5019207ac05182ab0552091c126801a81c70d041a580f9069103261468243048e096c00dc01b0079023e09282f105de03e4175403d823602d404780c88057024409b802b01ae0534141838b039a08a411581a901c600f40ee824e81c7039c07140ef835a068a015c02b00a609941c4838b0329024e1c5822a805704dc015806f007a039c05980ef04d20bcc181809301c503be01e81a9035e038a073c0b301dd038e05982e301c60c0c04080e681ef0c6418980f9062d00ae08b8137005604f416883b5058d00ae01580e3007a02cc09b80ef812e0ed418a40e785c60bcc16683bb00d6008c13740e385c6036c17940c1876a0daa059c12502460b92056c1fb03ee057a050c1ad01ed004e14d82590025025e04d80a0812301dc048409587560d52001c003037a01aa049c3b902ed02460db804503d9023612f80e680cb091412b8012805b00bc0e8400d804201ac032800d034a00b2042c097069d01ee04b809d067d012603d80e2808f008419f400180020b7400082d30156011c16b82df04160562023c00105c100b60b681be804f03bc0594001804e000415981f0804f0004013837d067600b41b580490736064c13d82510352030414282bd05760d44042804706f5021611c83a5012a075a016c02700020df40e3815b033606640aa802d047a062407781d303720572016c379004f009c0ad80ab03ca00b400081e506860d4a023c1dd045100b61058352804f07a40ad400182b607c40008047004e0dac1b980490226064c0d781b106f60bb4098802c804f009c023c1f102b6011c1b980ab023e0dd2023c001008e0dac046833a808f011c04682050669011e0f8815b0156000408f836c807f01bc09e402d84760372000c1f102b60004016813f022608841bd817f06f208fc07e814f025e0c5414b81f904a5) (ReplayFast.packedGroup 4 0xe341b6800701d20094113803702d601041014009805e00b2003c38d000e04a4087800f06e1001e19b80290266089c00481f300220db41b8802500a203b40118007028e00cc03980670076006c0688161017601bc026806a80530ba41b6800903e60dc4012822f03820124030800700ce015414f80f30085007e04d8111005e03d4058400f827e007a004c36d060200241b88025064100261c6836d06e201c419b800f05d204cc180809700120132007c37104520b04143803505b2003c1d980610281007e075814e80230dc414a8371028a08b409183630022027c19f4011824604740d3811b017a0a7c05b8029003e0d8c02e833f0022013401c816d076d00e6091801102e20cfc04f80d2806b08040fe829e8043017c119401180ae049c0268011008e0cfc04f802100b600e406980cf02de02dc0658035005100e601c838f0215016e093829f02c60eec01c80ce808f015c023806a8023016c008406585aa000c187403180ca01b40184071821e04a406e4015802a00a2037c1cb037d00c60ed803080db020c0184069833e00c2033c18d006101960c5803080c30714018405f838e00c202ac1830061014e12080308023004406f403180020c9416d80310672000c029403186ea00041928303005e021408a400980620022029c22506d1))) (q (ReplayFast.packedGroup 3 0x1411b80068023008c000832300220c02001c2f900060c02009c22505e9003e007802105f204b4014812b02420c2417382f705a607c417e801b008a06dc03c81cd0126028413482c104ca09ac02c80630386005c00c80128043000c169401f80060082008c01f002100160618004805304a40084023860e00361c0800d05be008c1b68003067a04fc0254023831e0034112836c80430b7c1708025007a0b5a00dc05300d2017c010803101e10046008801b027e0c6200dc02b00350076027814e80370004186401180020c3403282250621003e1128300800f0074003838d044e003c19b837105b20014180400f86e2) (q (ReplayFast.packedGroup 2 0x5c01f8001063d002e001800d00020c6c08880130016005419a4007801e001a004c00d002e0022002c01f0009004e054801a80070b4c00080130005001e00c8006803704340a381f0803304fc0f84017804a07c2008c23f03e1002e0888026800b001419b4007821e007400540058602008c00881f105b2) (ReplayFast.packedGroup 1 0x1000600240118011000d0006000800905e9000e001800d0016003c1128004801f))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2170816 : (runProg 5 (evenMask 217) (s2170816,get4 s2170816 0) p2170816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h50 h58 h60 h64 h75 h91 h107 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u59 := (R (R (R u60 (R (R (R Z3075 u28 28) u44 44) u58 58) 60) u64 64) u188 188)
  have u52 := (R (R (R u60 (R (R (R Z3078 u28 28) u44 44) u58 58) 60) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u52 (R u50 Z2649 50) 52) 60)
  have u56 := (R u60 (R u52 (R u50 Z2658 50) 52) 60)
  have u36 := (R u60 (R u52 (R u50 Z2661 50) 52) 60)
  have u20 := (R u60 (R u52 (R u50 Z2662 50) 52) 60)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have good : Claims4 f s2170816 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2795,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z799,Z3613,Z799,Z799⟩,⟨Z1228,(R Z3990 u20 20),Z1228,Z1228⟩,⟨(R (R Z2034 u36 36) u56 56),(R (R Z4164 u56 56) u63 63),(R (R Z2034 u36 36) u56 56),(R (R Z2034 u36 36) u56 56)⟩⟩,⟨⟨Z290,(R u122 (R u121 Z2978 121) 122),Z290,Z290⟩,⟨(R Z914 u114 114),Z3759,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1527,Z4024,Z1527,Z1527⟩,(R u37 Z2291 37)⟩,⟨⟨Z444,Z3300,Z444,Z444⟩,⟨(R Z1075 u69 69),Z3879,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1588,Z4089,Z1588,Z1588⟩,Z2382⟩,⟨⟨(R Z676 u30 30),Z3385,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u71 Z1171 71),(R (R Z3959 u63 63) u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u101 Z1901 101),(R Z4124 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R (R (R Z2641 u113 113) u116 116) u123 123)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2834,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),Z3620,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1335 u89 89),(R Z3997 u20 20),(R Z1335 u89 89),(R Z1335 u89 89)⟩,Z2054⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨(R u91 Z948 91),Z3820,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1537,(R Z4030 u56 56),Z1537,Z1537⟩,Z2329⟩,⟨⟨Z456,Z3322,Z456,Z456⟩,⟨(R Z1101 u30 30),Z3901,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1606,(R Z4095 u56 56),Z1606,Z1606⟩,(R u107 Z2420 107)⟩,⟨⟨Z703,Z3439,Z703,Z703⟩,⟨Z1209,Z3971,Z1209,Z1209⟩,⟨(R u37 Z1913 37),Z4133,(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2850,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u50 Z873 50),Z3689,(R u50 Z873 50),(R u50 Z873 50)⟩,⟨(R u91 Z1422 91),Z4008,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R (R (R Z2138 u41 41) u44 44) u58 58)⟩,⟨⟨(R u71 Z362 71),(R (R Z3259 u123 123) u125 125),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1018 u116 116),Z3861,(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z1542,Z4058,Z1542,Z1542⟩,Z2342⟩,⟨⟨(R (R Z568 u11 11) u44 44),Z3333,(R (R Z568 u11 11) u44 44),(R (R Z568 u11 11) u44 44)⟩,⟨Z1126,(R Z3929 u51 51),Z1126,Z1126⟩,⟨Z1655,(R (R Z4109 u36 36) u51 51),Z1655,Z1655⟩,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z758,Z3534,Z758,Z758⟩,⟨Z1217,(R Z3979 u63 63),Z1217,Z1217⟩,⟨(R u101 Z1939 101),(R Z4139 u63 63),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨Z264,(R Z2907 u116 116),Z264,Z264⟩,⟨Z895,Z3739,Z895,Z895⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),(R Z4016 u63 63),(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,(R (R u107 (R Z2217 u105 105) 107) u123 123)⟩,⟨⟨(R u71 Z368 71),Z3293,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1054,Z3874,Z1054,Z1054⟩,⟨Z1555,Z4072,Z1555,Z1555⟩,Z2356⟩,⟨⟨Z602,Z3353,Z602,Z602⟩,⟨(R u71 Z1161 71),(R Z3951 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z1799 107),Z4115,(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z2485⟩,⟨⟨Z771,Z3566,Z771,Z771⟩,⟨Z1223,(R Z3984 u20 20),Z1223,Z1223⟩,⟨(R u101 (R u71 Z1988 71) 101),(R (R Z4158 u51 51) u56 56),(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩,(R u50 Z2771 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2804 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z804,Z3615,Z804,Z804⟩,⟨Z1288,(R Z3992 u20 20),Z1288,Z1288⟩,⟨Z2051,(R Z4167 u63 63),Z2051,Z2051⟩⟩,⟨⟨Z293,(R u122 (R u121 Z2979 121) 122),Z293,Z293⟩,⟨(R (R (R Z942 u20 20) u27 27) u51 51),Z3762,(R (R (R Z942 u20 20) u27 27) u51 51),(R (R (R Z942 u20 20) u27 27) u51 51)⟩,⟨Z1531,Z4025,Z1531,Z1531⟩,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z452,Z3318,Z452,Z452⟩,⟨Z1076,Z3881,Z1076,Z1076⟩,⟨(R u91 Z1590 91),Z4090,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R Z2408 u43 43) u63 63)⟩,⟨⟨(R Z678 u30 30),Z3386,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u71 Z1172 71),(R Z3960 u20 20),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z4125 u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R (R (R Z2642 u113 113) u116 116) u123 123)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2837,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z843 65),Z3661,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u91 (R u75 Z1384 75) 91),(R (R Z3998 u20 20) u63 63),(R u91 (R u75 Z1384 75) 91),(R u91 (R u75 Z1384 75) 91)⟩,Z2055⟩,⟨⟨Z334,(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),Z334,Z334⟩,⟨(R u91 Z952 91),Z3821,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1538,Z4032,Z1538,Z1538⟩,Z2332⟩,⟨⟨Z483,Z3323,Z483,Z483⟩,⟨Z1109,Z3907,Z1109,Z1109⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z4101 u63 63),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2435⟩,⟨⟨Z704,Z3458,Z704,Z704⟩,⟨Z1210,Z3973,Z1210,Z1210⟩,⟨(R u101 Z1934 101),(R Z4135 u51 51),(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R (R Z2722 u49 49) u61 61)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z2855,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u50 Z882 50),Z3708,(R u50 Z882 50),(R u50 Z882 50)⟩,⟨(R u91 Z1425 91),Z4010,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R (R (R Z2140 u41 41) u44 44) u58 58)⟩,⟨⟨(R u71 Z364 71),(R (R Z3260 u123 123) u125 125),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1021 u116 116),Z3866,(R Z1021 u116 116),(R Z1021 u116 116)⟩,⟨Z1543,(R Z4061 u56 56),Z1543,Z1543⟩,Z2345⟩,⟨⟨(R (R (R Z569 u11 11) u28 28) u44 44),Z3337,(R (R (R Z569 u11 11) u28 28) u44 44),(R (R (R Z569 u11 11) u28 28) u44 44)⟩,⟨Z1128,(R (R Z3940 u20 20) u76 76),Z1128,Z1128⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z4110 u36 36) u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2482⟩,⟨⟨Z759,Z3545,Z759,Z759⟩,⟨Z1220,(R Z3980 u20 20),Z1220,Z1220⟩,⟨(R u37 (R u7 Z1962 7) 37),(R Z4148 u51 51),(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,Z2753⟩⟩,⟨⟨⟨(R Z269 u5 5),Z2909,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z901,Z3753,Z901,Z901⟩,⟨(R (R Z1495 u89 89) u125 125),Z4019,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,(R u107 Z2250 107)⟩,⟨⟨(R u71 Z369 71),Z3294,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1056,Z3875,Z1056,Z1056⟩,⟨Z1556,(R Z4074 u51 51),Z1556,Z1556⟩,Z2359⟩,⟨⟨Z635,Z3372,Z635,Z635⟩,⟨(R u71 Z1163 71),(R Z3953 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1814 u67 67),Z4118,(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2486⟩,⟨⟨Z774,Z3569,Z774,Z774⟩,⟨Z1224,(R Z3986 u20 20),Z1224,Z1224⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z4160 u51 51),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,Z2773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z2831 u51 51) u56 56) u63 63),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z811,Z3616,Z811,Z811⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R Z3994 u20 20) u51 51),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,Z2052⟩,⟨⟨(R u7 Z304 7),(R u122 (R u121 Z2982 121) 122),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u91 Z945 91),Z3763,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1532,Z4027,Z1532,Z1532⟩,(R u101 Z2311 101)⟩,⟨⟨Z453,Z3319,Z453,Z453⟩,⟨Z1079,Z3897,Z1079,Z1079⟩,⟨(R u91 Z1592 91),(R Z4093 u51 51),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2411⟩,⟨⟨Z699,Z3433,Z699,Z699⟩,⟨Z1196,Z3961,Z1196,Z1196⟩,⟨(R u37 Z1906 37),(R Z4130 u63 63),(R u37 Z1906 37),(R u37 Z1906 37)⟩,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩⟩,⟨⟨⟨Z87,Z2841,Z87,Z87⟩,⟨(R (R Z859 u89 89) u113 113),Z3665,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),Z3999,(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩,Z2057⟩,⟨⟨(R u7 Z340 7),Z3257,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z958 91),Z3823,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1539,(R Z4033 u63 63),Z1539,Z1539⟩,Z2335⟩,⟨⟨Z485,Z3325,Z485,Z485⟩,⟨Z1112,Z3912,Z1112,Z1112⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z4102 u63 63),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u7 Z719 7),Z3481,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1212,(R Z3975 u51 51),Z1212,Z1212⟩,⟨(R u101 Z1936 101),(R Z4136 u56 56),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u101 Z2729 101)⟩⟩,⟨⟨⟨Z186,Z2857,Z186,Z186⟩,⟨Z891,Z3710,Z891,Z891⟩,⟨Z1431,(R Z4012 u51 51),Z1431,Z1431⟩,(R (R (R Z2141 u41 41) u44 44) u58 58)⟩,⟨⟨(R u71 Z365 71),(R (R Z3263 u123 123) u125 125),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1023,Z3868,Z1023,Z1023⟩,⟨Z1550,(R Z4067 u36 36),Z1550,Z1550⟩,Z2346⟩,⟨⟨(R (R (R Z571 u11 11) u28 28) u44 44),Z3339,(R (R (R Z571 u11 11) u28 28) u44 44),(R (R (R Z571 u11 11) u28 28) u44 44)⟩,⟨Z1129,(R Z3941 u76 76),Z1129,Z1129⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z4112 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2483⟩,⟨⟨Z764,Z3550,Z764,Z764⟩,⟨Z1221,(R Z3981 u20 20),Z1221,Z1221⟩,⟨(R u37 (R u7 Z1973 7) 37),(R Z4149 u56 56),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,(R u50 Z2758 50)⟩⟩,⟨⟨⟨Z287,(R Z2910 u116 116),Z287,Z287⟩,⟨Z904,Z3754,Z904,Z904⟩,⟨(R (R Z1496 u89 89) u125 125),Z4021,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,(R u107 Z2251 107)⟩,⟨⟨Z440,Z3298,Z440,Z440⟩,⟨Z1058,Z3876,Z1058,Z1058⟩,⟨(R (R Z1579 u27 27) u63 63),(R Z4075 u56 56),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,Z2370⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z3373,(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,⟨(R u71 Z1165 71),(R (R Z3955 u51 51) u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1865 u116 116),(R Z4122 u51 51),(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u52 (R u50 Z2553 50) 52)⟩,⟨⟨Z775,Z3589,Z775,Z775⟩,⟨Z1226,(R (R Z3987 u20 20) u36 36),Z1226,Z1226⟩,⟨(R u101 (R u71 Z1999 71) 101),(R (R Z4161 u51 51) u63 63),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,Z2783⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z2833,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,⟨(R (R Z833 u25 25) u49 49),Z3619,(R (R Z833 u25 25) u49 49),(R (R Z833 u25 25) u49 49)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R Z3995 u20 20) u56 56),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,Z2053⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3158,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z947,Z3801,Z947,Z947⟩,⟨Z1534,(R Z4029 u51 51),Z1534,Z1534⟩,(R u101 Z2317 101)⟩,⟨⟨Z454,Z3321,Z454,Z454⟩,⟨Z1089,(R Z3899 u20 20),Z1089,Z1089⟩,⟨(R u91 Z1597 91),(R Z4094 u51 51),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u107 Z2414 107)⟩,⟨⟨Z701,Z3437,Z701,Z701⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z3968 u36 36),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u37 Z1912 37),(R Z4131 u63 63),(R u37 Z1912 37),(R u37 Z1912 37)⟩,(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2843,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u50 Z871 50),Z3670,(R u50 Z871 50),(R u50 Z871 50)⟩,⟨(R u91 Z1421 91),Z4002,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2117⟩,⟨⟨(R u7 Z344 7),(R (R Z3258 u123 123) u125 125),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1017,Z3854,Z1017,Z1017⟩,⟨Z1540,Z4054,Z1540,Z1540⟩,Z2341⟩,⟨⟨(R (R Z488 u73 73) u76 76),Z3331,(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,⟨Z1123,Z3925,Z1123,Z1123⟩,⟨Z1654,(R Z4107 u36 36),Z1654,Z1654⟩,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u7 Z725 7),Z3506,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1215,(R Z3976 u56 56),Z1215,Z1215⟩,⟨(R u101 Z1937 101),Z4138,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u101 Z2742 101)⟩⟩,⟨⟨⟨Z261,(R Z2906 u116 116),Z261,Z261⟩,⟨Z892,Z3713,Z892,Z892⟩,⟨Z1447,(R Z4013 u56 56),Z1447,Z1447⟩,(R Z2165 u105 105)⟩,⟨⟨(R u71 Z366 71),Z3292,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1051,Z3873,Z1051,Z1051⟩,⟨Z1553,Z4070,Z1553,Z1553⟩,Z2348⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z3352,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u7 Z1137 7),(R (R Z3948 u36 36) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1753,(R (R Z4113 u36 36) u63 63),Z1753,Z1753⟩,Z2484⟩,⟨⟨Z770,Z3551,Z770,Z770⟩,⟨Z1222,(R Z3983 u20 20),Z1222,Z1222⟩,⟨(R u37 (R u7 Z1974 7) 37),(R Z4152 u63 63),(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,Z2762⟩⟩,⟨⟨⟨Z289,(R Z2911 u116 116),Z289,Z289⟩,⟨Z907,Z3756,Z907,Z907⟩,⟨(R (R Z1498 u89 89) u125 125),(R Z4022 u36 36),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,(R u107 Z2254 107)⟩,⟨⟨Z443,Z3299,Z443,Z443⟩,⟨(R Z1072 u69 69),Z3878,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u91 Z1586 91),Z4086,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2376⟩,⟨⟨(R Z675 u30 30),Z3382,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u71 Z1169 71),(R (R Z3956 u56 56) u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z4123 u51 51),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,(R u52 (R u50 Z2554 50) 52)⟩,⟨⟨Z777,Z3610,Z777,Z777⟩,⟨Z1227,(R Z3989 u20 20),Z1227,Z1227⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z4163 u56 56),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,Z2793⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2170816 ok2170816)
