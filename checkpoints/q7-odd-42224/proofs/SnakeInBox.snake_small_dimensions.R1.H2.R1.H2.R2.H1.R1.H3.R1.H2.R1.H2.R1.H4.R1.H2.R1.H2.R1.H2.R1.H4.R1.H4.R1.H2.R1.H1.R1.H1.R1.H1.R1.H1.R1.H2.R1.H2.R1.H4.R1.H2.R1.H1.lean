import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s2296214 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16913031292) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486285992611741450374) (lf 5839151123) (lf 3227907)) (node (lf 5435957257) (lf 91880723694654925561987088) (lf 123709890978005) (lf 3195211)) (node (lf 10330573015638421438472) (lf 483357) (lf 6913024035) (lf 11275395112)) (node (lf 53328528744465) (lf 1613893) (lf 202317522370640) (lf 13892911144))) (node (node (node (lf 13221601413) (lf 15436775526) (lf 13221601413) (lf 13221601413)) (lf 6789194545579406164104) (lf 1761367) (lf 3408153)) (node (lf 7748434236364146507923) (lf 3959873587) (lf 9298167940976811344076) (lf 3440993)) (node (lf 7969822190145161576584) (lf 69823350956079) (lf 128108608643271) (lf 1736839)) (node (lf 106113677861009) (lf 1477229061658427400) (lf 1859795) (lf 123156845821996))) (node (node (lf 1677795333) (lf 130303739125901) (lf 999917878962077846) (lf 3375413)) (node (lf 954846693886673028) (lf 11437512784544503578646) (lf 140202699612319) (lf 3285391)) (node (lf 121506572230805) (lf 140200686117047) (lf 15906726059) (lf 10201096216)) (node (lf 2751766563) (lf 14027432133) (lf 8523849851) (lf 12482797626))) (node (node (lf 112710479093893) (lf 11745452199) (lf 1008925627905638552) (lf 3408193)) (node (lf 118209782210711) (lf 106115288604825) (lf 12986944728738332016672) (lf 3441021)) (node (lf 12819112095) (lf 106115288670369) (lf 7449960551) (lf 13087506460)) (node (lf 1368103) (lf 1695943) (lf 69827243663423) (lf 123158187999296)))) (node (node (node (node (lf 1597573) (lf 14362001487) (lf 1597573) (lf 1597573)) (lf 1333091880732508196) (lf 14295916691) (lf 3350935)) (node (lf 14026940557) (lf 106114751766697) (lf 121510733455517) (lf 3227987)) (node (lf 119307280507029) (lf 532525) (lf 1053968771877191842) (lf 12214919222)) (node (lf 87046201075363972919820304) (lf 116561924366530) (lf 202317522141232) (lf 126455112319016))) (node (node (node (lf 7231862348606289805445) (lf 126458199326806) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118009301034123400) (lf 65427317907479) (lf 3522841)) (node (lf 15944596496389) (lf 12282388643) (lf 69825498701915) (lf 3539297)) (node (lf 102815008792731) (lf 69823216705591) (lf 128108608413863) (lf 15033491552)) (node (lf 1335331) (lf 1679555) (lf 8523800679) (lf 102266795671606))) (node (node (lf 2751602697) (lf 1062946280693907620) (lf 53332287348761) (lf 3506485)) (node (lf 30238650343447) (lf 105015777091735) (lf 9371954918370892693662) (lf 3457393)) (node (lf 990879889489084556) (lf 105015911309471) (lf 893035) (lf 14228324376)) (node (lf 3020234789) (lf 14832738501) (lf 8523833451) (lf 14228602938))) (node (node (lf 9961593105864873607174) (lf 16040452263) (lf 14967087323) (lf 3522881)) (node (lf 7896026205551422750854) (lf 864792845495894168) (lf 123710025179297) (lf 3359103)) (node (lf 14966579355) (lf 106115624206496) (lf 7449927727) (lf 117658213859356)) (node (lf 56628540137507) (lf 6510223437) (lf 14093884496544902529086) (lf 1695811)))) (node (node (node (node (lf 1597587) (lf 15435874383) (lf 1597587) (lf 1597587)) (lf 92919941079177) (lf 8043744303020015894674) (lf 3162383)) (node (lf 14027071633) (lf 864788446912544936) (lf 123709890928797) (lf 3473751)) (node (lf 119307280507017) (lf 1024045) (lf 195719646969892) (lf 12886007872)) (node (lf 106113677910169) (lf 98531217821735768159698950) (lf 974899) (lf 102266124582956))) (node (node (node (lf 319495) (lf 138553498501216) (lf 319495) (lf 319495)) (lf 129205167038635) (lf 103367511432038939215052822) (lf 3211559)) (node (lf 86321931657363) (lf 837769598262853778) (lf 69825364451415) (lf 3457381)) (node (lf 120409073868947) (lf 96111964126363120197550110) (lf 1044962122311188646) (lf 16912539772)) (node (lf 12013838499) (lf 1925327) (lf 7986798647) (lf 13893025846))) (node (node (lf 92919001325701) (lf 3288719399) (lf 14564384981) (lf 3424567)) (node (lf 47832447049751) (lf 855785096552431766) (lf 53332690051153) (lf 3359091)) (node (lf 4228128799) (lf 9371810785588483047582) (lf 8389501005) (lf 138548666662936)) (node (lf 368677) (lf 14832738445) (lf 1711436586065690716) (lf 138550948364346))) (node (node (lf 1302663) (lf 3288719401) (lf 14967070875) (lf 3342663)) (node (lf 48929945346069) (lf 855786745484361882) (lf 1013431976714698912) (lf 3473791)) (node (lf 1318945) (lf 565315) (lf 140203773485231) (lf 139648446742556)) (node (lf 100616656707747) (lf 6510223377) (lf 17114710238) (lf 1736899)))) (node (node (node (node (lf 4630683653) (lf 17046683727) (lf 4630683653) (lf 4630683653)) (lf 128105521160357) (lf 990910679573217428) (lf 3326223)) (node (lf 10134659219) (lf 1466419) (lf 139103053717709) (lf 3277149)) (node (lf 6789122479188201341064) (lf 69823350956091) (lf 13208400242012121219110) (lf 1695751)) (node (lf 123705863938201) (lf 4765294601) (lf 811091) (lf 11543371820))) (node (node (node (lf 1368199) (lf 139654889193596) (lf 1368199) (lf 1368199)) (lf 1417261) (lf 122609976533143) (lf 3457321)) (node (lf 117108525703317) (lf 34638307581975) (lf 140202833862875) (lf 3408231)) (node (lf 6241394717) (lf 106115691405471) (lf 15638249640) (lf 94568200896536)) (node (lf 12013887651) (lf 1053962173398220994) (lf 1900728) (lf 126456051843126))) (node (node (lf 86321394720901) (lf 7449600047) (lf 14564384921) (lf 3244349)) (node (lf 118207768879251) (lf 12953526455) (lf 53332287299617) (lf 3219847)) (node (lf 6375858207) (lf 4362477601) (lf 138554371817644) (lf 100066027552796)) (node (lf 94569275629730) (lf 647239) (lf 16980476124) (lf 12885549120))) (node (node (lf 1695919) (lf 35737416572945) (lf 68725987057741) (lf 3457353)) (node (lf 10330320810210796666888) (lf 102816283967642) (lf 843875) (lf 10201653272)) (node (lf 35736342732825) (lf 1614019) (lf 1144045712696787118) (lf 105564391079976)) (node (lf 127005338427555) (lf 123159329751244) (lf 140203706269886) (lf 15033983072))))) (node (node (node (node (node (lf 1106053) (lf 17047249022) (lf 1106053) (lf 1106053)) (lf 8486322021408760414342) (lf 12470404365078690807826) (lf 3252619)) (node (lf 5436219409) (lf 97318524526761) (lf 139103322218715) (lf 3244363)) (node (lf 88520954929301) (lf 1024059) (lf 15772475619) (lf 11543085063)) (node (lf 53330676293657) (lf 630853) (lf 202317522370608) (lf 14228455464))) (node (node (node (lf 11074183301) (lf 16913170556) (lf 11074183301) (lf 11074183301)) (lf 8560118009301034123428) (lf 47834326425623) (lf 3424537)) (node (lf 1220629) (lf 3691405347) (lf 8265136760400524181660) (lf 3473761)) (node (lf 7969822190145161560200) (lf 69823350956063) (lf 128108608643239) (lf 14362001415)) (node (lf 123708011454617) (lf 1477229061658411016) (lf 1859763) (lf 126455380754476))) (node (node (lf 2751537157) (lf 130304007577765) (lf 999917328870719638) (lf 3391797)) (node (lf 1237015) (lf 11437512780695877238806) (lf 140202699579551) (lf 3375473)) (node (lf 121506572230797) (lf 140200686117039) (lf 16040943787) (lf 13087473688)) (node (lf 2751766563) (lf 14832771277) (lf 8389615723) (lf 13087752250))) (node (node (lf 112711552966797) (lf 12819226795) (lf 1794139) (lf 3440961)) (node (lf 6715326495144419672198) (lf 12953526441) (lf 12986944727638820388896) (lf 3473789)) (node (lf 14966595743) (lf 869299194036617376) (lf 8523735147) (lf 10469629980)) (node (lf 30239321546787) (lf 1827023) (lf 69826975096895) (lf 126456722931776)))) (node (node (node (node (lf 1204359) (lf 14362992726) (lf 1204359) (lf 1204359)) (lf 1333088032240467976) (lf 14698602707) (lf 3449251)) (node (lf 10805715081) (lf 97318390276241) (lf 139103053766813) (lf 3277139)) (node (lf 88520954929289) (lf 532509) (lf 7315431461) (lf 12482723847)) (node (lf 88521357631641) (lf 112163408068740) (lf 202317387923504) (lf 138549740404776))) (node (node (node (lf 1105927) (lf 138552827412566) (lf 1105927) (lf 1105927)) (lf 102816082665643) (lf 103367511432038939215151174) (lf 3244315)) (node (lf 1946361877) (lf 12282388627) (lf 69825498701911) (lf 3375461)) (node (lf 102814874558611) (lf 69823216705583) (lf 131407143526567) (lf 15435874311)) (node (lf 2617548835) (lf 1794253) (lf 8523800663) (lf 105565330604086))) (node (node (lf 2751668233) (lf 1062946280693907596) (lf 5973401625) (lf 3522869)) (node (lf 47830836387863) (lf 855785096552530086) (lf 9371950412022486253726) (lf 3482023)) (node (lf 990878240020267148) (lf 140200551866551) (lf 1024109) (lf 117657945423896)) (node (lf 2751766533) (lf 15906480325) (lf 8523833435) (lf 117660227125306))) (node (node (lf 1187975) (lf 16040583343) (lf 14832853203) (lf 3547567)) (node (lf 1253401) (lf 105015911276699) (lf 1013431976714764496) (lf 3383707)) (node (lf 12819095703) (lf 869299194036617376) (lf 8523735087) (lf 123155772080156)) (node (lf 56628540203047) (lf 663629) (lf 14093884496544902398014) (lf 1597519)))) (node (node (node (node (lf 1597603) (lf 15436734566) (lf 1597603) (lf 1597603)) (lf 128104984289447) (lf 121510330785989) (lf 3211535)) (node (lf 14027202705) (lf 797232803100295312) (lf 139103322218701) (lf 3490135)) (node (lf 101715631349909) (lf 1024029) (lf 195720318058532) (lf 1597447)) (node (lf 123708011454623) (lf 963883583311200390) (lf 1007715) (lf 105564659515436))) (node (node (node (lf 581639) (lf 139653010145376) (lf 581639) (lf 581639)) (lf 129205167022243) (lf 122610110882003) (lf 3375401)) (node (lf 117108257235091) (lf 303125) (lf 52232909938719) (lf 3506533)) (node (lf 981871590655615122) (lf 96114251527134608856825886) (lf 1071984270166769830) (lf 17046757502)) (node (lf 15235063971) (lf 1794243) (lf 7986667575) (lf 14228570166))) (node (node (lf 92919001391241) (lf 7449485359) (lf 119311441764505) (lf 3473719)) (node (lf 84023517546408279781031942) (lf 855784546461073558) (lf 53332690051105) (lf 3252619)) (node (lf 6375612447) (lf 1581121) (lf 139104127639725) (lf 139648178307096)) (node (lf 303109) (lf 8707854109071898083468) (lf 16980476124) (lf 139650460008506))) (node (node (lf 1433735) (lf 4362477615) (lf 999920078253867162) (lf 3375433)) (node (lf 18143619768329) (lf 104466155454634) (lf 1013431976446263456) (lf 3506559)) (node (lf 35736342749209) (lf 581699) (lf 140203773452463) (lf 94569274638376)) (node (lf 127004935774371) (lf 663569) (lf 17114710206) (lf 14362001475)))) (node (node (node (node (lf 10000343173) (lf 17047347326) (lf 10000343173) (lf 10000343173)) (lf 128104447385737) (lf 972894631594852500) (lf 3178773)) (node (lf 10403094675) (lf 450611) (lf 121510330736797) (lf 3211615)) (node (lf 7969714099905612644488) (lf 35738356211759) (lf 13208400238163494748198) (lf 1105999)) (node (lf 106113677893777) (lf 5973254153) (lf 811059) (lf 13892943916))) (node (node (lf 1630343) (lf 97318390292645) (lf 999917878962176198) (lf 3506473)) (node (lf 117108257235077) (lf 65425170161703) (lf 140202833862871) (lf 3424615)) (node (lf 88521223397525) (lf 140200686117051) (lf 1925227) (lf 100065759117336)) (node (lf 15235113123) (lf 6241755205) (lf 1769656) (lf 138550679928886))) (node (node (lf 95117487743109) (lf 11879702695) (lf 15101272277) (lf 3277119)) (node (lf 100615985504407) (lf 101717107875993) (lf 12986944728738600517712) (lf 3375485)) (node (lf 86441664369572614550798358) (lf 1441187619047604256) (lf 130307833036972) (lf 102265050841116)) (node (lf 92370051022980) (lf 778319) (lf 16980476124) (lf 13893107776))) (node (node (lf 927837191354318982) (lf 4362477609) (lf 53332555702301) (lf 3490121)) (node (lf 10330573015638421454868) (lf 855786745484361882) (lf 876643) (lf 10469212167)) (node (lf 53328528777241) (lf 1630403) (lf 1144045712428351662) (lf 11274838056)) (node (lf 127005875298467) (lf 114912791199888) (lf 3162371) (lf 15435874371))))) (node (node (node (node (node (lf 1204357) (lf 1736783) (lf 1204357) (lf 1204357)) (lf 1384489) (lf 14430150867) (lf 3285391)) (node (lf 10805715085) (lf 106114751783085) (lf 123709890977949) (lf 3260747)) (node (lf 84122774184073) (lf 3959791645) (lf 15504007331) (lf 11543830572)) (node (lf 53330676293649) (lf 565253) (lf 1657385143260282928) (lf 117659019165736))) (node (node (node (lf 13221666949) (lf 17047388286) (lf 13221666949) (lf 13221666949)) (lf 8560081976655523119240) (lf 65427317907527) (lf 3473689)) (node (lf 15944596496403) (lf 3691405331) (lf 1826911) (lf 3490145)) (node (lf 32437673631771) (lf 34638576148527) (lf 131407277777095) (lf 14362402902)) (node (lf 123708011454609) (lf 12175328519692063703106) (lf 1728691) (lf 138550008840236))) (node (node (lf 22541666230281) (lf 130303739076749) (lf 1777753) (lf 3424565)) (node (lf 30238247673875) (lf 11437512784544503480342) (lf 8265145767599913156766) (lf 3408241)) (node (lf 720662262378037388) (lf 140200686117023) (lf 1071986469458690218) (lf 10201194520)) (node (lf 303139) (lf 15906513101) (lf 8389615707) (lf 12482895930))) (node (node (lf 918828891648401540) (lf 16040452267) (lf 6376104027) (lf 3473729)) (node (lf 7895918115861830975622) (lf 12953526425) (lf 123710025212121) (lf 3506557)) (node (lf 10671579287) (lf 106115624272048) (lf 7449960495) (lf 13892812828)) (node (lf 30239724216359) (lf 1958095) (lf 69826438225983) (lf 138551351017536)))) (node (node (node (node (lf 1335431) (lf 15033172047) (lf 1335431) (lf 1335431)) (lf 1333091880732508168) (lf 14430134419) (lf 3482023)) (node (lf 11879456905) (lf 106114751766673) (lf 123709890928845) (lf 3359063)) (node (lf 101715631349911) (lf 1024065) (lf 195720318304324) (lf 12483354682)) (node (lf 106113677910173) (lf 1630279) (lf 1007735) (lf 139649252048936))) (node (node (node (lf 73735) (lf 139652339056726) (lf 73735) (lf 73735)) (lf 102815948431523) (lf 103367511432038939215151126) (lf 3440927)) (node (lf 1677893637) (lf 12550824099) (lf 53332690001951) (lf 3391845)) (node (lf 120409073885339) (lf 69823216672815) (lf 1071984270166999238) (lf 15436144742)) (node (lf 11208532131) (lf 1925325) (lf 8523800631) (lf 13087719478))) (node (node (lf 84122371432581) (lf 1062944631225090188) (lf 6510288921) (lf 3359031)) (node (lf 47832447000599) (lf 855785096552530070) (lf 1843297) (lf 3506545)) (node (lf 990879889489035404) (lf 140200551866543) (lf 893005) (lf 123155503644696)) (node (lf 335909) (lf 13758931085) (lf 8523833403) (lf 123157785346106))) (node (node (lf 1302673) (lf 8781505959783715651750) (lf 14832853147) (lf 3211591)) (node (lf 18143619768341) (lf 105015911211163) (lf 8302034753247350751392) (lf 3408255)) (node (lf 14966579351) (lf 106115221553312) (lf 140203773485287) (lf 126454307012636)) (node (lf 88859811120685952352403462) (lf 6510223437) (lf 14093884496544365527102) (lf 1695939)))) (node (node (node (node (lf 873787397950718084) (lf 16912449615) (lf 873787397950718084) (lf 873787397950718084)) (lf 128105521160359) (lf 121510330785941) (lf 3244303)) (node (lf 7674638256168252833928) (lf 864788446912512144) (lf 123709890863261) (lf 3539287)) (node (lf 101715094446217) (lf 11658900736126495326236) (lf 1892455) (lf 1105987)) (node (lf 88521223381137) (lf 1035941177349128326) (lf 1007699) (lf 11543273516))) (node (node (node (lf 1122439) (lf 138553901154406) (lf 1122439) (lf 1122439)) (lf 1053937981860438178) (lf 122610110881991) (lf 3408169)) (node (lf 117108525670547) (lf 169328146415636) (lf 69825364418591) (lf 3539301)) (node (lf 981886983952621714) (lf 106115691405495) (lf 1071983720075411622) (lf 85772107743256)) (node (lf 11476983971) (lf 1925315) (lf 15638143161) (lf 117659958689846))) (node (node (lf 684626317392527492) (lf 4228243495) (lf 15101272279) (lf 3506487)) (node (lf 87421443301523) (lf 106115288719529) (lf 53332555800657) (lf 3449251)) (node (lf 4228112407) (lf 4362592305) (lf 139104127393965) (lf 92369446043676)) (node (lf 95119098552483) (lf 1695823) (lf 2072812) (lf 12885450816))) (node (node (lf 1433759) (lf 3288703017) (lf 1810525) (lf 3408201)) (node (lf 18143619751945) (lf 104466155454618) (lf 1013430876934635680) (lf 3539327)) (node (lf 53328528793625) (lf 680003) (lf 1144045712696983758) (lf 100066832859176)) (node (lf 100617059377319) (lf 6510223377) (lf 17114579134) (lf 14362894422)))) (node (node (node (node (lf 11074084997) (lf 14363033686) (lf 11074084997) (lf 11074084997)) (lf 128105521225897) (lf 990909030104334484) (lf 3227927)) (node (lf 12013707411) (lf 417827) (lf 139103053717661) (lf 3375457)) (node (lf 7969822190145161576596) (lf 35738356211743) (lf 13208400242012120989734) (lf 1695879)) (node (lf 123705863938193) (lf 1477229061658427460) (lf 679987) (lf 14228488236))) (node (node (lf 1122313) (lf 97318390292621) (lf 999917878962176150) (lf 3522857)) (node (lf 117108525670533) (lf 11437260579116744491030) (lf 140202833862815) (lf 3457383)) (node (lf 88521223397517) (lf 106115691372719) (lf 16040960235) (lf 102264782405656)) (node (lf 8338730055520019054755) (lf 7315497029) (lf 15571026104) (lf 139650191573046))) (node (node (lf 95118293082253) (lf 12819243183) (lf 14564368537) (lf 3350935)) (node (lf 118208171548823) (lf 12416639145) (lf 12986944728738600517664) (lf 3391869)) (node (lf 10805829787) (lf 106115691389105) (lf 138554371571884) (lf 105563585773596)) (node (lf 94569074278532) (lf 909391) (lf 2089087) (lf 14228652096))) (node (node (lf 1187857) (lf 3288670225) (lf 68725987057693) (lf 3539273)) (node (lf 10330573011789929414664) (lf 532539) (lf 811043) (lf 10470088732)) (node (lf 53330676293661) (lf 1728707) (lf 7449976881) (lf 13087604776)) (node (lf 127005875364007) (lf 1728595) (lf 3187075) (lf 15436636262))))) (node (node (node (node (node (lf 1335429) (lf 1736911) (lf 1335429) (lf 1335429)) (lf 10920688686960707141640) (lf 14698586323) (lf 3326211)) (node (lf 11879456909) (lf 106114751783081) (lf 139103053766869) (lf 3342667)) (node (lf 101715094462613) (lf 8389091357) (lf 15772442787) (lf 12214255623)) (node (lf 87045020344130017658339344) (lf 117111747289221) (lf 1657385143260282928) (lf 123156577386536))) (node (node (node (lf 13221798021) (lf 123159664394326) (lf 13221798021) (lf 13221798021)) (lf 8560118005452542083208) (lf 52232641372183) (lf 3490073)) (node (lf 1677893651) (lf 12550856883) (lf 53332690034775) (lf 3514795)) (node (lf 10404224882845128286226) (lf 34638576148511) (lf 131407277777063) (lf 15033171975)) (node (lf 8265006124671624741008) (lf 1695949) (lf 15168323762) (lf 139649520484396))) (node (node (lf 1677860873) (lf 792728653582860428) (lf 6510288983) (lf 3473717)) (node (lf 47830433718291) (lf 105015777091751) (lf 9371954918371161129118) (lf 3441009)) (node (lf 990879889489084564) (lf 105015911309487) (lf 1941613) (lf 13892780056)) (node (lf 3020234789) (lf 14027432077) (lf 8389615675) (lf 13893058618))) (node (node (lf 385055) (lf 12819226791) (lf 104576584825608357357961242) (lf 3506497)) (node (lf 7896026205551489900678) (lf 12416524441) (lf 123710025212065) (lf 3539325)) (node (lf 12819095707) (lf 106115624272032) (lf 8523735143) (lf 14228357148)) (node (lf 56628540153895) (lf 1712209) (lf 14093884496544902529118) (lf 139650862661696)))) (node (node (node (node (lf 1335443) (lf 15034081376) (lf 1335443) (lf 1335443)) (lf 1333091880732491784) (lf 14698569875) (lf 3547567)) (node (lf 11879587985) (lf 106114751733905) (lf 139103322218709) (lf 3424599)) (node (lf 119307817394327) (lf 368669) (lf 195720318304292) (lf 12885426183)) (node (lf 123705863954589) (lf 6912925767) (lf 974947) (lf 100067101294636))) (node (node (node (lf 188423) (lf 126458870415456) (lf 188423) (lf 188423)) (lf 129204227498147) (lf 103367511405016791359471638) (lf 3178785)) (node (lf 10182728842672787832836) (lf 12550824083) (lf 69825498701855) (lf 3424613)) (node (lf 102815008776339) (lf 69823216672799) (lf 1071984270166999206) (lf 16912449543)) (node (lf 11476967587) (lf 1794255) (lf 7986798679) (lf 12214460470))) (node (node (lf 92918464454789) (lf 1062946280693858444) (lf 123709622509781) (lf 3408183)) (node (lf 47832446984211) (lf 828762948696850582) (lf 53332690051161) (lf 3539313)) (node (lf 1302559) (lf 140200551866527) (lf 892973) (lf 126454038577176)) (node (lf 2751766533) (lf 15906611405) (lf 2072701) (lf 126456320278586))) (node (node (lf 1433745) (lf 1450033) (lf 14967070931) (lf 3227975)) (node (lf 13745439023113) (lf 102816351084699) (lf 1013431976714764448) (lf 3441023)) (node (lf 14966841503) (lf 1597507) (lf 131407411994799) (lf 138548935098396)) (node (lf 96218610196643) (lf 794705) (lf 14093884494345342271550) (lf 1736771)))) (node (node (node (node (lf 1089541) (lf 16913129596) (lf 1089541) (lf 1089541)) (lf 128104984289445) (lf 990910679573217476) (lf 3260687)) (node (lf 1543675923) (lf 864788446778294416) (lf 139103322218653) (lf 3539291)) (node (lf 119309428072601) (lf 1564735) (lf 13208400242012121219142) (lf 1597575)) (node (lf 106113677893785) (lf 5436399685) (lf 1007667) (lf 13087637548))) (node (node (node (lf 1237127) (lf 139653412798566) (lf 1237127) (lf 1237127)) (lf 1053944579064422562) (lf 122610110881943) (lf 3424553)) (node (lf 86321931657349) (lf 1499191) (lf 105785658228184424664121374) (lf 3359079)) (node (lf 1286173) (lf 106115691405487) (lf 15638257833) (lf 92369177608216)) (node (lf 12013854883) (lf 1925339) (lf 1900760) (lf 123157516910646))) (node (node (lf 756688309476966532) (lf 7449468967) (lf 123709622509721) (lf 3522871)) (node (lf 100615582834835) (lf 106115288719513) (lf 53332555735073) (lf 3187075)) (node (lf 6375596055) (lf 4362592289) (lf 138554371817676) (lf 94568469331996)) (node (lf 95119098552453) (lf 663631) (lf 2072796) (lf 13087801408))) (node (node (lf 1695903) (lf 4362477613) (lf 68725987057755) (lf 3424585)) (node (lf 48929945329673) (lf 104466155389082) (lf 1859683) (lf 10200743943)) (node (lf 53330676293663) (lf 811075) (lf 1076488969238724782) (lf 102265856147496)) (node (lf 127005875314855) (lf 123709085556881) (lf 140203706269886) (lf 15033172035)))) (node (node (node (node (lf 13221568645) (lf 15034122336) (lf 13221568645) (lf 13221568645)) (lf 128105521160329) (lf 990910679573102740) (lf 3375385)) (node (lf 10403111059) (lf 417811) (lf 139103053652125) (lf 3408225)) (node (lf 7969822186296669536392) (lf 69823350956087) (lf 131407277777123) (lf 1736711)) (node (lf 123708011454621) (lf 1477224662940811272) (lf 13651140118577370775602) (lf 117659287601196))) (node (node (lf 22541666164741) (lf 130303739125925) (lf 972895731106496662) (lf 3178801)) (node (lf 702645114753925252) (lf 11437512784544503578662) (lf 140202699612375) (lf 3506535)) (node (lf 121506840682651) (lf 106115691372703) (lf 15906726115) (lf 105563317338136)) (node (lf 1351717) (lf 7315628109) (lf 15571026104) (lf 105565599039546))) (node (node (lf 95118293049477) (lf 16040468655) (lf 15101272217) (lf 3375425)) (node (lf 118209782161559) (lf 12416639129) (lf 12986944728738600452128) (lf 3416479)) (node (lf 10805829783) (lf 106115691389089) (lf 1957999) (lf 10469531676)) (node (lf 94569275629700) (lf 1712335) (lf 69827243663455) (lf 117660629778496))) (node (node (lf 2214731785) (lf 4362477585) (lf 12839366271999406604316) (lf 3162443)) (node (lf 10330573015638421454856) (lf 483373) (lf 7181492323) (lf 11274616839)) (node (lf 35736342700049) (lf 1859779) (lf 7449747505) (lf 11274936360)) (node (lf 6715398561535624495238) (lf 6107619411) (lf 3195139) (lf 16912449603))))))
set_option maxRecDepth 524288 in
private def p2296214 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe4100457787ca15da0ffc03903fd131e1f184c688230df4208438986f20e221c5c379071515d61f285748af30f942bc457b87ca15ea284c37f0a11132e1f184ca898b0f8c26244c987c613221c9c37b0725080e01c8202872b0dec1ca4057806a015a4bbc26512ed17be1f185ee9377159c4dcc4f90a31185e30b8068936f17a42c182710bce160c0ac827d0c37186c19845ff8bfe00024dac5810b16158c13e88989367045404a49b1894a17e245ac08f116926be28786eb8b360ad22cfc6eb0b3d26b611682f293570bb412349a981c20b324d3c4690be926961e783d10495268e01b803905a525ee3e3897a93430a9c4cfc23105e5267604680288daf14f42f9462f86260c0c3ad44b5867617da258c4b509622262308c61100d1061e03481870c23184436b862e909b0c5c375884c9337157c2c4499987c60f7c27946c184e209f4199c3330c37186c03446178d82185a4cbc3cf0941265614d890c919311b44c9814500be23224c9c46d05e926463e687d309561f2a4c7c05d0289263619d83689317226c03d828506d1262606c843c930f0f941f08532930b11ac234843a93070cfc19e807a93030a3c458497f87de162a4bec0c3087925ee386807a92f3030c252843c92ef150c11a497583aa08b41234973845a06f24b8c3ff094e10aa4b7c5c10bd525b602e819502991a3e28285a68c17182c347490586fa175c2ea846b120922de16a88b692d710fc220840b098d22062228447104a22044164969906e16c43de4967905a16cc3de496585120d924b1c4550879258643186328d0f0c343f343a58d0e0e924afc1cd041d257627c8909124a143a4adc29b0585256624e841892af0fc41d049558b4214d2300c0690c2a184436986d70c0218bc00080a50311254e06480c510b525460e6894f85360ad24a6c4550b75252e06685b305810bc619c812905e125261c7851a928f0a34142807a90930a044248068928b05ec27146b18ba2089611286b092871134495491f88b616ea314c44d123d188e36a86228c1f183c31446138c2601a24a0c38f127f13e428b493d85ca219a49dc2e710cd24e604d8134926f05a409a463980c60932306c60d0c7124d62aa8914926707dc16549318b32143a31bc6d50c6d2176107835b10ba18da497c3ef03060e8c1ad892d90ba19da495c3ef09c51a0e34183a492530404493c6390d961892492c6ad0c69248e172892188b216ea48fc17b0096040248ec2df1237117c2dd491980c60532085c10b0441245e2aa85da8d3307c416546858d3218161d286050d092456031824e8c4f1a9c313491384620932488c3ef0741243e06f82ce921b16c40f382be921700bc01882c29213079c104490783ce082a480c48712011a36375868c83bf0a9c19a82f483b3076400381de920b0f3c2a083b8920711b4099461b8c2e1b0432d45fb82c6023c03d40af800202bc2fd86d70c352406203841c91ff036c03d410d821a13ca33fc08f04be01ea2fec5fd0cfe0e9247ec567095617b247dc4f90a1d23e613f83f50b1523de29e857904d6099417948f58b5a0c7c2b388408bdf05a423884c68bdb17bc2c685ec91e716442cb85ea91e316b419482c091df239c03d88ed82520d2417a48e78456239a475c2e50b7523a62b385808d031a041d248e7868e0bca472c34d069e01ea471c4bb0be9238611682f891bf02e446ec49d080a106245cc3371171236e25585ea91b30574463c2f505f2058446348d7850601ea46ac34b0599234e05c811a90a71dbc429875691a30c2417e879091370d0c1a2807a8d6f226c35b48cf866a0b32466c30d0ea1232e184830d0f49232615782ad0029231e131807a918b0f2c1e485d2844b1b2c37141ef83aa0a0c0f78224918707c415482ce9183192c15a48bf8346117c09048bd868217ca45dc2b510ae144245cc33900f522de0fa833d05a122d612e816100f522ce14381f5045122c6143807a915f162c28986df8d8a1ab636f86ac915b0cec17a48ab880e1062305c60b0d411fc63f8801491531c84403807a914f102405046af8daa1aba3e1c7c30e1a0052452c6e90d39228e16188a190be18ca44fc1690265227622885ba91371bac361464d81f61934375861e913301a41d286130db21a0244bc2cb059e05ac072489589221062429c5d50bae154c4294893893a175a448c48f0831223e33386a58d4e1a92446c45d0b791b7636e86df0d3d222e202843e91131ba436146bb8daa1aea32bc60f0cad221e35586e98dd61ba2442c6bb0daa1bba441c4ab09b92206202843c90ff12742ec487d8dde194636a865090f71bbc43cc6d50d1d21de20385a690eb151c2ea464b8c1e192a368c4050875190e32186df0c41167e368859e90e711d42e8487180ba093a30cc6710c1301a4304861890df1914370486d849e092c0d7823690d71b7c36e486985be219e22e85ba90cb1aac431c6eb0d6d218632f885f8dd6193242ec6d50cc5216e00080690bfe1b6430946038002180c30048598a1e215e32388558d961ac2334c60f0cd1214e24384990771214600083a50c021b4c341484f891e174a322c60b0c89213632682c090971b7c32148498c221b5c31f484785da092a422c19d031e01ea421c19f06d10ed61da80149083079c28c859b057d20fe0f585690a3120f606884ad063a20ee216859d0581) (ReplayFast.packedGroup 6 0x19e43324ab586061efa559c4510da109a613382690be52a961308aa49563074c15a4aaf955a1c4c4d6c2ad13592ab6157812b05e92aae1ad866715531a94553c3ef09c12a960da823495470b642dd4aa185360c7c1604a9f86161f92467c2a7119d2a7628a853895370ad432486270d4a03ec4bc84dc9533057c0714a978c5a194a54ac41708322a4e012838a9523165c2f448ff85ae260c16582cd03fa23fa547c3ff08022142259c42f0862100430184b2951b08cc0de44b38d0612cc0344a8b8196031c42d42a5839209d42a7895c85470a8c15285fe9513168420d4a878bce2a164448580950715c42f94a4b8b62079c28c855f14960afa540c1cd0a1d29fe31186a094fb19e42c54a7b8b5612ac2f34a798a6214b413481fe94ef11542db4a7591121622539c2d9129929c619482a1141221f44a54a6f85b20d041b3432785b2260c1b34325864e0c940344a6d851a21c2535c4fb0a19294e15080c914a51596138856494d31a0c27ec4fd0c0528e63358a4714722262533c3290bd129960ba80c901fd1a162b185e888ff1a1423f45518aa21742485c90b0e0d298e1eb83dd0b01291627e8a4494c3102c2d34a5f857e274c1604a5d83ca0afa52dc17f00d1296601f81cf041d295e10781ab041929560f6820c8acb15942c14a53864e0b02528c8170026002400887128ec3201c3b04a4f83c21462526c26f06d1292e18b85f2949309d413d8792948f0cbc1968612948b070c28743ed8b160fb41fa86129487012c1054a41805e00b407f4a3f86fa0dfc2d34a3d84e2095412c82090a16160a12bc2710b12162c12b850b041118461eb83db09c1054e0a881530bd50626308818894770f741ed85e693ff0dd41bb859e87db162c2c183ed13fd0cae2e6832b147315ac2f44a378f02002400980110d2d281e18c8a06946b0bf43f24a338ace16a42f34a3181360302517c4e10afe17b22a4c54909f6143a516c0c301f528ae2b185490b050a5603a806d052928a644485828ec300243b04a2785b228961b68367067e251a511c2d90b7127ae3ed89ea93b300244ec4a21805e00b407e40e181c210fa50fc62d0c8d2876190832300d124a6494895e94371ab433a4a198a7a15da0bcc18302f21daa50bc7b10026002400886d4942b10b4509c68d0c3d2846356850e941f1b7c2c140e181c22836263843a94171a943664a098b9a236a503c5cd13f5281646d87b4940714b429882690af128062f3887b085522be13a854f07de22ba4ffc5630cd527f61c0838d0739236e2d588da93f716a42b385e893f3079c27c851a93ef078410549ed8c9627b24eec00913b927d625484af113127ce0228181020127c6025820e92ab255422149ef807e082a4f6c1cd0569277e00489de93d7004c00880090da527a631e867c93cf278c08049e58b5a07942b582bf10fa17a2497c04b04f624ba4f1c6150c4927861f6889893bf0044009869293bb004c00887c293b7012c48849d98026004435e49d7871a2756025844d12211d86009876093a707940f1895293a3012c07e49cf8b1618dc363461987b218641c849cd8a8e143a4e5c1c9041d27262d682be938f15b429649c582ca027c07449c380ba091a4e0c56d0a061512340c36f0d02216a0f8c2a703aa07c416782cb01b60d1c03d8053051608824dfc33505ae0d8c4a380db137923660138557049d214e157899f0021200e15782ad07650a7614e829f0c0520061e783cb08391ff6094834905ed1fe6153834b05e504be142828d0fe90356157840901aa04bc05047f5917201ec3f8c12905ed04c623681310fdb0ab417c47eb8246046422980e88faf169420e47ad839a1d523cbc29b05811df614d82be82630ecc09882af05f104c609883b28ec3004437e474386f21072390c7db046200243ed822d04620044369471d8eca214a38bc07111b1005639480148e271cc438946d98df21b6236ac7090da91b4e38886d28dfb1c843f846cb8e4a1b2a364c72d0d911af637e86bc8d4f1ccc35346978e021a5a349c7050d250ee638e83b88d031c6c340465d805619721bdc03b06f50dbe38a836e87270f841c9439587c20e52345c71d0d150e461ec837307210ee638b83b88027004c1dc400980120ee2008c011077100563fc80148e27200400a46d98e86005236ac7ad00291b4e3eb80148d971fd400a46c98ffa005235ec76100291a9e40180148d2f1df400a46938f2e0052345c7ed00291a063f580148cbb1c4c00a43b3876600521bdc37b00290dbe1b7801486fb0df400a43a9875200521bcc37900290dfe1bf80148003197400044038da6100a30ec6d30c3919be369866e8cd71b6434045ff8db217fa31ec66b0c7919de36a86768d131a9c349467b8d4e19ea33cc6cb0d9118b636586bc8c2b1b2c33c44678d2e119a201c6890805181e345840282b718b40ad40698c2a01a2000c607000123261d988c88d8309ec3604953805e254a477c2a711dd214e3b08852907b16cc41e48f787ca23da46cc07711b126f615382cc907f16c441f49138aa6244a473c2a711cd23c615088f091670b5445948bf85ca22fa0f6c03103d9100e1ba8402896f0f6c25b439180660e42069c02f01a519fe1f2867e8bf70f8c2fd4055806a01521fdc3df07f50fe61ef83f881cb00dc07240e9806e03a2071c03701c5039e01b80e68403)) (q (ReplayFast.packedGroup 6 0xd9c2fd85f48967067c1b643eb815a029c2ff439785c62c3212bc175095a285407f40a9888a16ea033ca3d16621f2c225804b16521ea406685b3168e2c4438587c10f8a095c1f980670c1e195c5ab80a880cf095c1f983eb147a23443e8854b16621f2c2258b290f5203342d9870b0f821f1434a86b50d9e1b9c37a8a4500ce12dc1c28397096610bc2b28a8e896f152c2d9850d14d6164c2cc85d1085a11943358a390d3612da033c6b511a21f442a58067161e12ce46887d10a961ad452286e70d2a095c1f983eb07ce28f43e68b310f96112c59487a9019a16cc38587c10f8a0e141cb843109661f2425285c308b621cc2754257947a23443e8854b16621f2c225804b16521ea406685b3168e1f043e28b5504fa095c5ab867d0d2a1ad437383a30706073428785490b2616642e8842d0626119423f4b57819a183c32b80ff02a2252a5aac8d10fa2152c598804b0b161806367863d12bd095e5888a3d11a21f442a58b310f96112c0258b290f5203342d98b470e161f043e286010c1a185442a8679074629141c282570c2617fc0538adc8c03194c31280a9858603f407f81e503c618040548188947b23443e8854b16621f2c225804b16521ea406685b3168e2c4438587c10f8a0fbc5a985e502ea28f432986e312960b0c0f28613066617042558a870ba2158c23b84790cd528f659887c50e162ca43d48b11168e1f2c46887d10a9617940ba80cd0096112c1f78b530f82183430a88550cf20e8c522858b070a095c30985ff080228f430f80a701f928f606685b310be1a344a5842d09561b022f2c0cd0096112c1f78b5301fe187c312862310be183430a86790d42252c1d18581154e28f42f284ad06652d4e0c0827d01fe162c5a8c6790c49216e0f281e310b52d3e53f80fe95b3012c56e49f382da038a3e5cb110f7e22c43e58b3116521ea446887d100962b642da854b039a1f24202862f169a1f3422689f307de028c20d83810746286c2894b4d892222540cf841709ea02f41e0838a95b31f2c56c87c8916322c43e54b4b90be218c161851b1693030c1c6843e968f2ca414d87a895df16c4066844b071e2bbc217859d0b320b0c54b851a95df16c434a86910cae18b4161859b0a35264646887d10b82177459487a9166203342d984210f9a264446d86f50de6195c3448aee968b16742174b43880a1144559888b160a05b420c8b4188d2131a151c2a305852cfe25d8455088128a64fd856714512cf605c841e967707344ae439d8a1a286c1ce4b398a6e16f2598c73d11a21f4459882e516192cde13d8208966b16c40f389070732146a599c54b0a252cc639e88670f912cbe25684a711312cb62a58aea9657058c2fa4b2991a21f443e3870d061a18bc18887bf0f220b645138b07833606344c18b06964f0b7455c4b258a1a164c2e84b238bea10dc1664b218a96143a527c55f149d2c7e0e68208963b12b45534b1b8ad6158c44c4b1987de23a258bc24f048e150411b4b158a6e14ca589c38f07411b762e886dd09b524fe2d48567127d2c46468830d0fa12c3e0e68512928316ac2b38940961b0c343df4b0b8c8e2c263068abc958b2b142184b07928e0d92326c64d0f2d2c1621f843b02da02640714ae593521a82444c55f0bda222456b43ed8cc61a8436386ef06b617b446d8177030a15ac2b185cb11320fb44f083bf09b529d632a86510d121bbc57249a98c6e188c08082b3041d25ae220843f12d616940b789a88b0f00941d5838a86430d6c55b858684e70c842b5827314ea17b257fc5c915fd2c0e190827306b52c06202841695ff172c44c4afd8cfa028c4604afb895627d430c838307392be62a68898844309bc1104af78b32145a57ac5030b4d2bce243841893c30fd44f04af1819a2bbe224894b0b3a10b2576c0ab0c512bae0e688fa95cb10b42ca88da95a70e342184ab98a6e16e2468cab90f7e0c2c468875b0baa154c569486186b621843cb488f8be217cc252831709c2223c1ad4ad787de162256ac4870bad2b4e3e385d70aaa2b52566c18306b52ae656987cd15ae2b9439e87c9159a17543c8854715721f3c29b877704ea072456fc3ef159f162c56786ce95732b7c3e585af0f9217542a38ad30f9a13e41f7838f15d61f4c2eb8487157214f42f885f3068a1312575c56711d21ade35b851695d30d0c2bb4ae788ea175a572c8eb08ba1f2253dc5170d7e1aec34486ef0856165453d4adf95be248c39e4adf95be1ddc17188b1913a1f22193c2e315c60c9c4c1818d11620d92571c19b15c30a3c1b64adf95c21ea456f8aa295c32b8405180ab0eb61f2422888dc95c32b4c3e689f38f821f144a881cd07de012c22686490c8e189c33d860d01fa27cc1d1820b070a274a56bc5b715ae1f2c56fc4510f912b5e2dc82e30eee0b9439e85b7088a288c3d480cd0f92012c56e8ad70bad2b7607e8adb8c42212c4a84ad988a216da56bc45d093a1cf4055875a95ab122c4ee4ad395861f224e8c0cd13a12b4622d85b6959f18f44f84acd8baa175c2a98ab89597060c13d804b07de040431286230cf2198c350858906b617942704a13885a284c07d4ac9880a169a55cc7c7090e2ae2563c17b01f52b1634486be9587123c2eb4ac18096249e107892701fd2afe505858a925f11344974abd84f627c255dc5a508312ae624c89dc956f) (q (ReplayFast.packedGroup 6 0x4ec202834b083e0e4c29a855f17ce209c3c287df07de0c825f3c44502e22f645f3874d0f6e1f8406685b304f621825f3c3ef0b021b3c30783210e7e1eac0668ba4864309ec1904be591ca09ae2d388f704d52f861c9853497a314f42d3826b8a6a10141c94245845a003400388e1055a018c02e80131172239428387ed02ce23bc1a888b104d609142a241ef845a003400388e1055a07544ba89c300c6004c28387ed11622f8202ac22d001a001c5e881d5138601540f787ed17c3059c03d4bd197ba08b40068bd10ff21ff419a834700f6270c0d681b30b6e11441c98531179e2f84418883917c7280441a4bcf979e20aa5f0c30d17bf1f843f38a010fc52f460038057045a00342dc82e906be2f425eec00d000e238424e85d917b715542a9801297b31e2c5ebc30d0ef12f5618687e297a70c343d54bd19172017404a824b078a0fe2502ca050f6d2f3e18687de979b09745e64acb85362b2c4864bcd825e0d425e5c4170282106a31cc22d000e2d5c31c841702821fb231cc22d055a001c1c583cb0c7206cc2d341f9835a06d40fc89c30fe92f2622c8392978f17541e785d687d72ecc07e83eb0c252f162438499142d2386096880311c1262e0a4805d13152f0e13e827113e907b62ff863103d92f0619d82f2977f0f4409d8bbd866e0bda5ddc4970bad2ee61e0841e976f038c21f4bb584661fb212cc5eb04b2179a5d9c181008a03fa5d8c22b048d2ebe09682f4975b15041794bab833601640a64ba9871200a25d3c48b0bad26262068988974b012c07f4ba388b62a8a0e0c1cb0382180a5d0c4bb08ae13ba5cfc5a5173b17c4292843a97370c5c2fa4b7191e624324b9c2ad0a0a07544b94b5988322d645ab46d1880a1b44582816d16ae00140714b53839a13e414d85b103ce0b0c59ac64f0ca61ab4306862d166a1442565c6570d692a862d68aa0943f13e42d881e712a2287c28d4a8d825a052a239c12d08e528ee0228b52915f072445748d9870e23621f8c04707e115762268aca83e300340f844d5880a13522acc50715190a5e2ac83ad0ab90a46148806f052d0fb625583ec936f28ec4db49b594c626d25a9c3f516a5236601088d887e311341f84b6f86e22dc2562c44b15892cbe2d58b6e872f0edc1cb4b1b87ba2c6a4f0c3d713c12bde1ed8b2e907716cc41d485b8062216a578c5b315e121062d88840951700bc54544b187b612c2340c65d0d0127d61ed89f4951f16bc57b437586ea2a3a0f8c2db03e122ce16a88b297330b7459c4ab5861a2ad2546c2ad1519186601986188e2f01b438b49c78a06271a4efc79b13bd27763e389dc81ab02cc06a4a69807229a21cac03b07292e5e0a6814700be04ac3534b89903600245c44b95836a08025c9c90713d20e821f8c3f103020e844f180fe972308c417c4b8f8aa61752563c0cd08922b1a5c6c1e715dd2e2e1c281d30a212e2640d801300221a9a1e9c66306b508fe1e083fa8477016c0028027003a08ec11f82f5012a0f4c09f8132970f05bc23784c695ef1a344318af7085d2e1619a82a705952a1654285ec95f70fbc22685c10a96174436e86e10dc61b9425786770cf21a942c084e30ac615ac0c08afa93fb17042a5847908ee2c6c543458788a210142c389fd082d161e22884050aca03842c38416916722cc0fa8287170a007411148e98a9e2dfc36f88e883bf0cd40ef4897859e225a5c2c06f00aa22ca5c1c2a703ea0d1c1654a7d8a8e29f20efc2a703be027c1664b818596169421d4b7f83a2153c47d4b7d8bf610142288537072a2acc07083ab08d22dee2b28a93082d2de61b28367050e0f42500c56714012dde1f8818509c52dd6095814a96e7182c218494989f22522453c0c3114d2dc61c1838510a12dbe25588db0b2a10aa5b6c5c10bcd2dae432851696d30d2c2f94b6786da0d941a183d096cb1a243594ac58b620e3c0668ac50a2d2d8e01c82d096c30aac0724b5f886a17c25aec05902891ade35b858096b717cc2f8816f09892d6624d848900112d5e20d841907920e2a167c03700720b3a5aac223003a08a234cc2a90d31059620480990839027e04f8164945317042a58a28968f0ca45044b318fbe09dc3cf4b2b8fba09dc3ce4b2986c609b41e84b11866a0d92586c54b11f52ba62d68a470c2612bc2f549bb8b5226ea54fc3e507c617c253dc18311a105960b280e4912302b4020810089ab113c44844cf899e13545434a6b823a006c0904a698a520e5251ec2a906f50e4e01d839294730c4c54f49d98eca276250ac5950bcd28061c785ab088e12ac53d85930b3228024c8c405089e123c54a48d18096113408048b184c6099c0de48738026004400483b9056228fa3e5c34106c90a7e0e6829f014e0ad23e2c3ef09b51f0627d8a688e1b0b841478287130601ec06d82d08e1712a426d46eb882e10641c080a30dd6144234dc573068617ca08fc12302be047a128c25304a2146234ac1c50c050f460cd818d00f501960a3814507a201922e1c34106ce0d94595867e872f11a44d38ae90be10206040807f09c1019e033877711a21f441cb85c28bf711442de45c391a21f440338777061a1efc2e183110c5e1e44144836509660c5c4c888b08b87019c3bb88d10fa21f1c38687d3061a1efc17184b706ca226c571862e8acb10142288418896f0a3c14382e31136) (ReplayFast.packedGroup 6 0xe4a0d6c3090f4906a61718ab882af141415685d908d6127c00982330fda15142b782f302520d42049c1f9012504560aa80fa81272e4c122822d03521ff446b87f902ae0eb456f8575022a06b40df8247039a024a0d6c30d0359045619a8114835b25743f141a982ae0eb456f8055001a08b412282ad035204bc5e08975048e26940df8575022a0c5c45c819b029a028c0d9878312a2190442f8995104104561168245001a04bc12381ad02ae092c1e289a500aa001c0078b2904da1fd41e88095029a045406041a982ae2b7c006822d048a06a425984d9116a15640ea88d7049a04a45e8455995be06a45eb44d992ea2f5a259c1a915be173c116824505ee04a446b8bd8812709bc049432186b613642c541a995be26b418b832082af2b7c006800711c208b41228013135a141c18b815704961514097825d035207e42bd87f906430c342ac42c5914224220d4c22d001a1fb4094824502ae092c09788d70965055e122822d001a1fb409488d7135a0c5c56f82ad058a055c3bc812f178200f4123878d0f1206fc4584157839a0b144d6831715be08b40ab81f90fc625743fc84ec82af00342a38245045a26b418b8adf00aa0ab40d4812f178200f419a8157117106ce3dc88b10f79055e0cd807d02ae23ec41041578d6a192c35581b30f7220dc19085c102ad06ce374885f132a06cc3de42c5861a2b7a15ec2c50b220af2259cbd715bd07e65f2803d807a0cd44d6403d8afe0ab41168245001a001c02a8adf025e091c01e81f917ce06fc1258547001e12cc17280c1029a11d4437894f0f6515fe156822d048a003402a8adf12e604bc0fc8be7178206a44d688b900fa1e0c18b87b302af15fc14d80a3029a11d412381bf0496151c2e88acb0dc2193c36286ed0d5e298c5998a2906e200642c78bc914be0b043a980970bd6055c42d457f8536028c0a68475048e06fc1258547026e03ac2e88acb0dc2193c3578b3314520dc400c858f12160b04178c097015d07e65e085c1104900f65f3800d000e2384116812f12e6091402a82ad17822b7c2e7800f17d6053405180c1137e00f42c985c10f1a1ef44a88857145100f65f3800d00aa001c007822d048a04bc4708adf0b9e2fac0a680c1049600f41e2836906da26cc45c403d97ce003402a8007001e08b4122812f048e238456f85cf17d6053406089bf055a2f044b982f1098e06fc125854703f2141400989ad0a7614f418b88b9007a04161fc8094807b00f40828535071a2fb43c1881f17de1bb433a8bf30afe24441cf888106e21c7c3d983830b5a2f0c2f5486f90de17425f9c635041d2fb65f68bef0d8a2fc61f7858097df1e0c56587b297db1e1c41987b7159616b437685e897d726942504be7801a0f4419b89ac97cb01545ed8ade8d6311d43584bdb861a1f7256fc055001a001c4708adf17b6208a5eec2d917092f461e781489793166c2c782be97270c5c4d64adf80aa17544114ad192f217aa21cc5f10a6a131421c8bc90235243e16f890e9597212c43589510ba2028c23a814c848b09144d6497383e625ca46bc00d12ea0a2c46b4a298496091c2a381bf0a1d257634388b18b8227ec37686ad161918e6472834b032a0ba22acc7e309db1eac5658b2c858f1f9413d82c6864325443dc40938f1a28a43c44055845a0ab4006805508b618e42d082f305f209140b3809303aa25d414588b100f5024e006800711c208b4156805508b618e417982450b4212445f584ed01260c82276c49108b60d341a585bb108a053405c833b05d1024e156822d05e60be40b3800d0996156445a825d09da024c03d4559845a0ab41258247035a09aa190c53915a1090e186878a836717044fd405597d62f74156822d001a001c47080550172117431c85a105e60be41228167036607c412582470a8e06fc0d68869138a090c472833b12da065424d811b002600f45e883210fc21f7c3d587790fc6111c1f7838f17250c86190830d04f61e2a190c30d058f1e2c3dd895d1069090e22e826b03f714e42db41f182ce22d412e807b011a046c09182c9138906ce122822d001a25d40f8828b11ca2f3202ac9ad17ba08b4006824500aa09bc12e812f17ce059c03d828b03f609340df81b30fc21cfc3f287790a962b7a0d9c245045a07ec12681bf00aa00345f3816704ba01ec145812f04de0c5c5ee824303662f92121c6630c6e0c343c58abd0ea107ee02a800d17ce059c12e807b051608b4097826f062e2fac5ee82ad000e238412183210ff207ec29c8bcf0b722f7c1638bed037a156405185a11002004a0fdc2ad0a0a07ec1354bed93a206cc3318623061a1e2c53d875097d3170446d49d1861a20c2190c00d0a8e01545f3816704ba01ec145822d025e09bc18b8beb17ba0c8405189d117d22f924e8c7e113a21f7a5f5c40508a218e25f4c1b30cca19e44bf49d1888e0fbc2c586cf0cd2183c5ec81b30e7e27443d541b383660d6a5f3c22d0fd90c862a3822d001a015409788b504de091418b8bdd055a001c470814d08ea126c00985070b4e10145e7832117cb20c418687e08643111c1f7858b0d861b3442f86a509c606cc39f87ab03df0a6c4a541b38306233202ac245062e2f74156822d001a001c470805503de015c12582470a8e06b40d9853917a2004c24d83cb17ca0f14037809502e20f4417c85a704d6)))) (q (q (ReplayFast.packedGroup 6 0x15241c883830cda175c33584750e15190e0e685910c9618f415a895f015609bc3b3836d06ca066c0c6833d115118760e6858f0a96143c18186b500ce18f44fb8bdc8bc70c0c033457f8b1e16440e6854b10b20ad22b7c0d30fb911ae0b880fa81a70c342d5846b01a6073432180a302c9034e23580d30b5615bc2bf85e31602207c2b785ab01a615fc2f18b010c39190e2c88b0b056918761858bbb0ecd178e2d5830b0ed2224c40e457f8afe13c622a84f08aff209c22d881c8af70bf4033456f8702163c13d804b039a257c49285108abb26441e585da8ab30bf43e644f188a2207a26cc30b0ed112ce4188455105511ae23584b306161dbc24888228967125c025827b0b1e12cc10786350d5a27342ea44b3840a0c2c3d6446b81a620c4185876b093a207a1f5c30b0ed5034e22680d287cb0edc243821e876320a42b2882081a7034c159855c874f1eec3d9849d0eb1034e55e83a7014e060c13d863b0c6e189c35286630c220d6c2f184e107ea034a1d3c591056a19243138a7a8647190c15a421f90461dbc24d848914a106b624e8487093227620b2c82b01cb159441140d38646060c52085ab0b5a287430e80d3174901de03b84b30b5216b41d8881280ef01dc40780e50fb606b440b830b17761d9203bc07707d6204c0b2874707c2201a0b2c3eb10260e9c3d881650892033410f43e18a6e0b9c446421f81ca1f6c25983eb10260e9c3d8831f00ee0f841f28b1503c2059410f842b895629d21f5c165140212ca1f1c2e712410f7e36f858087ab0a9c17943bd89e20d6a072c3e107c6039403b82e31572204c2598a010779087e3d884b304461f6a109cbdd066a16e41098364835b01dc18687db05c606b410f83bd901e247c40341ad861a1f6c18181ac843f0ef410f83e107c615621dec077061a1f6c1718ab9102506b60d6881a80ef01dc3c043b1874e1ec21d7c38f08550e9e03b878103ee14dc4c3427780be052a0d6c3b1075e0e9c0d689dc846716545194143830609ec0258ae5154d01e62c58a0b154d01de11987db00ee11ac3a34077828612cc03c807704ee0f7c40742778f620cbc196804b0f6216b414d84450fd21c641f083d507ca059406684ab04ee204c0e6857b03c2078c29a83eb09ee187c310868d0d5a10b42a4850f171614441de837484ef09dc403416587c20f8c072407787c20f8c03b80e58ab2202a03bc2330fb60b6403c844501d6050c18b84b300ee10840b282ab01ca0b440f081cd0096082c403863b08b61a9440784ab154e05c41b3416581d610842228077074e0b3416580e503c200141c581cd0096082c403863b08b60594352880f08ea12ac3e2407984661f6c55184b302861ec4194806709b20c5c11987db040a0f841f1843b101603345c688130896012c40380790ade00145ab80a315b915ee16188a1041501e61f0807907ca168c15681ff0a6915be40987e90e320f541d780770b4e141434582f502662d3444980bd101e205c20c847515f513660758143062e12cc11987db040a0f8403c83e50b42169455187b10652019c26c880b171a204c29a82f3036a07fa26cc3e100ee0f8c26c414387c20f8c0a185599566201a0a1c1430e8e08cc3ed846b85ca219c40341438286203c40587e907aa1124025846b0f620a6c4a580cd0c9e194c32a884b0c1a189c4a8829f048a29945d980ad10b511ae259880b0286203c025844901d612ac11987db05b211ac37a86f30c7a1a944af8aa704de05c41b6446b901628240ef80668287202c11987db08d61d1c2ac81430f62252c06686550c4e08cc3ed846b0e8e112c02580ff02e226641efc45b100d050e11987db08d60ebc1d883df07c60e9c16c81df0f8e0c0c40b8143060227622acc29b0f622e8c40344f1956e1622119c30d102e0ebc1d883a7061608cc4ec44d988821034071446b88be11aa25ac1e7057911ae0d1899884ef11745c68746848b0734105422385360c7c4e441bd85ba088a0d6c3e307ca12d20a1c19f092e13c2098c2ad026206b40de8143074e0ec43ed82e30baa175c2ad822d05120be409f836c82870034122827702861f9a13bc00d048a1f8c5dd87e101261e4c1f788e8842b2f7c3ef41bd835a04c40de8bbb042a08ce2eb849d100d087e500880a842b2f1c10f82ad0a0e169c0498215080a0d4c4108567165611ac3ce4215842a159c11987a104ee11aa119c567046611ac219ca010f3d08ce1a98a011661087e04980130916156c2ec41bd8966024c0de414389660ab4006800f178e224c2ea85d7092e122c009850704662eb429e87ed0b4e23942f8813f0286104421985b70b76087410f810489670f941f185f11035085618487a2837b06b4156800f09662f1c44985d50bae156c2458507175a14f42d381bd0be2104421985b7042a16ea0dec1ad055a169c00783090f361e9c5e384d9112617542eb89050ab6122c0de853d082208642f884330b6d136615685a7001a2f1c54f88e50bae24142dc849705f206f410d8217027e050c08244b386121e9a235c54f096506b60d6846b0fc906b640b8093035912ce5078b7e88d7205c006824585c6075657188b916f104c6282897303e614dc4c3852f03522ae416e81310f4a0c243f24157880a208a098c505055a003400385a702ae2f1c2b685d7120a04c40094157855a23dc0ab41b38bf6) (q (ReplayFast.packedGroup 6 0xf0c0a4407d8a5e03ac43782e90fb626b440085f5094a231418983b112161d543ac842111c6130c2d8876b0eda1a6c03e800b00061af203ec077089a012c4a3807b06d201f40b88aa70d521a843078677135229944ed82710c310ec607582e90be6157c4d6858f155a0ec401b800300761c2434b85b10b661b2436588e3002a0fbc2bf88ad1086263413785890d8a1ab442cc1cd1641210e09f813b0aca1bf22bfc5a30b4a29e42da843e876301dc0318aad0bea17cc4d688e1076208ac1e8898d128e130c0948149028a126c05187b30b6615fc3c243b180ee0eac17b812f134a22c45df8129108621641e884c50ae610843d985b10761231603b85f50f761e2c39889090b62238c26188351062251c34d836907a21dbc055862995b618a2400c0770a5e03ac43782e90fb6034c3c688390e660c4c3b88063100208ac1e88369128e04a40a280a30afd200603b89ad155a1a9c031873305e604bc123824b0b4a008c40088249163018c12389a500460532297c07701d621bc17487db01a6130419d8339066e0d7c1ae88390e661ef4189807b0b6216cc3b8805d106e20b401e81ff0a5e2e2409688c48a5f140c1188247049614f429781db0b6a009c0118825028a10145e544c1935a22c42fa890508e212fc4d384c105ee0bd411582af12120c4c485892500061c242d986ca924b01dc1e8898a92171d642d9876892131eec2d9882a920b01dc2f989ad10a6235c1898909120a000c38483b90b6215b436449098eb227642d8856d0ed9241603b88530bea26b4470800900be08c436b812f0495238603b86d50b6216cc36486cb0d36130c1e889471319235e3dd8a510b6215b441a48b180ee26b406988390e661ef418985b30ee220b455686a700be22c45c4812d05ee08ac1e888c58292122441248bb8c962542458c07701a626b455686a700be1ccc11882f305ee04bc12385a5004e20942288bca90df1f6c16c887110de220646587e506221e4a438c067156a28d2437c0770fb60b6440980d30d0e0a9c1a587f90126268c17a8aad11de04b40948a3f00b61ec4437814107920f3c1e1823b133a21c2437c0770fb60b64409809301a60a9c343834b13460bd409687b1155a28fc09485f510b21f7442b8859817a159440d845b0989215e1868822903702f41c3841e902728e43b7830d0eb91a1e34388388fb7204c3ed806705fe0c0440bc7570fd3224c3ce47db902603ac3f482e90baa2f1c2eb87db067601dc36b89a70026205a3edc0d30f4e0c3c3ed481380ee03ac3f482e90baa2f1c2eb85531026206c03388730602121c2458766903701dc19d89a7135a205e008800907720df41bf80770bea269c50b80090b6216cc364837b0d9629e426185b5176d204e0698b89090e20923f4c0d305b21fa4405480f8bae2f1c2ea8bbb090627642a9875690171f9c3fecbc70bae17543fe89eb0aa615043c987f9100f0bfc03347fd934e122c1a587ed8e321d723f4c0d306120bf403387e90f4e175c5e385d506961fe44d3854113bd1fa606982fd00ce0c2c3e3834b0fb7209444987708f8f0bf403382a7134626b418482fd00ce0bcc2eb8993178e1ec44bb85f30f4d1ec603b89a110a6002451f479b893a06b411887568f0302fc5ab470b882e009420c40e1882e10644628a9281a716b406980e10b561ed422887b281a716a406980e10b5620a4228882081a72c9c06980e10b561e14228878281c316b407087b30b521c2c06987890ecb0b742dd470b81a603845cc87828b0f0c2c3ac40e181c216b406987750b521d1c3dc40e18b5216b42d580d30b0e1c2c07080d317321d945d184910ef21dde18587548ecb2e642d480d30b5a16ac2c380e108ea101406985a90efe1dec37f878715f61e2c24e848709321d5451b85030b4e0a9c180877681c316a42d680d301c21ee43ba87478a6e16da070c5a90b5a16ac069858701c21c2e3c4855d85ba2272070c0e1174616a42d680d30b56161c2ae85b70a6e2f622aec4050ab903862ee85a90b5a034c2d5858701c21e241ca82dd111600dc5be40e18b5216b42d580d30b0e15942028417004a17741c583ab01c20e341e583810b1e16dc29b8787089a0fbc1ce854b0bb61e2a358c2fd0eed161e3c2882917321ed2191c3230c5115be22884050b1e16442b2841701460e0445d40d381a615bc2c3858f0b1a1ac2069c5ab01a615bc2c386df0b5a18743da46df8b1e16343ef86b1839a15fc2a580a30a1e1ac42b245878b5a16ac069856f0b0e1c2c36f874708a22a8c3dd848f0f6d1d1e3da8ba3104d1b7e2d685ab0e161b7c2b2840508a2105c012838b07962a8c2ed87ba8e171f7c3f287e1080a1144247855d8aba105a2c3c0eb0bba16b42b7804b099a11341f785870e161d1c3b28b43074e0e34055862913c6276a3b2c56f009611342c383ef0e161d1c2288aa28e8f15bc2d585ad01d61ed441582d9093a077c3b487198602019a385c5910dbe11442b28b0101460e041d189ed0cf91b7e2d585d71055161e2ee85ad0b56034c2b783ef089a13342c887ab0fbe1f942028451039a161c23a849d0eba02ac0bd8a9a8b0f16442c38afd0ac91a2e0b88aa88adf15bc2d585ad103a1ecc3458a73103d1876025861c8d1715bc2d687b305b21fbc40285ab0b52012c1f7844d039a187441186430cfa1aa435a89110746) (ReplayFast.packedGroup 6 0x1ef426084cd0f7a22742dd87dd086e27cc18183130622019c297833b155a01dc1b28003001a0a2434944c181a600f4212871d0b7615fc21b803d084a034c38e857f13e60c0c033833b06ce0d9404785f304be0a4c2bb83ad098110de1a088bd0bea170c21b8b628aff15fc43882a706961fe416585f304ca2e523dec9df13260c0c1898067139a0cec2fa85f306ca0d9c12f818d0aee0edc262471d8e661f9c41c883700ae0c4c2d887710f7a190e47f88e4864f034c21285230e3a190c2ea85d7178e13345138825072e128c4f688bd064e14f41dc471d901615fa321c425007a16ec07584511126277c4e6830100ce077c4ce45918bea149c16882cb02da2d82291c03d0b7214dc21285bb088a148c32187830096208c2a585908c87148c01e85b90c8614dc3c146438baa151c01e8523084a16ec222804b0b23163c2c887dd100a1fbc0e6850f0d6a192c307863d0c860ad414f820f04161ecc056827d14ca216a291c03d0b72109429b84cd0b76114422a80eb0e3a1f2c18183130622019c29184351086242c19d8367098217d40c683ab0989148e18180670b72148c15388bd059e170a3e5c7310fca24243c6c5c311791c7601e85b90a6e109406987e710721e3430e88e688ab034c2ea8bc70bae224c2a3848708aa12ce2598755146e0c3c2a987728967163c2c8804b039a143c35a864b0c7a0ad410780ab04de1d743e5890a88ab1dc45c4830f0aa61e9a214c833106e11542144425884a0d4c01e85bb0b72034c186871d107212cc2108993143a10d238ec03d084a0c34184830b0e3a175c40f84970ecd1c7648f871d112620c20dcc5d70aa606e2212c03d0b7613340758a2508c2278c212830d05fa019c52089f3054e0d2c5914a4193c6289421280d305fa019c18489ed0f3a1f1e1a587c6944b00f421285bb08a20c2c51289cc93c700f45208425099a034c41b85b10f7a278c4124a41884a289e01e85398a7216e2512c353061a224c41585af0fb51096512803d0b7616e429b8425088a289c3c14a358916154c51b4a2787de060c13d804b111e26a42af86c715ad2896512803d0b760d4c228843511260ec2512c03d0b7616e429b8425143b0bf403382a706960b2c29385f2884b060c22280d30f1a050c212882508a220b250dc0a30702276a507c429106d278e3998b7d105a16bc55c883691cf034c3de85b3105a1334075858f16860e340e6854b13aa286c28745238b9e0c3418888710fba1e4c153834b0ff2239c4de82f505962e5404f8523159110a62d7882c884b11340258429084a03fc4f189d49417027c17a49f7904216bc40e49f3906a16c43dd49ed8f6616c441049bf893227aa4cec99d137d277e3ef85af0fc5277624780e093b711d420f49cd8ed216bc3b649c980220ee40048a3e938f20bc2d78826933b16c44ce49bf8f7216cc414484f939a213a4c9c993105526ce3cf85af0f4526762d787b49333114422d88270b661eda4c9c5af106926460e68abc8da31014368843e931707440e68772930f12945534983855e00524c0c9f3087525d623a894292d70ac42d341d5893a176438584170aaa0e2a03bc07703a9024e03b809283f301dc0fc495d80ee2d6231cc0770c71251e03b898083e301dc0f8493980ee2d9a492c0771799241603b8ade80ab01dc02a470d80ee1c32439c07710e50c9e03b832691ff01dc58344b780ee12da477c07712d50f4603b83d091cb01dc51348e180ee23fa463c0771449002603b8008802301dc008485380ee214a462c077128d04be03b812e8feb01dc3fa401380ee004a45cc077137d22d603b8982915b01dc45a489b80ee2392437c077118d211603b88ee845f01dc45c407b80ee01ea0abc077108900f601e82dd05c6055c117888110da2f1c2eb886f0f561e4c2d8830f0fc61d7429b848b0b6e27ac2b68b5f138d21be2eb8bc706120c2c3c787570b62122c3d189df0a6e15b44e38b5f0b6d21b642183090469210e3c785b30f3d08be01e82e305ba08bc30c85b10fb614dc21a85b708a220065ed88228fb72f5441a461997a61eea21ac909061a08d2117cbc7045e0ec421a852f061615fe3d585b10fc514be3ac85b10ed910d629b85b708a21d9c18587dc8763242c18582358f5616cc3ef422f8baa154c2eb88930373122c3b04157807a0b8c06987e70d0e01f6184830b0f4e1dc42eb8bc70baa122c2a98b88807b034c07587db10de0ba401e805700fa0c0c189831100ce1e3c3ab833b0b6216cc55685f30bea1e8c3cf856d0ae6130c0718157036208d45e0857f0a4a10d42db41b1855a1a3a0abc79f080a1e7203ec0d300ae1eec3c587a5121216c417f830f106a019c19d85f30ada01f202bc7a7062220e201ec86f0fb600f403383030602015c3b7407d839a208c10f856e80af01dc3dd85b1106a03ac17480d310722424398869b07a2015c1ae83451136017403e83ab075a21b41e7814d1272249203ec07700ba1cc434d83d102ae01f400281b100462c5a0d8c145029a11b409a415780ee14140ab8247037208bc530801282af06c40ab85a680fb017403e82370a82076c536407d83b6091a02bc0d3118a20e201ec07701d621bc17487db01a614bc03e833b06be0d7441c87330f7a0c4c45c85b10ee2017441b803d00ae22c41768149028a0f3c0118a6c80af0ea402b812b012a))) (q (ReplayFast.packedGroup 6 0x127c0044109816e01340ca811a81af0ee43d840d383ee1c32043c1f70e1a08a203ec1a1032201ea01ec07d01a6021c01e8459127a27da069c8eb007b00f4043888d046a0b640698437007a021c551823481a70e9c47388e4810f06dc1728921036e0b941f1893d0b7216ec55c845f01a61a6c1a088bd0bea149c16882cb006e035c0848111021e036c15488c706d601ec26281d9010e0eac5d483b2836f00f40db88d5036e00f41f182e30e6e0f9c3a8854b09821abc363830300ce0cec47185f30e9a157c5f843e7807a06dc1f183e70e9216d401e82d90da2224c29287350be60cec38c43e7807a1ff42db41b7807a0f8c0db82d9068216e42c885f287c700f41d383e3113a0f9c22c874887cf00f41d385ba87c700f4477875310d220942d5881c874f0b9416c8528821b114c46f407d874e00f403e810d133a0f8c11ac73b0b621d3a0fdc0110db107e60ca807a836f1cec2d9874a821b01f429b83a7021a00f42dc85b705ce1ff2086c43510da2e3c11a407d874e043403e88ff036e11640fd410d821a01f41d388ff036e07e43f2877908421b7c40041f988b207e45e385d513d6154c3c9830f0eba237c3ee43e58cf223221d8c231138109a62a9887283f316dc25f840b1739043603e83a7061a23fc0db830b06120bf4033810d0e62204c22c81f9106212ec471819909e617c444d8ba107ee15b42428a5083f30c3417e806711fe06dc1858309021a204c44081f90f1609ec13484cd100223fc0db84590b761e2c0e68731080a15bc05c83e50936106c4ae8b5711ae007c28185f10be6130c31c843884d31e2c2c781e103fe2c7c130825b04ce18d455786ad00be28a2086c4590b7616dc5e385d50bae04343aa8a350ee504362a3858f04f6073428786af0d8e09a41d88b9f0be2157c2b6851f0a4a1614530844107ce043429743b1897612fc3d085530a5d09a613d897e836f06dc4ce839310b210d411ac3b1178e175c3fc848b0b6615fa0dbc91d046a23fc4b4827b086a078448e899d0b1e16dc23782690a4e17c425c81ff039a2c7c00781b70d1e18d420886ad109d25a622e80d288df16dc134852703fe17cc2f881b70d1e05bc23784c4923b1dd42d9878491ff00f439d82e90b661d2c46ac5bb0ffb11443a4458d87de0e7229cc49d167914ae05b8a3e874f01f41d3852b0b1a14e23e3c11d0b7d14e601e873f061a23fc3a8452b964e277c18689930bba0c2417e89b30f8e019a1d3c3a7007a14ac48e873e8a570e9c48e8999123a14aa1d3c03d074e14e43fe88d492cf0b7c2dd47fd8a7216344cc87fd0a71243e18b890b8abe26c229cc03d111a0b7c29c488d8e9616bc3a743a7807a0e9c44688d58b1a1cfa446c3a70ffa16344cc47fd8a56163616f8920874f01f401e858d074e1cfc3bc87e107de1ff43f284c10a961f74357845d0dc21b1c2e8858b10e2204c440847504de0d2c15381f9134202e420c841f13462ab446c837c874f0e9c03e88d5111a266246ac3a700fa14ac446c2df143914ae01e88fe874f0e9c01e873f05be16e2214c44710390e9e03e83a713320b7c2de888d05be21c4409830d06960a9c46a873105960bd406d8429025a14ac26285f8919309ec56b442985be0adc4388813110210a44de8aad108a043c0848411119225b21d3c03d0b720b7c47f407d80fa243c3a9803d0a5211641d382e716710e9e1d3890a921f25a42d485ad0f71242e3f385ad0f550e9e3a9803d0a520e9c22c830d061620e43b888df10490e9e2d687750b5a1d4c0e6830d06161ecc1d3856e8ea7259c2d685ab0f6914a63a985ad0e75047629b839480fb14a403e890b1332117c48787e70b5216ac3f187df01be21c4409888103f2066408e8a6b138f02c4369490f8a5201f4485899908be1a1c438881311020c342d58199012620ac06f811d14d602c438948ef8ea616ac3a5452980fa242c294899891cf248447345298d0e21c42d485ab054e1f6c5e7845901be243c2df852911dd266601e88cc921700f403e82df119901f648585bb13321164434881d0b5601f43f34999807a2422485c03d05be242639f88ff86160c2417e87350e721cf404982a70bae2f1c2ea848b0aa62722466c8cd0e7d239e50785a90b5620a2472c7530b521d3a0eac40503a921662b685030a691fb63f6830b05fa1d6a421c82306061f2240dc00b00060034398830d0da5202e3ee82fd0f911fe6245849f142d0aae2d181f70a622d5415547d1893214ba3e5c34b054e0b4a3dec1ad043d1c760a3814b02be02140d3461d8932121c5c442ab855628f22e1cbb909e915fe004801100261b2a297c0110012004c00a45238022004c00486c88983163c42c44b38936206a22ac2a711a910a618682fd0c321f44212c2a70b4d0c9e01b803b087d034e40e85b30f6500f6069803d0b7610941938455085212cc4a687e1105e16c421b87b6896700f42dd80d3064e115421489c7084a277c291899c88ab0c9c01e8455129a227440f445581a600f419384c1084a16ec07584550966118440e85b30fba1ecc291c34114de13a42fa44b3807a0c9c2dc8537084a16ec4cc891f0fc21e1c30e883088ab03ac01e85b9084a034c1938537098216ec2ea8bc70bae151c22a84611776120c2594455807a16e429b842508a91306419891f10490c9e29184cd084a00f406983270e3a) (q (ReplayFast.packedGroup 6 0x33c0f88779059e1eac2298405046a0c5c19487bf01aa028c05980bb0da60ab42e581b103761f8c17d8a1f0bde0e3455940d5880a1de42b2841b090e12644f5826907da1b4c06a84c713110fb61c080270042244c4578792846b07c43bc82cf08a6033c46f87ab046a028c05980bb0da61fb420281b10fc612d42a2423583e21de422980cf11be08d43f6429590be1ba45688796846b1594243849913d60b3c46f875d080a1eac134830f046a1e4a134c5070b9508d620d811b0fc61ec415786510da507c611a82690485015602a80b90b4a101c20482c706fa12cc02f800904620be40f88847048e151c01389db0ba108d6134881304d20b3c14a8234858f01542d2840708120df417984b30462002211ac235019e09a422982cf058d0c863ff85c113fd0b1e18688711196015405c81370ffe1cbc40a87311056099c20c841b0936122410f8381046224941bc805f004e091c12681cd088e09bc2a383ed0d5e144a133c73100aa02e42d085a5080e10241be84b300be002411882f305f2059c0f8884706a2091c2a38267037e09ac163423584d20b3c11a8295863e186211ac0cf01721594244849b08a609a41678619119615ec05c840508360e04193823500aa0de402f8009004e08c412682470a8e14fc14a85a7098e23fc32786ad161d09a61678269019e114c3bb86b10cc21042134c5eb019e114c16782690af60c84184843706160c7c3b484ab04f623d43b6884103621e6c20c870b01661af23cdc1ad0f36140c2a9888890831694203840902ee1e6c11885d90aaa27620bbc2f302ee0be2190c31f0a7212741c085d90a8e198418483208cc314e424e85d90796211420386610aa60ee2190c79f0e061e543cc827b1316144c35a86af0cd21b1c19083ec84d3033c22982cf04d11d0e1e5855a84d31c24184878f06161d64422887f0cc2101c2aa82688cc3211443f8055030a101c1be85550aa6002225ac85f117a25e425a45eb859e114c06785eb11be0c24477830b0fda237c20287570eda06c433080b301761af2330c4050362159420d8743035a0abc35e86518042009c48945eb91be161a2e5c2ad0b4d046e08d89688b2f159c47e86f50de2195c31688408a8b19044a8451988561e5a067c0cf0fb9102e58d8aff0bd1033e067878287c717b42f585cb16350bc6517835a819f0c2c067417782ce04ca067c0cf0ecd046e28c811b0b2e2432067c0cf1001046e2b389fb0a32221442040cf8af6256422980cf094a12a425784ab103a08d440287ef0e3e0c243ce809307c61bf40e6827b07de046c32786530d5a183433c8549163e083c2c581e500922be208dc05f00060c7c55088ff0186042421e898f0816046c0a6801d093e25f2067c9590536114c16782f106121e7404981850dfa005c40e827b100a1fbc38f831f08520fb43fc865102ee033a178c31f12d2208413d87ef0e3e03ac11a83090f3a024c1f186fd0006005c2a2817110c20d6c32f866110be212c3be895103c60bc24c9c3090f39146632886ef0ca618b40f3851913f5263e0b8886f06b604fc3328a7d0bb123d618f85670bda1bd437886570c5a23d20c2c0b1055e04ac55682f9046208ac4728145028e018c2458010819f06140674925855e04ac5c880108a8b017c0a68145093e122c2f781290012154c118850304961514492855f05e617b443e88fe92d325a44ca497d922600224b4c5670ca21bbc2f64959859e1eca444c8890a8924760f389b891ff0a642d2897d058109de05b8276846b02c411a445388ba114a3e8c4870fa11fe613d8aaa88a71f74229845d0ff120f6010838a8ff3207c3c182cf0fba1fe422c831f088a1c7c3f78805103a0a6c13d83ed039a18dc3288879041e20f40248043019d23be18f89950ace0f9432948e7816e271a11ac2af01b208d2472c16106a1130609684c0837317542aa81b88ff30c343dd85d70baa0c243fc85530f1d235e3da8a010f71033e15f82c1019e216a46ac55f03c214ca154c05f055122f642f86e916e108d62068234911b2d5c013841a846708cc216486d8abe2f82427c0bb0da5211605c8958859f0b3c4b347fd940220723d8caf508321d4e24389be8e872bd436f841889e704a4279470d895610b236fc1ad0ecd08061538200812f100404b842e8d1f06ac28d46398fc628043ef4591816e18e20c5c591031518e605880148317062c03d45df86fa1d0a2c8c053032a04620fcc18b03f114662c985df0a310b3e167845d103d0b3e167845d1049163e500876c8adf28043b4452b88ba2072130c2a705e60b2c1308b94859f0b3c22e8459103a280441044f383160512088c48b0221080627982008a5300bc01984308a3f002c095898f00f513ce16981b505e5130e18587568983122c0a3420185a60bcc1308200897f1ba43468373165e1fca25cc05f0df911be05c83e280c3127c030814c859f1164167845d0fba114e22e843986161d9a21bc30b06121d5a167c45d059e1f72208c3090ee50b3e2bd8309061a0b7c15382cf08ba10dc208879c886f11744114411854e024c4228411016214aa208c05d032a024c4b681450916127c0958411147e2bd40044435816202dc38943e7816202dc36543e3816202dc37e43a7880e11ca154c14d0052127c1c44235825602820fdc499036d07662aa824e836f002400981fa8223) (ReplayFast.packedGroup 6 0x55c3c583470af50a562028294868f116c1a9830b0ede124439888810ab2024c29f84090e2602f40eb805f0b2e05320abc30d00a2215c0758353040a012c0ab883103060bf41858067068e13540e68349062e09ec42e45398a7210621a4c3530ede1cc444089a101260b1c10f853912b90d1e41884510c7220aa0abc1cd00a2116c0ab882b080a2af418586350ede212c35684910dd5055e22d8051039a1cc4185876f119619842bd81570f760a6c4a58b090ca5055e24887310ab2024c1a483470a7e055c03d840900ba1c4c358c0bd0299198618b83190ab2019a328c40916ad1936019802d074118e625581428ab30b1c2ac45ef816a02f400a45eb85f6107a112c22501fd17865a2894a8b8714642294597829622b44d54559812614fa2a2c27b13aa24b4566453f8922225429cc4170e1602d41bc4519823a16da26ac2e90b75114e22886d0857b1134225882684cf033442f845311aa0af2098c02706f101460988267007a17741a9805105ce246a133c1310a320c3401e85dd06a60144434853906a600f42ee805109aa0bf403382a91102204c05c8491112a1594133453985521e2a28cc131007a0d4c2ee8051061a0aa441144d588be00f402842c5880a135453b811d160904c618687510e920b1417e873d05521d241a9830906161ce439a8093096a04c2162c49d058912d605a80bd0db10286050849f89361224492449594021d2a242c0330062146a060c12b05da030401189c288a716b442f86e91522252a220c009002628fa11dc3ab0475050e226814284af112412b44298b622472205c1b508150a5601e8294847701b411d408785aa021a12bc0cb04ad108e19689e4836311440d8441586ee1f02207c093172d103601e864c880712342e143ed854e23b21e9c5af12910f3601e8796877f00f43be43bb891e1f4217dc3cd107909fe0bf827f06b50bc65a4893e859f155450b42c586161cd2154c30b0612203a14ec17314b509de52b8a5484d7078c3014241825609040a342698c7a2642120c485092a2492050c12b0e3a2dd40508063081e249211ac87b11e5089631183d2837b06f43ee42158aaa27aa0f9c49f091627aa040c08101fd07c614e84030b3d06f640081bd087107660668518837b06e44c940d782c2024c15389a105ea04b406b41858a6e07dc0de4161893e245a098c5d90aaa154c0db812d0982052c02e8241034e058417b411f8c3e188c37486630d420bc2067c3bb077e144a028c0cf00a21a1a067c2cf00a2033c22e87e706160c2417e87710f4e19843e940dd8a6e141408f40cf80a2209202ac2c51219014606e87e113a2014406e87e1059e015422e82e707c206c4417882706121e844a0830b0d761dac3778661140e1f32028c0dd0fc2156406e82cf00aa01442e787290fc20c2c184876b0f4204c40c280cf0029014616780dd0fc2015417e87cd0fc20c2c18480510ed606143d040518b9e0c2c18482fd0ed61e843e6890500a200520ddc40715e5037602a893b01b906c63e384051566222c0b684c70756121c5bd40dd8fba037442b411785ce16ea06ec7dd0616045c22280dd0851045e3ee830b00aa0b9c1678959022e2ce441087fd01bb1d9c02a82e7167220841f788e90f3a037440541178fba0c7c22c881d0a32030c21c87dd036215ec2e78131022d06c64c987dc822f061408b86fc80a302dc028810f022d037617385bd023a06ec06e80370362173c48280cf06fa0ecc50640cf83ae033a0ddc43f088216942f78b8705e9045e05b8116831704b4245827680a301440eb82a8822f075c028805f0052000c154811703160e241418934836b0f741ed85ec83630b9c20680d90b7a047421f411f83e614c2067c2e700a202dc02f811f024600a40ca807b050607641c440bb82e22a9a059c2831761015602a87e113a202cc02a82cf08a61f8418487a105fa0c2c3e686610ed502ce40f805588a6033c0f8877901661f942e080bb0362015420c811b883611d41c080d58a9617441128b0e80ab0b3c3d587e50b8210143ef84ab00aa06ec18b83290f7e1c4444082c71025015620287e50e221b6c18887931026015443840bb83e21de416787ab0fc6079c05987e5019e114c14d80d502361f7c05d81b108360e040da411b81aa046c0d8c0b91025046e2b28395156610fc0b68b4081ab101410a40bb97d221f44ca40b3823603540f88779059e1eac067845301760ca43df8269036208d4059884e846b106420d87b1090e126411a89ea84d307c406a8638836b073427c85110d56217c43182fb0586108c4fc40bb908a1de43d581b504d202cc05d86d303621fb2134c7ab0ef206d4422841908361ec4243849913d61fb411ac269055e0fb436941b58fbe165c3f1411b819e10242d285a103e2035416787ab08a6046c18b83290f7e08d405d84150da6085417985d9036a09aa11ac7ab06521efc18b84070b4a08d420f85d907962eb44f544118956111c3e242fb89f2218c2cf85e11239046e16781f101aa1f7c25587790f56046c05189510c8206ec45e87e282370b3c0f880d50fbe12ac3bc87ab019e114c0e6811b0f7e282437686ad0fda14e417d887e8237073408d87e303761aac11a841f0bb20bee1c085470a2508d620484070b4a127424c875d061e1e4c39081768377168442f86e90efa17b40f0886c81ab))))) (q (q (q (ReplayFast.packedGroup 6 0x170e049872d093e126c24486c90a46017c25945ab85c2040a2d1c49f028d165e02e805f045e2ab4364458f87a21154115813d049507c6532829b007a2ecc07e82c3015a029c42d4109807a07c2074c0e9021116262e284770ba1161e00e80948b0b171c2e087cf067620da19fc36d06ce0cfc4a34241906a0c4418983030fb61e8c3b687cf033e1244049857d0d9202d4120457d80be1ac22bdc455029114362a5850c8abb0c443f2454590e2220404988e7012605340a3805f02561b4a0d0c471126d040e1b68365034208ba04cc10301322a6210ac2150f2508ce2d5868d0dd208ca106c27d0419150e2e68a668a5f011c0c080fe82b702ac5634125895a0494218887902b508562a982148a3300f427c8b6b15d50d26066868d06922a3c48784308a23254432388550c1a073427c8a1f120e0e64288450b84fa09c444c450785e609942f944b1830612c227fc0930e7107ee0fd85d689b32ebc42941fb890e07ea26ac55d09a913262b084fe897f08bc5d644b3846204bc125445587a208ac5de44418186222c3ef443990ca250204dc09b013a2e42215c3ab076e156a212c45116010fae2278b0085bb218c37489bb127e27ec51981e1071a0c5c2528b8081af1024203813481430d2c19a883900a21f92027c04f085602842ea85d70aa60c2c0d640a1837210e2027c24306a621c442b804f05ba10ac07582a70696115450582dd06961a641538933080a10944d08508809f0d4c43883531026215c215835301d6024c06b845b09b20284264800303ae017c0598219009e002411882470516226c3f8807a809f075c02f80b300060e1c24d804f0fae053438b807a81430abc050421989122a3206bc42b012612fc42b821913a2060c26c830d10561124398809301ae00140eb84b30a0e169420382c707d61102283c05f07de106c20c895d003e11d4118821d125609341378a7d0d45035e06b8b5687d7226c11883ea843b017c01488d90462091a10cc093123e12442db87470432087426c841f05f602cc127814b048e286417685f289b302f405a84c9861a1c4a25fc0eb09aa215a258c3ef089a266c447442b885610da239cb9b0d4a261a214c5f3085217d2233c49b091214ba215c8cb06121fa2214c4a50abe2b120e9c1d30d290fae14589c2810b052c042814687c7033420643a78ba2164c287404f809e075c01443578abe10a2139c34b04e50d262d98348868f0d2c1654273854e09ca162c4bb12c509fe2c4890b09c109ce2f985d7134e2f1c2ea853d03b109962a182650aed099e363858483b30ee40ec4235894e119a0ecc011088104560a8811483ab11c444f41b58296051c02e886e83632dd4031892482ff024c3c7417981261b220b9c00b00061b620abc449110501e60668449095601e208fc7a30126249436440d788121c4a03cc42b129608d4578405180a203ac0ab81730ab201e406b84510bba06c416e85191685035e228894d05ba0b1203cc55902e601e40ab805101ae15ec15e839302f22c9c06e8537007a07540ec818307de12ac553811f0d3a1aa434f868d0dd2099c25f86690d5a09cc0da8a050bda09fc1ad85930b2a22440bf41d98bba0c2c3b58309093a17bc3d085d902c2154c501852f0b4211cc2608163099107562ee8b270a6e1fcc39188270f6a060c1858769093a17642a381d50a7a23dc2d18a0283ab0fbc29b8b150a5a078427b82230c9e194c32a885f0d5a19e4352865f0a1a160447c8aa716060e0c2b189f482f305e41ab82bd03aa03340ec882f079a2a5c4a041d5904e20a41f783090ace0c2c3cf876902c212742ec85470aa62a142bf84a5074d05e615b830b1126141a0b9c17302ae05e41a981bd08a20c2c3aa81d50af505e6028817300f2055c06b857b07c611440ea817904f60d6c33386a507d611342a28aa7071a0d1a1f1c04b04f61c7c3f7881f159a060c22683ef125e199442e87f9077a0e0c2858679095e12a447c8b1a86af235c3db417380f2055c0b98050863f1da43ac8b8d0ed905ce2ac8ac3057a00f40b9877f0ef61e143c384ab03060fbc08f8aa704e6224434e86a90d3e1a3437486690d5a236c2f6835b04fe164c2ca817f8afa143c21681c5151505ce01e827b00960d5c24e85d90a8e0c7c0b9817f0306209c39387f7039a257c31986350c6e1ba435686c7161e15242c183830ad612c41f1431f809609ec18f4357809609ec0bc831f86b6217433186230566040218cc60b154d01e60ab8051063201e403340d78552055a03cc31f0bba136403c855908a210144ee81b105ba07542c3407989b20c7c18b80eb0ab20d541ab830b05520af4283849d01ae17643da87b707de151c25580788a0f1da43ac876b164e163a26cc4d90ab2114420289dd03aa05e41aa830b0612165c3aa87ad089a050c0258979124d07562028327093a075429c85d91602172c28387428ab30d4c0de44d9863e0c5c075830906a60aa40de855906a606f418584d90b2e18e43aa455981ae1edc3ba86390f69035e06b85588b2f1d5c3b5884108b627722acc2a7093a0bd42ec82f3013e2eb455282d28a7f280441544ff89fe145a1a4c0cd10be1a342f04347894a2aca0abc05110ae0c340ab878b068e20c422680eb06921eec18f81d91056135622885c283b300f40ec434985ba22744158831164e2f8a1a3c30d10ae) (ReplayFast.packedGroup 6 0x47a09ac5150a1104ce281811e822714541ca4065826a0034001800b00ca116c37e4065826a01941e283cf001a000c00581330da6014435385c309ea13ac39284a50b761bf414785b302e201941e583cf001a107c20b80a302260ff40b980cd0896284a099c13502661c040d4c249044904ce0058071075604d403283c5079e13d40cf81330006003435e8037006a22fc0b984eb0806132c19385bb0b4a0d7c17a83010f8504d613f800d0006002c00a806507960f3c1d683ab00e601c403588a9084a1c942628135035215540f8870105c60a820f8c705051e0334226804b04ea272c319863b10be189c0f84135801a000c00586d3044e09ec025813483530034001800b002a1cc41f7827f051e01ac0398071115201941e783cb084a1c94066844d0a8e00ec01c829704421cb40d487010096083c31086250d5a19e42c0855f0a6a13dc540422187de1134147800d0006002c5c68a01071e1c0435382e3044109fe006800300161be437e800d0006002c03283cb079e117420f80b90d7a24f418586d280cb0eb41d58073001a000c00580650e0209fc14986d300a21a9c11386f905ce08a429b85770b7611645ad422985ce16e2113c00d0006002c028804f0d4d077601c803505c608a41448227001a000c0ee429384fe0eac0388293098a1c94032870105c60034001800b002a0eb403982a185422ae42bb85f08443152c55c811f051e16cc01c803506921aac3618b0d037e08842c542a180e600ec01c87330af2280458a872c8527019438082e3001a002c001889d0df909fe0328701001a000c005822504921b4c02886a71276013c0b9424988b60b8c2dd4225801a002c00186fc826b112c14780cd00a20034001800b0d4e0fbc0c180ff044a189431183170cf21a8413f40658c72019433086f880cb03ac14782b700760034001800b00ca114c37e4065801a000c00586fd0e4a190c22283fb07560a3c039807100d60034001800b08b6005426280650b6a04d4150897b046f0cec2fa4135851e03342d9804b026a083c30f885f17360b02107c3ad001a000c00580ff01fa05c40bd80a30d7a148c48c4135851e03342d9804b040a01cc03587050526072413a8ac1041e05c4319884d06d5019614780cd0c86111402583fb040a0eb41d5807300e201ac0068003001616e42fa81db06760d741af8add046e04d412480a30156019435e465f867617ca321c00d0006002c1fd8403002a113402580eb040a0eac14782b700e601c4035803b03b622a422985bb0e4a13140668add014602ac35e85f506760d741af8135122a0192201c04b051e01cc038806b001a000c00585c30e4a112c06688a915ba028c0558403033e1af21fdc3ad075601cc038806b007600e40068003001615e432f86430e5a14d42d0866102e61994193872508960fec4548b4d0f011996321800d0006002c22285b507f6247c37e43fb851e0034396866102e61ccc2d680710e2a1c6c01580030016005426383ef07f61c9406684ab00f20cbc2ea87310a962bec51d89fc8cc30034001800b11d6117437e46438c861cca32fc073075a15e4399803b007214cc08f8643851e079c4dd86b90d5a175459687308c732f1c40d45ed801a002c00186d30552206a2e1c03b006e2cfa2cbc31706c915d6243857487f700ec01c803712a90f1e1e383fa8b0b04fc17b45238912126c1dc41f1851e1c5438d804b03e102060c08080891702b4558428f851e148c006800300160bfc18086930d7a05842eb8b8f09160ee22bac4990771148e14783030e610b4e01d803708a2222a147c70900e601c40358039001a000c01b800b12f60a9c3e5873305a60cd402886d284830b840818367051e08ba101c5f30bea080c4bb82f303ab0bdc15781d48407003c15681d505e9047e101811f105e09044104203823e20bc561882082f324c4216411f823e1d3c2ba87db106a05e410183130eda065c18187cf06221e8c2cb814508da1334279809302561b242c289970e5a22e446283cf0a4608c4123801d05ca1faa2c2c72d118a165c10184cd0b86092c12784a1045600741e1809500f515d608f874f040617545e385850aea1f8c291830b09161db22c2c2e510ce20822bac7e30fb60c242a987a287ab0cd41ea411f8aea080c23a87fb0e5617b43b68821093a126c24488350fb6148c181831105c60b643e787a30f121ee42e1811f0a8e14f400b85850ba21b6c37386e10dc6217c32586af0cf20a7c52285ff0c720fd61fa827d0b1518e614d803d10221fec3958a5f148e0c5c31c45858b82161431cc5f3106d182e37286b3074d17b61018313061e20d42f687a28b8b05ec4a18a7f15d915d62e2876d061e1e8c2ba8835040617b62ea8bc70aa6148c24388208b8b15d441a8203093a20822bac2030e5a173c3ed831306060c443b687cf0f46172c09f84548407175c41a85c50e5a1f6c189830306221db43e787a30b8e024c2cb8b750af605340ae819b07a22314117822b0b1e0d9412382e30262080c136853d0aea2f043eb88208b2f024c39685968bc3075c059410f80fa043c45b45c58b8a20822ecc13b08a9172e1b68367051a08ba2e3c2d90c8505e6181831106261f3c3d1876d016202dc0bc45c58b8a1f3c18185c68b8b17143d185d7062220d22e2c5c50eda0c4c2e3c5d71069171605e80b502f1)) (q (ReplayFast.packedGroup 6 0x1d14226801515862012154c3b1102a201443382e505521f621d8c113058e11141ee83d9007a00542238805101222744348405087e0b9c3d780c30efe0a6c0f3851d152e0b0a163c805102a0f741ec83d7007a0b1c00a848f0ba6151c1d5c4f90d6d0b1e1d5869d10c600f427c82c6875720541ed83d709b6184409c833991261d8a163c3d907ba145a145c55307610a0e20383ab16f5076e04982c706f903063638580810b0fa423c84e2802b12cc3f0881f010a0ce41dd85cf06260c0c3b587cd012617bc2338473018200ec1fe81db002a0a0c14584b6807711cc2be818d045e0ee401d822b0fae0bca233c33907760c0c3e683130ed6024c25987e1103e119c24f8231002a04bc02f824b0a2a20cc19d86d68a2b0ce41dd83030f9a0c4c3b58093103e127c00a84b30fc2119c118812f00be091c00e83d50f6e005c23a80850f0e152c2f7880d0fee1c9c2e085d10db61b9c370885f0c9618f43578a4509b21d34172819709e61faa26cc29b039a00f414f89f10bfe09f45238a5e897f112c589436b825e091a145c18d045e08845d842838672018c19c809300be017400a806b09b107d61a0836a82170a2c1418064820b01f40fa810b116d0216042876b06260eea042c33909661f841448137010a1f3425f82e3020a0d8a25fc339012608bc1bf812b027a178400a44b78256168a042c303077501c60428071028d12ce18683ba868f0a9c1a3433987760c443d041058ed601ac0cd8339066e024c02e80c10966051428f82ed002a270c4d2801d020912ce3b580930bde207a060c76b00d60174049819b029a0ed42c885ef018111ce0978221047a04a41da42c1858221dc0074455840a013a109c2d5042510a603582f487fb0ab44c143bb903e20c41fe83bb0bad0ff65c788930f420c3c3b543a985c613aa12dc1e7121a228459b4191808e255a0bbc33516220d9c12d815f011e0192081c3e502060644110400f801e08b40498176867f1f5c5d583a88007000c19f424180060902087c003021d0fae00185d887cb000c2e543d18006171a1dec0030b550ee6001858e876b000c2bd43b3800612ca1d4c003097d0dfe001845483f3000c0fc4131800604c2081c003020506d600181b486fb000c29c42c780060b1a1bcc0030bbd034e00180d280fb000c03e434980061e32043c003010d01de001807685a7000c4a34297800624e2147c003096d08be00183d08453000c1fe42278006231a112c0031005088600188c483bb000c1bc41a980060dfa0bfc003076505f6001837c825f000c097415380060ea2092c0030fe9045e00188b8817f000c45a40a5800622b203dc003113501ce001867e80e3000c437406b800608ba032c00300f500ee00180bd004e007c14b88c5043900e624783ea806f000c1e183cf00be04a409f88c51162093c423822b05de08ec03d40358f5205fc3ac402b895e054c26e400d80061bf4186871301d60df41bc83b3076a0144353804f0bae0eec24781ad093a02fc20d845116b62bb42af83e50c49002e2288981087d000e006800b000600dc0d48015006a0a3c15b807300e201ac01d802b0bba28043658b43115100ae006800b000600ac10280370db2089c36981a9002a11341f7803509f20a3c2d886a7044a0b4c36580cd15de0e3c110842907e207ac0f483490e260c5c19d861f0ce6224c0338b130d7a01040bd8ac7024a0294340403780e601c4035803708ba22a201bc117005500d60158205001a000c005829303ba1b4c11482270db100ae112803700060034005869705a61b2c0d4801500ca0a3c01d803907de00d438985150da600ac353893d0db2012c5c680cd0716148c2a583b902fa0cec2f1417d880e269c2f9841d0abe028c2c08b5101f900ae006800b000606a400a80350e26145436983ef044a00dc34b828f05a61b2c2d987150e3600ac2e084ab127a152c36c86dd150e033403c847708f2158c2b58a3b065e226201ac28f001a002c001822505a61b2c2d981a9002a01c401a86d302fa24f436c807914e20c5c03385d50bae224c2ba89030a820bda0bec00d0016000c01a86d3044a0b4c365869700ca0a3c01d80390d4e24f444986d9171a0e2c29183b9017e240201ac00d0006002c0d4801507de089401b869700a209ec01a86a7111e157c46483bd08e61b3201bc00d0006002c0d48015007600dc222844711161b2a01ac00d0006002c0d48015006a00dc0b8817d03061af436c845d11a514561a985cf103506a60d4806b00e601c422d88a883530034001800b0a2a08140d486d3044e089449d86d8835306a428ac00d0016000c01b80350bda22fc36c869700960a3c15b806500e601c4035803b071622a422986cb019a112c56e80a30156107c24886bc84cb145413245078a2a141a130c51504c10c7e28a831e823f1d1c08f452d9672047a0c2c185023d037606e811e84031454100452795ea047a069c0d3023d149628a89de87630ec408f42ab8556047a291c859023d021e043811e8a432f8408f43e187c2047a284c973023d141634d811e872f14541cb4503962a047a275cab9023d100e593811e87fb238408f41fd83fa047a1fdc527023d0e562b9811e864f15b408f42c18a0a047a0fbc1f7023d0a86292811e852714dc08f427f8a6a047a124c533023d083e298811e83e314b408f41738a42) (q (ReplayFast.packedGroup 6 0x41606f8793042209f4082804b040a036c1f7844d010e1e943ca870313160c0c033823f0c4218d433a820b074607841c28bdd0f1e2994155c4e7014e128456e423f8a96212c356886b053e291458785490b12145a114c1e70419084606d80870f4a084410dc54b12fd0846082804b0c01037e4658087820a037c3c980870ee601443d380db089a012c0c18a49096226a436340df8fd21d5c06f878f0baa2f1c2ad854107aa084206fc817020a036c05580df0c521dca06fc13701b60b8c06f879f113a07d2108c3010f21037e17181050156036c0bd844902b60f8c31183170d420d942eb828f08ea055c3d340db81b608443d240db81b6037c2dd40db81b6037e0cf879c81b7036c16c878f05c604143b9804b0f3a037c3cf80cd08962b7405180ab0eae013c16483f7083e08fc044814c81bf037c02782c91602123410bc3c107ed04860cf8aa281b7048406d421189021e72082c1050f3907d62eb85d5079e15ea090c7930bae0b14261410f90ea2cea070c487080e0382082c739020a1e9449e8793112610da082c739020a24f43c941058b9e232a06fc3130ead036e4658792810f014422a87a680a70c0c1b1833500cd000e16d805301be22dc001807d0209014e02980db0242043c04382d303ea09a422e82290a56048616d85ba80a70b6c45b807d00060484001821704d1000e00182db0422014c05f82d0842f22dc03e82db0232000c45b807d042e086a114ca011049085e0fa82171445086e16d88cf00ce230c043821b0602061210dc5bf14020f9a0c2c56f0ee1041622c81208007000c0e5810481a726ec416408781a6061406982db010e014c10d82ab0451021e1498086867f10240be433781622ab403d834d069e065428f4287812612e2117c73d0e6a13fc25a41cb850e01f2097c1e105722b4c124412585aa000c2bf819305a60d9203fc0fb00fe03f2031ca7f154d015e16a81f71709006e2e783030626015c3e9801b0ee100ee0e580ad129d007653284e6803700ec031809300360eb41db89250d4e08c402f836b003a04bc41282c9045e04941fc8094845f0cdc1b44063827e0dfa01dc09300360eb41db89250d4e08c402f836b076604c4011833f1049006e2e3847300760fac00d8b89025a0ed402e805f044a10a200dc09300c6052409581290d4e008c458801b049e08ac1e2809500c900ee2e384730126103c1bf83b9045e04ac09683370d4e2e242aa803b1049171e412849b09122e222e1cb8f0c3a175a0e7c1cf13dd083601e895a815f01141064097812e02ba2dfc0b701621a9a2d9c2a90ba513c6278843a8b572da45278bdc8b470674032459180d60bca2c7c3e906721d821e9c1e7041225841e9457f817e0694001457b8ab60edc22f457787d2175a2bac193034a01922b9c29b007a228c122456d874217d22a1c2690b7d06e63ce81b90ecd14e61f28365034a01aa25cc46f0126051c0a6812b097101c60968070835f06bc098453788e2113a29ac1c704ea10064f889e913a90b3e2a982ce8313067c2db4041871e0fbc33d8689162610bc2188041080212b4301806880ff01fc0c4453385ca09a42dd44d9940215fa01cc03909b1142e01c850a8a6300e4428429d80720a7220ac039082914be01c861a830f00e40c3451d8072212228bc03916dd145601c8afa89eb00e44fe44ef80722ba2274c0390bc9139e01c885a86eb00e41ba433380720cca192c0390649062601c818889cb00e452f44cd8072291a263c039113111fe01c847e898b00e42fe44bd8072181225dc0390cd50e9601c83a4896f00e430444b38072185a251c0390c25128601c89d2892f00e43414069807201a2249c0390d81124601c8952891f259c2dd82e50f5512362028b7a89070e842f844818552175a170c54b0c1501e62d98078820b0b840824191889a06421d7c5af075d119e226852e83eb0b640fa44618b5a150a001c2d50005069e26681a688bf1334251445b899a128222bc4cd08c10fe626683f8889f133426343fd899a131200ac4ef00290fde27a8014834b069400a418f831e00520c9c19300290fa6241801487bb120400a41a3834600521edc4e900290f66227801487af115c00a43bb87ee00521d8c4e700290eae25e8014874312ec00a439f891a005219cc49300290b2624880148333066400a419d833a0052162c49700290af627280148553123c00a426988be00520cfc45b0029013e0cf801480730aa43a2804f0efe00e43ec88050096014440c82bd05d20f641eb82690cfa0e84225844d10120054471840505920b12134c2a90e8a00e43ec804f04d21dfa01cc805057a0b6419c880905521d14027877f00960f641eb8451080a0eac4ea839f002a0e045a680390ec60c4c40a43ab809e1dfc19c880908a2073420287af05521d1433e86750c961ab44a880a30156106c3b1838111ba2ccc40a433985521d14027877f00961ebc1ed83d907ae00f422580cd08621a4430a83a0857b013c3bf81cd05521d141ed83d9007a201448f889d002a202415e814313aa1f64339867d0d1a183c31e843115da27c4066876304ea1ebc1e8879885530aa4433880485530b943ec82a9061a2052154c2e50fb220141858338809f0aa414985b905ce1d1410282e30fb20144027881885530aa401e83dd07b20f5c163c54b07550aa640a82c70552) (ReplayFast.packedGroup 6 0x173c409410f866a098206fc0df05ca1d740288771035e173c08787ed06121d9c2eb828b0f79043e06f8185035e1d54172875d04f60b7c0878758835f037c172881281bf06bc06f82d9102609cc3f640df830a1d5439a81c70ece012c3ac81af0ebe1bec17487ad03aa00042b981db019215041c680de8003084c14f803b089a012c0f180010ce208dc3128a6501be139c1c880cd08cd08de109803b053e078c0008671089a0fbc01e804b0c1a185442a895f12220e8c2a4827d07220e0c273837504ad084e22683ef0096192432386270cf6183453283a3048a257c1c2827d05550756240876f062218bc11b8505075615d4110898c838f1d640d781850eaa0ba40e3862f0ede175c5e3839713b20a9426141c7867608dc32f826503aa141a0d7c1850eaa1dc4028875d05b206bc11c81130a8106be3b3877100a21d7416c87590e6a06143aa87ad00721dbc24080d5876a05e201cc1850eaa012c14d875f0df617042a581c7033e072c327863513e2082c13e81e301aa11d40d78b0f0d6a192c01d8038835f012c3af8381070a06bc20f84a10ed2028c2258adc81ab152c2e080d50ba20e14373864b0071072e42586ad10d60ad45878a1b0ba1071e14d85c10846152c02583ef089a08fc28a86210d8a11dc23c8a65136906160c282e705c61cd43ae845500a21dc20c2c1850eba01443b3877108aa219c39a41ad8512145a0c2c1ad030a1d6c0e58213075215440e387708aa3044c2b7854188a61d9a29ec311020618ba29cc1cd047d14de2618bc48a6b02ac0668ad886730ce43a8425d802609721e5c54b1649098e4a18a7f11a109760088009001908e618f8734801b003436c41b184c60974123407180e206c20fdc3cb079e105a043c1fb010d073e0e7808683eb08e40fa40438472010a0bcc179010d0a1e1438086859f0b3c0434337866e021a28fc917010d145e29c80868a13170c04341b18362021a145c28b010d040e081808685830b04043400f801e021a1b5c36b010d042e085808689ff267c04344e18a12021a261cb8f010d13062be808687cb0f940434037806e021a04dc09b010d087610e8086816702cc043449f893e021a0dac1b5010d12e65c8808682c30584043418b8316021a25ac239119512c64928086892708e444044739162021a049c093010d115e4d68086847708ec043429184720a4221bc965010d10ce390808684430884043442b934a021a08bc117010d106611c8976881f268404343ff92da021a1fec913010d017602e808680b7016c043423d847a021a142c285010d08c6118808687e7154c04343eb8472156a02fc05f010d08b6116808685130a24043424d849a021a125c24b010d0ef62aa8086849f093c04341d783ae021a146c28d010d08ae11580868397072c1de4247848e021a1a4c5c90d09006e2e7801b0d0d061e0c3808683b71cd40668768830f0b240ed413989b6138409c818683bf242416c83530e920d2444e873503be1cf40fd8305010d07ee5c781fa87d311d45bb40bf817e0d9219cc5d7058a0ce439a8b8f061e021a19cc3e9067206da129c58b04a616021eac1310fae16421e8c53d0ba9073e1b0824a8387004c004801106f502be06687f3015e073c24881c31485034e06687f303ce034c3198641015e073c1e884910386082c077895087a3034c31981e704e22c7a069c0cd10c6079c06984f910be0a6c52543c58b622d2a1dac1c904ea0fbc1ea401d9766007208ec4510da204742fd417f82a605fc22d4151895a054427043af88f215421ccc07b0bf1089e113808686930f4402142a38b5a0cbc26684e705450c760bd8b4f076909465b98aa683d30e3c33d81910b5e2bbc06681e903d60102120c5af071e13241288af7015108d615c80af039e1242101c34d05e5071e19d89650405061617183030ede0ea40c28771035a071c44e85d50bae2f1c0fa8553072e27620e3c2e3035a1d9c2ea85d702f210ac36f853d0481061617181ad075217741718185113a1d9a0d6c767031f067c2dd41798bae2e3c0d6412585aa0d24092889d1049049600182d50692049410987d30b76115c2e182ff010d049e18e806881530e3c1d7843107fe032c2634097831e168a03bc68d0d5a05e2021c0431126021c03b87830fba1c7c3f7813705b20b943d98749131609d414d82a5009627c42a786350c7618f442586ad0c4e0bfc14f848b0a1e15241e28a450a2e180c2ff85930b32175c315866d08ea0b14226853514ca0e4409382348087224c04380770f0602a40438275038e00f438f87ef026e153c1f586c30d9e1b14346864b0c7a1ab44f8895f0a1e0f1452287490086166c1cc8921056a025c40e43eb810e153c13a85d712fe0b1203bc7dd05c601dc17f87c887cf24843fe43d58a9e2b3a1e2c1d10a250ee61f9858a848317c42f9834507f9072e0e58240876b11f44a243b388e205a41fe437f880a0f6420c4225898202dc112430782d214da16dc58104a61472168c047092105560aa84928107160c0418580852f1334272428f82be0192041c0830a3908460f089b903ed06be1ec8b00820b106420f8409035e0bca06fc9d50cfa192c01d863d009610044a7820b04fa029c27340db83ce2cb443289ba810f037c3c980870f4a036c082877305c61e7444e83a908661e9c1478365052e0cec3ab83070f21)))) (q (q (ReplayFast.packedGroup 6 0xc341848823012e024c01f8564812f0c241a98871061a208c185821f0462233401c82c908ea024c01f80710e26101404b813108a2106a04bc18300be0934123854704de250c1f78abe80e30abc038403f817a02d43894001839a00044a786470c1a19243138353119a0c34411830b00720c244388093012e005c52c803f0e260d6407c82af016a04ac4534097839a00044a786470c1a0d4c466830d0ffe0654006c04b12bd000614d803d03160d4c466830d0e5e1ffc05380ad001a078c00086030539003618687ff06a6233405681950e5e029c09381cd012e081a000c30d0ffe0d4c46680ad032a1cbc05381cd104621c418580390612079c0cc86370cc603b41e68aa1062e006c000800c81db0ae41ad409781da18d44258951014618ec352829b007a062c186882306a623343ff8871061600e418482c3019a1244078882b08a205941f4809681db18d44258951014618ec352830d10460d4c4668871061600e4184829b007a078c16182bf044603340768317003605944ba800c824f0a6c01e80ef024e09ac1614199839a257c104826b024d065614d803d04f20d542724127853600f40c580ef008a049c1e6418b863629720c3c02f0062083438341618456080a0a6c34b081d041e0168031041500361648093012e2ab400684c107b617d2074c3a10035039e0a6803881cb122401c4099864e120a04ac5010d1d018640e80cd0f65016616582cd03fa0a3a026c15f01320dfc07340378552163a014c2af055a00a42d281dd0dfa11bc22e841a805302dc072801f006e00a415685f308320bdc026801f016e039401b85f300c200a4094806504be0da4249404d803e02dc07280370bea00a415782a700da013402c80e9020e0ecc0a689230129041e05b80e516b9025649082e7052202541e183f880c3007c07280b7044a018400485d50dae00de03d82eb16b900a6014803709860582014c0b70052169422e888c806f017c05b84f301ca0514153810700ca0abc0a6846d05d61564074845b006e1f72074c01f04d215b407441598be6006a083c05f016e03940a6814508da0bbc1758107001211cc12f85f3003d043e5a987aa8053017c05b80e5029a051423682ef049a0f3c0048029020f01bc0834029816e017c2798065009a00a41c080e5028a0bbc085824d029a11b41e7800907fa091c137854702b21e2c0e6810f0a25056605b805f09e601940268029070203940a282ef021609340a683cf048e09bc2a3836b061a1de40e68b33021f1abc363838912fe0b22085c10b03ae091a072c1f901ca05640cb8493021e04442eb40e5821e03940b08309030d05860c581610011061e0728197021e07cc2eb40e5832e06540fc82ad0b4a03943f2801f00f60c441158585030e1f72072c197033207e40ca816f00f60a9c25a822b05ee161405b861904860c340e6827b01ca0ecc415839907a60e520d1c3c50c65061e22e837c82df014400d415980be02ca087c1f9032a041e083801b00f62a0a059c1d70165041e2ee801e820708ac20f82f3026206c2038c49f00e10386028877881b3175c162830f0071010e1728102803f010c00f801b00a2036449e87e481b3010c433804308ba006c02882e501b203842d981850429036600d805105be0b943d5810f008611741f780d90fbe12ac2238185020e254405181bb021b08542ea41078c921a9457384da81b3006c028810f0086117417282df0f56056408684050072036421e8719061e0c1c021801b00a2175c24c84870866113c0b782f681b3101417282df08ba041c06c888d0aca2d5c20d8753000e00841c08527115e0ff41584159822628042208b528087007c00d80510fba248c40e82e5104616ec13480430bae040c03e847500ce1ecc20888a5168d010e028804303e9043e00d8051021e1f743c1892305ca13ac40e8a010346150c4a086b90d5a061c09cc28906d9043e00d8051127a24ec3bc401f8036014400f845d0fba09a422285c108b214ac25583ef0a961b7423e8039032e11d42e7884306220a1a00fc5cf0036014400f88eb0fba06bc16481990a89020e0ac8082817321c404b8812803f075400d85c10b9e0144075810f127a123c387877907de157414d854b039a108c0e5887110261a7c36286ed0172086c137827d02721f7c202841b16ae223400f81c6827312ac2238be902a204e2087c01b021e0f820eac01b00a223ac3ee418796fe0a4a029c05306220882087c4f90a96170458c86c50d5a21ac28685d1070211d423e841f017200e200dc8250036224c0878038812f0b24049818706fa0cfc05e805f0982107c04b80270361071e05e821c835b09ec0f2831b077e228458f41ab85c606b20c2c309061e010c01c4177859200e200dc01b1071043e1878508809f013c01c40df84420da206ac1ab0a6101f616b822700fa0cf4142836480731d9c06f80390ede06143aa818f10ce035439a40398b9e037c0c28755102600e408781770c5e0d1c32f83fb0b7105de01e8b2d09f21aac43185ab0bc5043e0c287ad021e1d640c287550e6a037c3af86fb00961d9c0c7889d063e076c0008572821f173c08788128073173c4098039021f037c29e4039821e1dc40c287ad0e6a05dc3ac80390ecd05de31785cf1026037c5ee8177119d043e3b885cf1026061406f875501b618bc0878758835f) (q (ReplayFast.packedGroup 6 0x6f402087ab12761cfc22987df15de07ac22580cd071e00f4006810d0fca06f43ea870f00da0c0c50083f100f607a4199865507990256116800f025a0be2042c00d037a1b4c19f80b516ad01060068764803310140a2400d821a1f94181810d0fca152c08687e5037a067c228804108ba1cfc3ef8019019a1eac20187790e1e1f5406580c70f7e0254006827d00d20704042823f0dd900360de845d0e7e067c22880410fbe006406687ab08061de4006897e812b06f422e873f08a201043ef8019019a1eac2018094810b0a9c2978be900fe0bd41d980f0803301040de819f07de04343f2845d0e7e11443ef8393088a1c3c042854b00321de420187ab06220c0c06a86530caa19e431386a50b16119c28e81751639035614983ef041a07bc0f085030abe160436186cf0d9a01c430786a508ce0544199401981aa06f422e873f009604343f2854b0082067c1f78451072611143ea870f0606073451d87bf047e188431a86750d8a03f407f820b0746160400c80a702ea0784273855f0f56092415385b5112d03560de845d0e7e012c08687e5033e0fbc222870f08120354079841d07020e8c29c867481e706f4204845d0e7e012c020819f07de04343f2844506060c743df812f01ca0abc29389ea81ab06f40868a390169021604280958ef209c404a800d8d9e18f40de845d001a1cfa04ac1bd033e043410d87e4810b010420187ab010a083412a83cc810b02140de819f07de194c33c8252810b04342a587e480f7032c0424041837a11443ef8525033e04343f2845d0e7e11143ea870f00820254063838f07de13e42a5839d0d6e0e0c1c2856100f619cc33a868d10c61ab44b8851b01aa2c3203dc38f07de064425f8af701e60c6403d4095837a11443ef838f0a4a067c1f7810d0fca15a41634041837a11443ef838f033e0fbc08687e5088a01042b48a8f0d86152c129408582ea12b41284041837a067c22e873f08a21f7c1c783f10a4a0fbc08687e5088a1f54387818d0cf61a243528041097e10bc218859d0b2a021435c886310d61b0c1d78af70a9615842c04085837a11443ef838f0a4a04343f2819f08ba1cfc22287d50e1e132404a8af7010a0ebc07a88c10dcd063638781bd033e11443ef838f0a4a04343f2845d0e7e11143ea86bf0dca1b3435984c909f2152c10d850d0b120e0c1208af7098e1a340ba869d154d062e2b384610dea1bc432b862d05e223c2038c6e90d1a00f406684ab089201c4216855f1429060e20281fb091901c6346885f019a12ac03c8071041905be226804b039a02ac0bd8aed1252098c310862308f61ab4350854917862a9a086c185021a2b540de416d889212ac06682330c3e056a082c43f02da04120b0c3df0a25057609980a9003609fc0748392828b03a4278413d827a175a020c449008104de09b845e8073051401c4149829200e20a5c14b0071051e0a3803882af0b1401c414d831a00e202ec05d0071017e02f80388283050401c40b7816e00e205ec0bd007104ee09d80388287066c01c413f832e00e209ec49d007102c60588038816b02d401c412f893600e2096c12d007104ae09f8038825304a401c4127827a00e2088c12b007104162ee844e820717742bc40f98bba132a00dc5f1003503c62fa801a81db17dc00d40b98756006a054c327003502862b8801a81330d3400d4097869e006a049c345003502461a1801a811f0e5400d408b8676006a044c341003501fe1a5801a80f714a40544075944201fa038c2bb025d01be55d810480db124c05c4055889614d201fc2ad0581003e156800e8007000c459402981120f1a00fc4990a3d000600f8001061600e418485d507e60ef45d3825c803f000418484c302de0c2417e830b0072000403383370052024c00f8111035205f42d3401f8bae0006186835310e20c2c01c800100520c240498435007e0ffc0da812900ca058400f403f861a0c2c10f835310e20c2c01c800100520c3418484ff007e02843dd403f86a60c24185803910e2024c18683ad076e12c4389805f0462000401484b90252042c12181cd007e10d41ff806f04f613fc18b82b705360d440ff825b00aa116c2918099072501563dd829b005213fc18b81cd00aa148c0998ac9072500fe185803906120d4c4388001005213fc03d801e80030c2c01c830906a621c4049830d104600fc038871300be022c10f8231000201d4036812907da0bdc0a2807b11c90006184835310e20c34411830b0116087c118853b119a025c4158039059211240c18475012600fc038871300be1cbc3ff810b04860004271815709ba006c25384ad029a27840d687ba80030c341a98309061600e44388823012600fc03887130116087c118805f0216090c13d82c9119a1a74354885f0cd2000456687bb062e103a045c309061600e41a9887101260c34411803f00e21c4c02f84c1029603b40458091011e03c4049803f00e21c4c02f821904620bbc1768a510476071a078c30b00720c241a9887101260c34411803f00e21c4c26080ed011e017c078824681db024c411803f00e21c4c02f814b0982057403280ed1576040a078c30d061600e4184835310e2024c411803f00e204c420f84450e26075c12181bf098205c404b882b119a067413d81430802109c56040ed90460d4c0d3819e812f0c2c01c835310e2) (ReplayFast.packedGroup 6 0x1405280010032035c18180670626022c04a80cb01e2157c04886d900be038c23a8749045e15941d9814a81c712942a581cd05c21a941f7858102c2137c26d86cf02e20e6c31e8a4d12bd035e1728000816f07340f38b3b01ae0efc0aa820c803b0014189801c8113022c0a68143016d01de045836904de160c2af80ca803b0294000804b003a0104144873680970b941718736803b010409f80ec800b038c03b80a50002006449e875101120734002817b01561134576804b12521884180826f1096019c4a7808b0f760b641b24007840a14443dd8a9d144500160718077000224f43a88019014a02240e687ff0e5e0d4c07f80bf089a012c07980a7015a001441580cd0ae6078c3018659003a187c312885f0c1a07bc4f8831504fa0c92002c01901c601dc000893d014a022407f80bf0ea2034c07980a3080a114422985b716ae00140b982a1000e032c4b540f38ea2012c226895115ba1924066867b105627541c6845281a70a6c0e684f903ce144406b822901de034c122840508a2068a06bc4f91669022649e875101ae1e2c0bd80ab05120b8c26a85bb1056111407987bb01120d92079c59707c501de0528001003203cc043817909862b5400f80ab03b20a6403b804d039a0c8a03bc12505c610dc045807681e724f400040e39046038c00080a5003217541de85d7026e11a4078808b0e31038e41180a50371035e3c5828905c60102052c0d703a2000400c80a501c60bfc03380cb0abe153c18882750ea227c41f7863704cd038e00082e501c503a6171800080830d941b681430081035e07480d7014b000405280cb100d03a600082e301c7201c039c08b019603c41b3836502c601ca06fc2e709d5035616d858a81330ef407c404d803e175456a80f88037168420285208033013400080190132056200cc04d000201040d2836d051a013400c85d7014a006a05cc0251462039a026c00105b202e400c804d014a056205cc019000201342eb80f101720ec406f40a587a217545e383ea80ef130c439404d80020064079808b00ce0c14045857709862f1c439401980020064026808d1045013600c8001009a01da04cc36706ca064c039407781e20b8c0528040809b006400080b905a601341898026809b000401fc08b0bc5009e0278368803301dc18780e30002048404c87bb007a1e2c03b893d067202ac4a8864110be218c06a806714a601342a68189039a191c42a85490c1a1ffc397819f153a015402589f1105609142858019080a009c0f0846305420e7c0ae803e81ab03541ab80ca809b24f419c80ab02421eec4a8864710aa2bac06a8718804f03a4013804d0029038e04c8822818f14cc0004099862601da021c0430e3101de04c80c70002048403b83110f7501de00080c7013224f407180d7009e05dc0cf801501d212940e8803d062220ac2a78275019a27c4225863300ee18d2047c08f02b1038e188875081af0c443c540c790460c4404cc0990002013c0bb819f01c600541fb80b90442035c06340ff817e1eea07ec0bf0f6502664118001009e038c2f14097812e026403240f987e628da05bc0b700c903d605180e681e7055c2eb40018002003206ac0cb01aa038a046c2e3031d016e02e805b00720234091811908b2271205fc2d9017d02de22b822b01320bdc157812b024e04ec3eb8131048d016e02e80e7007204b4088845b0856016c07940b1827e0d8c110812905ee08b411e8039029202dc058817e81e708b40bf40ed86ce024c11040e585120b541b140218252008206bc177004a0eec06b8a9481c7022c07883690172088204ac2ad0129035604785748197022c0ac40c780820da205fc227029a050c11080be8153050c03240a5834a2b8204ec1a10291006e00d82bd0b75025e04b80a48133026404e40a582520bd204fc19f013d016e02d83cf0786161c127409d84560bca048c2af02220bd2042c46b06c5020e02e805f00d6115c38982af022210a203fc5eb01cd01b60b480f8800b0014328403f8022070c074843b08860f5c076816b007e0224071404181260244032403f84ba27aa013c40507b203a421e402580ba0522010c149047a0bda006c0210082003408687e5037a01b451c88710926009420f841b1512020c01f8475025e1694202833f13d610cc17c82f30fbe0e4c02f816702161de40e682e10d4a1044054802704fd0096086887114720084020800d037a009405e80b5082e1b4c09780e502822ed44f540278b4a0cfc17c82f300be059c085807e804b28e44388493007e02f419f4021804204340de80250792009c4f54025804200340de8085004a0e1c45589ea810b02740868a3910e2124c04a8084813b043400681bd1576027436982ad10e1009e51c80e48043008423a802680430084013407f813201fc0ff4027875a003408681bd147221c4249823107162a5417d80bd004e16940738247014a0bca010c381008204cc006810d0fca06f420985a700da21c4249803f055e08c409886d30042091c137821b0d8a1ab443583ca813f0f74455408381ca22aa03dc5670db61b8c43186e90cf220fc519808313f5010608687e50a9600340de80410ef22a7457586af0d8e0c0c3df806d1472124c58c897f0b7a01ec153807f05be0254207820105ea04d4564809e80f704343f2870f021e055427640418226))) (q (ReplayFast.packedGroup 6 0x36c2a5807b0ba20c0c23a822f0aca1252025c025127a01263d98823000e000406d8060804b0124012400383ee0a4c00181b3041e09240998102809301a405f4025804a00ce09e8032808b24f4019c069037100960008025007a001c03080230096170401987370526152c29685fb036611143a580dd07de12ac543855f03e213dc2d08045017a02d436c40458a96001c00085c107de1b7423a841d07020bec28680e70d161aca019c007127a0182012c0250e3e24f437b4025806e008c01e83030066009400085c100d21d243a5822f004f1144202811b0ac900962a58027127a000414d85c1084604fc0348007039a0c0c033802505ca12a425780b1062e01ac02d80a30052254423c86410dd2102a019c007006e111c01940378f6624f439d40338046001c000829b0956170401e854b08460fbc36e8a8708ee11e42b184bb004e01dc26384cd0dea1bcc06886570d1220ea013c00704fa0fd40248600804b04fc003806900020b94058831700d625bc02d86f5014622ea011c823127a1d42006c6310946011413e8276800f01a4003800d1046175c2618036801b001c034800100a200342e780230f0606ac4214023800e00042a585c1018e1d24034803d00a200343f7871f039a0c0c0338313004603f423a829b0052174403980a7015a1b8432786c50d5e29142ff8099052d008e02783e5004e0d74035805d004a02e407382ed0046091a013c04f0042009a014c0010b82152c2e886e70dc2192c35789ae80430084110401b800214c42ff8349145609f42664007800202dc49e8006801f101c00740078242001a00ac5670d561abc28c86e90d8e00cc4db4007800e0c0c033801506a601a401480a3017a08bc05a801b006a1b52014c04f02ee067c040401b800201b406d85c10536108c2a58177039a00f42e789510c821924323864510be1ba419086270c1a21543708549166629142e88381019e11fc232896f0bce0cbc11a855f041a01d40f084450036105a00ac313000f01a4090819f000e05dc027807f011a0fdc00a80bd016a05f401480950139001e38c8339015601b4034809312a2191c30681cd0902001c04f819f00aa27c40b2882b04de0e7c20284530386106c446823105f6091a049c7bb05521eec00bc5db15aa0b3a003c339015601b40e6803d00d212043ff87bb033e001c02a8951053620ac32086470312063c202845310be18341508a6913e209bc13e8093011a0da41ee839f062e2944272800f0136005c1bd40938aea0d7c049409984fa0ee2046c417042e2a52036c001011a01b40704081812a02a2036c08d00d202643c58001033e0c4c0bb804f07ee00540148081029211c4036409985522b5404c85da816f014400640a981ce107c0a3805f02220772046c00100a2023400640a58106039a050c0b5017a1c4a04bc0b5017a1b52049c22b04d9022e4c28089820a10ea030c7830116173c0008051001a0b8c03087b30112015c4214089807a152c00085cf0ace2c64361884310c608445c24061800201a40448051001a022c3a487ef0e3e152c17182890b820fbc00282930a2a11dc23c8061015a029c20a80850ac6125c0e9850f0d5601c408440858a96160436282b31421018638f80010fde145423c8477089a018421080850ad6158c1d284bb0cda0e4402384cd096e05d4064840c808f1134023818113ce0642042c44d07de0a6c01e854b00021704543858109a61b0c36786e90c96183c2f4848b129e03ec080832d038a0b42002c44d07de0a6c01e854b0002170403484f90ace2c6403d8a870d861b3c36285d10b1212bc431859f0c1e1ab4269883f161a0acc0024061856e0004030881d00f201c418b861f0109022e3c1800100a2003417184eb0112022c411408f9706233c072815f0151022e0008051001a0b8c034813902e21d242eb847512861a8c33c8875163102263c180df0002014400682e507cd020658083c1091901a618880690002014400680890102067c551808b0f7501a60008051001a022403482750392020449e819f06720c3c4f8804f02ee18d41fb884b005203d44a8408b81b20226000806900a20034040893d030a0ed43a84081830a208a034c311011201a40cf848103a20004028800d0a9e1e2c171811f113a23ec21c882a80d3000403481850f161eec1f788e9080501a60008051001a022449e81d10a9e0a6c0c2872f0ffe1e2c3a882e307de1134474852d0526114441584ab00e2033403c861f0c821a743558081065a0cbc15a848b0a1e01a405384fc8113022406c8822811300041f788e90002014400683a90f0501de2d684cd12dd007616c801c80830db41b2814300d500fe0ba818109ae0352002c10101f6011c06680c50966181a000c0050626000200ec2e30ee9006609382f6800302940008041003a022c00280a5000200642a58303007e019c16c809100ee05340a1836100ca022404780fd0e3e02da048c6c30d8a217c0c3853881170294000808b008301041b3814d04420d92020c09304420102045c0a5000200142e7803f0116019c04a8091029a050c1b08065012e022411582af05ee032c09380a1039e091c2ab815303ae1e0a048c0a5012a0004074836901e208840b4809105ee1a5c3c1823d017a00e2045c303000901ce43586ad074d00760028001003a01cc2f1401d803a) (q (ReplayFast.packedGroup 6 0x1400383130e5e05ba001c001016e001416c8003002e0c4c00a40178002001c034801f15aa130c44e84d8802b001c00081130a7e1144202808b05060222001c001016e01a4001800f009a1e2a005c00b002e00543a44017800a00040348043016d005600580050002001c030871f02dd002e002800b003201a429b80168017005400080b700d224f400d800b000a0c4c3a880ab0a21006e00080b7127a01a400e800b95aa130c00f8013036e00240e1801100360cfc00586ca803f01a400f401d800202dc002801d00430c4c011401d800202dc49e80050626006c3c5882b05c6047200dc001000e05b40024015800202dc0028007002a1c1c01b816f000202dc1d4877480330c4c3dd4015801e005400c8069000202dc49e8005000e175c04384750b89006600080b7127a00140038751015603ca00ac001001e02dc49e8019002a1d4200cc001016e01a41d4804c802b000405b8005000e1e2c17182930bf620ac0ad80710c3d003e1898005800202dc00287ef027a1ffc2a587ef127a1d041bb837106e6001c226858c801b00441b7400580660012001c2d9000500160348005001a0adc07f400d801e003400085a90b82001415b83530a962cb41818014801b006400780070002170400282b7004a0d4c01e81cd0606152c17080290ba201cc35280a7015a1b8431a86c50dda1abc08389b7148a15ac2ff81ed001a082c07b802a8033001c0078025039a006437a86ed0c7a041c29c40198a96003c0e6803d000e000400c85630a922db435784d101810066002800700020c0c0338335054e00f423c84770b820adc1a984bd0cb600644b782590662053c16c801b00a500660038005001e0c0c0338335054e152c26882d917ba078400c826f06c6006e0a180588033273c58f400f807a003c2a58007000217042e886e50d4a1b8c33c86e10cee1b6c374802506a6113401583ef000e01a427182530b160604326851c801f00142a58007007a00042e08025001e159c26780010ace13e4003854b007a170400c400f800a152c003803d00021704012844d001e13ec2b1801980320fbc5434019800e152c16c84d109a6160404286cf06060072007c007004a0014226800f000e11dc23c84c50c7e0b6423a80690a960d4c01086f50de61bc430786890cf20c0c00c803f00ce0acc00d400f80d21bfc00785e28043001c23b8479098a18fc24b84750a96008405380ad03a6105400c8b650a1d0086003847908ee12f432d80010a9600f42e0802112de096418182b706a60cc40ba80630229008624b866f000e0b64000803d095612bc26884d30722008402384c68043094c19586cf003b019c307801b945a233a00cc00700c20b64034854b007a0d4c181806700ae233c06183ef00321ad4357860f0d8e119c10d8253050100662a580070002143c5998599070210943868784801f0b5419a808e800b009400380010036006400287bb0f160074007806714e220ac22884050315003e171800e803b1e2c1718001000e14b4149844508a206cc41580dd095629c403880a100ce1a7405d802c800b0064002801d0eea003c18187a8801f01a41448040800b009400c803d06a6003c27c8005030e2a5c2424005800a001a007c0250036006401e85e3004a001c0008069001e05c40a68143044201ac032822b05ee04ec093812b0222091c2b2806f088a009c37f8785095601e4066832f0041009e27080268043001c000851507de2a9c27a86a90c1e119a007c02500d2003c05e80b5005e0084018878509c21b2a018c06908a2109417d818303ba052411681290442092a010c069000e000403c831700420da2017c54b004a001c00085c1005d003e2a58025000e00042e0800f005f11d42e886db10be061c28a402781660de200cc0250036009c3dd80d3039a000400387bb003217341948a711056114420282950c8219cc35586eb13ae022a00cc7bb00d20a6c003872f06a6019c017802d02e205340a1801900d601942a3822b05ee04ac2748164805f1eec0758007014603ca016c0690106001c00080a500721ef4094813304420da418b82eb00f22b244154027804e00042d484f9000e17040128353039a00b4383854b01220c0c2b3850f110e26da016c0db0001009e0128027003500660a68143044201ac032822b0032092a013c02500d20c0c03380270e0e00d404b802d08ea003c0a6814304420194035822b05ee049c08883d5048d00b600385150001009e00380010a9602441fa81cd0b820a6c211804508ee11e402489510146009c01d802f005a00c42b9403b853e00ec00380010b820a6c211803d0a72193c31a84e505460ae4057404980021704320804910be061a007c069028e039c088805f05f60de4007841c808b152c0e6804500e618d4083401b800e000438f87b3104601842d685c10a96073414d809108460fd4022847708f2012429c803b12a20a7c32786350dda006c27282a303c603bc1224049800e000432086470dd2215427785490975011600085c10536108c0e6854b0b5a00a42e88073014e02b4370864f0c6a1abc27282a3148a08d2012c049004a01140ef4025809200940258751000e00042e0874905b2152c5008b190e961b0c22882dc809724f40348049027e045c4214049806600941a9804900961d4439d80070002170437b84f900d2) (ReplayFast.packedGroup 2 0x6900021fbc001801f15aa130c00980090019000e000800f0ffd00060058003000202dc034800700c21c7c002807d02de1d22001c00b000601a400080b7000a001c49e8015003e077c56a84c300260024008865d02dd005600080b7000a0084000800b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296214 : (runProg 6 (evenMask 217) (s2296214,get4 s2296214 0) p2296214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h36 h42 h50 h56 h58 h64 h90 h100 h122 h123 h124 h125 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u52 := (R u56 (R u50 (R u36 Z2659 36) 50) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296214 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4100,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z966,(R u57 Z2080 57),Z3321⟩,⟨(R u7 Z341 7),Z1203,Z2356,Z3663⟩,⟨(R Z572 u28 28),(R u30 (R u26 Z1506 26) 30),(R u57 Z2503 57),Z3900⟩,⟨Z776,Z1712,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3989⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4135 u42 42),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1017,Z2170,Z3433⟩,⟨Z436,(R u57 Z1248 57),Z2376,Z3760⟩,⟨Z597,Z1562,Z2623,(R Z3922 u42 42)⟩,⟨Z801,(R (R u36 Z1843 36) u52 52),(R u121 Z2942 121),Z4010⟩⟩,⟨⟨(R u36 Z156 36),Z1112,(R Z2221 u123 123),Z3563⟩,⟨(R Z490 u90 90),(R Z1364 u28 28),Z2424,Z3823⟩,⟨Z685,Z1586,(R u101 Z2736 101),Z3946⟩,⟨(R u26 Z866 26),(R u101 Z1932 101),(R u57 Z3106 57),Z4051⟩⟩,⟨⟨Z291,(R u71 Z1167 71),(R Z2271 u100 100),Z3615⟩,⟨Z538,Z1437,(R Z2460 u64 64),Z3876⟩,⟨(R u71 Z739 71),Z1649,(R u56 Z2807 56),Z3967⟩,⟨Z917,(R u101 (R u71 Z1997 71) 101),Z3226,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4116,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z992 u28 28) u52 52),(R u121 Z2100 121),Z3328⟩,⟨(R u71 Z364 71),Z1219,Z2362,Z3701⟩,⟨Z576,(R u30 (R u26 Z1511 26) 30),(R Z2537 u114 114),Z3906⟩,⟨Z782,(R (R Z1759 u100 100) u114 114),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3994⟩⟩,⟨⟨⟨Z87,Z4142,Z87,Z87⟩,Z1021,Z2189,Z3439⟩,⟨Z451,(R u121 Z1276 121),Z2385,Z3764⟩,⟨Z628,Z1566,Z2630,Z3926⟩,⟨Z811,(R u101 Z1890 101),(R u57 Z3010 57),Z4034⟩⟩,⟨⟨(R u36 Z160 36),(R Z1124 u94 94),Z2230,Z3569⟩,⟨Z499,Z1373,Z2433,Z3829⟩,⟨(R Z702 u94 94),Z1591,(R u56 (R u50 Z2754 50) 56),(R Z3951 u42 42)⟩,⟨(R u50 Z877 50),(R u101 Z1936 101),(R u57 Z3116 57),(R Z4056 u42 42)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1174 71),(R u101 Z2304 101),Z3619⟩,⟨Z545,(R Z1441 u90 90),Z2468,Z3880⟩,⟨(R u71 Z746 71),(R (R Z1656 u94 94) u128 128),(R u56 Z2813 56),Z3972⟩,⟨Z932,(R u36 Z2022 36),(R Z3233 u64 64),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4122,(R u65 Z32 65),(R u65 Z32 65)⟩,Z999,Z2112,Z3382⟩,⟨(R u71 Z369 71),(R Z1230 u120 120),Z2368,Z3721⟩,⟨Z581,(R u30 (R u26 Z1518 26) 30),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3910⟩,⟨Z790,Z1791,(R u57 Z2922 57),Z4001⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4151,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1058,Z2195,Z3500⟩,⟨Z467,(R Z1282 u90 90),Z2394,Z3780⟩,⟨Z644,Z1574,(R Z2644 u123 123),Z3936⟩,⟨(R u65 Z845 65),(R u101 Z1896 101),(R u57 Z3014 57),Z4040⟩⟩,⟨⟨Z181,(R u7 Z1135 7),(R u124 Z2252 124),Z3575⟩,⟨Z512,(R Z1392 u123 123),Z2437,Z3833⟩,⟨(R u7 Z713 7),Z1604,(R u56 Z2767 56),Z3958⟩,⟨(R u50 (R u26 Z882 26) 50),(R u101 Z1940 101),(R (R Z3179 u58 58) u64 64),Z4063⟩⟩,⟨⟨(R u71 Z327 71),(R u56 Z1189 56),(R u101 Z2317 101),Z3651⟩,⟨Z550,(R Z1494 u94 94),(R Z2485 u128 128),Z3884⟩,⟨Z758,(R u37 (R u1 Z1666 1) 37),Z2847,Z3979⟩,⟨Z945,(R u36 Z2029 36),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4086 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4130,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1011,(R Z2166 u122 122),Z3390⟩,⟨(R u65 Z415 65),Z1235,Z2372,Z3746⟩,⟨Z593,Z1557,(R Z2616 u52 52),Z3918⟩,⟨Z797,(R u36 Z1822 36),(R u57 Z2926 57),Z4006⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4167,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1076,Z2214,Z3512⟩,⟨Z479,Z1358,Z2411,Z3786⟩,⟨(R u30 Z668 30),Z1582,(R (R (R Z2696 u100 100) u114 114) u120 120),Z3941⟩,⟨(R u65 Z854 65),(R u101 (R Z1904 u69 69) 101),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z4045⟩⟩,⟨⟨Z284,(R u7 Z1149 7),(R u124 Z2259 124),Z3601⟩,⟨Z523,(R u124 Z1427 124),Z2453,Z3868⟩,⟨(R u7 Z725 7),(R u30 Z1620 30),(R (R Z2801 u114 114) u120 120),Z3963⟩,⟨(R (R Z912 u90 90) u114 114),(R u37 (R u7 Z1971 7) 37),(R (R (R Z3209 u94 94) u122 122) u125 125),Z4068⟩⟩,⟨⟨(R u71 Z332 71),Z1199,Z2343,Z3656⟩,⟨(R Z567 u28 28),(R (R Z1498 u94 94) u125 125),(R u57 (R u50 Z2490 50) 57),Z3896⟩,⟨Z770,(R u101 (R u65 Z1692 65) 101),(R Z2856 u120 120),Z3984⟩,⟨Z956,(R (R Z2058 u100 100) u120 120),(R (R Z3263 u123 123) u125 125),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4102,(R u65 Z19 65),(R u65 Z19 65)⟩,Z967,(R Z2086 u42 42),Z3322⟩,⟨(R u7 Z344 7),Z1209,Z2358,Z3665⟩,⟨Z573,(R u30 (R u26 Z1507 26) 30),(R u121 Z2525 121),Z3901⟩,⟨Z777,(R u50 (R u36 Z1724 36) 50),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z3990 u42 42)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4138 u42 42),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1018,Z2185,Z3434⟩,⟨Z440,(R u57 Z1250 57),Z2377,Z3761⟩,⟨Z598,Z1563,Z2624,Z3923⟩,⟨Z803,(R (R u36 Z1844 36) u52 52),(R u121 Z2943 121),Z4012⟩⟩,⟨⟨(R u36 Z157 36),Z1115,(R Z2222 u123 123),Z3564⟩,⟨Z493,(R Z1365 u28 28),Z2427,Z3826⟩,⟨Z687,Z1588,(R u101 Z2742 101),Z3947⟩,⟨(R u50 Z868 50),(R u101 Z1933 101),(R u57 Z3110 57),Z4052⟩⟩,⟨⟨Z293,(R u71 Z1169 71),Z2276,Z3616⟩,⟨Z540,(R u124 Z1438 124),(R Z2461 u64 64),Z3877⟩,⟨(R u71 Z740 71),(R Z1653 u94 94),(R u56 Z2808 56),Z3969⟩,⟨Z919,(R u101 (R u71 Z1999 71) 101),Z3230,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4117,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z994 u28 28) u52 52),(R u121 Z2102 121),Z3333⟩,⟨(R u71 Z365 71),Z1220,Z2365,Z3703⟩,⟨Z577,(R u30 (R u26 Z1512 26) 30),(R u50 Z2560 50),Z3907⟩,⟨Z785,(R (R Z1761 u100 100) u114 114),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3997⟩⟩,⟨⟨⟨Z88,Z4145,Z88,Z88⟩,Z1051,Z2191,Z3445⟩,⟨(R u26 Z452 26),(R u121 Z1277 121),Z2388,Z3775⟩,⟨Z631,Z1568,Z2633,Z3929⟩,⟨(R u1 Z814 1),(R u101 Z1891 101),(R u57 Z3011 57),Z4035⟩⟩,⟨⟨(R u36 Z161 36),(R Z1126 u94 94),(R u36 Z2232 36),Z3570⟩,⟨Z500,(R Z1389 u123 123),Z2434,Z3830⟩,⟨(R Z703 u94 94),Z1592,(R u56 (R u50 Z2764 50) 56),Z3952⟩,⟨(R u26 Z878 26),(R u101 Z1937 101),(R u57 Z3117 57),Z4057⟩⟩,⟨⟨(R u71 Z319 71),(R u71 Z1175 71),(R u101 Z2307 101),Z3620⟩,⟨Z546,Z1485,(R Z2482 u128 128),Z3881⟩,⟨(R u71 Z748 71),(R Z1657 u128 128),(R u56 Z2815 56),Z3973⟩,⟨Z935,(R u56 (R u36 Z2023 36) 56),(R Z3234 u64 64),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4123,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1003,Z2148,Z3384⟩,⟨(R u71 Z370 71),(R Z1231 u120 120),Z2369,Z3722⟩,⟨Z584,(R u30 (R u26 Z1519 26) 30),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3912⟩,⟨Z794,(R Z1813 u100 100),(R u57 Z2923 57),Z4002⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4152,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1067,Z2197,Z3508⟩,⟨Z470,(R u30 (R u26 Z1305 26) 30),Z2395,Z3782⟩,⟨(R Z647 u69 69),Z1577,(R Z2645 u123 123),Z3938⟩,⟨(R u65 Z847 65),(R u101 Z1898 101),(R u57 Z3015 57),(R Z4041 u42 42)⟩⟩,⟨⟨Z184,(R u7 Z1139 7),Z2253,Z3577⟩,⟨Z519,(R Z1393 u123 123),Z2439,Z3854⟩,⟨(R u7 Z714 7),Z1606,Z2788,Z3959⟩,⟨(R u50 (R u26 Z884 26) 50),Z1957,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4064⟩⟩,⟨⟨(R u71 Z328 71),(R u56 Z1191 56),(R Z2325 u125 125),Z3652⟩,⟨Z551,(R (R Z1495 u94 94) u125 125),(R Z2486 u128 128),Z3885⟩,⟨Z764,(R u37 (R u1 Z1672 1) 37),Z2850,Z3980⟩,⟨Z947,(R u56 (R u36 Z2030 36) 56),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4131,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1012,(R Z2167 u122 122),Z3412⟩,⟨(R u65 Z418 65),(R u57 (R u26 Z1239 26) 57),Z2373,Z3752⟩,⟨Z594,Z1558,(R Z2618 u52 52),Z3919⟩,⟨Z798,(R u36 Z1833 36),(R u57 Z2927 57),Z4007⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1103,(R Z2217 u123 123),Z3514⟩,⟨Z481,Z1359,Z2414,Z3787⟩,⟨Z679,Z1583,Z2700,Z3943⟩,⟨(R u65 Z856 65),(R u37 Z1910 37),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z4048⟩⟩,⟨⟨Z285,(R u71 Z1161 71),(R u124 Z2261 124),Z3610⟩,⟨Z525,Z1428,(R Z2456 u64 64),Z3873⟩,⟨Z728,(R (R Z1631 u28 28) u64 64),(R (R Z2802 u114 114) u120 120),Z3964⟩,⟨(R (R Z914 u90 90) u114 114),(R u37 (R u7 Z1973 7) 37),(R (R (R Z3210 u94 94) u122 122) u128 128),Z4069⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u56 Z1200 56),Z2344,Z3658⟩,⟨(R Z569 u28 28),(R Z1499 u125 125),(R u57 (R u50 Z2493 50) 57),Z3897⟩,⟨Z771,(R u101 (R u65 Z1698 65) 101),(R Z2857 u120 120),Z3985⟩,⟨Z958,(R (R Z2060 u100 100) u120 120),Z3317,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4114 u42 42),(R u65 Z21 65),(R u65 Z21 65)⟩,Z970,(R u121 Z2093 121),Z3324⟩,⟨(R u71 Z362 71),Z1210,Z2359,Z3666⟩,⟨Z574,(R u30 Z1508 30),(R u121 Z2529 121),Z3902⟩,⟨Z778,(R u50 (R u36 Z1728 36) 50),(R u56 (R Z2882 u52 52) 56),Z3991⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4139 u42 42),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1019,Z2187,Z3436⟩,⟨Z441,(R u57 Z1251 57),Z2382,Z3762⟩,⟨Z602,Z1564,Z2626,Z3924⟩,⟨Z804,(R u37 (R Z1888 u5 5) 37),(R u121 Z2944 121),Z4015⟩⟩,⟨⟨Z158,Z1121,Z2223,Z3566⟩,⟨Z496,(R Z1366 u28 28),Z2430,Z3827⟩,⟨(R Z699 u94 94),Z1589,(R Z2748 u125 125),Z3949⟩,⟨(R u50 (R u26 Z873 26) 50),(R u101 Z1934 101),(R u57 Z3111 57),Z4054⟩⟩,⟨⟨(R Z296 u69 69),(R u71 Z1171 71),(R u37 Z2278 37),Z3617⟩,⟨Z541,(R u124 Z1439 124),Z2462,Z3878⟩,⟨(R u71 Z742 71),(R (R Z1654 u94 94) u128 128),(R u56 Z2810 56),Z3970⟩,⟨Z922,(R u101 (R u71 Z2000 71) 101),Z3231,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4118,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z995 u28 28) u52 52),(R u121 Z2106 121),Z3335⟩,⟨(R u71 Z366 71),Z1222,Z2366,Z3716⟩,⟨Z578,(R u30 (R u26 Z1513 26) 30),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3908⟩,⟨Z787,Z1765,(R u57 Z2919 57),Z3998⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4146,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1054,Z2193,Z3463⟩,⟨(R u26 Z454 26),(R u121 Z1279 121),Z2389,Z3776⟩,⟨Z635,Z1571,(R Z2641 u123 123),Z3930⟩,⟨(R u65 Z840 65),(R u101 Z1892 101),(R u57 Z3012 57),Z4037⟩⟩,⟨⟨Z178,(R Z1127 u94 94),(R u36 Z2241 36),Z3572⟩,⟨Z503,(R Z1390 u123 123),Z2435,Z3831⟩,⟨(R Z704 u94 94),Z1594,(R u56 (R u50 Z2765 50) 56),Z3953⟩,⟨(R u50 (R u26 Z879 26) 50),(R u101 Z1938 101),(R u57 Z3118 57),Z4058⟩⟩,⟨⟨(R u71 Z320 71),Z1177,(R u101 Z2311 101),Z3644⟩,⟨Z547,Z1487,Z2483,Z3882⟩,⟨(R u71 Z749 71),(R (R Z1658 u94 94) u128 128),Z2843,Z3975⟩,⟨Z943,(R u56 Z2025 56),(R Z3235 u64 64),Z4084⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4128,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1005,Z2150,Z3385⟩,⟨Z386,(R Z1233 u120 120),Z2370,Z3724⟩,⟨Z586,(R u30 Z1524 30),Z2594,Z3913⟩,⟨Z795,(R Z1814 u100 100),(R u57 Z2924 57),Z4003⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4160,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1072 u69 69),Z2201,Z3509⟩,⟨Z473,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2401,Z3783⟩,⟨(R Z651 u69 69),Z1580,(R Z2646 u123 123),Z3939⟩,⟨(R u65 Z849 65),(R u101 Z1899 101),(R u124 Z3098 124),Z4042⟩⟩,⟨⟨(R Z189 u100 100),(R u7 Z1146 7),(R u124 Z2255 124),Z3578⟩,⟨Z520,Z1425,Z2446,Z3861⟩,⟨(R u7 Z722 7),(R u30 Z1608 30),Z2799,Z3960⟩,⟨Z891,Z1958,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),Z4065⟩⟩,⟨⟨(R u71 Z330 71),(R u56 Z1195 56),Z2329,Z3653⟩,⟨Z557,(R (R Z1496 u94 94) u125 125),(R Z2487 u128 128),Z3886⟩,⟨Z765,(R u37 (R u1 Z1677 1) 37),(R Z2853 u120 120),Z3982⟩,⟨Z948,(R u56 Z2031 56),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z4132 u42 42),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1014,(R Z2168 u122 122),Z3425⟩,⟨(R u65 Z421 65),(R u57 (R u26 Z1244 26) 57),Z2374,Z3758⟩,⟨Z595,Z1559,(R Z2619 u52 52),Z3920⟩,⟨Z799,(R (R u36 Z1839 36) u52 52),(R u57 Z2928 57),(R Z4008 u42 42)⟩⟩,⟨⟨Z141,Z1105,(R Z2219 u123 123),Z3515⟩,⟨Z484,(R Z1362 u28 28),Z2418,Z3789⟩,⟨Z680,Z1584,(R u101 Z2729 101),Z3944⟩,⟨Z859,(R u37 Z1911 37),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z4049⟩⟩,⟨⟨Z287,(R u71 Z1163 71),(R u124 Z2265 124),Z3613⟩,⟨Z526,(R u124 Z1429 124),(R Z2458 u64 64),Z3874⟩,⟨(R u71 Z733 71),Z1637,(R (R Z2805 u114 114) u120 120),Z3965⟩,⟨(R (R Z915 u90 90) u114 114),(R u37 (R u7 Z1974 7) 37),Z3211,(R Z4070 u42 42)⟩⟩,⟨⟨Z334,(R u56 Z1201 56),Z2345,Z3660⟩,⟨(R Z570 u28 28),(R u30 (R u26 Z1501 26) 30),(R u57 (R u50 Z2497 50) 57),Z3898⟩,⟨Z774,(R u101 (R u65 Z1703 65) 101),(R u56 Z2863 56),Z3986⟩,⟨Z961,Z2064,Z3318,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4115 u42 42),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z991 u28 28),(R u121 Z2096 121),Z3327⟩,⟨(R u71 Z363 71),Z1213,Z2361,Z3670⟩,⟨Z575,(R u30 Z1510 30),(R u121 Z2532 121),Z3905⟩,⟨Z779,Z1756,(R (R u56 Z2883 56) u64 64),Z3992⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4140,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1020,Z2188,Z3437⟩,⟨(R u26 Z443 26),(R u121 Z1274 121),Z2383,Z3763⟩,⟨(R Z620 u5 5),Z1565,Z2627,Z3925⟩,⟨Z809,(R u101 Z1889 101),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4016⟩⟩,⟨⟨(R u36 Z159 36),(R Z1123 u94 94),(R u36 Z2228 36),Z3568⟩,⟨Z497,Z1372,Z2432,Z3828⟩,⟨(R Z701 u94 94),Z1590,Z2753,Z3950⟩,⟨(R u26 Z875 26),(R u101 Z1935 101),(R u57 Z3112 57),Z4055⟩⟩,⟨⟨(R u7 Z314 7),(R u71 Z1172 71),Z2299,Z3618⟩,⟨Z544,(R u124 Z1440 124),Z2465,Z3879⟩,⟨(R u71 Z745 71),(R (R Z1655 u94 94) u128 128),(R u56 Z2811 56),(R Z3971 u42 42)⟩,⟨Z926,Z2011,(R Z3232 u64 64),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4119,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z996 u28 28) u52 52),(R u121 Z2109 121),Z3339⟩,⟨(R u71 Z368 71),Z1225,Z2367,Z3719⟩,⟨Z579,(R u30 (R u26 Z1517 26) 30),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3909⟩,⟨Z788,(R u36 Z1773 36),(R u57 Z2920 57),Z4000⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4148,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1056,Z2194,Z3469⟩,⟨(R Z462 u42 42),(R u121 Z1280 121),Z2392,Z3778⟩,⟨Z637,Z1572,(R Z2642 u123 123),Z3935⟩,⟨(R u65 Z843 65),(R u101 Z1895 101),(R u57 Z3013 57),Z4039⟩⟩,⟨⟨Z179,(R Z1128 u94 94),Z2250,Z3574⟩,⟨Z509,(R Z1391 u123 123),Z2436,Z3832⟩,⟨Z705,Z1595,(R u56 (R u50 Z2766 50) 56),Z3955⟩,⟨(R u50 Z880 50),(R u101 Z1939 101),Z3158,Z4060⟩⟩,⟨⟨(R u71 Z321 71),Z1182,(R u101 Z2313 101),Z3645⟩,⟨Z548,Z1490,(R Z2484 u128 128),Z3883⟩,⟨(R u71 Z751 71),Z1659,Z2845,Z3978⟩,⟨Z944,(R u56 (R u36 Z2028 36) 56),(R Z3236 u64 64),(R Z4085 u42 42)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4129,Z35,Z35⟩,Z1009,(R Z2164 u122 122),Z3386⟩,⟨(R u1 Z389 1),(R Z1234 u120 120),Z2371,Z3741⟩,⟨Z591,Z1553,(R Z2615 u52 52),Z3914⟩,⟨Z796,(R u36 Z1819 36),(R u57 Z2925 57),Z4004⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4161,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1075 u69 69),Z2203,Z3510⟩,⟨Z477,Z1341,Z2406,Z3784⟩,⟨Z652,Z1581,(R u124 Z2682 124),Z3940⟩,⟨(R u65 Z851 65),(R u101 Z1901 101),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z4043⟩⟩,⟨⟨(R Z191 u100 100),(R u7 Z1148 7),Z2256,Z3579⟩,⟨Z522,Z1426,Z2450,Z3866⟩,⟨(R u7 Z723 7),(R u30 Z1609 30),(R (R Z2800 u114 114) u120 120),Z3961⟩,⟨Z902,(R u37 (R u7 Z1962 7) 37),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),Z4066⟩⟩,⟨⟨(R u71 Z331 71),(R u56 Z1197 56),Z2332,Z3654⟩,⟨Z561,(R (R Z1497 u94 94) u125 125),Z2488,Z3895⟩,⟨Z768,(R u37 (R u1 Z1678 1) 37),(R Z2855 u120 120),Z3983⟩,⟨Z952,Z2052,(R (R Z3262 u123 123) u128 128),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z4133 u42 42),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1016,(R Z2169 u122 122),Z3432⟩,⟨(R u65 Z424 65),(R u57 (R u26 Z1245 26) 57),Z2375,Z3759⟩,⟨Z596,Z1560,Z2621,(R Z3921 u42 42)⟩,⟨Z800,(R (R u36 Z1841 36) u52 52),(R (R u57 Z2929 57) u58 58),Z4009⟩⟩,⟨⟨Z155,Z1109,(R Z2220 u123 123),Z3545⟩,⟨(R Z487 u90 90),(R Z1363 u28 28),Z2420,Z3791⟩,⟨Z682,Z1585,(R u101 Z2732 101),Z3945⟩,⟨Z864,(R u37 Z1913 37),(R (R u124 (R Z3103 u123 123) 124) u128 128),Z4050⟩⟩,⟨⟨Z290,(R u71 Z1165 71),(R u124 Z2268 124),Z3614⟩,⟨Z529,(R u124 Z1430 124),(R Z2459 u64 64),Z3875⟩,⟨(R u71 Z736 71),Z1638,Z2806,Z3966⟩,⟨(R (R Z916 u90 90) u114 114),(R u101 (R u71 Z1988 71) 101),Z3225,Z4071⟩⟩,⟨⟨(R u7 Z339 7),(R u56 Z1202 56),(R Z2351 u42 42),Z3661⟩,⟨(R Z571 u28 28),(R u30 (R u26 Z1505 26) 30),(R u57 Z2499 57),Z3899⟩,⟨Z775,(R u101 (R u65 Z1704 65) 101),(R u56 Z2869 56),Z3988⟩,⟨Z964,(R u57 Z2076 57),Z3319,Z4099⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296214 ok2296214)
