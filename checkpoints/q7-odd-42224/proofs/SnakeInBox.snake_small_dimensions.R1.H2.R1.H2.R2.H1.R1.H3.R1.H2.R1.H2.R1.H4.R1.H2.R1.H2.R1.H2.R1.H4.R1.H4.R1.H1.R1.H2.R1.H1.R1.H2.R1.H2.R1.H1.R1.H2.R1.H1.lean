import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2076002 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 121510330785941) (lf 3359031) (lf 141839281831940)) (node (lf 1261056276323024904) (lf 140202833862871) (lf 139652339056726) (lf 1261056276323024904)) (node (lf 1333122667527847972) (lf 1144046262788374758) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 4228341807) (lf 14020102025499227422780) (lf 4228341807) (lf 4228341807))) (node (node (lf 139273) (lf 5973401685) (lf 3359063) (lf 139273)) (node (lf 85837127663781805736230924) (lf 1013431976714698912) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1062946280693858444) (lf 1007715) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1613893) (lf 1148555360443678910) (lf 1613893) (lf 1613893))) (node (node (lf 11879456905) (lf 1810525) (lf 3449251) (lf 11879456905)) (node (lf 12819095707) (lf 16175145191) (lf 12819095707) (lf 12819095707)) (node (lf 16174686381) (lf 974935) (lf 16174686381) (lf 16174686381)) (node (lf 1925339) (lf 3547567) (lf 1925339) (lf 1925339))) (node (node (lf 5704491029) (lf 139103053766813) (lf 1277980) (lf 5704491029)) (node (lf 11208532131) (lf 139104127639725) (lf 11208532131) (lf 11208532131)) (node (lf 11585104750433446215706) (lf 8523833435) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 16175079633) (lf 3326235) (lf 16175079633) (lf 16175079633)))) (node (node (node (lf 10872832132) (lf 990910679573217428) (lf 3359035) (lf 10872832132)) (node (lf 32437539397651) (lf 140202699612319) (lf 138553498501216) (lf 32437539397651)) (node (lf 32438747504683) (lf 1974385) (lf 32438747504683) (lf 32438747504683)) (node (lf 8523341871) (lf 16980590828) (lf 8523341871) (lf 8523341871))) (node (node (lf 24740957888517) (lf 14564384981) (lf 3490145) (lf 24740957888517)) (node (lf 86322065875085) (lf 15772475619) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819243183) (lf 2023635) (lf 12819243183) (lf 12819243183)) (node (lf 1630279) (lf 70927023841393) (lf 1630279) (lf 1630279))) (node (node (lf 7674638256168252833928) (lf 68725718605853) (lf 3391869) (lf 7674638256168252833928)) (node (lf 6509830175) (lf 7315742763) (lf 6509830175) (lf 6509830175)) (node (lf 12550824083) (lf 17114783975) (lf 12550824083) (lf 12550824083)) (node (lf 7315497029) (lf 3162383) (lf 7315497029) (lf 7315497029))) (node (node (lf 117108525670547) (lf 123709890863261) (lf 1409068) (lf 117108525670547)) (node (lf 303139) (lf 139104127393965) (lf 303139) (lf 303139)) (node (lf 1126004372998078634) (lf 17114833147) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 5839167571) (lf 3359011) (lf 5839167571) (lf 5839167571)))) (node (node (node (lf 2483134469) (lf 103367511432038939215151126) (lf 3195211) (lf 2483134469)) (node (lf 102814874558611) (lf 1144036915530088606) (lf 2064508) (lf 102814874558611)) (node (lf 129204361732267) (lf 111225898279995991730552880) (lf 129204361732267) (lf 129204361732267)) (node (lf 17114325179) (lf 2089087) (lf 17114325179) (lf 17114325179))) (node (node (lf 95118293049477) (lf 1777877) (lf 3506535) (lf 95118293049477)) (node (lf 990879889489084564) (lf 108203214782563847118798886) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8781505959783715651750) (lf 1859795) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1044953874766020804) (lf 3195139) (lf 1044953874766020804) (lf 1044953874766020804))) (node (node (lf 10134659219) (lf 68725987057693) (lf 3539325) (lf 10134659219)) (node (lf 10805829789) (lf 16040943787) (lf 10805829789) (lf 10805829789)) (node (lf 169328817504276) (lf 1908953) (lf 169328817504276) (lf 169328817504276)) (node (lf 15906480325) (lf 3490065) (lf 15906480325) (lf 15906480325))) (node (node (lf 116558702747780) (lf 139103053652125) (lf 117661971955796) (lf 116558702747780)) (node (lf 11074289796) (lf 69826572574823) (lf 11074289796) (lf 11074289796)) (node (lf 4094124077) (lf 17114816747) (lf 4094124077) (lf 4094124077)) (node (lf 14698586323) (lf 3522857) (lf 14698586323) (lf 14698586323)))) (node (node (node (lf 13221798021) (lf 9076770979996205891734) (lf 3391829) (lf 13221798021)) (node (lf 981871590655615122) (lf 106390194929471084095537184) (lf 139653412798566) (lf 981871590655615122)) (node (lf 1053944579064422562) (lf 1085498367650955440) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 140200551866527) (lf 115457138711704186097745982) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 11678236816) (lf 14967087323) (lf 3457393) (lf 11678236816)) (node (lf 1302559) (lf 9076870068535266394278) (lf 1302559) (lf 1302559)) (node (lf 11879702701) (lf 8523800679) (lf 11879702701) (lf 11879702701)) (node (lf 1044953874766004360) (lf 3350935) (lf 1044953874766004360) (lf 1044953874766004360))) (node (node (lf 5704425491) (lf 139103322218715) (lf 3441023) (lf 5704425491)) (node (lf 15100813457) (lf 68727060930637) (lf 15100813457) (lf 15100813457)) (node (lf 1396180759831953430) (lf 8389615723) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 1712209) (lf 3490073) (lf 1712209) (lf 1712209))) (node (node (lf 712727) (lf 69825498701915) (lf 1753174) (lf 712727)) (node (lf 385063) (lf 140203907735783) (lf 385063) (lf 385063)) (node (lf 4094009373) (lf 16846119099) (lf 4094009373) (lf 4094009373)) (node (lf 12544200349672429731860) (lf 3424565) (lf 12544200349672429731860) (lf 12544200349672429731860))))) (node (node (node (node (lf 1204357) (lf 117112149942421) (lf 3408183) (lf 1204357)) (node (lf 1261056276323008520) (lf 123710025162911) (lf 1835104) (lf 1261056276323008520)) (node (lf 1333122666856742920) (lf 1080995317913796782) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 4228341791) (lf 14020088513050138345532) (lf 4228341791) (lf 4228341791))) (node (node (lf 9664798852) (lf 6510288983) (lf 3490135) (lf 9664798852)) (node (lf 88521223397525) (lf 1013431976446263456) (lf 88521223397525) (lf 88521223397525)) (node (lf 1433647) (lf 1007699) (lf 1433647) (lf 1433647)) (node (lf 178125984538628) (lf 1148555360443547838) (lf 178125984538628) (lf 178125984538628))) (node (node (lf 14026940553) (lf 53332555817045) (lf 3187075) (lf 14026940553)) (node (lf 14966579355) (lf 16175145191) (lf 14966579355) (lf 14966579355)) (node (lf 132503030833297) (lf 2089207) (lf 132503030833297) (lf 132503030833297)) (node (lf 15705260236) (lf 3383707) (lf 15705260236) (lf 15705260236))) (node (node (lf 172037) (lf 139103322218709) (lf 126454307012636) (lf 172037)) (node (lf 11476967587) (lf 139104396091597) (lf 11476967587) (lf 11476967587)) (node (lf 105015911276699) (lf 8523833403) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101206673) (lf 3490077) (lf 15101206673) (lf 15101206673)))) (node (node (node (lf 1089541) (lf 990909030104334484) (lf 3350935) (lf 1089541)) (node (lf 10404368998033204142098) (lf 140202699579551) (lf 139653010145376) (lf 10404368998033204142098)) (node (lf 32438613270563) (lf 62129856946257) (lf 32438613270563) (lf 32438613270563)) (node (lf 8523341855) (lf 16980590812) (lf 8523341855) (lf 8523341855))) (node (node (lf 9887797121270329483268) (lf 15101272279) (lf 3514795) (lf 9887797121270329483268)) (node (lf 121506572230797) (lf 15504007331) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819226795) (lf 2023603) (lf 12819226795) (lf 12819226795)) (node (lf 15503909063) (lf 70927023841377) (lf 15503909063) (lf 15503909063))) (node (node (lf 1543675923) (lf 68725987057749) (lf 3416479) (lf 1543675923)) (node (lf 6509830173) (lf 7449960491) (lf 6509830173) (lf 6509830173)) (node (lf 20670021668) (lf 17114783959) (lf 20670021668) (lf 20670021668)) (node (lf 7315496973) (lf 3211535) (lf 7315496973) (lf 7315496973))) (node (node (lf 117108525670533) (lf 139103053717709) (lf 126455380754476) (lf 117108525670533)) (node (lf 368677) (lf 1080994218401956012) (lf 368677) (lf 368677)) (node (lf 1126004372998078618) (lf 16980599019) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6107603027) (lf 3375401) (lf 6107603027) (lf 6107603027)))) (node (node (node (lf 2483200005) (lf 9076798002144061571270) (lf 3244363) (lf 2483200005)) (node (lf 120409073885339) (lf 1843297) (lf 2080894) (lf 120409073885339)) (node (lf 102815948431523) (lf 111225898279994892218925104) (lf 102815948431523) (lf 102815948431523)) (node (lf 17114325167) (lf 115457138711704186634747998) (lf 17114325167) (lf 17114325167))) (node (node (lf 112711552966797) (lf 1843417) (lf 3211631) (lf 112711552966797)) (node (lf 990879889489084556) (lf 108203214755541699262988326) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1450033) (lf 1728691) (lf 1450033) (lf 1450033)) (node (lf 972891882010476680) (lf 3227907) (lf 972891882010476680) (lf 972891882010476680))) (node (node (lf 12013756563) (lf 68725718556749) (lf 3359103) (lf 12013756563)) (node (lf 15100813471) (lf 1941613) (lf 15100813471) (lf 15100813471)) (node (lf 170432221659174) (lf 16510681304) (lf 170432221659174) (lf 170432221659174)) (node (lf 13758931085) (lf 3358995) (lf 13758931085) (lf 13758931085))) (node (node (lf 1237015) (lf 9298167940976811344076) (lf 1736788) (lf 1237015)) (node (lf 11544076420) (lf 69826572574767) (lf 11544076420) (lf 11544076420)) (node (lf 4094124061) (lf 17114816731) (lf 4094124061) (lf 4094124061)) (node (lf 14295916691) (lf 3309867) (lf 14295916691) (lf 14295916691)))) (node (node (node (lf 7231862348606289805445) (lf 9076798002144061472918) (lf 3424597) (lf 7231862348606289805445)) (node (lf 981886983952621714) (lf 106390194929469984315408416) (lf 138554572243056) (lf 981886983952621714)) (node (lf 1417261) (lf 1085497268139327664) (lf 1417261) (lf 1417261)) (node (lf 1564833) (lf 115457138711701987074490430) (lf 1564833) (lf 1564833))) (node (node (lf 1140957193) (lf 14832853203) (lf 3482023) (lf 1140957193)) (node (lf 2080595991) (lf 9076870067985174806694) (lf 2080595991) (lf 2080595991)) (node (lf 132503030849709) (lf 8523800663) (lf 132503030849709) (lf 132503030849709)) (node (lf 181426532859980) (lf 3449251) (lf 181426532859980) (lf 181426532859980))) (node (node (lf 1946329107) (lf 123709890977949) (lf 3473791) (lf 1946329107)) (node (lf 1335331) (lf 68727060930605) (lf 1335331) (lf 1335331)) (node (lf 1531963) (lf 8389615707) (lf 1531963) (lf 1531963)) (node (lf 62128917192721) (lf 3522841) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 10604437650) (lf 69825498701911) (lf 126458199326806) (lf 10604437650)) (node (lf 843815) (lf 140203907735727) (lf 843815) (lf 843815)) (node (lf 8389107757) (lf 2072701) (lf 8389107757) (lf 8389107757)) (node (lf 12544182333624451366932) (lf 3473717) (lf 12544182333624451366932) (lf 12544182333624451366932))))) (node (node (node (node (lf 1335429) (lf 121510599237781) (lf 3424567) (lf 1335429)) (node (lf 1269787) (lf 140202833862815) (lf 126458870415456) (lf 1269787)) (node (lf 1333122667527847944) (lf 1144046262788374702) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 8523341883) (lf 14020102025498287898684) (lf 8523341883) (lf 8523341883))) (node (node (lf 1155085) (lf 6510288981) (lf 3318163) (lf 1155085)) (node (lf 88521223397517) (lf 1013430876934635680) (lf 88521223397517) (lf 88521223397517)) (node (lf 7449468971) (lf 811091) (lf 7449468971) (lf 7449468971)) (node (lf 14295867589) (lf 1148555359906676926) (lf 14295867589) (lf 14295867589))) (node (node (lf 11879587985) (lf 68725987057755) (lf 3219847) (lf 11879587985)) (node (lf 1318945) (lf 1908967) (lf 1318945) (lf 1318945)) (node (lf 16174686353) (lf 2023655) (lf 16174686353) (lf 16174686353)) (node (lf 5436448781) (lf 3244301) (lf 5436448781) (lf 5436448781))) (node (node (lf 696341) (lf 123709890928797) (lf 139648446742556) (lf 696341)) (node (lf 11476983971) (lf 139104396091565) (lf 11476983971) (lf 11476983971)) (node (lf 138001528610971) (lf 8255266875) (lf 138001528610971) (lf 138001528610971)) (node (lf 16174948497) (lf 3522847) (lf 16174948497) (lf 16174948497)))) (node (node (node (lf 872488965) (lf 990910679573102740) (lf 3547567) (lf 872488965)) (node (lf 10404369013426501148690) (lf 1008928926708973726) (lf 1884262) (lf 10404369013426501148690)) (node (lf 10994736874783114616866) (lf 111225898279995991999184976) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 12819325103) (lf 139105000063196) (lf 12819325103) (lf 12819325103))) (node (node (lf 9887797121271134789636) (lf 1777879) (lf 3359079) (lf 9887797121271134789636)) (node (lf 121506840682637) (lf 15772442787) (lf 121506840682637) (lf 121506840682637)) (node (lf 16040452267) (lf 2056403) (lf 16040452267) (lf 16040452267)) (node (lf 15436792007) (lf 70927023743073) (lf 15436792007) (lf 15436792007))) (node (node (lf 1812127763) (lf 53332555767837) (lf 3441021) (lf 1812127763)) (node (lf 6509830161) (lf 16040960235) (lf 6509830161) (lf 6509830161)) (node (lf 20670021652) (lf 16577781975) (lf 20670021652) (lf 20670021652)) (node (lf 14832771277) (lf 3244303) (lf 14832771277) (lf 14832771277))) (node (node (lf 116558702747794) (lf 121510330736797) (lf 117660227125306) (lf 116558702747794)) (node (lf 303109) (lf 1957999) (lf 303109) (lf 303109)) (node (lf 1126004372998013082) (lf 16980599003) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 5704933395) (lf 3408169) (lf 5704933395) (lf 5704933395)))) (node (node (node (lf 13221568645) (lf 8191327264458147414166) (lf 3342667) (lf 13221568645)) (node (lf 102815008776339) (lf 53332690051105) (lf 131956831289446) (lf 102815008776339)) (node (lf 129205167038635) (lf 1085498367919587504) (lf 129205167038635) (lf 129205167038635)) (node (lf 17114325151) (lf 115457138711704186634747966) (lf 17114325151) (lf 17114325151))) (node (node (lf 148437157003280) (lf 1794139) (lf 3375473) (lf 148437157003280)) (node (lf 990878240020267148) (lf 108203214782563847118569510) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7583703085) (lf 1126035161941164210) (lf 7583703085) (lf 7583703085)) (node (lf 1044953874094915720) (lf 3252619) (lf 1044953874094915720) (lf 1044953874094915720))) (node (node (lf 1220629) (lf 68725718556701) (lf 3383707) (lf 1220629)) (node (lf 10805813393) (lf 68727060930667) (lf 10805813393) (lf 10805813393)) (node (lf 170432221659158) (lf 2056315) (lf 170432221659158) (lf 170432221659158)) (node (lf 15906611405) (lf 3375385) (lf 15906611405) (lf 15906611405))) (node (node (lf 188435) (lf 8265136760400524181660) (lf 126458065109076) (lf 188435)) (node (lf 319523) (lf 13503521126143666995246) (lf 319523) (lf 319523)) (node (lf 8389107771) (lf 17114816699) (lf 8389107771) (lf 8389107771)) (node (lf 14698602707) (lf 3375413) (lf 14698602707) (lf 14698602707)))) (node (node (node (lf 1122313) (lf 1777753) (lf 3490133) (lf 1122313)) (node (lf 1286173) (lf 8302034753247350751392) (lf 139654083887216) (lf 1286173)) (node (lf 792728653582860428) (lf 1007735) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1450145) (lf 140204578693311) (lf 1450145) (lf 1450145))) (node (node (lf 2214731785) (lf 16846135515) (lf 3539313) (lf 2214731785)) (node (lf 86441664369572614550798358) (lf 1908841) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16174686383) (lf 1040503) (lf 16174686383) (lf 16174686383)) (node (lf 1794253) (lf 3482023) (lf 1794253) (lf 1794253))) (node (node (lf 5704425491) (lf 139103053766869) (lf 3539327) (lf 5704425491)) (node (lf 2617548835) (lf 139104396091627) (lf 2617548835) (lf 2617548835)) (node (lf 11585104751533025091626) (lf 8389615675) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 16174948557) (lf 3195163) (lf 16174948557) (lf 16174948557))) (node (node (lf 1261056276323024916) (lf 69825498701855) (lf 131955757547606) (lf 1261056276323024916)) (node (lf 127005338427555) (lf 140203773485287) (lf 127005338427555) (lf 127005338427555)) (node (lf 8389107741) (lf 14020102025499227553884) (lf 8389107741) (lf 8389107741)) (node (lf 12544200349672429617172) (lf 3506485) (lf 12544200349672429617172) (lf 12544200349672429617172))))) (node (node (node (node (lf 1335443) (lf 990910679573217476) (lf 3506487) (lf 1335443)) (node (lf 32437673631771) (lf 140202699612375) (lf 131956428636256) (lf 32437673631771)) (node (lf 1333122667527831560) (lf 1144045712696983726) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 69823216705583) (lf 139105000063196) (lf 69823216705583) (lf 69823216705583))) (node (node (lf 24740957921293) (lf 14564384981) (lf 3408225) (lf 24740957921293)) (node (lf 121506840682651) (lf 6913024035) (lf 121506840682651) (lf 121506840682651)) (node (lf 7449600047) (lf 2056439) (lf 7449600047) (lf 7449600047)) (node (lf 116561924366468) (lf 1148553160883421374) (lf 116561924366468) (lf 116561924366468))) (node (node (lf 14027202705) (lf 68725718605909) (lf 3375485) (lf 14027202705)) (node (lf 2214846493) (lf 1974505) (lf 2214846493) (lf 2214846493)) (node (lf 12550824099) (lf 2023639) (lf 12550824099) (lf 12550824099)) (node (lf 6241755205) (lf 3326221) (lf 6241755205) (lf 6241755205))) (node (node (lf 5704491029) (lf 139103322218701) (lf 117659287601196) (lf 5704491029)) (node (lf 1351717) (lf 132507057627309) (lf 1351717) (lf 1351717)) (node (lf 855786745484361882) (lf 8255135803) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1080987069898653840) (lf 3178785) (lf 1080987069898653840) (lf 1080987069898653840)))) (node (node (node (lf 2483101701) (lf 1761367) (lf 3178821) (lf 2483101701)) (node (lf 102815008792731) (lf 1144037465621479582) (lf 1966192) (lf 102815008792731)) (node (lf 102816082665643) (lf 111225898279995991999184944) (lf 102816082665643) (lf 102816082665643)) (node (lf 12819325087) (lf 16980476124) (lf 12819325087) (lf 12819325087))) (node (node (lf 95118293082253) (lf 15101272277) (lf 3408231) (lf 95118293082253)) (node (lf 720662262378037388) (lf 1892455) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 16040583343) (lf 2056371) (lf 16040583343) (lf 16040583343)) (node (lf 15638077639) (lf 70926889525345) (lf 15638077639) (lf 15638077639))) (node (node (lf 10109185061857406386195) (lf 68725987057741) (lf 3506557) (lf 10109185061857406386195)) (node (lf 10625756950164884652048) (lf 15906726059) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 20669825044) (lf 2023641) (lf 20669825044) (lf 20669825044)) (node (lf 15906513101) (lf 3326223) (lf 15906513101) (lf 15906513101))) (node (node (lf 116558232961156) (lf 139103053717661) (lf 1523770) (lf 116558232961156)) (node (lf 11544076450) (lf 69826572574827) (lf 11544076450) (lf 11544076450)) (node (lf 1126002723126591642) (lf 16980598971) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14430150867) (lf 3457321) (lf 14430150867) (lf 14430150867)))) (node (node (node (lf 11074183301) (lf 9076798002144061571222) (lf 3375445) (lf 11074183301)) (node (lf 120409073868947) (lf 106390194929471084095537232) (lf 138553901154406) (lf 120409073868947)) (node (lf 1053937981860438178) (lf 1085498367919390896) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 140200551866543) (lf 115457138711704186634616894) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 1433745) (lf 6376087579) (lf 3408241) (lf 1433745)) (node (lf 990879889489035404) (lf 108203214782563297027211302) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 7583703057) (lf 2023543) (lf 7583703057) (lf 7583703057)) (node (lf 1044953874766020744) (lf 3293443) (lf 1044953874766020744) (lf 1044953874766020744))) (node (node (lf 172051) (lf 68725718491165) (lf 3408255) (lf 172051)) (node (lf 15100813469) (lf 68726792478765) (lf 15100813469) (lf 15100813469)) (node (lf 170432221462550) (lf 8523849851) (lf 170432221462550) (lf 170432221462550)) (node (lf 14832738445) (lf 3408153) (lf 14832738445) (lf 14832738445))) (node (node (lf 253975) (lf 1826911) (lf 123159664394326) (lf 253975)) (node (lf 6912532515) (lf 140203907735787) (lf 6912532515) (lf 6912532515)) (node (lf 33539064438813) (lf 16846250171) (lf 33539064438813) (lf 33539064438813)) (node (lf 1744981) (lf 3391797) (lf 1744981) (lf 1744981)))) (node (node (node (lf 73733) (lf 53332287348821) (lf 3539285) (lf 73733)) (node (lf 85837127663781805736280084) (lf 1013431976714764448) (lf 139654889193596) (lf 85837127663781805736280084)) (node (lf 1062946280693907596) (lf 974931) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12752126112) (lf 1148555360443678942) (lf 12752126112) (lf 12752126112))) (node (node (lf 82209907429036952849055752) (lf 14967070875) (lf 3252619) (lf 82209907429036952849055752)) (node (lf 12819112095) (lf 7584161895) (lf 12819112095) (lf 12819112095)) (node (lf 11879686289) (lf 974951) (lf 11879686289) (lf 11879686289)) (node (lf 1925325) (lf 3514795) (lf 1925325) (lf 1925325))) (node (node (lf 237589) (lf 121510733455517) (lf 117658213859356) (lf 237589)) (node (lf 10699552938607316860963) (lf 132507057873069) (lf 10699552938607316860963) (lf 10699552938607316860963)) (node (lf 11585104751533025091610) (lf 8523833451) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 123709085556881) (lf 3244315) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 1261056275651919880) (lf 140202833862875) (lf 138552827412566) (lf 1261056275651919880)) (node (lf 2617548809) (lf 140203773452463) (lf 2617548809) (lf 2617548809)) (node (lf 1564735) (lf 14020102025499227553852) (lf 1564735) (lf 1564735)) (node (lf 121510330785989) (lf 3522869) (lf 121510330785989) (lf 121510330785989))))))
set_option maxRecDepth 524288 in
private def p2076002 : Prog := (q (q (ReplayFast.packedGroup 6 0x52a03fc07f02ad12d627b837c86b70bc4158424984920d6a1bfc34909a1016e02d814c86b30354068803885af07bc114820885970d6416b837e81ff088403c8065096a0fca03fc0ff00fd0ace1a282ca843312b42168157056601cc0d4821889b70ea41c944d9844a092c14c415981f60a5425b8158880f0a5417884da86b70d6c1c04405846213620a1c3cb0286015c0a6431386260e12191c065064611441ff814c864701941c083f3064613fa1e6c2d506b20dfa03dc1e900ca13e2028c05100f508462038405079a11641084311886a0c4228cc2c7021908461088323067513be03280f307e509761b6825d07150f8e1a2823109dd01c61d683e280db01b400180708a2f0dac1c4410d868e043228ac0fb0a111036032840c8a27032c03e4507896e0a52199c333041112ee112806509f212cc0a643df828e0f7a1d8c149012205aa1b2c4f306ca0ec222ac3d9085201f42818298861b12ec186442b8282067a207c17507e60f4e25784ce809b057c026836782ba057c164808b07a610521b2c3cd080d0d360f4822104960df4226841b03f301940fc42ef8442141a063c087018e027a171c18508aa12dc2794121827e04820c1c077030507f6177839483f702ec0af415382a610ac0aa41a186460d941b381a10829060e0c181548393123c17181c2838f04cc0cf400f8202003c08241a3839207f20d0c1f9038e07ea01fc0cd007d00d601a83cb081e050c0f681f903f6071c0d140cf869a033a01fc021026e076c01f401b814207f401281a10035144617883390725090e0f5824303f1136e25d830e895707a41128061049a07e222ac36306770cec26d429586720bc41ca40f380f207a411283f507fa03cc1ec841d07620a540fc444585ca0e3a205c40b029d110e01080cd0105013e0f68075009d10ee0f681f885e713b41c540f9867a03e41798153096e0e5221cc2c505710fce032814c85970b14086c22d06a50006165800107e60432219c34509dd0fae21083eb020106ae0d581b2885703e42154109821212aa215c0f509e9109619e8152884700bc08e4411865a08221d9c1130766070a18bc149062e070a024c1e3009110360aa814d0817129420141d388160cac08f81d30415102e0ea81d104150f961bc83e502d510261ba816887f304e409f83f1899600e4047816687d3051c0b743e78666082a1f2c09700110f8608f82df03850ec61a083b087a7102c1f043c788160f1a000c4250001050e2228142806b110c01a40bd881a02f21e8c40d07e100fe215803e879b10ac21143c9887610e206fc45501bd013e22a804e81bf0fa406f40bd87ca02f2027c3d3009d00fe1e8803e806b0f2401a43b7879a00d2000c3b7000104f61f3813c876308841d843e782821432168c12d05a10ec60f4807904210cbe12a832e82870ec400040bf88aa1022022c045017d04ee0a1813b00710f7e089816887670ddc0b442f580020ecc1ef41bb83760bd42088445086508f611e823907450cae0ea81d7023d0c5e1bb811502d10bde17b83a0839b07340ea8316859f0ddc16682cf06560e8209ec13d0a190cae1958168827b0dd40c8813d09ca023c0b3816b0656051c16883a0869b00d41e4844307cd0cbe0be806707f1086e07d82f10569085610a8329043505b61a681ab0435059e0b6832f02cd143e1ab83968a1b06440cf42c385860be418c450b89aa00e409c819e8a13053c1f7c3ef0201141e0f481f887370d5c1cd450586320c6c0ea82cd03850e9e02a814c874b0e9c19383a487f305341cdc3f907360e02281c07304ee085a168c2d1022d14060a684ff896607e227ec2510701105620a81ba89f70894032808307ee0532267c175099d13e612581f889ef0c8c0fc44f580ee01d425544c982ea05321f7c4c907dd10de1168216862710dc18944f380f20d040aa43db827e04e401c43c187820f6a1e5c3cb006913c61fb808289df0b141a943bd877a0fba225c1dd0635104e20981ba8833112c20c4295852a01f2276c369092513ae07c818102a50f6621583d888430cfc07d815281e7115421040ef81de001407944e982f6052a273c4ad088d13461b484d089cb051409e8038888312bc1bf439b88821132182c2cd060a04bc096816887330e6c18e839889c70d8c0ae441b8882106a270c33d030a05521f1c2f106190efe1df83e28333065c0cc803889bf0cb410b43c3878610240af44dd822605ba265c18d0995136e13d839689b30b1c1a944d786d20e2a26ac193032a00e2269c149028e0022268c2f90741133e1ae8380899b0d141a381ac8997063c01c40bf825202fc01c44c9877a0fea263c2e5071113160f8820887bb11141ee43eb895a0faa261c0c3013110060c2839687ab100422a83d4898300d40dd83cb088a104225fc265041112f6137838a885310ac2144437889210da25dc43508a7115422944b983de085a25bc459080b110420243ff87820ffa25ac07f07ef0fdc225c44b07ad12ce20e83fc879f0cfc0ab4121805e04821dcc03507720f3a258c0eb029512be1dd844c883b0efc20e41198242047c07181188893112c224442d88aa10b2256c455080112ae0008035076211141e543b580020ece1da83b28953112c20c443f800206ec1d9843f08250eee1dd83f8894f0d741bf44a588960fda251c0d7033d128613082710385) (q (ReplayFast.packedGroup 6 0x3f607e84f28377017c2788150837300640044155895a02ec0aa4071802e01c20dac3ad04f103e60c480f881830ce406041b3875613f20abc01702ad06b600b840c83570b9402441198656075c0e68059825a0462011c22500ca090c02c802283370dbc1c5419983d607b4045416f85d20e32086c4a5029d017602e819880e312b4229807102a902660b4809902dd0306178810c8133030404c419983da14020c6c0fb084904ee033814c821b10b422982b10642144202dc05b0a36052a066c0cd03760e4a026c1fb009902ae05583a28207079416140ab851600e2054c47f02ea11b200bc0ab043a005c18f810300ca0fcc1fe841d015213e408640a9815202aa086c10300ca02ac10e8017063e14041208351031a043426b819a815308b411980a8820702ac1a88103068204342384103846202ae055833f091902ae19e82c5081502a61a08476802f066400b81b502f606aa00bc199002e11bc0ba81b4802f0cf400b83750275005e19e81b3015206640c681b502fa005c0d6833f0566118a00bc3b1066e0e8c1d083df0012005c08783590a1a0f6c145834108f1005e01981bd063a059c1fc811d023e02ac19580170a46023c25180e705a60d6414682ff041e0cfc24a848502060ebc0ac41b583360cfc1598496802f00cc08e832b002e02da054c199067a02a40d9c191027502a619b818d074602a411f8287047a0a240b3810f033605f40d68359052d06b61a0845e83370d0423f40a9866e0e840cd817d0152070c19f82fd08c502a618b83df0012070c0188115059e02a20cdc1c3067e0bf424b419983360664237817103570cfc1a0846b0566119a0ccc33d09da0e2421d838b031a0644167819883370cf4276838908760e2c170818d033611bc0e18173034f0984230419b8322066619b823d0385063619e813b867e0d0424c82b3090104c61cd814a825712cc0a7410388f60b5c23a40fd84f60842072c24b0645038602a84c880df0b6412b8384808f141c21040238a36104a00ac015004501160758150800b011c002404380ca11ca002c06f037e010c0028113008a051c00383f90812047c19582e70602038426580d502750386089804507f20474070806f0656010c002800702620d6409d406f82260114054806f000a0c2c08983b302fe03f40a38409008e1234249842106ae0ea4283406f800a0c2c0e182df091d011e0a38113008a0014185804307f202ac0818047023e039420482ab000e128c03780af02ca0c140954103808e010c0028007022601141fc830b01fa0dec081813b80de02da095c3450871040e1958272808f0014185811307f201140558043023e04ac1698147081203f41bd80d706b203540d38023031a0f7c1aa8103008e04ea0acc06504960df422883ff029d040e2118103093904ee2418473069a11e2094c3f700f9040e1bd83af090d03f6002830b01fa056424840fd82260114054c3f9023d01c6281839680930dbc1c44047845a06aa022c005061600cc19483b28087051c089823101520cb40b483e30336044c0a3823101520cb40b48191046200141858147055a0d3c054832d022605a409d816f01820ca41018045023e011c0218291009200740bf84dd01ce124c07e847708fe11f423d83ab06ae01c414a40fd8922108c247835700e20f8414a848480e311741e8848d01f6040a024c2650539010e0218128808f08c4054814702260cb40b4832903fe0d3c0b780c1008a047c169820301c203f41988005061604ec15681b303b2073c0e182cd008e06d415d82bd025201240bf8191092601c4244849b08fe125c13d82f1075a0c32038c42308f2120c1ab833b08b60f242468071091d04a61188199034e0a44132829e808f06bc15c81ac808b08c402281290072010402381ff036706e40d982c50359080e11880a9028e044c196816906520fc20ffc20303fe02da09dc147022605a40b780c106520014185813b01550f861ab833a869f07bc11480a8865300bc26542ad800a0c2c1b7826f071a056617482e1038503f6194834f015102ae08f82e707c102a608980050616051c07e81c307660ab41f4837702fe030419a8343068e0a441fc80a9023e0b8416f8347068a0d0c1f283370156099425f80a3053d02ae2488357084611e4246848f00f20562054c0ab0152082226ec48d09a70afc24744238756121a1f8c3f9023903f60d2826d040d039607080e501fa108c1f8443b871207541c54425830a10921b0c4a502990c2e049837909a6137214bc0b3005e142a02cc059087509e61b0827907260c2c14b440983221022291c359014614860c68166881f0d0c20243c38496103a18cc37509fd049e18c81cf062903361cb81270725020606680210101021604283c285ef0dc417b451f87ca101225ac4a9089212d21f4c37707d110de1a384368a3b0db4130838a8a3703b407483b4843f093403381e9043e1402205c3e506a5013e02c804e8767051c1d9407b844a01ea001c37900050126017804882af0194205815687cb0d0c249439985c20e2208bc0790446144a04bc27b06c9000e04b8149000e000c0e083e5022e05ba186c30d07310c1e138838e83cf0c6c1838318834f073c0f3412b83a2069a08bc12b022d13fe0c982fb07410c1e166830689170dcc1d14487891612241d4848689fb0d5c27e44d1894a) (ReplayFast.packedGroup 6 0x760fe851d0106070a00dc037002a11cc0018465030a025c28c845e8007005401b84730006006c249400388e6005400182250a3211fc03f84aa80370eac0be80e48007017c2398025002a032c2398225013a01b402f824d02b606ac0cd804901de03ac0bc804503aa043406e805d07fa09d41eb801d003e0efc20e8235000601f400d809f001202ec04680db05e9009600a80cb044a093400b846f02e60fcc28084fb07ea0ff4192801f00420efc05080c7004a013c06f81e103fa052c16380590629037e07580de802b0b1c1198029002a13341a94015806e08cc00a403d80ca00f2055c51d03920e2418381be806f0e4401b8233029900de01b837506d2103c28c8473015602a410640ab806e0da4207847306ea11bc2778175092100de2078473006e051426a84e506860e8c14280ab03c204f42378171041900de081803709220da410881e701d603ec207851908e611e403c8156806f05442078473002e0d0c08182f70432070c0dd80fb058e0774282812706360bb417d818703a200dc075817b0362134425d81a9085e0c9415b4151868610141a1810305ee11cc10c81c3037611cc0a88351030e112a0ddc1e50376049a10cc48b04fe0a1c03d847882a303ec075815700f208b423c410389aa040c0c8846f02fe108420184a504321324248836903ce03ac0b881508433103c021420d89de11e2105c3af091d08260d48431056907f61b581fc823304642344083810611a207fc0ff08d106f62158468823f047c234411b823606f20b7c16f08d1016602c8468835706ac234413d823604f2003c00708d107f61cc84688217042c23441e7898e11a2002c00508d1074e1ef84688007046c0014121824211a20e2c3db08d106e60e98468805f00bc2344111822211a209cc13908d1045608a8468836f0b842344031806211a2089c11308d100ce019846883470ba423440ef823603ba0c3c2e708d1052e1728468827f04fc234412f825e079a087c10f08d1047608e846882830d7c0fe411987b6067a02dc44900b5020e17481410232111201dc10105220fb2006c0cb07b20efc21480830142027c14c829b007600340e28237034503fe00281b701aa0d640c3814b021e024405283f103720f9c105832d01fd067612c81c2809b0eec22683f5017e12b41d58357030a05d4267827909c2093c026415d85b60574274411f833a047a092c3d3024907ee19f821881ef0a9c07b835a81c70d1c07141e1828211a20d2c459089a0cf40c283a90a1e0df413b8241052d068e1e38414831711cc13784bd065a0dac1b680c98462069205ec0c9031602f20aac23f01860a3201bc037052e0a5414281e0817b01dc0aa827d017901be12981a280b701bc0be824900b60f3420941f3839e07ea015c209082208340f9802b02d1073615f821a810f0b540114029846608f2013c029004e073404341e183c600e20b5c0ed00c6053a04ac14902d6025401c41b7814e061a095c225049601940ac812b09ed06060bd80e4820b0084082412982520b742768388829b0b1c205412989420bca07fc4cb02d10366068818f033d034e0698283053d016602c811e806f034c06c8038802b07840d881b7006e0052071c22b06a500ae07181b8801b00340e2802a819f08bc1a9403d802e05341fa84ad030603cc279812901fe060401e80ce8547061407d83ea8543078c06c829e8527099c1c74109867a042207ec34101f9055619e8154827b064409e4089867a022213ac29304e90a3e149828e851b0a4c146429f8546120a14ec2a109050a5e14f8482852b0a9424140d981b2120a069c0d30905096e12d848284b3096424141df83be120a0f1c1e3090507860f0848285070a0c2414285850a120a13fc27f09050a06140848284d309a4241426784ce120a132c2650905098e1318482845708ac24140d781ae120a117c22f090508ce119848282bb05ec22040ab89fe02aa000c17506ba005c26781d70262111c25680bf08a6000209ec31902ba0d6409e4291894a12c213cc175094d05ae265816a820304d408041b380f2138204cc17d0365001e0038113000a0262043c177010d01160bc804484e7017c289426180be05f40a6425789ee0e0a01bc2af006d08f6219848c8207040c246416d82da1232111c3e3091908461bf848c841f0acc246420785fa1232101c349091907fe1a2848c83cf0abc18141e585f212320e7c2a9091906ee160848c82bb0dd41d083a302ba0b440b481670292073a0aec007028e073c0b5414b8146061a03dc22500fe01ea092c175029502ae1a584d50155042e1ac8187021e029408f408986c61002027c4ad09d60edc1da8089009d04261d680fc81eb10640ae40df81ea042c06f40dd819606ea03fc07900ca005c20b841f095a0ffc1e0807f029d021e1b1815f09c6021c044810880971084009c4e7099d00060928013030a138421284e3072a012c06e8000820b04dc082410181d60402020c05f022d00de020803703ca079a0fdc3770669070607580fb07de13a20c3c359021e1482072c22501c905760308116824b061c0ae8125072906f60de81c105d507c625681ed81f60f3a0f5c1f303e2026a0ebc4cf095e13220e4c1c905ba123a094c06507e6088403c8128839f08fc26141cd8216138a0dfc36b038503f603c822301f9069610381a50385))) (q (q (ReplayFast.packedGroup 6 0x24c048806b000e002200ac01f08de000c247800b09220054012822f003a0a5c13b8029033e071406c82830752022425b8034805311bc012822f002a007414a800b09220d74001848f02fe078c05083a9008e00a2012c015001612440ba8473004a0cb41938031033e071401e84790456038c14180d3035e084a018c025064e0cb4239800b092205d41ae8003091e05fc01883a9007a0fcc23c83f5045601c2018c015013e028405580ff03be0a72012c473002a002c2488175004a067c0e2803d07e611e41fa8347050612b4107818d01bd00962398015001612440ba835d0006123c0bf80250752010c01e83f3035a075c23c83f5077601d403b824704a608ac05f8367011500960bf800b092205d41f9803d035a0fd423c8073095a08ac02e842102d9007e001848f0016124400a8031003e0ea4012822f003a0a5414b81d904ee088c0f182bf05e203ec26580c1038e0c42018c01506f20ddc0e1803301fe02cc0b2808f023100962398015003e00940cf81d3027e071409c8095011e00240b38031022a02cc07e80ff03850096119800b09220d5c001848f02fe132c02382a1041e09dc1b28478803f0f9405880df033e03640e2400d80ca0122005c0250016000c006811b003e0114030c00309a6088c107820d08e50116001848f026a03ac0308473008a03dc1c5832d06d60322022c003091e01141fd83bd00ce088a030c20d00ca142407d820e804b002c001848f026a03ac0138263033611bc014802509a60a8a013c003008600a42698514801700340db81a303860974021847306da007c1c5800b025e08ec11c822506c20f5c1398073086e083200fc003091e009c030801f01d6019408683ed041e134c033c0fb0201018601383470006123c00681fd0346070c1b6825d03ea0e2c005812f08e6010c120823902e611bc03083ad0162037a030c0cb044a0d1c001848f002e083c11684d301f603b422a821305e20822013c479004e04a400f819b03ee0904021804980fe0bba013c00d03fa068c0e1836d04ba002c097847301ea12aa006c51700190096118822303ee000c247840b057a0092006c0f103860034239826b070e0cb4064400d81e2070c00684ed0875003604e804908de05cc1b18185071e0e241498241065a0c9c0138003091e0eb40338017043e04ec23c83f507fa01c4229821d02820032013c173030a04ec1fa83fd017e0efc01380608103130421f8075010104c6079803300b502a6054809f0386073c19a40c78062002205dc097018e02ea097c389071610ec0db81a7038502ee0878168814302f405d8038813f028404f81c2825305c423740f186da0e2204ec0f1071d023604e805d0119049e01780b2824300dc262410b811e059a011c0650952008c08641038456085413b805d05e20d5c26d40ed81da04bc06f40af815e1182059c0b308c102d605a846081ff09a423040fd84b61182068c0d108c100be0178460815b02b4230403180621182035c06b08c1028e051846081ab035423040f784de1182034c06908c100ce019846081e709b423040f184e21182049c09308c1029e0538460811f023c23040a5814a1182048c09108c103be1c8828e81db0e7c24940df8746124a06ec3a10925036e1d2849281b30a1424940d7840e124a066c2890925031e0cb8492817b065424940bb8326124a05bc28b092502c60c8849281570e7424940a98406124a050c3730925027e1b88492813b0d2c249409786ea124a046c2270971022e1ae81a4804f05dc013402b866600aa01dc3a9007501fe110807e80c30934030408386720732003c147000d01f6001820a80db04540b3406180c2032c050405d8502124a022c05f0089016e05b846080b30eac072404f81621182020c003091d00ee1ab80eb02b900de12f8460806b11bc0d98478801707f4005819d0715009607d803b003f05e40c58460803b0994230401b82fa129402d401581ae1182005c26702dd0016178833d06ae0afc07d830f080e10d421e8189085a07c41ff83d101ee05ac08284f48007000c28f800b002a0eac002851908f10016002801b002a000c07e82e302fe11bc07f81bc80370c2400a8519002e03ac0058357075605ec274847902620fd41dd807904f6093c12284ad08a611340f682cb0199002e002800303ee062c248400588c2000c1118519002a11e403c804107aa07b2001c00308c211cc00a822500ca00dc00d801d003e053c1fe83d908860fd42568017000a00940058492804b005423980650036007400f814f01e60124012400b87560602002c1e1000a0364085811902fe132c0a98121001603c200fc0e701d604840f084cb0216067a00ec473002a089400d82d3003a007c0f4807f03f209040cd8490803f0b4c00e801f004b146423f401f861202aa00ec01508e6092c1128065006e005c2498357075605641be84b501d203b42238451089a100c1eb80bd0836110c0a981890069006e237801b002a11cc001801700ca089400e83f307ea0ff425680bf07b2107427581830886090c1e583b907ba068400f818509c2057c03a808a803f0054112806507e60ff420e8243002e0fd425681830776113405f80370252127c12584bb04ae066403781610592130200ec46f003600dc0ba801d0252127a00ec46f02e20054239801b030a025c00e85190151) (ReplayFast.packedGroup 5 0x4d40134001800e003c2378009000a0054008800b09220004171824508f2013407082d6800f003c237800701aa034401c81c5000a0054008800b0922090401b80f3015a04940e180e702220472007c00701aa034401c81c5000a132c0878167014e0294051811d046200aa003c00708de002c24881750012001400a801100020b8c120824508f201341d382d6800f003c0c78009002a0014003803701de05fc005849106ae0044001848f0026011c0848201040a01440ff821708f1003e0cf800f038a044c0854013800a04c4001848f001612440048357002a00440bf80070996011c0848037005e07fc23c81c3015e07bc0b181f2801300540048011801601f424840098022035406880390246002c248800908de05d40028015002e000c24780610026075c264824f048a0fd41fd83bb095a0ef42268183079a130411180fb0209004e00880d5014203440e2800b092200242378175002a0184001848f000a0f9401c812300aa004c12082d7003202d4019809f01be0a34118812080330f940f5815501be036c04f812d0371004e031805702ea005c2678125088e114422780e90a3612b41ff83c50306050c0ed8137007e0c4c0e5802c8023002c248800908de05d400a8017000601f41f2848f0032067c09981c500c202e4009805503ae1324127824507ea0ff41fd83bb095a0ef422684eb079a130420a8021007e0f1c08380110059004e0cf81c5001211bc002800b092204c404f80dd01be033405b80c3038611e402780d700f2090400981ec8033002c248801500fa0024237817506ba05fc05e80a1005e006402a81d7099209041fa8085024d0066237800500161244098805b015e090401b81eb0136012c02980a88013001404b80b103a6003c06a80d1038a00e408780bb02ce052405380a5014600241f380190239003e002819f003a00dc07981c50386023c03640058016124400a801f08e60014237817500b100160058491002a007c1d58473000a035406884cb038a00e40878167014a047c08e82d301ce04aa002c01508e60894001848f003e010c005849107560d5c125801700f611e407c8025033e071c0e280b9041e134c00280fb05aa0b64284802301d20f5c1f6842708ae003c0da8080804b000c247800b09220eac1ab807b08f205fc023820e803f002c248801508e601f400f83c308dd007e001848f07ca002c248801500fa11cc12580970162037c13b8043044a007c06284d9084e12a425a810d00de021a00fc3e5012e02c406f800b0922067c0e2807b016e11e200ec01d00d201ac00440078996001c0b28126803b013c02d8091018d001e017812700b6)) (q (ReplayFast.packedGroup 3 0x40028251002205f400d83d700c2017c130811701ca0fd41dd847908e6113411481ef041e0e0407d832103f50016002800b09220d5c00080170006123c1d4832f003611cc201842f08ae088c0f6808300e601e40d4810308f10016002800708e50016000800b092209841fa84ad0009001e1f2800b092200040be825502760fd42568233001a11e402e820f054207b4050807309be037a002c22303da01cc03c808d08f1000600280010016124401d8040800b0004002800b09220044001848f02f603942398061026a001a002c001000a002c248800307ca123c0678135057a001e0e08222800b0004001848f01d6) (ReplayFast.packedGroup 0 0x800b09220014001809908a20ffc130400387ca000c247800b0922))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2076002 : (runProg 5 (evenMask 217) (s2076002,get4 s2076002 0) p2076002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h50 h58 h60 h92 h94 h100 h114 h122 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3927 u50 50) u114 114)
  have u67 := (R (R Z3928 u50 50) u114 114)
  have u96 := (R (R (R Z4073 u32 32) u50 50) u114 114)
  have u33 := (R (R Z4091 u50 50) u114 114)
  have u97 := (R (R Z4092 u50 50) u114 114)
  have u39 := (R (R Z4120 u50 50) u114 114)
  have u103 := (R (R Z4121 u50 50) u114 114)
  have u124 := (R (R (R Z4155 u50 50) u60 60) u114 114)
  have u90 := (R u124 (R u96 (R u92 Z1433 92) 96) 124)
  have u84 := (R u124 (R u96 (R u92 Z1438 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1439 92) 96) 124)
  have u12 := (R (R (R Z3954 u50 50) u76 76) u114 114)
  have u20 := (R (R (R Z3993 u50 50) u84 84) u114 114)
  have u26 := (R (R (R Z4028 u50 50) u90 90) u114 114)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2076002 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z2150,Z3572,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R (R u12 Z571 12) u28 28),Z2414,Z4146,(R (R u12 Z571 12) u28 28)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z2853 u103 103),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u27 Z1564 27),(R Z3181 u58 58),(R u27 Z1564 27),(R u27 Z1564 27)⟩⟩,⟨⟨(R u20 (R u12 Z158 12) 20),(R u12 Z2227 12),Z3716,(R u20 (R u12 Z158 12) 20)⟩,⟨Z678,(R Z2485 u128 128),Z678,Z678⟩,⟨(R Z1128 u94 94),(R u57 Z2923 57),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1712,(R Z3259 u128 128),Z1712,Z1712⟩⟩,⟨⟨(R u71 Z366 71),Z2329,Z3861,(R u71 Z366 71)⟩,⟨(R u71 Z745 71),(R u124 Z2678 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u96 Z1223 96),(R u57 (R u27 Z3015 27) 57),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u101 Z1901 101),Z3339,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨(R u12 Z453 12),Z2365,(R (R Z3974 u50 50) u114 114),(R u12 Z453 12)⟩,⟨(R u65 Z840 65),Z2788,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1472 u25 25),(R u57 Z3117 57),(R Z1472 u25 25),(R Z1472 u25 25)⟩,⟨(R u100 Z2054 100),Z3449,(R u100 Z2054 100),(R u100 Z2054 100)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z2166 u122 122),Z3589,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z605,Z2424,Z4151,Z605⟩,⟨Z1025,Z2859,Z1025,Z1025⟩,⟨(R u27 Z1571 27),(R (R (R Z3206 u94 94) u122 122) u128 128),(R u27 Z1571 27),(R u27 Z1571 27)⟩⟩,⟨⟨Z264,(R u124 Z2252 124),Z3762,Z264⟩,⟨Z683,(R u121 Z2525 121),Z683,Z683⟩,⟨(R u71 Z1163 71),(R u121 Z2937 121),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1765,Z3266,Z1765,Z1765⟩⟩,⟨⟨Z386,Z2339,Z3874,Z386⟩,⟨(R u12 Z765 12),(R u37 Z2710 37),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u121 Z1280 121),(R u121 Z3036 121),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u37 Z1911 37),Z3382,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨Z473,Z2370,(R (R Z4011 u50 50) u114 114),Z473⟩,⟨(R u26 (R u20 Z866 20) 26),Z2799,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R Z1495 u94 94),(R u121 Z3132 121),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u57 Z2067 57),Z3477,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2193,Z3663,(R u1 Z41 1)⟩,⟨Z631,(R Z2434 u103 103),(R (R Z4156 u50 50) u114 114),Z631⟩,⟨Z1053,Z2884,Z1053,Z1053⟩,⟨(R u96 Z1583 96),Z3211,(R u96 Z1583 96),(R u96 Z1583 96)⟩⟩,⟨⟨Z290,(R u124 (R u100 Z2263 100) 124),Z3791,Z290⟩,⟨(R Z701 u94 94),Z2616,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1177,(R u121 Z2942 121),Z1177,Z1177⟩,⟨(R u100 Z1865 100),Z3319,(R u100 Z1865 100),(R u100 Z1865 100)⟩⟩,⟨⟨(R u65 Z415 65),Z2345,Z3879,(R u65 Z415 65)⟩,⟨(R u96 Z787 96),(R u101 Z2742 101),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R (R (R u26 Z1314 26) u28 28) u58 58),(R u124 (R u92 Z3098 92) 124),(R (R (R u26 Z1314 26) u28 28) u58 58),(R (R (R u26 Z1314 26) u28 28) u58 58)⟩,⟨(R u101 Z1937 101),Z3397,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z2375,Z4132,(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z2811,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u26 Z1505 26),(R u121 Z3142 121),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u121 Z2096 121),Z3515,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2220,Z3708,(R u65 Z71 65)⟩,⟨(R Z647 u69 69),Z2458,Z4161,(R Z647 u69 69)⟩,⟨(R Z1075 u69 69),(R Z2910 u128 128),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1595,Z3235,Z1595,Z1595⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u101 Z2304 101),Z3829,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z705,Z2642,Z705,Z705⟩,⟨(R u96 Z1210 96),(R u57 Z3010 57),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u100 Z1870 100),Z3328,(R u100 Z1870 100),(R u100 Z1870 100)⟩⟩,⟨⟨(R u12 Z444 12),Z2358,Z3883,(R u12 Z444 12)⟩,⟨(R u96 Z804 96),Z2767,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R u27 Z1366 27) u28 28),(R u57 Z3110 57),(R (R u27 Z1366 27) u28 28),(R (R u27 Z1366 27) u28 28)⟩,⟨Z2011,Z3437,Z2011,Z2011⟩⟩,⟨⟨(R u27 (R u12 Z503 12) 27),Z2385,(R (R Z4141 u50 50) u114 114),(R u27 (R u12 Z503 12) 27)⟩,⟨(R u27 (R u20 Z922 20) 27),Z2837,(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,⟨(R u26 Z1517 26),(R u121 Z3150 121),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R Z2140 u58 58),Z3566,(R Z2140 u58 58),(R Z2140 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2152,Z3574,(R u65 Z21 65)⟩,⟨(R (R u12 Z572 12) u28 28),Z2415,(R (R Z4147 u50 50) u114 114),(R (R u12 Z572 12) u28 28)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z2855 u103 103),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u27 Z1565 27),(R Z3183 u58 58),(R u27 Z1565 27),(R u27 Z1565 27)⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R u12 Z2230 12),Z3722,(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z679,(R Z2486 u128 128),Z679,Z679⟩,⟨Z1129,(R u57 Z2924 57),Z1129,Z1129⟩,⟨(R (R (R Z1735 u33 33) u36 36) u50 50),(R Z3260 u128 128),(R (R (R Z1735 u33 33) u36 36) u50 50),(R (R (R Z1735 u33 33) u36 36) u50 50)⟩⟩,⟨⟨(R u71 Z367 71),Z2330,Z3866,(R u71 Z367 71)⟩,⟨(R u71 Z746 71),(R u100 Z2679 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1224,(R u124 (R u121 Z3026 121) 124),Z1224,Z1224⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3341,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),Z2367,Z3975,(R u26 (R u12 Z454 12) 26)⟩,⟨(R u65 Z843 65),Z2793,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1485,(R u57 Z3118 57),Z1485,Z1485⟩,⟨(R u100 Z2055 100),Z3456,(R u100 Z2055 100),(R u100 Z2055 100)⟩⟩⟩,⟨⟨⟨Z35,(R Z2168 u122 122),Z3613,Z35⟩,⟨(R Z621 u5 5),Z2427,Z4152,(R Z621 u5 5)⟩,⟨Z1028,Z2862,Z1028,Z1028⟩,⟨(R u27 Z1572 27),(R (R (R Z3207 u94 94) u122 122) u128 128),(R u27 Z1572 27),(R u27 Z1572 27)⟩⟩,⟨⟨(R Z270 u5 5),(R u124 Z2255 124),Z3763,(R Z270 u5 5)⟩,⟨Z687,(R u121 Z2529 121),Z687,Z687⟩,⟨(R u71 Z1169 71),(R u121 Z2938 121),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z1799 100),Z3267,(R u100 Z1799 100),(R u100 Z1799 100)⟩⟩,⟨⟨(R u1 Z389 1),Z2341,Z3875,(R u1 Z389 1)⟩,⟨(R u12 Z771 12),(R u37 Z2716 37),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58),(R u121 Z3037 121),(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58)⟩,⟨(R u37 Z1915 37),Z3384,(R u37 Z1915 37),(R u37 Z1915 37)⟩⟩,⟨⟨Z484,Z2372,Z4012,Z484⟩,⟨(R u26 (R u20 Z875 20) 26),(R Z2802 u114 114),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R Z1496 u94 94),(R u121 Z3136 121),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 Z2070 57),Z3508,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2217,Z3665,(R u1 Z43 1)⟩,⟨Z635,Z2435,(R (R Z4157 u50 50) u114 114),Z635⟩,⟨Z1054,Z2885,Z1054,Z1054⟩,⟨(R u96 Z1588 96),Z3232,(R u96 Z1588 96),(R u96 Z1588 96)⟩⟩,⟨⟨Z293,(R u124 (R u100 Z2266 100) 124),Z3820,Z293⟩,⟨(R Z702 u94 94),Z2618,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1182,(R u121 Z2944 121),Z1182,Z1182⟩,⟨(R u100 Z1866 100),Z3321,(R u100 Z1866 100),(R u100 Z1866 100)⟩⟩,⟨⟨(R u65 Z430 65),Z2346,Z3880,(R u65 Z430 65)⟩,⟨(R u96 Z794 96),Z2753,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R u124 (R Z3099 u122 122) 124) u128 128),(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩,⟨(R u101 Z1938 101),Z3401,(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨Z493,Z2376,(R (R Z4134 u50 50) u114 114),Z493⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z2815,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u26 Z1506 26),(R u121 Z3143 121),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u121 Z2100 121),Z3524,(R u121 Z2100 121),(R u121 Z2100 121)⟩⟩⟩,⟨⟨⟨Z87,Z2221,Z3710,Z87⟩,⟨(R Z651 u69 69),Z2461,Z4163,(R Z651 u69 69)⟩,⟨Z1076,(R Z2911 u128 128),Z1076,Z1076⟩,⟨(R u96 (R u92 Z1638 92) 96),Z3236,(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩⟩,⟨⟨(R u7 Z335 7),(R u101 Z2307 101),Z3830,(R u7 Z335 7)⟩,⟨(R u7 Z716 7),Z2646,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1212,(R u57 Z3011 57),Z1212,Z1212⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3333,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩,⟨⟨(R u26 Z446 26),Z2359,Z3884,(R u26 Z446 26)⟩,⟨Z811,Z2768,Z811,Z811⟩,⟨Z1447,(R u57 Z3111 57),Z1447,Z1447⟩,⟨Z2031,Z3439,Z2031,Z2031⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),Z2388,Z4142,(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨(R u27 (R u20 Z926 20) 27),Z2841,(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨(R u26 Z1518 26),Z3158,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R Z2141 u58 58),Z3568,(R Z2141 u58 58),(R Z2141 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2156,Z3575,(R u65 Z22 65)⟩,⟨Z599,Z2418,Z4148,Z599⟩,⟨(R (R u20 Z995 20) u28 28),(R Z2856 u103 103),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u27 Z1566 27),(R Z3184 u58 58),(R u27 Z1566 27),(R u27 Z1566 27)⟩⟩,⟨⟨Z247,(R u12 Z2236 12),Z3756,Z247⟩,⟨Z680,(R Z2487 u128 128),Z680,Z680⟩,⟨(R u7 Z1145 7),(R u57 Z2926 57),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z1749 100),(R Z3261 u128 128),(R u100 Z1749 100),(R u100 Z1749 100)⟩⟩,⟨⟨(R u71 Z368 71),Z2332,Z3868,(R u71 Z368 71)⟩,⟨Z758,(R u124 (R u100 Z2681 100) 124),Z758,Z758⟩,⟨(R u96 Z1228 96),(R u124 (R u121 Z3027 121) 124),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u37 Z1909 37),Z3375,(R u37 Z1909 37),(R u37 Z1909 37)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z2368,Z3979,(R u26 (R u12 Z456 12) 26)⟩,⟨(R u65 Z849 65),Z2794,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1489,(R u57 Z3123 57),Z1489,Z1489⟩,⟨(R u100 Z2056 100),Z3467,(R u100 Z2056 100),(R u100 Z2056 100)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z2169 u122 122),Z3620,(R u1 Z36 1)⟩,⟨(R Z625 u5 5),(R Z2430 u103 103),(R (R Z4153 u50 50) u114 114),(R Z625 u5 5)⟩,⟨(R Z1046 u5 5),Z2880,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u96 Z1581 96),(R (R Z3209 u94 94) u122 122),(R u96 Z1581 96),(R u96 Z1581 96)⟩⟩,⟨⟨(R Z272 u5 5),(R u124 (R u100 Z2257 100) 124),Z3784,(R Z272 u5 5)⟩,⟨Z693,(R u121 Z2532 121),Z693,Z693⟩,⟨(R u71 Z1171 71),(R u121 Z2940 121),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z3272,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩⟩,⟨⟨(R u1 Z398 1),Z2342,Z3876,(R u1 Z398 1)⟩,⟨(R u12 Z776 12),(R u101 Z2729 101),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58),(R u121 Z3039 121),(R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58)⟩,⟨(R u101 Z1933 101),Z3385,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z2373,Z4057,(R (R Z489 u76 76) u90 90)⟩,⟨(R u26 (R u20 Z878 20) 26),Z2806,(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨(R Z1497 u94 94),(R u121 Z3137 121),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u57 Z2074 57),Z3509,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2218,Z3670,(R u65 Z65 65)⟩,⟨Z637,Z2439,Z4158,Z637⟩,⟨Z1058,(R Z2907 u128 128),Z1058,Z1058⟩,⟨(R u96 Z1589 96),Z3233,(R u96 Z1589 96),(R u96 Z1589 96)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z2276,Z3826,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R Z703 u94 94),Z2619,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u20 Z1195 20),(R (R u121 Z2945 121) u122 122),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u100 Z1868 100),Z3322,(R u100 Z1868 100),(R u100 Z1868 100)⟩⟩,⟨⟨Z440,Z2348,Z3881,Z440⟩,⟨(R u96 Z798 96),Z2755,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),Z3105,(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,⟨(R u101 Z1939 101),Z3432,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R u27 (R u12 Z496 12) 27),Z2377,Z4135,(R u27 (R u12 Z496 12) 27)⟩,⟨(R u27 (R u20 Z919 20) 27),(R Z2829 u39 39),(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨(R u26 Z1507 26),(R u121 Z3144 121),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u121 Z2102 121),Z3563,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩⟩,⟨⟨⟨Z141,Z2223,Z3713,Z141⟩,⟨Z652,Z2483,Z4164,Z652⟩,⟨(R Z1123 u94 94),(R u57 Z2919 57),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u96 (R u92 Z1649 92) 96),Z3253,(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩⟩,⟨⟨(R u7 Z339 7),(R u101 Z2310 101),Z3832,(R u7 Z339 7)⟩,⟨Z728,Z2647,Z728,Z728⟩,⟨(R u96 Z1217 96),(R u57 (R u27 Z3012 27) 57),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u101 Z1891 101),Z3335,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u26 Z450 26),Z2361,Z3886,(R u26 Z450 26)⟩,⟨(R u1 Z814 1),Z2781,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1469 u25 25),(R u57 Z3112 57),(R Z1469 u25 25),(R Z1469 u25 25)⟩,⟨(R u100 Z2049 100),Z3443,(R u100 Z2049 100),(R u100 Z2049 100)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z2392,Z4143,(R (R u12 Z569 12) u28 28)⟩,⟨Z956,Z2843,Z956,Z956⟩,⟨(R u26 Z1519 26),(R Z3179 u58 58),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2143 u58 58),Z3569,(R Z2143 u58 58),(R Z2143 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2164 u122 122),Z3578,(R u65 Z31 65)⟩,⟨Z602,Z2420,Z4149,Z602⟩,⟨(R (R u20 Z996 20) u28 28),(R Z2858 u103 103),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1568,(R (R Z3205 u122 122) u128 128),Z1568,Z1568⟩⟩,⟨⟨Z261,(R u100 Z2251 100),Z3759,Z261⟩,⟨Z682,(R u57 Z2503 57),Z682,Z682⟩,⟨(R u7 Z1149 7),(R u121 Z2935 121),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z3262 u128 128),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩⟩,⟨⟨(R u71 Z370 71),Z2335,Z3873,(R u71 Z370 71)⟩,⟨(R u12 Z759 12),(R u124 (R u100 Z2690 100) 124),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u121 Z1279 121),(R u124 (R u121 Z3028 121) 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u37 Z1910 37),Z3380,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R u26 Z459 26),Z2369,Z4009,(R u26 Z459 26)⟩,⟨Z864,Z2795,Z864,Z864⟩,⟨(R Z1494 u94 94),(R u57 Z3124 57),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2061 u103 103),Z3469,(R Z2061 u103 103),(R Z2061 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2170,Z3632,(R u1 Z38 1)⟩,⟨Z628,(R Z2432 u103 103),(R (R Z4154 u50 50) u114 114),Z628⟩,⟨Z1051,Z2881,Z1051,Z1051⟩,⟨(R u96 Z1582 96),(R (R (R Z3210 u94 94) u122 122) u128 128),(R u96 Z1582 96),(R u96 Z1582 96)⟩⟩,⟨⟨Z287,(R u100 Z2260 100),Z3786,Z287⟩,⟨(R Z699 u94 94),Z2594,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u71 Z1175 71),(R u121 Z2941 121),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z1850 100),Z3278,(R u100 Z1850 100),(R u100 Z1850 100)⟩⟩,⟨⟨(R Z410 u25 25),Z2343,Z3878,(R Z410 u25 25)⟩,⟨(R Z782 u32 32),(R u101 Z2736 101),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R u124 (R u92 Z3088 92) 124),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u101 Z1934 101),Z3390,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z2374,(R (R Z4059 u50 50) u114 114),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z2808,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1498 u94 94),(R u121 Z3138 121),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u121 Z2093 121),Z3512,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2219,Z3707,(R u65 Z69 65)⟩,⟨Z644,Z2456,Z4160,Z644⟩,⟨(R Z1072 u69 69),(R Z2909 u128 128),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1594,Z3234,Z1594,Z1594⟩⟩,⟨⟨(R u71 Z321 71),(R u37 Z2291 37),Z3827,(R u71 Z321 71)⟩,⟨(R Z704 u94 94),Z2620,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u20 Z1201 20),Z2999,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u100 Z1869 100),Z3325,(R u100 Z1869 100),(R u100 Z1869 100)⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),Z2349,Z3882,(R u26 (R u12 Z443 12) 26)⟩,⟨(R u96 Z800 96),Z2762,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),(R u57 Z3106 57),(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,⟨(R u101 Z1940 101),Z3433,(R u101 Z1940 101),(R u101 Z1940 101)⟩⟩,⟨⟨(R u27 (R u12 Z499 12) 27),Z2382,Z4140,(R u27 (R u12 Z499 12) 27)⟩,⟨(R u20 Z921 20),Z2834,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1508,(R u121 Z3149 121),Z1508,Z1508⟩,⟨Z2117,Z3564,Z2117,Z2117⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z2224,Z3715,(R u20 (R u12 Z155 12) 20)⟩,⟨Z675,(R Z2484 u128 128),Z4167,Z675⟩,⟨(R Z1126 u94 94),(R u57 Z2921 57),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z3258 u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩⟩,⟨⟨Z360,(R u101 Z2317 101),Z3854,Z360⟩,⟨(R u71 Z739 71),(R u20 Z2654 20),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u96 Z1222 96),(R u57 (R u27 Z3014 27) 57),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u101 Z1892 101),Z3337,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z2362,Z3972,(R u26 (R u12 Z452 12) 26)⟩,⟨(R Z833 u25 25),Z2783,(R Z833 u25 25),(R Z833 u25 25)⟩,⟨(R Z1470 u25 25),(R u57 Z3116 57),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2052,Z3445,Z2052,Z2052⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z2411,Z4145,(R (R u12 Z570 12) u28 28)⟩,⟨(R u20 Z973 20),Z2850,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1553,(R Z3180 u58 58),Z1553,Z1553⟩,⟨Z2148,Z3570,Z2148,Z2148⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2076002 ok2076002)
