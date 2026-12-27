import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2369356 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244363) (lf 155653) (lf 155653)) (lf 53328528744465) (lf 68723570810909) (lf 8265145767599913156766)) (node (node (lf 7379454317793297612932) (lf 94568200896536) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 125905424130181) (lf 43985364615176) (lf 132506789388489)) (node (node (lf 29139004465171) (lf 102266661453876) (lf 29139004465171) (lf 29139004465171)) (lf 3984766962290204688420) (lf 123709085556937) (lf 132507192090799)) (node (node (lf 50031738707987) (lf 14227767375) (lf 50031738707987) (lf 50031738707987)) (lf 132503030800529) (lf 977398781112287384) (lf 3195139))) (node (node (node (lf 2483101701) (lf 3342687) (lf 2483101701) (lf 2483101701)) (lf 123705863938193) (lf 35738154827808) (lf 9445746397716005191888)) (node (node (lf 253969) (lf 92369446043676) (lf 253969) (lf 253969)) (lf 11745435815) (lf 876621) (lf 15772442795)) (node (node (lf 99516339626131) (lf 13087752250) (lf 99516339626131) (lf 99516339626131)) (lf 1062946280693858444) (lf 14430134419) (lf 62129655382064)) (node (node (lf 51131384569877) (lf 138552693194836) (lf 51131384569877) (lf 51131384569877)) (lf 101167217803412) (lf 53332555817045) (lf 3162383))) (node (node (node (lf 13221798021) (lf 11275395112) (lf 13221798021) (lf 13221798021)) (lf 11476967587) (lf 46734143692805) (lf 59380406452260)) (node (node (lf 2214731785) (lf 138548935098396) (lf 2214731785) (lf 2214731785)) (lf 128105521160359) (lf 6241787981) (lf 68726792429613)) (node (node (lf 1237015) (lf 116561118134336) (lf 1237015) (lf 1237015)) (lf 16040452263) (lf 990910679573217476) (lf 68726792364093)) (node (lf 990879889489084556) (lf 101716973658265) (lf 123709890978005) (lf 3277083))) (node (node (node (lf 40134926082057) (lf 14227767303) (lf 40134926082057) (lf 40134926082057)) (lf 55528088969221) (lf 125908377182341) (lf 131407277777063)) (node (node (lf 1204243) (lf 138549740404776) (lf 1204243) (lf 1204243)) (lf 102815948431523) (lf 8707854109071898083468) (lf 132507057627309)) (node (node (lf 18143619751945) (lf 15301640259) (lf 18143619751945) (lf 18143619751945)) (lf 62126769446929) (lf 999917878962176150) (lf 17181819102)) (node (lf 10671579287) (lf 35738222026781) (lf 9298167940976811344076) (lf 3178813)))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 1106053) (lf 1106053)) (lf 87046200935750735069642768) (lf 35738356244511) (lf 53332555735073)) (node (node (lf 9887797121270329483268) (lf 10201096216) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 125906229436549) (lf 110514274869385) (lf 1049465172316979368)) (node (node (lf 29139004497941) (lf 109963242962996) (lf 29139004497941) (lf 29139004497941)) (lf 97318390292645) (lf 123709085556881) (lf 16040943847)) (node (node (lf 102815008792731) (lf 15301640271) (lf 102815008792731) (lf 102815008792731)) (lf 8855301943827363070096) (lf 6376104027) (lf 3285391))) (node (node (node (lf 4630618117) (lf 3162479) (lf 4630618117) (lf 4630618117)) (lf 123708011454617) (lf 140750441873584) (lf 9445746396616225063072)) (node (node (lf 385055) (lf 105563585773596) (lf 385055) (lf 385055)) (lf 15503581351) (lf 12175328519692063703106) (lf 68727060930667)) (node (node (lf 99516339658901) (lf 116560715481146) (lf 99516339658901) (lf 99516339658901)) (lf 4228259887) (lf 51132995510293) (lf 141303419363505)) (node (node (lf 3394471143134332092428) (lf 16107880560) (lf 3394471143134332092428) (lf 3394471143134332092428)) (lf 1507478) (lf 68725718605853) (lf 3293455))) (node (node (node (lf 188423) (lf 12080701492) (lf 188423) (lf 188423)) (lf 15235113123) (lf 97926090784102505085681668) (lf 130307497681061)) (node (node (lf 5436088337) (lf 105564391079976) (lf 5436088337) (lf 5436088337)) (lf 8560118005452542083208) (lf 7315497029) (lf 110016824868412175078228012)) (node (node (lf 87421443301523) (lf 15436611648) (lf 87421443301523) (lf 87421443301523)) (lf 35737416622125) (lf 990910679573102740) (lf 68726725247036)) (node (lf 2214846491) (lf 34638710399019) (lf 121510733455517) (lf 3178789))) (node (node (node (lf 84122371432581) (lf 15033171975) (lf 84122371432581) (lf 84122371432581)) (lf 88255274378863047984037892) (lf 1630279) (lf 131407143297191)) (node (node (lf 14295127719955) (lf 11543273516) (lf 14295127719955) (lf 14295127719955)) (lf 129205167055019) (lf 909391) (lf 139104127393965)) (node (node (lf 17593863929864) (lf 16107044931) (lf 17593863929864) (lf 17593863929864)) (lf 132503030849709) (lf 123709622509781) (lf 17249050849)) (node (lf 1318945) (lf 68723570860085) (lf 9298154428528259072156) (lf 3277119)))) (node (node (node (node (lf 1204359) (lf 3342673) (lf 1204359) (lf 1204359)) (lf 123705863954589) (lf 35738356260913) (lf 53332488618016)) (node (node (lf 112710479126669) (lf 13892780056) (lf 112710479126669) (lf 112710479126669)) (lf 8412526037914533249156) (lf 8560262142083443769540) (lf 7315742763)) (node (node (lf 46732801155093) (lf 14362771508) (lf 46732801155093) (lf 46732801155093)) (lf 130303739125925) (lf 132505178546321) (lf 8855513644349823500462)) (node (node (lf 120409073885339) (lf 16107823216) (lf 120409073885339) (lf 120409073885339)) (lf 4026966036) (lf 14967087323) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (lf 8265006124671624741008) (lf 565315) (lf 15772475619)) (node (node (lf 1187975) (lf 10469629980) (lf 1187975) (lf 1187975)) (lf 26940786647049) (lf 1925325) (lf 68726792478765)) (node (node (lf 117110136316053) (lf 15436562490) (lf 117110136316053) (lf 117110136316053)) (lf 4228243495) (lf 5704810516) (lf 9445818464107210014896)) (node (node (lf 86322065875085) (lf 131956428636256) (lf 86322065875085) (lf 86322065875085)) (lf 12953526453) (lf 68725987057741) (lf 3277077))) (node (node (node (lf 1237127) (lf 12886007872) (lf 1237127) (lf 1237127)) (lf 29139809902627) (lf 125907840344261) (lf 1062977070778040516)) (node (node (lf 11879456909) (lf 11274936360) (lf 11879456909) (lf 11879456909)) (lf 32438613270563) (lf 14832771277) (lf 139104127639781)) (node (node (lf 14429659287) (lf 13423370312) (lf 14429659287) (lf 14429659287)) (lf 35737416605737) (lf 122610110881991) (lf 17181941996)) (node (lf 4228112411) (lf 32989308600346) (lf 123709890928797) (lf 3227943))) (node (node (node (lf 110511187370117) (lf 1884167) (lf 110511187370117) (lf 110511187370117)) (lf 99517413499043) (lf 8486430125394151096454) (lf 1071984270166769830)) (node (node (lf 10403111059) (lf 13892943916) (lf 10403111059) (lf 10403111059)) (lf 1053944579064422562) (lf 1958095) (lf 9298240007368015970476)) (node (node (lf 119309428007061) (lf 13422420040) (lf 119309428007061) (lf 119309428007061)) (lf 106114751766697) (lf 123709622509721) (lf 17248821441)) (node (lf 53330676293663) (lf 35738221977645) (lf 1576312102422429726) (lf 3195205)))) (node (node (node (node (lf 1597603) (lf 3277149) (lf 1597603) (lf 1597603)) (lf 88521223381137) (lf 292768064666468384) (lf 123710025113761)) (node (node (lf 112711552835717) (lf 125354526933016) (lf 112711552835717) (lf 112711552835717)) (lf 25841275035683) (lf 8560262142083443769480) (lf 15906726115)) (node (node (lf 83418980732527781374738436) (lf 131953475846196) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 792728653582860428) (lf 14430150867) (lf 62129789829200)) (node (node (lf 981871590655615122) (lf 123159530176596) (lf 981871590655615122) (lf 981871590655615122)) (lf 12349513892) (lf 14967070875) (lf 3326217))) (node (node (node (lf 11074117765) (lf 10201653272) (lf 11074117765) (lf 11074117765)) (lf 2885984291) (lf 1728707) (lf 1876069)) (node (node (lf 1433759) (lf 123155772080156) (lf 1433759) (lf 1433759)) (lf 26391030824968) (lf 1925339) (lf 68727060930637)) (node (node (lf 117110136283269) (lf 13087801408) (lf 117110136283269) (lf 117110136283269)) (lf 11879702695) (lf 121510330785941) (lf 9445818463007429755056)) (node (node (lf 121506840682645) (lf 138553766936676) (lf 121506840682645) (lf 121506840682645)) (lf 12953526425) (lf 68725718556701) (lf 3277079))) (node (node (node (lf 22541666164741) (lf 13422362631) (lf 22541666164741) (lf 22541666164741)) (lf 24741763391493) (lf 125907571875973) (lf 1062977070777794724)) (node (node (lf 11879587985) (lf 123156577386536) (lf 11879587985) (lf 11879587985)) (lf 10994736874783114616866) (lf 13758931085) (lf 132507057823949)) (node (node (lf 7895918115861830975622) (lf 1753155) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 62126769446957) (lf 122609976631447) (lf 17248936159)) (node (lf 6375858207) (lf 1532058) (lf 139103053717709) (lf 3309867))) (node (node (node (lf 110512261177481) (lf 16912449543) (lf 110512261177481) (lf 110512261177481)) (lf 95119098552453) (lf 43985364631620) (lf 128108608659625)) (node (node (lf 1220629) (lf 125355869110316) (lf 1220629) (lf 1220629)) (lf 59926672416805) (lf 62128917192721) (lf 62129856929839)) (node (node (lf 7969822190145161560200) (lf 125357748158536) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 132504104607917) (lf 119311307448473) (lf 141303419248833)) (node (lf 35736342732817) (lf 68723839311917) (lf 15101321375) (lf 3227975))))) (node (node (node (node (node (lf 548869) (lf 3260747) (lf 548869) (lf 548869)) (lf 53330676293657) (lf 68723570745373) (lf 1843297)) (node (node (lf 1155085) (lf 98966247473176) (lf 1155085) (lf 1155085)) (lf 99517413499013) (lf 114912455614661) (lf 132506789388457)) (node (node (lf 46731190509587) (lf 105565196386356) (lf 46731190509587) (lf 46731190509587)) (lf 3984712917445207425036) (lf 132505178579145) (lf 16175194343)) (node (node (lf 10404368998033204142098) (lf 14228774996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 132504104607889) (lf 1008925627905540248) (lf 3227907))) (node (node (node (lf 4630585349) (lf 3178861) (lf 4630585349) (lf 4630585349)) (lf 123708011454621) (lf 106115288670369) (lf 8302034753247350751392)) (node (node (lf 385041) (lf 94568469331996) (lf 385041) (lf 385041)) (lf 15503532199) (lf 745551) (lf 1071986469458690218)) (node (node (lf 117108525670547) (lf 109963645616186) (lf 117108525670547) (lf 117108525670547)) (lf 1433647) (lf 14698569875) (lf 141303419363565)) (node (node (lf 3394345040695296950284) (lf 15034138720) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 12416508055) (lf 68725987057755) (lf 3211535))) (node (node (node (lf 7231862348606289805445) (lf 11543085063) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15235063971) (lf 55530236715013) (lf 6778552356)) (node (node (lf 3288473609) (lf 94569274638376) (lf 3288473609) (lf 3288473609)) (lf 6789194545579406164104) (lf 7315529805) (lf 68726792233005)) (node (node (lf 17044108140563) (lf 14362869824) (lf 17044108140563) (lf 17044108140563)) (lf 1071953480082866342) (lf 990910679573217428) (lf 8389492828)) (node (lf 990878240020267148) (lf 106115288604825) (lf 139103322218715) (lf 3178785))) (node (node (node (lf 79790579942186610048679940) (lf 14228185172) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 55528894341157) (lf 7822338331541218279556) (lf 131407143526599)) (node (node (lf 1543675923) (lf 98967589650476) (lf 1543675923) (lf 1543675923)) (lf 129204227498147) (lf 663631) (lf 139104127590605)) (node (node (lf 17593863946260) (lf 15302418532) (lf 17593863946260) (lf 17593863946260)) (lf 91882494649641645491191824) (lf 972895731106496662) (lf 17181819102)) (node (lf 14966579355) (lf 68723839311931) (lf 8265136760400524181660) (lf 3326269)))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (lf 87046201075363972919820304) (lf 1432179870104141854) (lf 53332622934096)) (node (node (lf 86321394720901) (lf 13087473688) (lf 86321394720901) (lf 86321394720901)) (lf 6641602578041397330052) (lf 119311039013063) (lf 1080992018976014504)) (node (node (lf 46731190542357) (lf 12080242740) (lf 46731190542357) (lf 46731190542357)) (lf 97318390292621) (lf 132505178579089) (lf 131407411994799)) (node (node (lf 120407194837147) (lf 15302516836) (lf 120407194837147) (lf 120407194837147)) (lf 1482805) (lf 6241869851) (lf 3293443))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (lf 123708011454609) (lf 140750441873568) (lf 15504023779)) (node (node (lf 647199) (lf 10469531676) (lf 647199) (lf 647199)) (lf 8486285992611741450374) (lf 1695949) (lf 62129722712109)) (node (node (lf 117108525703317) (lf 14362820666) (lf 117108525703317) (lf 117108525703317)) (lf 7449485359) (lf 6174711876) (lf 141303419314353)) (node (node (lf 88521223397525) (lf 16913186940) (lf 88521223397525) (lf 88521223397525)) (lf 12349390998) (lf 53332555767885) (lf 3326223))) (node (node (node (lf 319495) (lf 12482723847) (lf 319495) (lf 319495)) (lf 1017906985415508131) (lf 97926681079912863791333380) (lf 125909316706469)) (node (node (lf 5436219409) (lf 11274838056) (lf 5436219409) (lf 5436219409)) (lf 8560118009301034123400) (lf 7315628109) (lf 132507057873125)) (node (node (lf 10268893331) (lf 131954281152576) (lf 10268893331) (lf 10268893331)) (lf 35737416622121) (lf 122610110882003) (lf 68726725247036)) (node (lf 2214846487) (lf 34638710399003) (lf 139103053766813) (lf 3227941))) (node (node (node (lf 92918464454789) (lf 15033491552) (lf 92918464454789) (lf 92918464454789)) (lf 88255274414894044026257412) (lf 1468216364241534982) (lf 1071984270166999238)) (node (node (lf 10134659219) (lf 13087637548) (lf 10134659219) (lf 10134659219)) (lf 129205167022243) (lf 1712335) (lf 9298240007368016167116)) (node (node (lf 88520954929301) (lf 16107724912) (lf 88520954929301) (lf 88520954929301)) (lf 106114751783081) (lf 119311441764553) (lf 17249050817)) (node (lf 35736342749213) (lf 33539064438813) (lf 9298167940976408625308) (lf 3309887)))) (node (node (node (node (lf 1335431) (lf 3178845) (lf 1335431) (lf 1335431)) (lf 106113677910169) (lf 35738356260897) (lf 141302345490653)) (node (node (lf 112711552868493) (lf 116558433779736) (lf 112711552868493) (lf 112711552868493)) (lf 8412526040113556504708) (lf 7969930299079227113608) (lf 7449960491)) (node (node (lf 46732801187861) (lf 123157382692916) (lf 46732801187861) (lf 46732801187861)) (lf 130303739125901) (lf 132506252353681) (lf 1974385)) (node (node (lf 102815008776339) (lf 16912449615) (lf 102815008776339) (lf 102815008776339)) (lf 3557064724) (lf 14832853203) (lf 3178761))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (lf 8265006124671490523280) (lf 581699) (lf 15504007331)) (node (node (lf 1302673) (lf 13892812828) (lf 1302673) (lf 1302673)) (lf 26391030841380) (lf 1794255) (lf 68727060930661)) (node (node (lf 99516339626117) (lf 131953878499386) (lf 99516339626117) (lf 99516339626117)) (lf 7449468967) (lf 50583239688212) (lf 8892402629997261095088)) (node (node (lf 121506572230805) (lf 138553498501216) (lf 121506572230805) (lf 121506572230805)) (lf 12416622761) (lf 53332555702301) (lf 3162391))) (node (node (node (lf 1368199) (lf 548871) (lf 1368199) (lf 1368199)) (lf 55528088969251) (lf 112713432342661) (lf 1062977070778040484)) (node (node (lf 10805715081) (lf 13892911144) (lf 10805715081) (lf 10805715081)) (lf 58827831877675) (lf 15906513101) (lf 130307900350637)) (node (node (lf 10671546515) (lf 1597519) (lf 10671546515) (lf 10671546515)) (lf 26941055115281) (lf 122610110881943) (lf 17181941980)) (node (lf 6375596059) (lf 34088820228122) (lf 139103322218701) (lf 3309863))) (node (node (node (lf 110512261111941) (lf 1884295) (lf 110512261111941) (lf 110512261111941)) (lf 125905692565667) (lf 8486466157489704943750) (lf 1071983720075411622)) (node (node (lf 14161207443) (lf 116559775957036) (lf 14161207443) (lf 14161207443)) (lf 1417261) (lf 1712209) (lf 9298226494919463764140)) (node (node (lf 119309428072601) (lf 116561655005256) (lf 119309428072601) (lf 119309428072601)) (lf 97318390276241) (lf 119311441666201) (lf 141304224686305)) (node (lf 18143888220177) (lf 35738221977629) (lf 15101321435) (lf 3227973)))) (node (node (node (node (lf 873787397950718084) (lf 3211615) (lf 873787397950718084) (lf 873787397950718084)) (lf 106113677893785) (lf 35738289143856) (lf 141302345474209)) (node (node (lf 112711552966797) (lf 15436283928) (lf 112711552966797) (lf 112711552966797)) (lf 1324083581831888902) (lf 8560262142083443753096) (lf 15906726059)) (node (node (lf 86321931657363) (lf 138550545711156) (lf 86321931657363) (lf 86321931657363)) (lf 1062946280693907620) (lf 14698586323) (lf 62129789829168)) (node (node (lf 981886983952621714) (lf 125358553464916) (lf 981886983952621714) (lf 981886983952621714)) (lf 12349513876) (lf 14698569883) (lf 3178765))) (node (node (node (lf 13221601413) (lf 10469212167) (lf 13221601413) (lf 13221601413)) (lf 2886000675) (lf 1859779) (lf 59930162274341)) (node (node (lf 927837191354318982) (lf 125354795368476) (lf 927837191354318982) (lf 927837191354318982)) (lf 101716168335525) (lf 1053962173398220994) (lf 68727060930605)) (node (node (lf 6641530511650192507012) (lf 109964048269376) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040468655) (lf 117112149942421) (lf 1859795)) (node (node (lf 121506572181645) (lf 16108011632) (lf 121506572181645) (lf 121506572181645)) (lf 12416524441) (lf 68725718491165) (lf 3293463))) (node (node (node (lf 40133852209157) (lf 13422878792) (lf 40133852209157) (lf 40133852209157)) (lf 55528357437477) (lf 125908377247941) (lf 131407277777123)) (node (node (lf 14027071633) (lf 125355600674856) (lf 14027071633) (lf 14027071633)) (lf 10994736881380318601250) (lf 15906611405) (lf 132507057823917)) (node (node (lf 1253401) (lf 1753283) (lf 1253401) (lf 1253401)) (lf 35737416572945) (lf 118211661586583) (lf 17181819102)) (node (lf 10805829787) (lf 12550750362) (lf 121510330736797) (lf 3178801))) (node (node (node (lf 110512261243017) (lf 16912539772) (lf 110512261243017) (lf 110512261243017)) (lf 125905692598437) (lf 360328107062231048) (lf 132506789404873)) (node (node (lf 15944596496403) (lf 15436447788) (lf 15944596496403) (lf 15944596496403)) (lf 59927477755949) (lf 101553310987325458780586000) (lf 1648378493627121710)) (node (node (lf 1269787) (lf 15436677192) (lf 1269787) (lf 1269787)) (lf 132503030833297) (lf 123709622395033) (lf 1157563658807279808)) (node (lf 53328528777233) (lf 68723839311901) (lf 14967070935) (lf 3342663))))) (node (node (node (node (node (lf 548883) (lf 3293515) (lf 548883) (lf 548883)) (lf 53330676293649) (lf 95509714830349899516968988) (lf 53332690051153)) (node (node (lf 24740957888517) (lf 102264782405656) (lf 24740957888517) (lf 24740957888517)) (lf 125906229502117) (lf 119310502125765) (lf 128108474212521)) (node (node (lf 46732801122323) (lf 12080144436) (lf 46732801122323) (lf 46732801122323)) (lf 3984766962290204688396) (lf 114912724066449) (lf 132507192058031)) (node (node (lf 10404369013426501148690) (lf 1753167) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8855301943827497320616) (lf 1008925627771322520) (lf 3252619))) (node (node (node (lf 1409392645) (lf 3244397) (lf 1409392645) (lf 1409392645)) (lf 106113677861009) (lf 141300197695665) (lf 9445746397716005191840)) (node (node (lf 647185) (lf 98966515908636) (lf 647185) (lf 647185)) (lf 11745419427) (lf 876623) (lf 1941613)) (node (node (lf 117110136283283) (lf 12482895930) (lf 117110136283283) (lf 117110136283283)) (lf 3288719403) (lf 8043744303020015894674) (lf 141303419363561)) (node (node (lf 3394471143134332141588) (lf 15302574180) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 12349390998) (lf 53332555816989) (lf 3244303))) (node (node (node (lf 1105927) (lf 11543830572) (lf 1105927) (lf 1105927)) (lf 11476983971) (lf 55531042086981) (lf 59380406452260)) (node (node (lf 5435957257) (lf 98967321215016) (lf 5435957257) (lf 5435957257)) (lf 8560118009301034123428) (lf 5436448781) (lf 110016382146554406048989228)) (node (node (lf 1252017190694215686) (lf 123158187999296) (lf 1252017190694215686) (lf 1252017190694215686)) (lf 1450033) (lf 972894631594852500) (lf 8389492796)) (node (lf 990879889489035404) (lf 864792845361676440) (lf 123709890977949) (lf 3211553))) (node (node (node (lf 79791760533807327459983364) (lf 1753095) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 55528894275589) (lf 8412634141899923931268) (lf 131407143526567)) (node (node (lf 1812111379) (lf 102266124582956) (lf 1812111379) (lf 1812111379)) (lf 129205167038635) (lf 647239) (lf 139104127590573)) (node (node (lf 13745371906056) (lf 1884227) (lf 13745371906056) (lf 13745371906056)) (lf 97318524526761) (lf 999917878962077846) (lf 1949918)) (node (lf 14966579351) (lf 33539064504365) (lf 9298167940976811344028) (lf 3211583)))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 1335429) (lf 1335429)) (lf 88521357631641) (lf 1432179320012783646) (lf 53332622934048)) (node (node (lf 95117487743109) (lf 109961363914776) (lf 95117487743109) (lf 95117487743109)) (lf 8412526040113757855906) (lf 119311039013061) (lf 1925227)) (node (node (lf 29138736029701) (lf 13893009460) (lf 29138736029701) (lf 29138736029701)) (lf 130304007577771) (lf 132506252353737) (lf 16040943791)) (node (node (lf 102814874558611) (lf 1884239) (lf 102814874558611) (lf 102814874558611)) (lf 33538661720085) (lf 6376087579) (lf 3318163))) (node (node (node (lf 4630683653) (lf 3309935) (lf 4630683653) (lf 4630683653)) (lf 7084274890716363292816) (lf 140750441808032) (lf 15772459235)) (node (node (lf 647215) (lf 13087506460) (lf 647215) (lf 647215)) (lf 1384489) (lf 1679555) (lf 68726792478821)) (node (node (lf 99516071190661) (lf 123157785346106) (lf 99516071190661) (lf 99516071190661)) (lf 4228243499) (lf 50583239688212) (lf 141303419117745)) (node (node (lf 88521223397517) (lf 125359358771296) (lf 88521223397517) (lf 88521223397517)) (lf 12349390998) (lf 68725987057749) (lf 3178773))) (node (node (node (lf 581639) (lf 12483354682) (lf 581639) (lf 581639)) (lf 1351717) (lf 97926681115943859833552900) (lf 130307766132933)) (node (node (lf 2951695242168969035784) (lf 13087604776) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1400875) (lf 7315496973) (lf 139104396091627)) (node (node (lf 118207768879251) (lf 138551351017536) (lf 118207768879251) (lf 118207768879251)) (lf 62125695688745) (lf 119311441748167) (lf 141304224653533)) (node (lf 4228128799) (lf 34088887476266) (lf 123709890928845) (lf 3309861))) (node (node (node (lf 110510650499205) (lf 15301640199) (lf 110510650499205) (lf 110510650499205)) (lf 95119098552483) (lf 127008023060679) (lf 1071984270166999206)) (node (node (lf 10403094675) (lf 109962706092076) (lf 10403094675) (lf 10403094675)) (lf 1053937981860438178) (lf 1695943) (lf 9298240007368016167084)) (node (node (lf 101715631349911) (lf 16912449603) (lf 101715631349911) (lf 101715631349911)) (lf 132503030849705) (lf 119311441764505) (lf 17248952545)) (node (lf 35736342749209) (lf 68723570860077) (lf 1826911) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3195229) (lf 1335443) (lf 1335443)) (lf 123705863954585) (lf 35738356162593) (lf 123710025212065)) (node (node (lf 95118293049477) (lf 14362542104) (lf 95118293049477) (lf 95118293049477)) (lf 8412526040113757855876) (lf 8560226109437932765320) (lf 60480388161578)) (node (node (lf 46732801122309) (lf 125356405981236) (lf 46732801122309) (lf 46732801122309)) (lf 97318390243469) (lf 8265082710607389065360) (lf 62129856716849)) (node (node (lf 120409073901723) (lf 16913129596) (lf 120409073901723) (lf 120409073901723)) (lf 32988905898004) (lf 14832853147) (lf 3211529))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (lf 1335331) (lf 1614019) (lf 15772442787)) (node (node (lf 1433745) (lf 116558702215196) (lf 1433745) (lf 1433745)) (lf 22542538801160) (lf 1794243) (lf 62129722662989)) (node (node (lf 117108525670533) (lf 138550948364346) (lf 117108525670533) (lf 117108525670533)) (lf 7449600047) (lf 121510599237843) (lf 9445818464107209818288)) (node (node (lf 121506572230797) (lf 15436906596) (lf 121506572230797) (lf 121506572230797)) (lf 12416622745) (lf 68725987057693) (lf 3211543))) (node (node (node (lf 1630343) (lf 1597447) (lf 1630343) (lf 1630343)) (lf 55528894275619) (lf 125908377215173) (lf 1044961022799544484)) (node (node (lf 11879456905) (lf 116559507521576) (lf 11879456905) (lf 11879456905)) (lf 32438747488291) (lf 14832738501) (lf 139104127639725)) (node (node (lf 14429642899) (lf 14227767363) (lf 14429642899) (lf 14429642899)) (lf 62125695672361) (lf 119311441649815) (lf 16980476124)) (node (lf 4228112407) (lf 12550750362) (lf 123709890863261) (lf 3326247))) (node (node (node (lf 92919001391241) (lf 16107044871) (lf 92919001391241) (lf 92919001391241)) (lf 125906229436579) (lf 1646665) (lf 132506789404901)) (node (node (lf 14161240211) (lf 14362705964) (lf 14161240211) (lf 14161240211)) (lf 59926403964965) (lf 62128917192781) (lf 9298240007367613317292)) (node (node (lf 6789122479188201341064) (lf 14362935368) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 132503030833321) (lf 123709622493385) (lf 141304224686273)) (node (lf 35736342732825) (lf 68723839311925) (lf 15101321431) (lf 3342661)))) (node (node (node (node (lf 1089541) (lf 3277151) (lf 1089541) (lf 1089541)) (lf 123705863938201) (lf 35738289143840) (lf 123709622460577)) (node (node (lf 918828891648401540) (lf 131951596797976) (lf 918828891648401540) (lf 918828891648401540)) (lf 11342766243) (lf 647245) (lf 16040943843)) (node (node (lf 99516071190675) (lf 105565599039546) (lf 99516071190675) (lf 99516071190675)) (lf 1062946280693907596) (lf 14295916691) (lf 508967238280806448)) (node (node (lf 1286173) (lf 15436775508) (lf 1286173) (lf 1286173)) (lf 101167217803412) (lf 999920078253867162) (lf 3195149))) (node (node (node (lf 11074183301) (lf 10470088732) (lf 11074183301) (lf 11074183301)) (lf 23092294615075) (lf 1613893) (lf 7248584772)) (node (node (lf 1187857) (lf 15436316700) (lf 1187857) (lf 1187857)) (lf 101716705222823) (lf 1679437) (lf 62129722466349)) (node (node (lf 7822122132367603810436) (lf 12885549120) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11745452199) (lf 121510599237829) (lf 1851602)) (node (node (lf 720662262378037388) (lf 16913318012) (lf 720662262378037388) (lf 720662262378037388)) (lf 106115288703145) (lf 105181121531399715726917660) (lf 3326231))) (node (node (node (lf 22541666230281) (lf 1105999) (lf 22541666230281) (lf 22541666230281)) (lf 29139809902597) (lf 117111747289221) (lf 128108608643239)) (node (node (lf 14027202705) (lf 15436415016) (lf 14027202705) (lf 14027202705)) (lf 96218878664867) (lf 14832738445) (lf 139104396091597)) (node (node (lf 18143619768341) (lf 15033172035) (lf 18143619768341) (lf 18143619768341)) (lf 62126769446953) (lf 122609976533143) (lf 2097390)) (node (lf 10805829783) (lf 35738222026805) (lf 139103053717661) (lf 3309873))) (node (node (node (lf 6198790635083801870468) (lf 85772107743256) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 99517145063557) (lf 40136872591368) (lf 132506789404841)) (node (node (lf 29138736029715) (lf 131952938975276) (lf 29138736029715) (lf 29138736029715)) (lf 59927477723173) (lf 101553901283135817486237712) (lf 132507192090855)) (node (node (lf 32437539397651) (lf 131954818023496) (lf 32437539397651) (lf 32437539397651)) (lf 106114751733905) (lf 1008925627905638600) (lf 3162371)) (node (lf 53330676293661) (lf 33538661785629) (lf 14967070879) (lf 3162443))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342667) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 87045020344130017658339344) (lf 35738356244527) (lf 53332689952801)) (node (node (lf 9887797112474236461060) (lf 105563317338136) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 125905692565637) (lf 128106595147973) (lf 132506789159081)) (node (node (lf 15944596496389) (lf 13087703092) (lf 15944596496389) (lf 15944596496389)) (lf 3984766962290204639244) (lf 132506252353741) (lf 16175194287)) (node (node (lf 87421711769747) (lf 15033172047) (lf 87421711769747) (lf 87421711769747)) (lf 8855301943827497287824) (lf 1794139) (lf 3260675))) (node (node (node (lf 2483134469) (lf 3309933) (lf 2483134469) (lf 2483134469)) (lf 123705863905425) (lf 106115221553312) (lf 9445746397716005126304)) (node (node (lf 253959) (lf 102265050841116) (lf 253959) (lf 253959)) (lf 15503515811) (lf 876635) (lf 62129722712165)) (node (node (lf 86321931657349) (lf 13893058618) (lf 86321931657349) (lf 86321931657349)) (lf 3288719399) (lf 1744981) (lf 141303419363537)) (node (node (lf 3394471143134332141580) (lf 1884374) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 1507494) (lf 68725718605909) (lf 3260687))) (node (node (node (lf 73735) (lf 12080021511) (lf 73735) (lf 73735)) (lf 15235080355) (lf 55531042021381) (lf 130307497681093)) (node (node (lf 3288604689) (lf 102265856147496) (lf 3288604689) (lf 3288604689)) (lf 8560081976655523119240) (lf 6241755205) (lf 110016824881924623630434348)) (node (node (lf 1252017190627065862) (lf 125357211287616) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 26941189365801) (lf 990909030104334484) (lf 8389361724)) (node (lf 1302559) (lf 1531963) (lf 139103053766869) (lf 3326241))) (node (node (node (lf 79791760605864921497911300) (lf 1753223) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 88253503491431971867082756) (lf 8412670170696942895236) (lf 127008828350631)) (node (node (lf 1812127763) (lf 105564659515436) (lf 1812127763) (lf 1812127763)) (lf 102816082649251) (lf 778319) (lf 130307497500845)) (node (node (lf 17593863946248) (lf 1884355) (lf 17593863946248) (lf 17593863946248)) (lf 106114751783085) (lf 999917328870719638) (lf 17249050865)) (node (lf 999887088878043286) (lf 33539064504349) (lf 9298167940976811278492) (lf 3244351)))) (node (node (node (node (lf 1597573) (lf 3293521) (lf 1597573) (lf 1597573)) (lf 106113677910173) (lf 1581121) (lf 53332622835744)) (node (node (lf 95118293082253) (lf 10201194520) (lf 95118293082253) (lf 95118293082253)) (lf 8412490009117514285188) (lf 128107668906181) (lf 7449976939)) (node (node (lf 46730922074117) (lf 116560312827956) (lf 46730922074117) (lf 46730922074117)) (lf 95119232770189) (lf 123709085524113) (lf 16040911023)) (node (node (lf 120407060603027) (lf 16107044943) (lf 120407060603027) (lf 120407060603027)) (lf 4026966052) (lf 51683221266458) (lf 3326211))) (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (lf 8265006124671624773784) (lf 1153027619828400288) (lf 15369789603)) (node (node (lf 9961593105864873607174) (lf 109961632350236) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 26940786663433) (lf 1794253) (lf 59930565189677)) (node (node (lf 117108257235077) (lf 125356808634426) (lf 117108257235077) (lf 117108257235077)) (lf 7449468971) (lf 6174711828) (lf 9445818464107210014928)) (node (node (lf 121506840682651) (lf 15436873824) (lf 121506840682651) (lf 121506840682651)) (lf 1360022) (lf 53332555767837) (lf 3195157))) (node (node (node (lf 1122439) (lf 12885426183) (lf 1122439) (lf 1122439)) (lf 24741763391523) (lf 117111747322053) (lf 130307497435301)) (node (node (lf 10805715085) (lf 109962437656616) (lf 10805715085) (lf 10805715085)) (lf 32438747504683) (lf 14027432133) (lf 132507057873069)) (node (node (lf 10671562903) (lf 13422362691) (lf 10671562903) (lf 10671562903)) (lf 62126769446959) (lf 119311441748119) (lf 140754468831452)) (node (lf 2080595991) (lf 34088887476250) (lf 139103322218709) (lf 3211559))) (node (node (node (lf 92919001325701) (lf 15301927012) (lf 92919001325701) (lf 92919001325701)) (lf 99517145063587) (lf 7896134315035445444742) (lf 1044962122311188646)) (node (node (lf 14161191059) (lf 11543371820) (lf 14161191059) (lf 14161191059)) (lf 1053944579064430763) (lf 1827023) (lf 8855504637150434525356)) (node (node (lf 119307817394327) (lf 16913031292) (lf 119307817394327) (lf 119307817394327)) (lf 132504104607919) (lf 123709622509769) (lf 17248952513)) (node (lf 53328528793625) (lf 68723570860061) (lf 53332690034719) (lf 3178821)))) (node (node (node (node (lf 1597587) (lf 3244381) (lf 1597587) (lf 1597587)) (lf 123708011454623) (lf 35738221944865) (lf 123710025179297)) (node (node (lf 112710479093893) (lf 123155503644696) (lf 112710479093893) (lf 112710479093893)) (lf 1368103) (lf 8560262138234951729288) (lf 16040960235)) (node (node (lf 83417800140907063963435012) (lf 15436513332) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 130303739076749) (lf 8855378520966094717072) (lf 62129722499121)) (node (node (lf 120409073868947) (lf 14363033684) (lf 120409073868947) (lf 120409073868947)) (lf 101716973625493) (lf 14967070931) (lf 3227913))) (node (node (node (lf 10000375941) (lf 10200743943) (lf 10000375941) (lf 10000375941)) (lf 2617548835) (lf 1630403) (lf 8634112179769926238370)) (node (node (lf 1302663) (lf 14362574876) (lf 1302663) (lf 1302663)) (lf 26391030841352) (lf 1925315) (lf 62129722662957)) (node (node (lf 117110136348821) (lf 12885450816) (lf 117110136348821) (lf 117110136348821)) (lf 11879702699) (lf 119311307530389) (lf 9445818464106941382832)) (node (node (lf 88521223348365) (lf 131956697071716) (lf 88521223348365) (lf 88521223348365)) (lf 12953526441) (lf 68725718556749) (lf 3227927))) (node (node (node (lf 1122313) (lf 1597575) (lf 1122313) (lf 1122313)) (lf 29140078370853) (lf 117111478853765) (lf 1062975421309026468)) (node (node (lf 14026940553) (lf 14362673192) (lf 14026940553) (lf 14026940553)) (lf 58827831861283) (lf 15906480325) (lf 139104396091621)) (node (node (lf 14429708439) (lf 14228676692) (lf 14429708439) (lf 14429708439)) (lf 35737416605713) (lf 122609976631495) (lf 140754468831452)) (node (lf 6375596055) (lf 1532074) (lf 139103322218653) (lf 3244331))) (node (node (node (lf 110511187435657) (lf 16107233392) (lf 110511187435657) (lf 110511187435657)) (lf 99517413531813) (lf 44535120437257) (lf 128108608659657)) (node (node (lf 945840594210685075) (lf 123156845821996) (lf 945840594210685075) (lf 945840594210685075)) (lf 33538393350181) (lf 62128917192777) (lf 1957999)) (node (node (lf 7969714099905612644488) (lf 123158724870216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106114751766673) (lf 123709622493337) (lf 141304224555201)) (node (lf 53328528777241) (lf 35738221912093) (lf 123710025162911) (lf 3211591)))) (node (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (lf 106113677893777) (lf 35738289045536) (lf 141302345441441)) (node (node (lf 139271) (lf 138548666662936) (lf 139271) (lf 139271)) (lf 127004935774371) (lf 745549) (lf 16040943787)) (node (node (lf 117108257235091) (lf 12482797626) (lf 117108257235091) (lf 117108257235091)) (lf 1062944631225090188) (lf 14698602707) (lf 62129789599792)) (node (node (lf 33537319477269) (lf 131955623329876) (lf 33537319477269) (lf 33537319477269)) (lf 12148048020) (lf 1810525) (lf 3326221))) (node (node (node (lf 13221666949) (lf 11274616839) (lf 13221666949) (lf 13221666949)) (lf 11208532131) (lf 55531042054213) (lf 7248584740)) (node (node (lf 1140957193) (lf 131951865233436) (lf 1140957193) (lf 1140957193)) (lf 128104984289447) (lf 5436448837) (lf 68726792429645)) (node (node (lf 7822230218758660702340) (lf 13893107776) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16040452267) (lf 121510330671253) (lf 2072701)) (node (node (lf 990879889489084564) (lf 138554572243056) (lf 990879889489084564) (lf 990879889489084564)) (lf 106115288703129) (lf 105181121517887267174711324) (lf 3195163))) (node (node (node (lf 40134926016521) (lf 1695879) (lf 40134926016521) (lf 40134926016521)) (lf 55528894308389) (lf 125907840311429) (lf 131407277777095)) (node (node (lf 7674638256168252833928) (lf 131952670539816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816082665643) (lf 15906480269) (lf 139104396091565)) (node (node (lf 18143619768329) (lf 15033983072) (lf 18143619768329) (lf 18143619768329)) (lf 62125695639569) (lf 999917878962176198) (lf 2097374)) (node (lf 14966595743) (lf 35738222026797) (lf 139103053652125) (lf 3326257))) (node (node (node (lf 7379382255801213173892) (lf 92369177608216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 125906229469349) (lf 43985364631560) (lf 128108608430249)) (node (node (lf 46730922074131) (lf 138550008840236) (lf 46730922074131) (lf 46730922074131)) (lf 2213825486369090469900) (lf 101553901350691461298487312) (lf 16175194347)) (node (node (lf 50031738724379) (lf 138551887888456) (lf 50031738724379) (lf 50031738724379)) (lf 132504104607913) (lf 1008925627905638552) (lf 3187075)) (node (lf 35736342700049) (lf 68723570810925) (lf 14967038111) (lf 3195211))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15024e0c3590835 0x16cc30849c388aa 0x12dc00d49c589ea 0x271e12082ed096f) (w 0x10b24e4c43f0a55 0x84405d49cb8446 0x173c3a749cd8442 0x1e0c4188800939f)) (q (w 0x12ea4e8c0070952 0x159a4e9c5c70bb2 0x1e143c149d58a3e 0x20d43d14783800e) (w 0x1e1600380af0f02 0xa3a4ebc2430c6d 0x10724ecc00b002a 0x90417849db8406))) (q (q (w 0xe3a4eec321063a 0xa1432949df84be 0x10f429849e18db6 0x85c11580ba93c7) (w 0x279e1bc842c93cb 0xe3a4f4c263071d 0x16d430649eb84ae 0x2bc3c887aa93db)) (q (w 0xc823d5c7fb0f23 0x4dc1cf49ef811e 0x1e84419879293e3 0x2ea4f9c0af00ce) (w 0x16e43a349f5844e 0x27e628c855e93ef 0x27ee2ea85c50975 0x10824fec5dd0ea9)))) (q (q (q (w 0x19e433649ff83ea 0x147439e4a018c56 0x16bc0fe860c9407 0x281e092839a940b) (w 0x1d4a504c5190ac5 0x1b544e94a0b8bba 0x150a4e9c7510ea6 0x10f42a24a0d8ba2)) (q (w 0x1e8c41a87fe941f 0x662508c0af0952 0x20cc3d94a1383c6 0x28563b489448f67) (w 0x2486490884d0035 0x6a50bc51d01ed 0x255c00d4a19823e 0x286e13b88f892af))) (q (q (w 0xe6a50ec6e50ea1 0x49450b4a1f823a 0x1efe41a87be9443 0x1512299c5af0a65) (w 0x286639d862f1432 0x150a3c6c78d0f75 0x1b7c3a847bb8a36 0x289613783989447)) (q (w 0xb2a513c36b0175 0xeaa514c36b0542 0x115432a4a2b853a 0x28be3348764945b) (w 0x1d72518c46d0ac5 0x1c1c05d4a338e06 0x135c26a874e946b 0x28e61388398946f))))) (q (q (q (q (w 0x28ee46e846d11ad 0xa1451ec6e50ca5 0x2906138839e947f 0x23fa521c62b0ca1) (w 0x227a522c3f107ea 0xa8405d4a4787ea 0xfc41ee88e49493 0x228c3b489d29497)) (q (w 0x18a24e9c8b91182 0x8740bb45018a02 0x177428c8542949b 0xf6a528c12b149f) (w 0x62405d4a5385c2 0x295e2fa875e94ab 0x9fc1ce4a598ed2 0x26cc1fc88f694b7))) (q (q (w 0x297e1ef893494bb 0x12a2530c5f90ebd 0x18bc32947ff8ffe 0x2996236856694c7) (w 0x1942533c76b0ea1 0xb7c52a4a6988aa 0x29ae16f83d694ab 0x2ec536c18907b1)) (q (w 0x15ec5264a6f94d6 0x29c60888390949b 0x29ce23e80c508f1 0x8ca53ac68f0c79) (w 0x1d92117c22f0166 0x1c82119c3d90b32 0xe3a53bc36109f2 0x5445184a7987ba)))) (q (q (q (w 0x12a253ec51914f7 0x2ea3fec77f0ffa 0x2ea53fc0d90676 0x19b21b7c38306de) (w 0x1512540c7030546 0x18b43284a83825e 0xdb405d4a858d96 0x2a1e0a780ba86db)) (q (w 0x1952544c6cd0e5d 0x1952140c28108c2 0x18ac22a8a8b8cee 0x2a3e28d8546951b) (w 0x2a4614382730035 0x4643be88330f59 0x20ac3f44119800e 0x1eb6057840d0f4e))) (q (q (w 0x2024104806109f5 0x2bc3d0877f0f86 0x32415982b90662 0xdf41e1842e8eff) (w 0x16540cc4a93844a 0x12ea54bc0ed152b 0xe3a54cc4db0d36 0x3414a4a9b87fe)) (q (w 0x171c547428d851a 0x11b433b866e852b 0x5441d54a8f8c56 0x2a7e27b847e953b) (w 0xc7a4fac21513e9 0xf944f54aa185ca 0x2a8e0a0816287cb 0x592552c4590ca9)))))) (q (q (q (q (q (w 0x7840cd4aa780c2 0x2aae04d83209553 0x1e2625487891005 0xae2401c3df0835) (w 0x116c32b4aad84b2 0x2ac614e83a6955f 0x2a72559c6e90ead 0x4442984ab58546)) (q (w 0x2ae604d81c4956f 0x5a255dc6790ca5 0x10f42964abd80c2 0x2b060fb8abc957f) (w 0x14b2561c1510751 0x2b1e2d78ac5887e 0x58a554c0f11551 0xa5c1594ac98406))) (q (q (w 0x2b3621f86449597 0x1072567c1510ac5 0x20042544ad183ea 0x2b461f08ad09003) (w 0xe7a569c1550755 0x13dc3084ad581f2 0x2b660858ac095af 0x195a56dc6750ca5)) (q (w 0xa141cf4add89b2 0x2b861d9839895bf 0x1a9431f4ae384fe 0x2b9e2d7852e95cb) (w 0x2b82574c3b10731 0x7f42104ae184ee 0x2bb615183a695d7 0x1e82577c6e91555)))) (q (q (q (w 0x2bc605788091066 0x7a42104af389fa 0x2bde04d831e95eb 0x190a57cc1370735) (w 0xd442104afb887a 0x2bfe1ac8aea95fb 0x10823d1c7a3015d 0x1acc3a24b0186b2)) (q (w 0x2c160fb86109607 0x2c1e1bb83670175 0xada584c18907a9 0xa5c1d54b0b852e) (w 0x2c3e1f48390961b 0x5a2588c5ad0a5d 0xf8c3a24b138222 0x2c5e1f48746962b))) (q (q (w 0x2c662e885750a91 0x2c6e28c856b0a85 0x1d5258ec3dd0721 0xa5c1d74b1f8d4a) (w 0x2c8e12f82b89643 0x1d1a403c8070951 0x14642c14b258b6a 0x1774593c5470a92)) (q (w 0x2cae1b884289653 0x19aa596c6330e79 0x20c43cb4b2f8e06 0x1fce41887f28f2f) (w 0x1df6419877d000d 0x2cc604782190389 0xbb2599c2e10495 0x17b42b04b358d3e))))) (q (q (q (q (w 0xffc5384b378282 0x2cee42680ba9673 0xeaa59ec62b165d 0x84c2154b3f8546) (w 0x2a4c1d382a10176 0x12bc2f243c38786 0x1a0432845e58bd6 0x1a0426885148bd7)) (q (w 0x2ec38387310e6a 0x2d0602b82b49527 0x1c825a1c3ff13d5 0x12e42f04b4589ee) (w 0x1bc626d86f1168f 0x17825a4c6bb0e95 0x26da5a5c4ad096a 0x1d2c5a6c6c10d76))) (q (q (w 0xafc2134b4f87fe 0x1d2c35d88df074e 0xd0416242bf87fe 0x237c57687110676) (w 0x12cc2c887651692 0x196426a85e10972 0x9345a783b9057e 0x17941ff821b1536)) (q (w 0xbcc378859f1686 0x14aa15fc73f0a4e 0x2d2444e433b887a 0x167c59c83ff057e) (w 0x1bc65a4894a857f 0xafe1ff859f057e 0x2a6e1ff89e9128d 0xf0a5a4c3ff13d1)))) (q (q (q (w 0x2d2446d886f1316 0x22621e1c76f1686 0xffc54d83c313d2 0x1d821e1c2bf1672) (w 0x1c1c36c85e10b22 0x22441bf80bb1526 0x83c10d887f1072 0x1d863b785e5043e)) (q (w 0x21fc1bf83b7085d 0x13ac39b4a938ede 0xee42154a9b89e2 0x1dbc3b08a93169f) (w 0x1d8639f85271686 0x2522549c14f0751 0x23245a8c3bb15da 0xf0c3b0888716a7))) (q (q (w 0xafe59c8b43057e 0x22521e1c37d144d 0x1d863b8875f0bea 0x289e15f8b39110e) (w 0x1dc459cc229169d 0x1d7c2fa894296ab 0x2d5e15f8a2716aa 0x2d545ab876d0de1)) (q (w 0xafc1ff859f144e 0x10d421b8490857f 0x14c02a86708de3 0x98c12b88da944f) (w 0x86c11485e496ab 0x136c34b84ba96af 0x5d25acc7370e72 0x53c5244b5b8296))))))) (q (q (q (q (q (q (w 0x1262524c3a9074e 0xd9c2164b5d80ae 0x1b3c39a4b5f8176 0x1c0c39b4b618dfe) (w 0x23c2f44b638cf6 0x2d625b2c0df09ba 0x12cc2f046f18de2 0x16541ec4b598956)) (q (w 0x2da652a831c96cf 0x2d9c2f084dd037a 0x17825b5cb590bca 0x2d9c5b58b6d89b6) (w 0x2dbe12f88f896d7 0x2ec5b8c2df07a9 0x2d645b581af041e 0x20ac3d34b6b8bca))) (q (q (w 0x23ec54788f88f4f 0x2dd602b817696e7 0x17a25bbc7fd0fdd 0x1592255c4ab0966) (w 0x6d418e44b388da 0x2dee3b88a6096f3 0x2df627986f70e3d 0x10045bfc1130721)) (q (w 0x2e0e384875c9703 0x6f4190818d1521 0x1e8441987c29523 0x81e0578207170b) (w 0x1c625c2cb85015d 0x1cc25c3c7650dee 0x2daa5c4c76f0e06 0x2a7a0dcc21f0372)))) (q (q (q (w 0x2dec5af4b8b88d2 0x2dd415c4b7b8ee2 0x10041f488a696eb 0xc840198b64971b) (w 0x2e3e06a804296cb 0x13542688b650612 0x6d40c685e10036 0xb8454c81af0366)) (q (w 0xf5c1ec8a6f16ce 0x6a54ccb591696 0x214454c4b9185c2 0x2c5a5c9c73f0a4e) (w 0x2e4c48e8b958b3e 0x2a445b282909727 0x9042688b4b16d6 0x137426d831d1556))) (q (q (w 0xe4a148c1b90bc2 0xedc1488a9181f2 0x2aac12681b9084e 0x2d9c2f084db0716) (w 0x26da0dcc73f0a4e 0x4441c9429184be 0x2d961f48a709697 0x22725b5c7070eb9)) (q (w 0x2c5c4424b978ede 0x2e6e0888b109733 0x2d9444b4b999732 0xee45b2cb99125a) (w 0x2e7e15083a6973b 0x2e742138b5716c9 0x1cfc293859f0372 0x1441d741b99726))))) (q (q (q (q (w 0x6e60dc8ba180a6 0x2e8e43f825f1131 0x2a6639f85271531 0x2a645ce8a9316c9) (w 0x149c5ac859f0176 0x2a661bb83670e7e 0x2a625acc053075d 0x6e65c981b91742)) (q (w 0xf5a54cc76d0eb9 0x1c244a44b6585ca 0x27ec4a185f50eca 0x2e4e0dc893f1272) (w 0x272a4fdcb6513f5 0x249c59d4ba58ee2 0x14402983a49677 0x10aa5d3c0bb074b))) (q (q (w 0x2ea5d4c2230ee2 0xddc5d4842514c2 0x2132530cba506ce 0x27ee530885713f6) (w 0x1d72530c1510ac9 0x2e544fd84f10ee2 0x22a20dcc1b91726 0x2e4e0dc89fb9702)) (q (w 0x2d5c5d2c3b9084d 0x10b25d4c73f0a4e 0x2e844f28bab8ee2 0x136c26e831d05be) (w 0x12ac2f28b670bd2 0x229a5d6c73f0a4e 0x2eb45c68b1716fe 0x137418e4b7f8b3e)))) (q (q (q (w 0x16443af4bad89b6 0x2ec61dc83a8975f 0x2dfc1bb8ba116f5 0x1cfc29385e50956) (w 0x2ece0ab83a896f7 0x2dec10b8423174d 0x17941b383770956 0x2e4c5bf873f0a4e)) (q (w 0x2d5c5a741b98372 0x14ba211c5270e7e 0x167c44084ab8222 0x2d3a211c423169f) (w 0x12c41764b4f9752 0xf5c2f08339048a 0x2c5c4728b67074e 0x108c21285270e7e))) (q (q (w 0x108c3b8859f169e 0x2d3e1dc8ac28847 0x108c4734b5791ce 0x188a0dcc2bf0372) (w 0xb8c12542bf8a1e 0x52429180f68847 0x6c25d81890236 0xb7c17082e50176)) (q (w 0xc8418d8aab012a 0xc620a4c321011e 0xf5a52ac1c114aa 0x49c5c843138626) (w 0x23c598831d0236 0x2da65b481c096f7 0x2dec5b4830f07ad 0xb841eb41498292)))))) (q (q (q (q (q (w 0x46c093801b16d3 0xdec1b480ba96f7 0x2e4618583d696ff 0x6c5c9c18d07b1) (w 0xc6c19082e1012a 0x2ed626980de9753 0x1a6c09f84bb0062 0x70418c8191031a)) (q (w 0x71252aca55038a 0x5241898b7b96f6 0x214449f89390372 0x864537414993f6) (w 0x5244fd8851127e 0x2ede2d68b168293 0x1594517ca2f075d 0x5442b885f51773))) (q (q (w 0x2ef64a189491777 0x52448e8bb7128a 0xf40c6813e8293 0x24725dfc1c50382) (w 0x10041c84bc1961e 0x29525e2c1111787 0xf5252acba90626 0x26c18784bb0322)) (q (w 0xf565b28a55177e 0x2f0252ac1550751 0xe2c5e288a907aa 0x24fc49c81b90a4e) (w 0x524443811110a2 0x10c0698a6e977f 0x6ac25d801b09ae 0xb841ec8191031a)))) (q (q (q (w 0x9345d483130632 0x214449f89391696 0x2f144548b65177e 0x1d92189c149110e) (w 0x25242fa8ba98e1e 0x2edc4a289cd1286 0x2f144548313123a 0x5244438851127e)) (q (w 0x29c44434149977e 0x2efe317824a8627 0x6e449c8b9116f5 0xe9a5bdc8510292) (w 0x2ec1b28339078a 0x138418683d69783 0x4fc01f8bc101ba 0x714293838b16f6))) (q (q (w 0x64425d8189031a 0x21440a48b910382 0x24e45b2893f0372 0x25145de831296f7) (w 0x2dec48e83e9176e 0x5b41d7431393f6 0x83405d8339074e 0xc4c06c8851127e)) (q (w 0xaf41e24b7b8292 0x2f040ee83a9075e 0x24fc1c58b7b01b2 0x27ec189814910a2) (w 0xc4e2f687648293 0x5224fdc2e30635 0x1e040034b7b974a 0x7140478a6e8f03))))) (q (q (q (q (w 0xf5400b800f027e 0x2dec0dc85270716 0xf562d68b9c827f 0xf5444b4b91925a) (w 0x109c5c883e914e2 0x2eac09f8b7b0292 0x13bc3b2413f8292 0x4fe09f83d589e2)) (q (w 0x1c7c5c8c6f70ec9 0x1e9e3d380ae973b 0x22e25d2c46d0cd5 0x21f408887711622) (w 0x5242168b7b027e 0x1dbc217413f9702 0x1d8c5be86268293 0x2df63b885f916f7))) (q (q (w 0x2a5a5ccc5ad1731 0xcfc59a4a978366 0x2060278080966b 0x11ba238c43708e1) (w 0x10dc239446f886e 0x1806277860088e7 0x275a31bc43b0c6d 0x10d423349d78876)) (q (w 0x119621a846488cf 0x1c42292c4390a49 0x14c155471189e2 0x56602881588557) (w 0x145a28ac4eb0a29 0x13c03f44eb89d6 0x1f6027807c80ff 0x29fa231c43508c5)))) (q (q (q (w 0x1240a244f189e2 0x51e0248146828b 0x13ea27fc4e309fd 0x13423544fb89c6) (w 0x18e023806288d7 0x19a032c04700c9 0x10c42244067808e 0x1136218844c8893)) (q (w 0x1bea28bc4e70be1 0x10c422545f189d2 0x13f627184fc8897 0x28a214dc04b0535) (w 0x1b5455046fb876e 0x27ce02389f29453 0x2bfa50cc43b1431 0x22b44e94a7f87ee))) (q (q (w 0x1bc654d86f093a7 0x1dfa524c3bb1491 0x1e3c003477f89c6 0x1e1e3c380068f1f) (w 0x2ba003c78b000d 0x1e84057478b8f4a 0x2be3d480ae8f43 0x20a2254c8050951)) (q (w 0x20cc3d047a59066 0x1e7641a879c8f43 0x1fc23d4c8350f5d 0x20d440a47af906a) (w 0x1e0641a87808fe3 0x1fe23ffc8350ffd 0x20c43db47f99062 0x1f2e41887ca8f6f)))))))) (q (q (q (q (q (q (q (w 0x1e1a3e8c8310fa1 0x207c40747879056 0x1e40f8006900b 0x12a2057c81f015d) (w 0x1fb43cc44a9903e 0x1e7e3f6879e8f33 0x1f1a3dec7ed0f79 0x1fb43ea47c78fda)) (q (w 0x1f7e3f687de8fab 0x1e3a3f1c7ed0fc5 0x10ec00d478f8fda 0x10d621a801a8877) (w 0x6a256c4ad0035 0x10dc00d44398872 0x12d625a801a886f 0x6a3f6c8550035))) (q (q (w 0x254400d480f92a6 0x207e475801a902b 0x6a414c8cd0035 0x22b400d482b92c6) (w 0x20ce4b3801a9063 0x6a41ac95b0035 0x24e400d4855920e 0x222e445801a915b)) (q (w 0x6a466c96f0035 0x25ac00d48eb92be 0x5e00b84ba8037 0x12ea007c00f0975) (w 0x215c25d40198032 0x1394219846a8977 0x11c6276847088d7 0x11ca237c4ed08dd)))) (q (q (q (w 0x15421b447389da 0x13b602287ec886f 0x12ea3f6c85d101d 0x216c40a44bb90be) (w 0x2056422881e901f 0x20aa40fc8411051 0x20f4418482990de 0x20c643988329057)) (q (w 0x255a419c8671069 0x212442a483590c6 0x211642888ac907b 0x233242ac8391115) (w 0x21ac475485790f6 0x6e43b801a90b7 0x1dfa42fc8b313a5 0x1afc134477f839a))) (q (q (w 0x1df43c187c91002 0x219e21a854684d3 0x3c437c0171069 0x21de4c182e105ca) (w 0x22ea0cbc1970969 0x2ea445c8a104be 0x22b61b383771612 0xf62466c06b01bd)) (q (w 0x135c2a348eb832e 0x6441ec490789b6 0x2546316873c9273 0x10b24a9cb65002d) (w 0x2c1a3bcc3790ef2 0x255e1dc84271526 0x256e38486310d45 0x257e1a786a91421))))) (q (q (q (q (w 0x1e1646888cb0f09 0x258e2da81fd0349 0x23924b3c7090cd5 0x118a4b5c3e107ee) (w 0x25be32a865309ae 0x25ac45183df114d 0x274e1ac872092d7 0x11aa54dc2350f01)) (q (w 0x1c823d5c4e50f56 0x17b43af4aa186aa 0x2c262f6860c95ff 0x2a7a437c01910dd) (w 0x5c4154bab80c2 0x5c4904bbd8032 0xd444014bc18032 0x2f1635287209007))) (q (q (w 0x2af424085290c21 0x157a5e3c06109ee 0x11b43358bc98e76 0x5c00c88149797) (w 0x704090819a979b 0x6421c4bcf838a 0x158402a851f0a42 0x13d45084bd18aca)) (q (w 0x2f56090839a97a7 0x158c3ac873b0cd5 0x3c4224bd78aca 0x20f25ecc019002e) (w 0x2f6e00c8017001e 0x2f325eec0171051 0x23f436e8bcd801e 0x16415a4bdf91e2)))) (q (q (q (w 0x2f8e03082b897c3 0x2f9602e820102d1 0x2f025f3c6df0ead 0x90c39e4bc1801e) (w 0x2fae21f864297d3 0x11e25f6c2970569 0x19ac21e8bef88d2 0x1c7c35286f70ca2)) (q (w 0x201a5f8c62b0e42 0x2d125f9c5a10b56 0x2b9a5fac3550d6e 0x13dc38f4bf78216) (w 0x2fee141839897f3 0x2ff610181f51171 0xeac07c814102c9 0xadc1268297073a))) (q (q (w 0x96c31f4bff8572 0x2f6e4868bda9803 0x2022601c6e30da2 0x2c8a602c4fd0ffa) (w 0x11c0b24b2380c2 0x95c5b74c078092 0x2ef60078bbc96df 0xeba5ecc93f17b1)) (q (w 0x302e14b8c098282 0x21ba606c6f70eb9 0x1b443aa486f801e 0x30460598386981f) (w 0x9141d74c138172 0x305e01c828e982b 0x306622886770ca1 0x17aa60dc43d09c1)))))) (q (q (q (q (q (w 0x1a9c38d45eb88a2 0x307e2d0852e983b 0xa6a610c6a70c7d 0x13f43074c238fa2) (w 0x6400b881e984b 0x1ad44004c27801e 0x30ae14183a09853 0x7141cf83170ea9)) (q (w 0x234e4698c26985b 0x308432284450ffd 0xd7c27c80cc984f 0x2e1410540cd80ba) (w 0x14c4263844a970b 0x30be3d087ef0a5e 0x2c72618c2010199 0x16242974c338222))) (q (q (w 0x7b40eb8162986b 0xd6c0ff841e986f 0x30ee37287549873 0x97c3b588e7128e) (w 0x240a61ec3e50726 0x1d9c4a54c3f8ed6 0x30f461f4c418ed6 0xd2c203841a987b)) (q (w 0x1640a381649887 0x1fbc3dc844b0002 0x660387a10f4e 0x31160f684090839) (w 0x58c623c1410751 0x1da448982031893 0x30f420783c5163a 0x20f407883a8987b)))) (q (q (q (w 0x3343d18781046a 0x20c04a84070812 0x7140df88e3083e 0x80c1ae842107be) (w 0x1d9c1e289131232 0x30fc452876b0ed2 0x43c42389051216 0x3e4088810b01fe)) (q (w 0x10c429840cd987a 0x8ec1b182b2987b 0x12fc3084c3f85a2 0x1ffc0c185ab0a66) (w 0x39c0a387b50f7e 0x14c23dacc1f187a 0x182a625c52f098e 0x24f2626c4f50b56))) (q (q (w 0xbc15c4c4f8ed6 0x2c7c38d4c5180b2 0xccc38f4c538df2 0x315e27b82b718ab) (w 0x14b262cc34d00c2 0x13d42d587210992 0x138c273860e98b7 0x317e203841e98bb)) (q (w 0xb442024c618696 0xf4a631c7e30f1e 0x1e0c3ff8c6585ae 0x319e27e880d1016) (w 0x1c84199863b0565 0x1c6a634c34d0e3e 0xcc419a82b30c76 0xb3c2024c6b869a))))) (q (q (q (q (w 0x1ed463583d3079e 0x112c634860902c6 0x1e8c3f187ef18b2 0x30f43ff88070ffa) (w 0x5923dacc07183e 0x1a4c073871b0562 0x1e0420283cd079e 0x3084353825304b6)) (q (w 0x2eac22547e3980e 0x1fbc3f5840b0fc6 0x2bc3d187ab0fc2 0x314a3f1cc070f42) (w 0xe2c3da87e3069a 0xd3400047b5987a 0x1ed462884470882 0x2fdc298852f1882))) (q (q (w 0x10ec39e44419896 0x17ec4d347b58872 0x314e27782a70032 0x4cc00785fb116d) (w 0xe7c5d08c530f6a 0x66a277c4ef075e 0x25ac47a81c10bfe 0x13bc25786e909be)) (q (w 0x1e043b2868d01c2 0x93412986f70ffe 0x431f871b0f46 0x314455e86a5080e) (w 0x5041ef8755083e 0xd740b184210092 0x314e28b860e89df 0x1e9c404881d09fa)))) (q (q (q (w 0x2af46308c6d8f42 0x1d9c43a4c618406 0x31c602c816898df 0x80c2778c6f18c1) (w 0x14c460f8c3d0882 0x3172220cc4b17ee 0x31be62784ef8406 0x112a639c35d083d)) (q (w 0x1a94406863f0fe6 0xac4307875509fa 0x107c55e8169186e 0x7bc2048c7303de) (w 0x31de37289b698eb 0x31d60f78c7118e9 0x1a4c61082b10e35 0x1a943fa88070896))) (q (q (w 0x5a402c875518c6 0x73c1e783d3157a 0x31040b181d50286 0x110405381ef18ea) (w 0x307c2988bf71896 0x1106637838b187a 0x202435284fb0e41 0x31cc20387a10eaa)) (q (w 0x31d6603835d157a 0x1dfc31d82f50d91 0x17c41e8871b0e3e 0x20b42de84a70b16) (w 0x1e8405788131046 0x1dfe1ae84070826 0x20643d386f90f11 0x20b42f848198b7a))))))) (q (q (q (q (q (q (w 0xf4c1978c79815e 0x1c6c40c84a70b16 0x7d43bf87550d4a 0x14bc2988c4b18ea) (w 0x1dfe603835d187a 0x31d626084bf0a59 0x7b46394c7b8e42 0x13a438f4c7d8812)) (q (w 0x31f43bf8c7f89c6 0x1d9c4d8477f86ba 0x1dfc50a4c818ed2 0x11062208c810ed6) (w 0x28543bfc1ff02d1 0x110402e8be50ed6 0x71445d4441819a 0x23d2641c285062e))) (q (q (w 0x18fc64188ed16e6 0xa5c5b9c24d0d4a 0x2f1c1cf824d0566 0xd7421083df0eaa) (w 0x1d9c47e4c858406 0x1845b94c839906 0x93415982b9052e 0x10841ef8755073e)) (q (w 0x320a5b9c10b01f2 0x1d541cf86a50c7e 0x321e27e86109907 0xd441cf824d1905) (w 0x42c642820316e6 0x17bc3064b7381f2 0x1e0c2d0878b1907 0x1a4c631823b100e)))) (q (q (q (w 0x239c1998303060e 0x93404183170566 0x22a449b839f038a 0x318e352838b109e) (w 0x318c642c3b10735 0x1a94390871b09ea 0xe7a631cc410eaa 0x58415c8c89849a)) (q (w 0x3fc07c8c631917 0x42c5b98c6f021e 0x239c18b81c498c7 0x31be3b588a9073e) (w 0xd5439084f918c5 0x31043aa86a518de 0x2dce08580f916e6 0x318e024804702cd))) (q (q (w 0x17c2637c0610569 0x202441684fb0942 0xccc02387a1015e 0x2f8c15c82b309c6) (w 0x1a9412687210e36 0x22e2646c755073e 0x2f404e4c8f8ed2 0x323418b84df0072)) (q (w 0x323c0e28755073e 0x1dac50a835d18fa 0x58420f4a159902 0xa144d64c8d8572) (w 0x2dcc50a4c8f91ee 0x33422080f90216 0x3a43dc8144819b 0x101c20483cb0f4e))))) (q (q (q (q (w 0x14bc3048c730842 0x5161ae872114ee 0xf2e20481f118e5 0x223c41b8b1f0289) (w 0x1e8c37c8800828b 0x2152220c7810f06 0xc0a50ac1210266 0xc5c15988810476)) (q (w 0xe7c0e2824d0106 0x2dce11a86a5142a 0xada648c3e115d5 0x1e2a649c2b30042) (w 0x324c1998c239846 0x1c8438d84f50882 0x1d543528b7314ee 0x2c7460f8883028a))) (q (q (w 0xf2c44788371112 0x221c1ae8c9110fa 0x22041ef8306828b 0x1a941268083062e) (w 0x221c3aa839f038a 0x1e0410287a2963b 0x454621842104a2 0x220c1ee8a79020a)) (q (w 0x21f40a280f9163a 0x22741ae83cb1922 0x1da43b38887112e 0x223c41b88890ed6) (w 0x9c45558018828b 0xf840fe841c963b 0xa5c12682b296e7 0x7ee0fd86109923)))) (q (q (q (w 0x51264acc270f45 0x7543d640cd819a 0x1f5c16d414582c6 0xc0c11d86930f06) (w 0xacc041831711ca 0xe7c453824d038a 0x3e408580ff021e 0x29dc38d8335028a)) (q (w 0x247c42587550d4a 0xd741018c73124a 0x97c64a4145910a 0x1b9438d892f066a) (w 0x249448f884b0d4a 0x2f9460f81d50eaa 0x24040888a4b02c6 0xd746398421028a))) (q (q (w 0x1d9c49689330406 0x1dfa0a2c8850ed2 0x7540b1423b80ba 0x2482181c1ef05b7) (w 0x18fa3bfc1210266 0x1dac48e47d784a6 0x239a066c0cd028a 0xe4a0a2c35506ba)) (q (w 0x1b545ed4c9584be 0x108264bc8e30dd2 0x326e1ae8c998406 0x327647e86d711f1) (w 0x245263bc6df18ed 0x2f7264fc9190dae 0x262c36e8019001e 0x5c00d498b936e)))))) (q (q (q (q (q (w 0x26464c88019001e 0x26425eec6d70dc6 0x5a2650c6df0dd2 0x2c320f9c05d03e6) (w 0x1b744a54b0d8282 0x2f744c54ca397b2 0x329636b874e9317 0x21ba066c0cd0ea5)) (q (w 0x17b430685bf0b0e 0x13d437b87f10eca 0x29dc390871b0f46 0x1d5435286e90daa) (w 0xf8463988f3080e 0x326c10183cb07be 0x25044cc899f06ba 0x21843b587690ece))) (q (q (w 0x21ba1e5c9811306 0xe1c58e45bf9306 0x66c41a80b90166 0x7140e081210266) (w 0x1fc62df89830136 0x224c3a983cb1251 0x17d429240cd819a 0xe7c09087650e7a)) (q (w 0x71409084b68797 0xf2c18b82710506 0xf2e43d84b90d32 0x4840cd85f90ec9) (w 0x12bc26f81c50382 0x27fa1e5c3cb0dd6 0x1bdc1e5486f87c2 0x1c4c3bd86a50e36)))) (q (q (q (w 0x3c00b88568797 0x14ba4c1c9950032 0x1c6c3908c751032 0x14b440985bc9033) (w 0x1ad4353863b0ffa 0xe7c07c823b1032 0x1e8a409c35d049a 0x329e38d8c270666)) (q (w 0x202c3d184fb18a9 0x17465386b50ffe 0x30845f182b30572 0x1a8a409c35d1026) (w 0x18d4171871b0dee 0x48429888570c76 0x9341cf80f90266 0x2bc657884fa98ab))) (q (q (w 0x3a263cc33318f1 0x32343c1815f0302 0x1e842038299083e 0x1c7c27d880d1012) (w 0xae402c805d18f2 0x127c1ae8be30566 0x30440cd4181894e 0x2aac57b81c1066e)) (q (w 0x315400c4c118136 0x4cc09088571822 0x161c0c0824d073e 0x25b443c83cb1026) (w 0x180c63e89951326 0x2304389840f0ef6 0x24d44d0835d10de 0xf2e31c80cd113e))))) (q (q (q (q (w 0x201c3c780ff0a61 0x204e35a86a70c76 0x10f432b86a51031 0x304240cc5870a62) (w 0x278c32b4c118dce 0x206460889830da6 0x48411d88570c5e 0xa141cf80f90266)) (q (w 0x21bc46083cb1372 0xd7463e877b0c06 0x264c4b68879081e 0x33444f89a1126a) (w 0xec41d443cb8e26 0x30460b188198282 0x110407f852f0c12 0x21e438d872109ea))) (q (q (w 0x1c8427c899312da 0x21e413082531026 0xe9a409c99312da 0xacc14b8c558762) (w 0xec421348139026 0x265443d81c7160e 0x3fc0a18162994f 0x329e65388129953)) (q (w 0x329c655c7711365 0x32b64a689830b0e 0x2fdc07c8ab91181 0x32ac6538caf983e) (w 0xf42653c94d195a 0x3fc0b28cad81ce 0xc6c3c182cd1963 0x93413082530562)))) (q (q (q (w 0xd341af878b068a 0x309c35a87fe9967 0x2fdc20246b59842 0x1e8c3f086b51966) (w 0xd7c1a682f30f42 0x1f8607c8c84880b 0x20660f7881902c6 0x260c37585870809)) (q (w 0x1c4c4c9896d10f2 0x2fdc3f144058c72 0x94c31e878301fe 0x201c35a86a704c2) (w 0x1e8c20284bd195e 0x21e440c87910f16 0x25341c5899312da 0x329c655835f069a))) (q (q (w 0x307a202c94d126a 0x26cc40986eb8fc2 0x26ca3f1c94d0ee2 0x3132409c7711032) (w 0x1bac3ff88198a2e 0x264c4b687711366 0x1e9c3d1881d1026 0x1a343f1834d06be)) (q (w 0x204c4c98879080a 0x1eac5d54405929a 0x312c29880010fc7 0x18ac5454c2797ca) (w 0x2a2e29889bd087a 0x21e46138c5912fe 0x1dc44d989b91326 0x26e41428ad5129a))))))))) (q (q (q (q (q (q (q (q (w 0xf2c4a68813080a 0xf2e066889f1342 0x96c38d8c210be1 0x21a202c3550d6e) (w 0xb4c180830504b2 0x329e1aa84a10d56 0xada63dc6bd18f5 0x1845538caf9816)) (q (w 0x60429882590896 0x1e4464d8c7b100e 0x2bc41684050fde 0x31f43d0879b194e) (w 0x21bc21081ff1886 0x322a202c3df06aa 0x10842028c7b81f2 0x264c4b6887907be))) (q (q (w 0x3002645c355113e 0x2b2c5474ca78d6e 0x2a2c4d589bd049a 0x32ce37c871a9517) (w 0x2a2e62c8a8b12fd 0x25343b889b3184e 0x21e44c98ca71372 0x204c4a687e106aa)) (q (w 0xf2c47f8c8b129a 0x33444f89a1126a 0x2a2c3f18c2e8797 0x26e412e899310f2) (w 0x4445f2839304be 0x204e655894c8fc7 0xac461787ab153d 0x264c43c87e3069a)))) (q (q (q (w 0x97412f881317ca 0x2a2e0888c330726 0xf4c34986910e35 0x1e0c0e78c5b1002) (w 0x2c4c65481630562 0x307c54581ef0606 0xe4c12e82511026 0xf2c48d81111866)) (q (w 0x24d44c9896d10f2 0xf2e066889f1342 0x3184409c76f1299 0x26fc4c988791896) (w 0x26ca545cbe5183e 0x2a2e5458c278eda 0x3c41d74c5b937e 0x8f442b8c61852e))) (q (q (w 0xada645c23504a6 0x1f3c02e8cab8536 0x322c3c187810f16 0x101c1e488ff012a) (w 0x80c210841f07be 0x25b443c876f129a 0x80c62f4cb59326 0x43c07f8cb498bf)) (q (w 0x42c46081bf038a 0x316c61380f9113e 0x58a613c9bf113e 0x2a2c44f4cb583ee) (w 0x32443364a8b937e 0x19d43158703073e 0x26e454580f9137a 0x23fa545c9bf184e))))) (q (q (q (q (w 0x25344f08c2786a2 0x26f43b786750c56 0x11143634cb79372 0x32ee32182d71973) (w 0x1e0c1298c8b0c7e 0x1e843c580951046 0xd441ad834b11fe 0x25b443c876f129a)) (q (w 0x32dc46089bf1326 0x43c46081bf038a 0x316c07c810b01fe 0x2a2e4df889f1516) (w 0x2a2c48d8c331025 0x107a545c9bf113e 0x319a62dc40903da 0x183430780590982))) (q (q (w 0x32a455e8169039e 0x307c1818ac9186e 0x1dbc4d9894d03de 0x264c4b688790eda) (w 0xd0a633c0a1137e 0x26f416687070552 0x23fc04780bb07a6 0x102462d8803068a)) (q (w 0x71c4df887b132a 0x23040df817b038a 0x2a2c63380f90216 0xf2c4df8813113e) (w 0xf2e06689a1126a 0x200e15c8237056d 0x25402148138f06 0xa9c07088570266)))) (q (q (q (w 0x1ee412683af028e 0x435a814100ae 0x2b240b487a70f46 0x80c5e38c5f183e) (w 0xd7443788c118fa 0x10f44de8c4b0476 0x246c20288ff0a62 0x21e44b689931866)) (q (w 0x18463c82b6880b 0x1c7c390897f0d1e 0x189c31284f30ade 0x26ac20289b30bea) (w 0xd7463e899310f2 0x98415c44058476 0x10144df4a8b80b2 0x1e0a202c89f126a))) (q (q (w 0x31cc1e4878b1916 0x30c41018c9b18be 0x31f44c9896d10f2 0x15bc27543c986ba) (w 0x26cc2fa86270c4a 0x26c04780950792 0x21bc4608ca711fe 0x26ac04189bf06ba)) (q (w 0x5841ef8b008793 0x93414282b911fe 0x3e41ae889f073e 0x319c1e489b898cf) (w 0x3fc08781bf038a 0x30cc48d840501f2 0x26fc1ae886f1182 0x1d8a1e4c89f126a)))))) (q (q (q (q (q (w 0x23c5e744058bea 0x319e2fc85f30176 0xc0417f84cd010d 0x195a127c24f05a2) (w 0x17d431344cd8c5e 0x322e51989bc98f3 0x1e2a65bccaf02cd 0x322c1e44cbd83fe)) (q (w 0xf2606689a10796 0x246c645c3b10855 0x17d45bd47e38fc6 0x1f8e4d587e31366) (w 0x23fc1d883e51235 0x1f8c0e38b070856 0x21ec4ca842d068a 0x2d7e5be8b5e8fc7))) (q (q (w 0x253444f87e31341 0x2ecc1b747e3937e 0x26544d583b1085a 0x164556436f90f6) (w 0x2ab638189bc932b 0x246c1f289e711fd 0xf243f1894d06de 0x3361e580cd126a)) (q (w 0x314a1b7c34f18bd 0x27cc3d38477103a 0x2a6c3da43c98046 0x19c09081330f2a) (w 0x183c46184f7185a 0x316c61b8ca906b2 0x1d543528a770792 0x14c45fb80231142)))) (q (q (q (w 0x232c41f88d11082 0x5a460f8c33118a 0x1da446c836f0406 0x1e121b7c8df11c2) (w 0xbfc0ff82cf05a2 0xd641ef8c5b0842 0xe7c4618083049a 0x43c4508c2d038a)) (q (w 0xdbc07c810b01fe 0x238441f8c33118a 0x232217fc8df10fe 0x1d9c47082ff0ed6) (w 0x238217fc8d511c2 0x1cf217fc2ff0ea6 0x15bc312436f8a3e 0x33417f88c68793))) (q (q (w 0x25844368a1085ff 0x3e44f143cb9312 0x28423f1c39f0cae 0x278e477884311d2) (w 0x2a6e6038c3d1421 0x8dc3c587cb04d5 0x58415b82b90096 0x169c63f8a9b021e)) (q (w 0x1d1c35d86b90d52 0x10840ff8c430e8a 0xf8c1ae8b0318fa 0x92c14b8c92846f) (w 0x12dc11a82e304d6 0x1fc409081330c5a 0x161c0c08285073e 0x1aa43e587ff11e6))))) (q (q (q (q (w 0x1e8c35286bb0d72 0x7fc62187450f16 0x21bc210899b116a 0x103c3898b0318fa) (w 0x255443083e306ba 0xe2c11b898110c6 0x1f2e33b86528303 0x180c0c047f18c56)) (q (w 0x1c4c39f840f0ef6 0x50c37c87a090c7 0x202c40487830ffe 0x1c8438d84fb101a) (w 0x2df6158863e96f7 0x5a402c805d16f6 0x1ffa616cabd02c6 0x82c5c287c50df2))) (q (q (w 0x203407487829867 0x72455384fb18a7 0x1c6c0648c330396 0x59262dca8b0e42) (w 0xd7c5c281cb16fa 0x30b45becc5b069a 0x4840998845046a 0x213c49b893d01f2)) (q (w 0x18fa62dc9471152 0x31f61cf8c5f849a 0x1d0c2d385b718b6 0x316e1f789470d66) (w 0x1fd465fc44b0a61 0xd346178ca90f1e 0x169c2db8c2f96f6 0x213c49b893d0e86)))) (q (q (q (w 0x1640b18abd0c06 0x195a660c16900ba 0x2afe3528741157e 0x59427d805918a5) (w 0x30cc0e581c9154e 0x30ce390871b0192 0x1bdc15282dd0685 0x13cc28787190176)) (q (w 0x250c2fa856f0c46 0x71c0e58aa71276 0xd141a6835f170a 0x33042d385b71866) (w 0x8d43178abf0e86 0x3e40908133108a 0x316c31c8285073e 0x239c3bd88a90c06))) (q (q (w 0x24dc427893f10a2 0xfb4389873f127a 0x30f4616434387de 0x18f2616c7d718c6) (w 0x30b66168c538a52 0x316e27184e90e31 0x16b42d385b7185a 0x13ea616c6b30e86)) (q (w 0x1dc44d64cc19012 0x33163a185ad1987 0x1642254cc7985a 0x1f84664c1690a5a) (w 0x25844c487fd0fde 0x1aa435c8bc70dd6 0x332655e8cc88dd7 0x331c3a086eb1985))))))) (q (q (q (q (q (q (w 0x30f45be46eb985a 0x314c5bec7d7180e 0x16b42d385b718b6 0x314e1f786b30e86) (w 0x14ba628cc510895 0x314c66287410fc2 0x1fbc65f46eb8dd6 0x2af46318c2e98a7)) (q (w 0x5a402e805902c6 0x7540e783d2985f 0xac4157823c997f 0x1e8440484fb0e42) (w 0xb5c34a86f9197e 0x58c55e8c63185e 0x314a617c16900ba 0x2af46178c538ffa))) (q (q (w 0x3322617c16900b2 0x2dde61e8c1f16ee 0x3142662c4310a55 0x1ff41a68c590fde) (w 0x139c3054cc79422 0x307c6634cc989c6 0x33246628c070a5a 0x205409088a29997)) (q (w 0xe64144828504ea 0x1c82666c3b1190a 0x1d0a667c35f0192 0x334e2db8cd18d72) (w 0xfb41a18ccd0dd5 0x7bc665434387de 0x1bae6648be516ee 0x2dde1d08315084d)))) (q (q (q (w 0x30b43a185a716f9 0x334c49e89470d66 0x334c6168c2e96fb 0x1d0c2d38c5b187a) (w 0x30be6618946985b 0x1f8a661c63d128d 0x4cc4228ccb8c5e 0xa1466ac39f0242)) (q (w 0x216a66bc8e71152 0x336645c81210266 0x314e02c8c3d18a5 0x30bc66b8ccd185d) (w 0x1a9435d85b90b5a 0xd0c58187450e8e 0x39c20583d28687 0xac405781650fd6))) (q (q (w 0x1c8463486930882 0x30440f786090e32 0x218461082610c7a 0x2f944a0898112aa) (w 0xd343904c2f8fae 0x30440f786091422 0x1d0c2d885a3185e 0x26044aa886117ca)) (q (w 0x2662608c6b31282 0x25046088c2f8ee2 0x17b434f87649823 0x335e666899a98d3) (w 0xfbc1f689411822 0x2dde1d88b769823 0x3e40e288f301f2 0xfb41f788b51822))))) (q (q (q (q (w 0x1acc66b4c119282 0x30ba66bc7450d76 0x30443a38cd70b6a 0xbfc43183431282) (w 0x26dc3b689ac8687 0x18427f847e90c7 0x1e8400087ab1012 0x301c1e685310812)) (q (w 0x2aac23140018476 0x195c329872b0d02 0xe7c66c81330c5e 0x22e447b8c8f1362) (w 0x4cc665801a8e57 0x23f4142839f0242 0x218c395876d117e 0x1cae35286b10d5a))) (q (q (w 0x30464c3876d131d 0xd6c617c1ff0841 0x21a44ae8a1099af 0x21d44b48a1099b7) (w 0x304466b8cdb0eda 0x132c2d3872b188a 0x1d143a385b90b5a 0x330a395c3e31886)) (q (w 0x304607c852915be 0x16b4661c76d1289 0x337e4a5874319bb 0x4cc55f862f1089) (w 0xa141cf80f90242 0x182c0f7851699c3 0x202c40d84fd0c22 0x307c5f28ac50ffe)))) (q (q (q (w 0x102c61f83d29037 0x1e043ee87eb04a6 0x1a8a205c7a3015e 0x211437f82e30c6a) (w 0x2b160c5818717b2 0x1ffc030880b09f9 0x18440eb85ef02ce 0x3fc20581ef0c1a)) (q (w 0x14aa205c81b021e 0x184406582b90c76 0xc8c205805d0402 0x26c0bd8ac50176) (w 0x7140df808f012a 0x24f44a5881b01f2 0x214449f884f126e 0x1ab435f8cc30d4a))) (q (q (w 0x337c3a08ce1128e 0xfb41f788e71152 0x33743a3440b9296 0x102e395894b0816) (w 0x16b43b8876f1361 0x2afa562c7430e57 0x2ddc0e24cc38c5e 0x3e445f88fd16ef)) (q (w 0x33761f783ed0ede 0x1b1466fc4a9104d 0x1d0466e852e99c7 0x1cac3a34ac5958a) (w 0x2662205c40b158a 0x50460a472b8eda 0x4840998163106a 0xd141cf831b01f2)))))) (q (q (q (q (q (w 0x16d410188b50842 0x266c142876d1332 0x1d1c35886ad11e6 0x25041f187450d4a) (w 0x201c2d1872a958b 0x1d1c3c884cb158a 0x310c6228cd70e8a 0x2554430894107c6)) (q (w 0x102c4cf876f1302 0x240a1a1c2ff0686 0x240a205c3e307d2 0x1cae2058a71046e) (w 0x16b4562c7711225 0x1aa466ec743182b 0x1caa672c3e90e56 0x112a66ec3e919ba))) (q (q (w 0x331c3f781ef178e 0x1c243b24cc78ffa 0x163c5ed85ed19cf 0x14ac48b8cc70b0e) (w 0x43c4858905108e 0x26c0bd8c310dd6 0x3e40e281bf0106 0x51c0b340838dd6)) (q (w 0x1d040418ac49863 0x22946728cdd0d66 0xfb41f483ef11c6 0x1d1a041c72b19a6) (w 0x1cac0418a71182a 0x1f741b188028107 0x2b163d180af0f02 0xfa4205876f1231)))) (q (q (q (w 0x1db44894c158106 0x29c43a389190b5a 0x1e02041c083182a 0xe3c3d18c1584a2) (w 0x4341ad834b188a 0x80c1c8842101fa 0x33763548744998f 0x1db44cf4ce587d2)) (q (w 0x2184663899919ca 0x331e1f4898112aa 0x250466e876f133d 0x3052663c3e9198e) (w 0xe3c3d180fd021a 0x310c6228cd7161e 0xb62672c94107d2 0x162c1e883cf065a))) (q (q (w 0x1c3c187d91002 0x3f408682510996 0x2c3c1c78b170e8a 0x331c16cc3e907ca) (w 0x21844aa8981121e 0x20e17f83430106 0xb7444a81570175 0x18bc14b83af0496)) (q (w 0x2f40608a15056e 0x102414287a3073e 0x108420d88811132 0xd7435d86b30ffe) (w 0x20dc44488390d52 0x132c6218891111e 0x16e443e85a70e8a 0xcb644383e30e8e))))) (q (q (q (q (w 0xcb41a1c76d1139 0xf8c3a385ad112e 0x1aa41a1432d910e 0x169c3c78897100e) (w 0x45412885ad0996 0x29e458b8745020a 0xf8c1968883161e 0x223c41b8889110e)) (q (w 0x16b43b88896865b 0xe7a1f2c7430687 0x14b23ecc62f142a 0x195c21e839f01f2) (w 0x1acc44c82850fb2 0x21f41f286a50e82 0xf961f683ef1102 0x2e5c1f283430e8d))) (q (q (w 0x111c130864287cb 0x331e1428398972f 0xcb2674c8991102 0xd0c58b43e587ca) (w 0x224c19683e51106 0x14c2041c2ff0106 0x1be43c8432d887e 0x202c40881ed0ffe)) (q (w 0xcb45bd84fb02c6 0x2a2c38d87210476 0x201a196c7d706ba 0x3fc294878f14ea) (w 0x1c6c54587d7065a 0x1534596432d86ba 0x19dc633846f0c46 0x19cc125866d05ba)))) (q (q (q (w 0x24c43178285054e 0xe7c09081331242 0x2134196892f050a 0x249448f884b124e) (w 0x1bdc39084f30c06 0x221448e835d0e36 0x1dec3a18cd30b4e 0xfec453873f0e26)) (q (w 0xcb648e83f911ca 0x1d121a1c3351421 0xa9c336432d865a 0x63c5e043e58c66) (w 0x6fc04a809b1242 0x2046493877f038a 0x71253ac67b07c9 0x2dee3bf8921012a))) (q (q (w 0x33ae2d6876d1259 0x24a419689330e86 0x1dfa196c08305fe 0xa141cf80f91986) (w 0x23941fd88a71987 0x1d92676c91d07f2 0x2f042c785ed0dfe 0x249c3c788070b0e)) (q (w 0x33be492891f1096 0x24b43b282031611 0x61c59d87010eda 0x33bc11a881116f6) (w 0x24a408780ff123a 0x26c0df817b011e 0x24cc29780f9038a 0x24bc35986ad0d7e)))))))) (q (q (q (q (q (q (q (w 0x1d0445388e519da 0x24a417f83fb07f2 0xcb4041891d110a 0x24cc67587469613) (w 0x332c3bf4cf18d66 0x7d414288a7073e 0xd7435d842111ca 0x1a9448e88851266)) (q (w 0x1d1c675892899e7 0x2c24678892f19e6 0xcb4041892905fe 0x2c263b8892c865b) (w 0x14ba675c7430b5a 0x24bc472828515aa 0x2b563a086b30d76 0x2b54678c76f1265))) (q (q (w 0x16e46664ad599d6 0x1d1c35d86b3125e 0xcb46788ad519d6 0xcb6041892905fe) (w 0x2c2256ac3f514e1 0x221456a891d1732 0x20c494832d1202 0x17d41e4408385fe)) (q (w 0x72c553893b1286 0x8d4619834d170a 0xe7c0908133108a 0x2df46168285199e) (w 0x22a44278937127a 0x30442d6894507de 0x16dc1f688e70b4e 0xcb63a283e30e86)))) (q (q (q (w 0x17e45ec809b179d 0x11a42b343c98be6 0x2a9c23f851f0282 0x160449d8bd900c2) (w 0x1894279850d0a0e 0x319a1e4c3c90c4e 0xda63138b6106d2 0x251c142862d0cad)) (q (w 0x184240843d087e 0xda4279850d1276 0x214449f83c90d9e 0x3044196894b06d3) (w 0x16b447388a9128a 0x1d0c1f183ed07de 0xcb617f80830e8a 0x1a942dc8cd51151))) (q (q (w 0x239c3598947050a 0xf261c582370d76 0x1d1c1f78ce11151 0x1aec4a388e70792) (w 0x8de1c582370d66 0x323c1cf8ccb19b1 0x261c66d86ad135a 0x169c2d685b90d4a)) (q (w 0x5ec1e843c98b6e 0x3e456f88bb037e 0x129434886ad0002 0x16dc2d685b90e82) (w 0x143463c898490a3 0x24fe298843f12e2 0x1fb2584c7030809 0xe7c09081331996))))) (q (q (q (q (w 0x22c449f83cb050a 0x24fe3528a9b131e 0x28425becc890c85 0xf2a608c83b1156) (w 0x3e42948adf16fa 0x16e411b8851127e 0x31141e485b70b4e 0xf263a08cd71886)) (q (w 0x407f818307a1 0x1a4435687c10003 0x23bc42189e30f4e 0x169c2d685b90e82) (w 0x310c62283c90b6e 0x60e3a0823719ae 0x251c1e4c24d0c85 0x3e42948adf073e))) (q (q (w 0x22a44a288e706d2 0x8dc04181831296 0xbfc2d685b9065a 0x1a0423c89708307) (w 0x18bc32b8653087a 0x1f0627284e304ea 0x214609081330fd9 0xa241598c610fd9)) (q (w 0x21440df839f049a 0x2a6c4c788b10f82 0x12c61147c198f6 0xf2c3e08420927f) (w 0x335c6218c4506a2 0x5a455e8c528f83 0x43c1278782985b 0x82c1a38c2d01fe)))) (q (q (q (w 0x1f1c3cf88010f22 0x7241e74347900e 0xf3e61681cd0393 0xb441e881d10799) (w 0xf3c07f810f0f06 0x32c43c742d19002 0x200c15c82f504b2 0xb441a3805d06a6)) (q (w 0x24f449b884f100e 0x60c36086b10f82 0x16e42d685a70b6e 0xcb411b86a50e82) (w 0xb5411e418385fe 0x43c3c182530532 0xb56662852f01fe 0x331440d83691289))) (q (q (w 0x21121b4c94b127a 0x94c61f823d18c2 0x6fc3c18095046a 0xda407c80ff038a) (w 0x239c42783631516 0x24f440387df1002 0x31c15c4369998a 0x17429681690c76)) (q (w 0x200c0638c30879b 0xf3407f810f0f06 0xb541b480a100ba 0x24f466288010f6e) (w 0x1bfc3ad40a1909e 0x2f642c782d58bda 0x7140df809b02f6 0x2842c3852f01f2)))))) (q (q (q (q (q (w 0x33844a386ad0d7e 0xfbc4a588a911ce 0x60c3a383e307da 0xbfc041832d046e) (w 0x60e1a68cb28143 0x2af211bcccd1175 0x82c2258aa70396 0x1ff461687c50fde)) (q (w 0x592196cc3d0ffe 0xcb402c820b0396 0x30f43ff87c5185a 0xa1432b432d8a62) (w 0xf361f789f686d3 0x82e053820b18c5 0xf3e199832b0565 0xbd412c8cad0f05))) (q (q (w 0x17440182b902ca 0x2004616832d018e 0xd1a063cc3d180e 0x1ffc3e2820b05a2) (w 0x1741a988128417 0x27e400820b013e 0x2860418c8b0141 0x6061f18c9b0301)) (q (w 0x26644cb8b091339 0x1ab450885a30417 0x21844c084cb12aa 0x5a40308c6c84b3) (w 0x82c4c088610406 0x267c66b8c451886 0x82c07c8ade8417 0x132c47986c5094e)))) (q (q (q (w 0x335c62180af104e 0x250462288611302 0x48441a420b9336 0xbd415c42d18266) (w 0x3a41e8815f05eb 0x93e127878081d3 0x3a41e8816105e9 0x21bc2c58995049e)) (q (w 0x1ac41a88a110842 0x1e8c4aa82590416 0x1e6c3a287470996 0x260466b8c430f42) (w 0xf8c4cf8c4510c2 0xbfc4a081811282 0x23ca050c0a10106 0x282074c6b113ce))) (q (q (w 0x1f8a050c0831916 0x226444082850fb2 0xf8c58186bb0303 0x82e352887d110e) (w 0x224c35686b10301 0x72420e41818d4a 0x55c51a41c98812 0x20e41d78895080a)) (q (w 0x30415b82971122 0x284405e835b0842 0x222444b8c43106e 0x22740c081c9111e) (w 0xf3443e87450416 0x1d1c2db85a70b5a 0x306449888707c6 0x6061a2837716bd))))) (q (q (q (q (w 0x1832105c7bd1041 0x3020e5c1cb03ae 0xbfc04180a11916 0x1a4435680008143) (w 0x31143d18a110f7e 0x169c2db8cd71886 0x241448589030b5a 0xf343a38745108e)) (q (w 0x6205872b14e2 0x25544c08ce5121d 0xaca000c00110c2 0x1f2414b80c184d6) (w 0x8d4317877d0496 0xc2c18a8187107a 0x2542168345160e 0x3fc08781c5037e))) (q (q (w 0x1acc48a86eb01f2 0x238c2d687430d52 0x24344248905108e 0x6044e5424f99a6) (w 0x238c12789130303 0x2294486884907da 0x2462127c3cd07d2 0xfa4471824f13ce)) (q (w 0x20c050800107da 0x604471424f85fe 0x243442487450d76 0x16b448983cd114a) (w 0x27a0c0ca710e8e 0x1ac406380ff021e 0x16b43a283cd0d82 0x27e3a385b70b4e)))) (q (q (q (w 0x246404f877911c5 0x242c2d689130302 0x93c5388747120a 0x20c0508001081e) (w 0x337416c409f85fe 0x26044aa886107d2 0xb640748744818f 0x243c1f480c7133e)) (q (w 0x27c43089551302 0x28417f80830002 0x1aa4584889c8003 0x225c40088951136) (w 0x16b42d385b70f06 0x1d14082811504a2 0xfa4587838f162e 0x222441b888f1106))) (q (q (w 0xbfc05080011126 0x33b449740018106 0x17d4495409f8d66 0x16b44968627125a) (w 0x13cc04182ff0e86 0x24a448e835d0e42 0xbfc494809f0002 0x8d4677409f8002)) (q (w 0x2dfc38087348143 0x20445bd81871676 0x26c047817b0142 0x3fc08781c5037e) (w 0x24bc356852f01f2 0x13cc26186a519da 0x80c2d686110e86 0x229c4428927109a))))))) (q (q (q (q (q (w 0x24741fc88e507f6 0x56415283ae8143 0x21342fa85f918ce 0x31e3af8015124e) (w 0x9c449486db1995 0x204437f875c81d3 0x44538083018e 0x2b7c074877e818f)) (q (w 0x406388e481d3 0x24a404180a1125a 0xbfc48e83f907f6 0x27e000809f1266) (w 0x27a050c08f0389 0x24ba04fc0831916 0x1aa4356893301d2 0x8d464980c081d3))) (q (q (w 0x2b7c508877f0662 0x108420d892f03da 0x31c499835d1606 0xbcc07487fd0f92) (w 0xe2c492891f1096 0x169c3a2891d19ae 0x24b42dc88a70b6e 0x221404f87470b5a)) (q (w 0x30600082ff1252 0xadc0308c510a61 0x1fbc5088c7b0662 0x108420d87fd03da) (w 0x23941a886b10d82 0x249448f884b0182 0x169c3a2891d19ae 0x221404f87470b6e)))) (q (q (q (w 0x27e000892905fe 0x27a060c37713dd 0x24b204fc0831916 0xddc4998b9916be) (w 0x239409f834506f2 0x2474493884d07fe 0x2404538888515aa 0x44948885013e)) (q (w 0x1fc2000c2ff0106 0x12fc27e4083850a 0x80c2d686110a56 0x31e31589e0813f) (w 0x268a074c46d165d 0x1cf20c0c97708da 0xd744ff424f8a46 0x9ae090839e84b3))) (q (q (w 0xb660aa85211461 0xbd64518bd51029 0x1d12185c0f91621 0x18bc4f0432d8d76) (w 0xd4e3608c00868f 0x2c52202c5ad0e8d 0x17d44fc458b8d66 0x11243d787948d8b)) (q (w 0x1c0627987328dd7 0x2a1a357c6af1801 0xee41d383a90552 0x16408381688e57) (w 0x150c01f84648ef3 0x58c59b860c8f7b 0x1f1e01e813c8f83 0xbb21b6c38106d9))))) (q (q (q (w 0x2da442b47c9848a 0xcf43e447d99726 0xfd41f189008f93 0x1f8e0f8841c8fbf) (w 0x20462a3864f0ea9 0x19ba409c5d91781 0x1b8c5e0481b8c56 0x12da41cc9270da2)) (q (w 0x2f8a437c273050e 0x1b5c3a8489186ba 0x249c2e38812921b 0x272e1d98ab09027) (w 0x1d443a986d51025 0x27860888c949027 0x107a4ffc35517c5 0x171c3a94a358406))) (w 0x150f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66498742336053757865033769),(3,14942159955973048942596),(7,1053962173398220933),(11,1053962173398220947),(12,1053962173398220963),(13,1080952980809744496),(49,9740061028098951421956),(50,9740205143287027277828),(51,9740205152083120300036),(62,756688309946753156),(63,900803498022609028),(64,900812294652502148),(65,8707903660212402692269),(79,6815199145690284607920472865316880),(80,8117346603139205333137),(87,14942214005766452543494),(96,8707732492637753811089),(99,8892375605650516254893),(102,544757697216952384430357315625),(116,8892375605650315206857),(140,1703885825068828578298268649308164),(159,435807185773713844138603446325),(162,864785694038827049),(163,152834129715218),(164,1085473625417842848),(172,963857191877664914),(192,1040454672580345928),(193,508966138701799465),(203,8080516166485946712196),(220,995364242830393397),(228,35738154917919),(229,53332488216599),(249,184663529318678545),(253,436899746758762513),(259,1582186419313723367543556622385158),(261,2875671),(279,1008911880453062808),(281,15973703867),(283,7121258449753059196956),(285,292756517445337105),(295,15168397459),(300,4169256927622238281753),(308,11419197076555677939049360733958707010131013451780),(309,99516809453715),(320,8560320698775009304709),(326,1026919682631073957),(328,8855464037671833509925),(330,1139531116543770772),(333,161631296610338),(341,1035923583082487970),(351,68010268698602296885641361),(360,7822234727856383107156),(362,140753663516767),(364,1040450275608436883),(365,283744370790965268),(378,55617266198335830102474780),(383,66498742336053757865033852),(385,436883800551792660),(389,81922005672021),(393,1949791),(406,68727060529197),(413,13221199957),(417,18445188599786478742658567536663199750),(419,8892375604547783336099),(425,68726255099945),(436,8707894651363544965293),(438,8892258482369363951750),(439,15168397527),(466,1507463),(481,7600927850414539522182),(484,11073790020),(485,564532698138107373520033136656),(486,68725181472797),(487,61026049794084),(490,207),(498,130857454854307),(514,68725986992188),(517,864790092890742843),(529,8670987623278172209315),(538,887298196832829572),(539,109412279795844),(540,950348591616016516),(541,1022406185653944452),(544,1260143204043290272890768723106387507726565380),(548,11953868503918762827780),(549,11953940561512800755716),(550,11953940565911115702276),(561,954875284611965060),(562,1026932878649892996),(563,1026937276696404100),(565,2670663),(567,117661167575174),(568,126457260597382),(569,126458200121478),(596,14942340130748496445506),(597,50583239565337),(598,923326993851793540),(601,8523395679932774949014),(602,986377388634980484),(603,1058434982672908420),(605,128657491853447),(614,1062975419295498403),(629,1080978823225868432),(630,89070240825351),(631,53331616079897),(632,1076457628526428294),(637,12396644407632368042000),(638,12396716465226405969936),(639,12396716473473078755344),(640,77379554481080115515695264),(650,1008921229187940496),(651,192420910940190),(658,981902380739747986),(665,436895897662758932),(709,563012082606809147),(735,1053962173800874068),(754,1135030266232471708),(757,8892393618949312979145),(760,201218077835310),(768,1008928926708973726),(795,1053968771944571042),(855,58830650449961),(858,973055026759360682935169073188),(866,1013428677844312262),(885,9777152703221035737092),(888,5192893615759615162255549444726960),(893,1044941228167471240),(896,8892402629997260832849),(904,1080995317913796782),(917,8523323609690192085126),(944,123708011380760),(956,184665178854596613),(958,14351864145614343290884),(959,6863004036023486423098),(960,14499438098204019703812),(961,14647012050793696116740),(962,3407558715987607596069618431606788),(963,14794586003383372529668),(964,14794766178158820032578),(965,14610172612439680614406),(966,3318039),(967,15089733908562725355524),(968,15089787958356128956422),(971,3252489),(972,3350793),(974,3219725),(975,3350797),(976,14351918195407746891782),(977,14462598659850004201478),(978,3187055),(979,14794640053176776130566),(980,3219733),(981,319780864324141062),(982,23576378033472625478598662),(983,3219781),(985,3186967),(986,89070240841860),(987,3252503),(989,990912329042010260),(990,564567156804165031984178462917),(991,3219739),(992,534855084482157975776111304724),(995,7822162666963474751634),(996,128654404575399),(997,8707903660214080577700),(1000,3252519),(1002,3350823),(1003,59380406231075),(1004,9298001281398225272956),(1007,837768495126552637),(1008,12953493525),(1009,436884902144081951),(1014,89070240825423),(1016,1062976521022021796),(1017,3252549),(1020,3252551),(1022,14352044320389790793794),(1023,14499618272979467206722),(1024,14610298737421724516418),(1025,26391030816776),(1026,3318097),(1027,15053020595190753755202),(1031,900808995714924616),(1032,76473007690320084378886292),(1033,9445872493555487187002),(1034,774708206148550700),(1036,105785178617339358728527902),(1037,1044962122512515238),(1039,756693807639068712),(1044,1026909785281298532),(1045,729668911339962396),(1048,126454710026372),(1049,117658617004164),(1050,954852191243370580),(1052,9335119980317432561722),(1054,810737003167514676),(1058,864780198695960640),(1064,815240603533221967),(1066,729666712316706840),(1067,1134996176338190460),(1069,1008895386771816544),(1071,7859015605118302519324),(1073,1157550456076796000),(1075,544758000333823975430472908932),(1079,8671001134076987064454),(1083,65894279507321682803384404),(1093,8412471988114417819676),(1096,4169292959168036372505),(1110,510089633756252594936701231238),(1126,62870636635070970534658181),(1129,1053962173263708200),(1141,986391133604069508),(1155,1067470223769706644),(1158,140754468872421),(1168,837758600931737658),(1180,14698373277),(1183,2877899262524307783696),(1192,15772459218),(1193,8043708269823339634835),(1195,7600927848214912245894),(1197,129758144553130),(1199,1393950400650569263106893410370587686361759750),(1201,37782510824074424436867092),(1203,1058473471284887750),(1205,837764099160416317),(1207,70126147164364328548991108),(1217,1135035763589218428),(1221,9335119983066211024996),(1224,1080992568060772464),(1226,216197523877076997),(1248,508942496182009901),(1249,8449599696438547857609),(1250,508960089374457885),(1251,52594619603403980974112900),(1252,55531511914569),(1253,12148088995),(1254,8301962670360853979270),(1255,1153060608667295957),(1256,2150158270771006118228631549427716),(1257,508966136890007597),(1258,999919528229519510),(1259,1053968771944571045),(1260,1026915284316102803),(1261,436884902144081945),(1262,71335257271255916770336908),(1263,55529364168745),(1264,454910295165706265),(1265,425883413369146834369548369936),(1266,8301962680807086891142),(1267,1153054008711422112),(1268,55529364168749),(1269,32988905971753),(1270,563003286043754525),(1271,8707655931444088512657),(1272,117110136406173),(1273,193140408490553001469529890820),(1274,8301962670360853946502),(1275,68725181480989),(1276,999917878962200774),(1277,8707921645471974850723),(1278,139104060350621),(1279,4169292948172920094745),(1280,1071983720276500646),(1281,15168348307),(1282,436900846606229533),(1283,117110337872019),(1284,972895731307823254),(1285,140754468642973),(1286,8302007727800892760212),(1287,972894631594459205),(1288,2150158270771006118235229424582662),(1289,1004422574141300882),(1290,6678451024144356253720),(1291,959351393092796563),(1292,567045152502920110435027959940),(1293,8412530542063915925548),(1294,140754468774061),(1295,101167217713299),(1296,959366236768223379),(1297,140754468872365),(1298,101167217844387),(1299,130857454854279),(1300,9335110950025413558412),(1301,101166412488854),(1302,8560320698775009566884),(1303,127008492806294),(1304,8523368657784919367830),(1305,17181843687),(1306,436884902143983641),(1307,140754468577477),(1308,101167217877155),(1309,110514274631720),(1310,9335097462319832473764),(1311,9335097462319832539309),(1312,99517413482644),(1313,1062977070912282820),(1314,1135001668459929653),(1315,9297843596031196307480),(1316,927834442239705222),(1317,837764093053476917),(1318,68009493651589786521206920),(1319,9335025397028340605076),(1320,9335025397028340605081),(1321,102815948365978),(1322,14429913235),(1323,17181712599),(1324,16980386007),(1325,1031425481885687956),(1326,9298167914030587977789),(1327,9297996750854388424749),(1328,999917878962077849),(1329,1062977070777532579),(1330,8523395679382683590806),(1331,16980476097),(1332,8707908163813708046537),(1333,12550791341),(1334,12550660253),(1335,7600900826616946622598),(1336,46733271146521),(1337,40136872591377),(1338,1085498367583789219),(1339,508966138030858257),(1340,35738087759908),(1341,8523368657784919367833),(1342,8523368657785120694425),(1343,508960088569258013),(1344,1085495069049110697),(1345,7969952822025031721093),(1346,1085496718383685828),(1347,140754468692181),(1348,77380587593335932066791632),(1349,454889953395154949),(1350,1040457422299799716),(1351,1040457422434017446),(1352,9999654948),(1353,12349333657),(1354,995382389537726610),(1355,121506639339669),(1356,16175186145),(1357,17614096571487847502423012084151386128),(1358,118209849376921),(1359,508960089106333704),(1360,508966136889843753),(1361,83015275585556),(1362,8560320698774203957381),(1363,328785314464317460),(1364,119859250946199),(1365,8707786537483153735837),(1366,138554640294012),(1367,8707894651364686012580),(1368,12349415587),(1369,1153060607593390253),(1370,1040449723771986073),(1371,46733808017433),(1372,8117490725474308169876),(1373,8707903660214080315556),(1374,328785314934104084),(1375,567044848352607458511412502548),(1376,3578997135614385790996),(1377,14429913241),(1378,10231381280224242745922140287371230975885530152964),(1379,3726679198787327729684),(1380,436884899660742676),(1381,91812442480676),(1382,486444290798067748),(1383,972895731106496665),(1384,292768064599203865),(1385,118209849376915),(1386,562996687028002841),(1387,508960090381426720),(1388,3579051196402905620505),(1389,8892393620049026105508),(1390,8707894651364148805773),(1391,125906229502100),(1392,12148121769),(1393,15369412777),(1394,15905628196),(1395,53332018438164),(1396,12953493668),(1397,436884902009765917),(1398,15503655081),(1399,9334975835989278490781),(1400,1947311891813782304172406491709446),(1401,2271830445472209030955562512285702),(1402,88515048603696),(1403,8707786535833684967581),(1404,117110337872029),(1405,13221273636),(1406,292766964148150304),(1407,2097247),(1408,508942496047669280),(1409,68727060865084),(1410,436899746758762521),(1411,7600927850414807957638),(1413,91812442480648),(1414,12348350487),(1416,68725986992148),(1417,382835107532316680),(1418,68726725025851),(1420,8301994210404001357972),(1421,990910129817329812),(1422,4787228088294237820824163638861981),(1423,16980344941),(1424,1228839),(1425,3726571094802407170073),(1426,68725986787357),(1427,67707963425188350933532820),(1428,626465367583514641421160349844),(1429,1153027619828375721),(1430,15503868067),(1431,1085495069049110726),(1432,8117346601489669456017),(1433,8338770589565932830883),(1434,131403183644834),(1436,140752589430937),(1438,1085495069049135302),(1439,127005942423702),(1440,75319298277412),(1441,68723033874473),(1442,508966138030923824),(1443,9298217482222181187788),(1444,68726255165485),(1445,46732801245209),(1446,1080989263283986477),(1447,14429986969),(1448,105564458917952),(1449,105563384447016),(1450,1026913077574344741),(1451,968368488152825900),(1452,1228935),(1453,6789122479188067115144),(1454,8560262142083443769353),(1456,9445818462456063066285),(1457,9445818460257040015536),(1458,15772115117),(1459,14832853179),(1460,12550774947),(1461,17181843631),(1462,9298226489421435977940),(1463,1026915276597567525),(1464,102816082665626),(1465,436884902144073757),(1466,534838459649448171789720297508),(1467,66498041337263707544330388),(1468,71334777610872354512281755),(1470,99515735253060),(1471,8892258482369632387206),(1472,68725181423645),(1473,17181794535),(1474,1947304459941199242945950717706246),(1475,122053374869584),(1476,8892393620598915866800),(1477,896278454763855880),(1478,837755300986986549),(1479,59243896047190635223023749),(1480,1818735),(1481,12550643859),(1482,121504423960629),(1483,55531041792005),(1485,563003285439946777),(1486,122053374640176),(1487,12349464745),(1488,135),(1489,8412471985915394564120),(1490,8781695141208057897161),(1491,927842689986314384),(1492,15503966383),(1493,4169401049959085973529),(1494,995408229403304106),(1495,17181679835),(1496,12953264278),(1497,14429913247),(1498,71636418769958504596865160),(1499,563003285439995957),(1500,1040453574210543766),(1501,127008694263961),(1502,8634058124478226071580),(1503,1031417784297619619),(1504,8634058124478226317370),(1505,68723033743380),(1506,130299711848496),(1507,34155733455309677091094553),(1508,1022439175701061830),(1509,71939646596774211337511113),(1510,8634058124478226202668),(1511,544759510605740353169678114956),(1512,579423041738508407597786382468),(1513,153825244086824920865670534109678828388358),(1514,101167217746067),(1515,77682044239940401315233942),(1516,1053962173263904832),(1517,1053962173263806516),(1518,9335119983066950090864),(1519,76473302901278404743397420),(1520,184668477859241989),(1521,328789163828871193),(1522,436871705521192977),(1523,1153060609002799277),(1524,14094213283),(1525,55531042054180),(1526,91811972677640),(1527,109406776270916),(1528,70126220964796988389924912),(1529,123314344747336099095494722),(1530,4169419077551936348201),(1531,53332018438169),(1532,508967237542551600),(1533,101167217877125),(1534,1008892082800304153),(1535,6789216997048699789320),(1536,59380406263849),(1537,9335119980317432512564),(1538,2271892346101135253292025345753104),(1539,1677885447),(1540,1359895),(1541,319511),(1542,2097263),(1543,139103993372892),(1544,3164318368661698062457567396986896),(1545,1080969475564830879),(1546,973040820109872077192202076164),(1547,8412490009117514285197),(1548,8707903660214080610505),(1549,8707854109071897624645),(1550,508967238213869616),(1551,53332421550100),(1552,62129588445220),(1553,23575750758599129364037638),(1554,831929559901816484800003047440),(1555,9297933700459605139497),(1556,980482667290292936154852999234),(1557,828761848849531013),(1559,292766964349345809),(1562,52232909922324),(1563,427877700808679444),(1564,292768063391211537),(1565,139103590645933),(1566,5704802324),(1568,141304223629376),(1569,292766965087723561),(1570,292766965087592473),(1571,1507351),(1572,101157217443860),(1573,5704884244),(1574,508960090515742797),(1575,141304223359040),(1576,802215371406646180177395392537),(1578,12953493670),(1579,34155733401252738070028296),(1580,4169401049957542469657),(1581,7584186447),(1582,6510207008),(1583,11073847397),(1585,2147688455),(1586,481919248948813850),(1588,15771983967),(1589,4169419062158102487081),(1591,328785315336847385),(1592,184665178586120197),(1593,508942496181854240),(1594,46734680629268),(1595,1139541009463378020),(1598,99515735310437),(1599,7583948848),(1600,141304223629408),(1601,436899747496984607),(1602,12953493652),(1603,831929559901807477600748306448),(1604,12147916837),(1605,140750441848992),(1606,19647332181198188591652885),(1607,8264956587270854148140),(1608,91820294275113),(1609,26391030841349),(1610,55528894308372),(1611,9335119974267567374380),(1612,436884902009765913),(1613,4169401045560368373785),(1614,9335119948974236925996),(1615,9335119953372283437108),(1616,9335119983066211524720),(1617,76473302901278406085574720),(1618,1153060609002873052),(1619,62129185333289),(1620,382823562593116179),(1621,10846901713414849314824),(1623,26391030718472),(1626,436865108451442708),(1627,216195324249841672),(1628,7383104138712895625479751568236588),(1629,495471731542720846064767895310596456087587),(1630,980472087565787576298069237766),(1631,32438411845655),(1632,14315105791298161410064),(1633,38052924355716082128416972541862060090),(1634,6174711875),(1635,125906430894253),(1636,6510313551),(1640,68727060791373),(1641,68727060734029),(1643,292766963879583761),(1644,8264956585624875040796),(1646,68727060914236),(1647,13466600604851732316226),(1649,2271899778577775274351287710793772),(1651,15772475614),(1652,6789217054227264012312)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2369356,get4 s2369356 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2369356 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c6a584c1df0c01 0x1042314b0f8d6e 0x2cde0848ac0962f 0x1cf259dc4f917a5) (w 0xd141614b5f8c62 0x15c23f42c380ae 0x2e6628c854096f7 0x24ba5e9c6a71851)) (q (w 0x1942614c90104be 0x177458f4b17962e 0x30c627b860e985b 0x10a2619c43f156d) (w 0xa9c1d74c3f960e 0x31861fc841a98a7 0x2482567c73b159d 0x14644e14c678506))) (q (q (w 0x31e60fb89ec98db 0xc8418c869b05e1 0x1d1263dc279012a 0x97c159495f92be) (w 0x1eb2658c35d195b 0x108420d833103da 0x30fa659c2b719ae 0x7741d44c3f841e)) (q (w 0x33361a087629997 0x1e8c3c080fd0721 0x33562cf8542999f 0x4241ca4cdb81f2) (w 0xd6c102842099c3 0x132c2d1880099cb 0x1d1a675c7470e8a 0x4ac2a44ced8b46)))) (q (q (q (w 0x3fc087878099df 0x33ce359863c99e3 0x33d649786b30e35 0x283267bc0f902d1) (w 0x94c4e84cf9826e 0x16b43064cfb8d5a 0x2f5a67fc20319fb 0x93432a4bd788da)) (q (w 0xe4466d87469a03 0x1e2440e851699b7 0x1ac635887448f13 0x24c2681c3750e61) (w 0x62c2ce4d058e06 0x17d43b6875a9a0f 0x2cf633a8b3c9a13 0x24c2685c0230899))) (q (q (w 0x343610f80bb0e1e 0x249c4268b07085a 0x34463a989349a1f 0x249c426820f1a19) (w 0x2c1c2ff892a9a1b 0x23946868d13885a 0x249c42683ff171a 0x24ba686c75d0ebe)) (q (w 0x95c12f88e5143a 0x10a466584f09a2b 0x343449a4d178856 0x345c1d889011a2a) (w 0x2392686c84d0eba 0x24041ff8b8d1a1e 0x77c4268d170762 0x343e2ef8bc0971b))))) (q (q (q (q (w 0x2ec3868d11175e 0x21343ae8927043e 0x1c3649a875f03be 0x23944098b4b1251) (w 0x221438688a707fa 0x24d41d889010772 0xedc4638d0d171a 0x1d743af884d1a2e)) (q (w 0x1c34689875e8e1b 0x272386c927109a 0x204e0df81bd09ba 0x343a426c20f0175) (w 0x19b25c6c9270b96 0x2e92686c6fd0c62 0x2132687c6fd0c62 0x1c0c684484d843e))) (q (q (w 0x177c36e87549a23 0x31e33a80c69a27 0x290a68ac25f0c89 0x9543c14d198cea) (w 0x40608083909a37 0x11ea68ec7671465 0xeec54e447b88d6 0x221449582a31a3f)) (q (w 0x348e1f983909a43 0xa8c692c3bb074d 0x348c0848d209a4f 0x348612f88c71262) (w 0x183406581d90f15 0xe3a691c3290c22 0xe52690cd2107e6 0x11221cac54301f2)))) (q (q (q (w 0x34a6321863f0992 0x1b12695c1d90c1d 0x1acc31f46c588da 0x1df43f784489a5b) (w 0x34c657d85409a5f 0xee41d481511255 0x231a699cd21123a 0x34cc4428109192a)) (q (w 0x1dde3bb87529a6b 0xe422d4c5a90e8d 0x34e62008d378212 0x34ce69c8d331109) (w 0x2ad64988ab51255 0x28260a8856d1411 0xedc55a8d371109 0x2ad669a8d21123a))) (q (q (w 0x34cc49a876b0e19 0x348448e83fd11ca 0xffc581470d956a 0x34863568744956b) (w 0x34ce12f80fd0725 0x34cc1c9802d1a5d 0x5c007813a9a67 0x34ee1df8a1e9a6b)) (q (w 0x2b7269ec2750731 0x11b43384add89be 0xd7420d4d3f8cfe 0x2ef26a1c3f51a83) (w 0xfcc4a648b39166 0x4244494bbd8802 0xa9c1d54d458226 0x35262f9875e9a8f)))))) (q (q (q (q (q (w 0x16e086805b02d1 0x2af26a5c1e102b1 0x1c5434a4d4d8406 0x16340c246959676) (w 0x13c02982ca830b 0x150409284348597 0x11b424b4d4f8a86 0x354e42684269aa3)) (q (w 0x35564a4835911f5 0x355e4a0835911e5 0x35664a1835911e9 0x22ea6adc59f0ea5) (w 0x1d226aec8290242 0x4cc4224d5f8b72 0x358e0a983a89ac3 0xdf405d81e107b1))) (q (q (w 0xea41d382a11aa6 0x352e0788d4a86fb 0x151a6a9c37313dd 0x151a6b2c51d01d6) (w 0x359e14081350e76 0xe726b4c69d0e79 0xfbc4544d6b849a 0x150c26a84649adb)) (q (w 0x17240074d6f8a8a 0x359c3168d718bb6 0x10e26b3c28108c2 0xe746b9c26f04fa) (w 0x149439e4d758a3a 0x22ec0998d5c9aef 0x220c1fa88869abb 0xfc2314d79913e)))) (q (q (q (w 0x33ae6908cea9af7 0x159a6bec18d0385 0x19b22b3c52102aa 0x2b1a6bfc633053e) (w 0x177c3ab4ac78216 0xfc075843a9b03 0x1bea6c1c5410a86 0x11ba03fc0b500fe)) (q (w 0xcc162446f80aa 0x1bec150836b00fe 0xb1621e847880ff 0x206a1b5c6d10ea1) (w 0x2c47546fb8cf2 0x154c249481b802a 0x6bc0cc48eb8aba 0xc441ec80df09c2))) (q (q (w 0x2c02080330612 0x1b543ab4d85811a 0x13ae26784ea9b0f 0x190a34ac7170d29) (w 0x1d426c4c44304ca 0x35c03e4d8b8daa 0x363e17283da9b1b 0x4b46c8c27d0739)) (q (w 0x36562cf852a9b27 0xaaa6cbc35d0565 0x8143c54d99848a 0x366e20d8421080e) (w 0x11c24fdc27313f5 0x154239447180aa 0x249e4938bc088e7 0x259a478c8f11799))))) (q (q (q (q (w 0x31dc64e49678c62 0x2f363688bdc9783 0x28525eec6d51941 0x4dc1684a158252) (w 0x31de36b8d1885a3 0x2f7a64ec67b1a1d 0x1343d54bdf97ba 0x17ae36c85ea809b)) (q (w 0x2b6a3d5c62b1831 0x1dbc5b54adb8c56 0x27ee36989fa9833 0x2c924b1c3fb12c5) (w 0xedc03f4ca187de 0x29ee2b98a7a80ff 0x3323c2c83f0f09 0x22c460840cd855a))) (q (q (w 0x33861f98ce09823 0x34ba63dc00d18f5 0xedc1be4d0f8862 0x346639d8d8286fb) (w 0x2baa59dc4e31675 0x31746914d2f87e6 0x110627484409a47 0x257a34ac4e30d29)) (q (w 0x2d41c4495f86c2 0x12c437a4385870a 0x4440d43898dda 0x1bd62e3874e8ddb) (w 0x167240dc73b0ca1 0x1bf43514d838322 0x260a37ec2e50d9e 0x35ba6cec6e10d9e)))) (q (q (q (w 0x2cca6b8c5431ae2 0x215a599c63304da 0x18926cfc2710506 0x1fea6d0c5f50ae2) (w 0x9443c14da38f32 0xfd41c74da584ba 0x36a62d18a109b4f 0x1d2a6d5c25f1b4d)) (q (w 0x51a6d6c6bf0b62 0x7126d7c7a70f72 0x36ce10f8db18116 0xc626dac69b07ad) (w 0x10fc31e4db785be 0x80402e81669b73 0x36f604a83209b77 0x7026dfc5ad0a59))) (q (q (w 0xbac1ed4dc18322 0x371614289f09b87 0x371e39b84d30e61 0xa6a6e4c5d70ea5) (w 0x110c3c08dcb8f9e 0xad432287d7069a 0x14ba221c06117c6 0x6445294dcd81fe)) (q (w 0x2d1e2588b4694a7 0x373e3a884db0ea5 0x374622b81350a89 0x1512322c6b30c89) (w 0x626e9c5410366 0x9c44f84dd58dce 0x1ba436a80189baf 0x294c2ee87551bb3))))))) (q (q (q (q (q (q (w 0x37563698dd494a7 0x376e46c835d1361 0x2abe13986e7155d 0x377648c835d1189) (w 0x24626efc5d10c45 0x26d2148c8df0522 0x2cca6f0c91704be 0x11dc6874b33853e)) (q (w 0x146439e4de38046 0x33063fe8cc09bcb 0x1e4a6f3c5df0ea9 0x35403e4de98efa) (w 0x37b61fa8b029bd7 0x244a6f7cd4b075d 0x5b40ac4df1827e 0xa9c00a8c53074e))) (q (q (w 0x37ce2cf874282db 0xc641258339070d 0x246456a889c9beb 0x44444c4df7933e) (w 0x5444d34df99336 0xfe42d6874a9bf7 0x1c6c34a87189bfb 0x177c2e580188d2b)) (q (w 0x38061ab8a109bff 0x3212701c2ab075d 0x9e46de4e05826e 0x381e1a88c989b7b) (w 0x1d5a704c7670ea1 0xed41cd4e0b8bae 0x383e0a583aa9c1b 0x1d0a708c3b50739)))) (q (q (q (w 0x4b41d04e138d66 0xa2428e84389c2b 0x4a47064e1784ea 0xee410d84269c33) (w 0x6840cf860c9c37 0x38762cf8b1e8343 0x96270fc3f90e89 0x16ec3a54e2187f6)) (q (w 0x1ae43a545bb8d72 0x35ae6b5863e9c47 0x1e00387cd04cd 0x7ea133c04108c9) (w 0xd8421041fb89f2 0x95466747cd840a 0x389e1018b009c4b 0x2adc1c9843d1a01))) (q (q (w 0x17644594d018222 0x260a714c5dd0b8e 0x268446085db0b92 0x38b63db81469c57) (w 0x130630684c10c1d 0x38be4d286e511e9 0x38c64798c3b1335 0x2f0447f86db137d)) (q (w 0x38d61f982589c67 0x118a71bc2210389 0x26d271cc03b15ba 0x27844d24e3b93c2) (w 0x147c6c14e3d932e 0x1d52720c5c51c7f 0x15ac4e14e438b3e 0x1bf631886fc9387))))) (q (q (q (q (w 0x239c2e485db17b2 0x391620083ff1152 0x2b12548ca910a85 0x2b166dd816703de) (w 0x150a723cb1f0c79 0x2ca2724c541007e 0xc42a44e4b887a 0xd613c82c7006a)) (q (w 0x3936690825504d1 0x1ed2727c43d0a91 0xf545b28953001e 0x3c25d87b49ca3) (w 0x394e1ea8b67002e 0x2ef446083f51151 0xa1c22f86589cab 0x114c282849a9caf))) (q (q (w 0x1b9c72b4e5980da 0x25341ff88e69cb7 0xf40e24e5d948a 0x397e04d8319175a) (w 0x66a730c25f1a59 0x398e0de81c50b2a 0x354603984531aa1 0x2522732c5ad1c25)) (q (w 0x2732733c9bd07ea 0xf5405d49cd87aa 0x29be1ea8a6e8177 0x27d24f2c3d513c9) (w 0xf545bf49f587aa 0x2e9e1ea8ba696ff 0x255a524c3d51491 0xf5400c495787aa)))) (q (q (q (w 0x22b61ea88ac8033 0x2c1a5e8c3d517a1 0xf544a94b0787aa 0x5e1ea801692a7) (w 0x2c72007c3d5001d 0xf541b64b1d87aa 0x1cae1ea872a86db 0x30fa426c3d51099)) (q (w 0xf546b34c3f87aa 0xdf61ea837c9acf 0x375269ac3d51a69 0xf546ec4dd587aa) (w 0x294e1ea8a529bb3 0x35c21e1c3d50785 0xf546ff4d7187aa 0x174428c89c287ab))) (q (q (w 0x39a61ae84209bff 0x1a943294e6b937e 0x39be53889a09cdb 0xe2c7378c9b1bed) (w 0x2b5446a4df782b6 0x145a6fbcdf711c2 0x30c2738c6110b12 0x2dbc4614aff95fe)) (q (w 0x95c7174b5596aa 0x22f40848abc9ce7 0x1ecc3cd4e7592f6 0x26e23cdc089028e) (w 0x1ece12f888b1416 0x23ca73bc5d917b1 0x39ee4d08e79943a 0x19b273ec7131bed)))))) (q (q (q (q (q (w 0x17ec4ea4e7f8e06 0x3a066a583d893ab 0x1952736c24d1cd9 0x29ba741c62b04f6) (w 0x7646184e8586e6 0x59a744cccf1d0f 0x36ac4cd4e8b83aa 0x29c44b94e8d91aa)) (q (w 0x1b542e585be9d1f 0x175c45a4e918ea6 0x7bc0264e939332 0x2d2e12b8b4a9d2b) (w 0x1d7274bca711281 0x2b547464d179a2e 0x3a3638380ba95ab 0x3a663af875d0bfe))) (q (q (w 0x3a6e02880550ac5 0x29a471783f115f9 0x3a7631c86770c56 0x22dc2ee8b1f0c7d) (w 0x269412f8c950212 0x250c4d182031d3a 0x259c69a4e9d934e 0x19dc2a285d90bba)) (q (w 0x15ac28c84551386 0x222c57d4e9f88da 0x42452785451176 0x3a8628c816301f2) (w 0x2d7c5ec4ea38406 0x251c12f8a910bb2 0x22e408483929d4b 0x26b412f8a910bba)))) (q (q (q (w 0x17ec74f8ea51d46 0x11b451889f90282 0x15ac28c815b0716 0x3e43e04ea39d3a) (w 0x11544e185450b3e 0x3a96101856b0a32 0x32542ee81091179 0x3a944da8de11522)) (q (w 0x15ac7518949135e 0x3a761c58e9d0a32 0x3a8e36e85030e5d 0x5042fd8e9f1d41) (w 0x14642b585630abe 0x28ec10188dd11ae 0xe2c74e88c911b2 0xe346a64e9d82b6))) (q (q (w 0x26a41ae8be30842 0x80c2378975167a 0x1a945a288ec9d4f 0x22ba754c7551876) (w 0x3aa42cf85dd15ae 0xd7471a842107e2 0x37947534eab8406 0x37944a14ea78c56)) (q (w 0x268a756c62b1d4e 0x3ab63158ead1bca 0x190c45780f91c95 0x25e471a825f192a) (w 0x1082757c15b12fa 0x3ac61ae8891071a 0xa4445f8e4b0c85 0x3e40848eb1136e))))) (q (q (q (q (w 0x56c1c58eaf1a9a 0x356c3064d4d8406 0x1d9c381875b0bda 0x110a6adc2031a9a) (w 0x42407e88a9185a 0x97c4278937192a 0x252c3668ca2985b 0x1d6c2fd87511947)) (q (w 0x30b4620894b0e06 0x356c4a389431276 0x2f8a616ce9d1d5a 0x1d9c5054d5b9bb6) (w 0x338445c8d5b1c97 0x26b44a2897704be 0x30b674e8ead185a 0x1d9c65285dd1ce9))) (q (q (w 0x26bc75582031376 0x356e6168e9d1292 0x33843b38a0b1179 0x25244d78de11a9a) (w 0x3a741c58c2d1ab6 0x3386315873c985b 0x353646b851911ba 0x1ba436a8d8311a5)) (q (w 0xf743aa88c3118e 0x9543c24d5b87e2 0x1f341a780fd03b2 0x10841c8841d071e) (w 0x356c45047858406 0x167c2f6878507e6 0x80c02d8ad71862 0x1e161ee88c680b7)))) (q (q (q (w 0x236c02d8d1d11bd 0x237446b85191a9a 0x30b446488d9119e 0x1a943a2405b9d3a) (w 0x19dc3158a69185b 0x3a7607c83909ab7 0x394c4e14eab8a8a 0x9cc37386d30a32)) (q (w 0xf7452289ab126a 0x19dc5348a8d07ea 0xd4471942738c56 0x9cc6ad842106ba) (w 0x18e433b862b14d2 0x14642b58eaa84e7 0x11541398e67134e 0x754026847c84e7))) (q (q (w 0x151c20e8167087a 0xe441ad834b01f2 0x3a9a756c0610842 0x3ab2753c20304e6) (w 0x269c3a385190b3e 0x3a9c4de897b1cce 0x3632139c20304e6 0x11b424b84911ba2)) (q (w 0x146422a86770ad6 0x3ab63158de49d4f 0x9ce13989491286 0x3abe4d78ead1345) (w 0x1522139c05b04e6 0x3e442b8e2b08ae 0x15ac5b48b9316ca 0x26e44d58935192a)))))))) (q (q (q (q (q (q (q (w 0x39541fa83dd148a 0xe525dec527177a 0x14642b581091c56 0x26ac12f8c95193a) (w 0x80c29389b91cd6 0x3ac66d589a49cd7 0x3ac428c856b19b5 0x19ec0744e6b9cd6)) (q (w 0x3ac633d8b2e81d3 0xe2c4de8de11b4d 0x3acc5de8e6a9d67 0xea40a081669cd7) (w 0x3ace1fa897f00c2 0x25e275ac9df1371 0x25846674eb79b56 0x317412f825103aa))) (q (q (w 0x10741c78c6302ce 0x184210835b0696 0x3ad41c8810d1d6e 0xf141018e6b1d66) (w 0x26b2667c15b0716 0x16c66789b31b56 0x154c2a44ccf84e6 0x391438183a90eca)) (q (w 0x10f4359891d1296 0xe3c321863f07d2 0x250c12f8c9501f2 0x333c4a689471292) (w 0x56c1c583c504e6 0x346c675427380b6 0x43407e8ccf9b4e 0xfd46a688db0722)))) (q (q (q (w 0x232c41f88e111b2 0x16c13988c911a2 0x18e46808e3080b7 0x172c4b385be84e7) (w 0x265c45a846d0bbe 0x19dc1398d011cd7 0xe9472842738c56 0x30ec5b485df0b96)) (q (w 0x3ace45e88fb1262 0x1d544768bc71781 0x18e41018e311876 0x172c43b83d6978f) (w 0x22d447989290bbe 0x2f1c2cf84ab1d6f 0xfc41ee8eb304e6 0x11b459e427387e6))) (q (q (w 0x39ea5e3c997133e 0x29c44cf876715fa 0x1cfc10182731cd2 0x32c614b8cb084e7) (w 0x266c68e83a7133e 0x31260888c489cf7 0x56c1c583c51cf6 0x38ec4ce4e7b80b6)) (q (w 0xe2c1e282731cf6 0x9ce101805b02b6 0xf141fa8c491341 0x39ee02d815b0716) (w 0xd1436d870108fd 0x18457e842111e6 0x19d45e3846912e6 0x29c44ce8b3d0e06))))) (q (q (q (q (w 0x16c73d8df71cfa 0x2682380c2730406 0x1c0456a89b913c2 0x234a139c05b04e6) (w 0x30ec2ef85cb16ca 0xf7445088c3118e 0x2352380c3f307e2 0xf1410182731892)) (q (w 0x9ce02d815b0716 0x2b56620890d1295 0x95c2cf8c3b11cd 0x312608883930956) (w 0x4446248c95128d 0x37de588894c9893 0x250446481111892 0x394a139c05b04e6))) (q (q (w 0x31265b485df16ca 0x22e447b892d1876 0x39ee1f983f107ba 0x32544d64e7d94e2) (w 0x44446c8e7d1d67 0xfd41c84e7d9332 0x44473e89b31d73 0x16c1398999128a)) (q (w 0x1c0c33d872e80b7 0x2d8c0198dea84e7 0x3ac09d4b63951a 0x37fc2a285610062) (w 0x2d8c23985190bea 0x1434340849b0922 0x37fc4604b6388aa 0x22da6f5c9a11356)))) (q (q (q (w 0x1da452b89971416 0x2ef44ef4deb9bd6 0x2b925dec9a11372 0x265c4d289cf0f66) (w 0x39f63b48a570ed2 0x38d402d8deb177a 0x26f475689aa977b 0x273a75dc9a11bd7)) (q (w 0x25d44cb8be31ce6 0x18e475d876914ae 0x2c8c4bf4e7386ba 0x2ef47398e7d1372) (w 0x2c8e71a835d00b6 0xadc02583311845 0x7340b08251177b 0x10841c88cd7071e))) (q (q (w 0x31fc59183f51a86 0x1db44df4b2386ba 0x15d45b14c238ed2 0x31b26a1c9971352) (w 0x2672636c56f0b9e 0x31b44df4bc7978e 0x350c2b78bc716c6 0x2cf44d44b639846)) (q (w 0x1d4a5e3c46f134e 0x1c0c4cf4c6d8b9e 0x17d43ad8c6d133a 0x39f638187629ce7) (w 0x17d473989bd137e 0x2d8e6118b63178e 0x38f2362c5750d89 0x26fa739ce7318da)))))) (q (q (q (q (q (w 0x39cc4de89ab1a22 0x56c1c58c2316c6 0x26ea5b1cb2300b6 0x1b164d4899f0d8a) (w 0x350c739c9df1349 0x350e362876d0716 0x188475dc59f0e8d 0x14346a185f50ade)) (q (w 0x1b161fa86c50eda 0x267c28c856919b5 0x2f1c7394d439352 0x27e473e84709d7b) (w 0x39f62fa876d0ad2 0x39f673e8d111339 0x3af275fc9df1335 0xfd43628d431cfa))) (q (q (w 0x16c0ad8b2316c6 0x1c8425386c88d8b 0x205c41284fb0b7a 0x31443d787f31016) (w 0x2a9c58682b68b7b 0x2adc62585bd00c2 0xfd41f8823b0956 0xd7471a8c950722)) (q (w 0x3c41945bd8222 0x9cc2f986dd002e 0x14341f28a890eb6 0x269c4d4867b0e06) (w 0x295a40bcc231356 0x28cc4df4a899846 0x2a2440b4b0d937a 0xf1430186c50b7a)))) (q (q (q (w 0x205e02d815b0716 0x149c5448bc71c79 0x180c36285bd102e 0x56c1c583c500b6) (w 0x16f636281111d72 0x11f2362c76918d9 0x42445485d11c9e 0x24ec0308aa701f2)) (q (w 0x1584234846d0282 0x252428c856913f2 0x340240bc9430bea 0x32544a38b238cee) (w 0x1cec40b89410222 0x17d44a4846d0abe 0x2a9a5b1c9430ade 0x4445b1893b188e))) (q (q (w 0xf142de88171282 0x16f602d815b0716 0x23841fa851919b5 0x235c2b488c90d8a) (w 0x238240bc5bd00b6 0x16f402d88d714b2 0x205c46a81111d72 0xf5a02dc5bd1192)) (q (w 0x144437845bd8622 0x1dbc51948178706 0x311e2ee8c3a96c7 0x350e5f28e951579) (w 0x11342cf84c90e85 0x3e408685471c6b 0x10f43fb87af1a86 0x31645d5848108d6))))) (q (q (q (q (w 0x282a727c06109ee 0x39f66f58a0b8ed6 0x3e408482951165 0x29a41c986d10dc6) (w 0x18ac5468677049a 0x167c3e04e9588aa 0x15ac4e1810903ee 0x3a544d388bd0a32)) (q (w 0x270c2e38e9e8f83 0x3a564d789a30a32 0x2f3428c85c71385 0x19dc63b8a691352) (w 0x3a5274fc4550c56 0x1f060ad838b0f82 0x2cde45b8b3712e9 0x39d274acb831165))) (q (q (w 0x146467088bd03ee 0x1b8c3a74b37966e 0x3abc3e08b369ceb 0x1f0602d8e7d1bd6) (w 0x269459bc1091929 0x17646984deb916e 0x7dc74a87b31176 0x37ac28c876b1d42)) (q (w 0x5042fd805b1416 0x15ac2368a3113f2 0x16c5058deb0a32 0x6400788309a63) (w 0x2cdc45e4deb802e 0x16c5058d31136a 0x18fc3528a669a63 0x16c3b587b31176)))) (q (q (q (w 0x325456089788f67 0x282c69887b30212 0x2cdc4d647b380b6 0x16c50587b31172) (w 0x7a455481bc8f67 0x12dc3068b65012a 0x17b42fd859f1c56 0x27e416c8549046a)) (q (w 0x15ac2368d331462 0x21ec43c896d08ea 0x10f412f819d0a32 0x259c71585469553) (w 0x25fc3458bab08d2 0x23fc21e84c91552 0x3e465386430c7e 0x14644de8713192a))) (q (q (w 0x6744dc825f1356 0x325408488c09553 0x26e45b189bf1552 0x1f043d989b3137a) (w 0x16f447a47b380b6 0xfa41ff8a691256 0x3a9c6ad8a8d0cee 0x350c5d547c18c56)) (q (w 0x37944ba4aa998b2 0x1ebc71a4b379552 0x11ac21e87f70a92 0x18427b8bab0902) (w 0x37940ad89750b06 0x18e459b80f9021a 0x1ecc0ad862b0f82 0xfa41ec8930966f))))))) (q (q (q (q (q (q (w 0x11542b58cdb1ba6 0x269c28c8e4f12f6 0x2cde3d98639166e 0x18ac3e08de5178d) (w 0x205c74c47c182b6 0x15ac4e186811d36 0x1dbc3af85fb0a32 0x7a44f388fa902f)) (q (w 0x31661c98abd04ae 0x34c600b80190869 0x34ce230845b0976 0x34cc59385db1bd5) (w 0x205c4bd8c5901f2 0x1d743af86ff0bf6 0x1f044d389bb0ede 0x1ecc02d815b166e))) (q (q (w 0x3ab445e47c19d5e 0x1ecc3e08d39116e 0x374459688288f83 0x269428c856b05b2) (w 0x393c4bc48179cc2 0x39844d28519102e 0x26a240bc7b30f82 0x13f43054b3796c6)) (q (w 0x1ebc35f87411016 0xe3c6dd8d290c7e 0x5042f68c95021a 0x28c44fc89b70522) (w 0x11d42b5846d16c6 0x316628c805b0716 0xa5c1938c091589 0x43407e82b9056a)))) (q (q (q (w 0x25f45a48c9500c2 0xa4443a898f12d2 0x103c1c58b63136e 0x2b1659b8c5900b6) (w 0x1ecc3e0805b102e 0x31665d0884c902f 0x26ec3b78c1913ce 0x26d45a488fb1cc2)) (q (w 0x1f043d9805b102e 0x2d8c73089b0902f 0x16c40b89af135a 0x22ea40bc7c10f66) (w 0x16a4f3cd391cc2 0x2d8c4d84ac5958a 0x205c4f3805b158a 0x22f23e0c7b30f82))) (q (q (w 0x205c3e089e79a72 0x17ec2df47b38f66 0x1d743af8dcf0e12 0xcc24a47c18ed6) (w 0x11643d584d30caa 0x147c29084390b7e 0x14c23686770c56 0x2e540004459951e)) (q (w 0x396c59a48179252 0x24e41eb88350b7e 0x259c42688171726 0x2e9402982a9054e) (w 0x18ac33b8a8f08da 0x13242d88742902f 0x11ac3fb87af089a 0x2aa45d58481021a))))) (q (q (q (q (w 0x205c4b9806109ee 0x56c31c87c11342 0x26745b1899f132e 0x1c242df444d80b6) (w 0x1d5c6c0875d0b96 0x18fc4d086a50ed6 0x11344cd825f1cc2 0x16c4ce8b63133e)) (q (w 0x266c1fe8e78889b 0x268464a83910ed6 0x113445a8d390212 0x113602d87b31332) (w 0xe3a264c9e71379 0x10d432a47b39116 0x5c00780190516 0x373c36885cb0976))) (q (q (w 0x1dac50e8a670ea6 0x205e49c89828f83 0x196447f80cd0dce 0x93412b859f087a) (w 0x21341c984ab156e 0x2a3c23682a912ce 0x19dc3e089ab10f6 0x16c0ad838b0c56)) (q (w 0x1f0622681110a4e 0x1dac50e8b4b11f5 0x95c4ff49e7937a 0x23c44c5880f13ff) (w 0x172c00b800f0032 0x299c3a98dcf0da2 0x299e31c876b143a 0x25fc5b18aa9137d)))) (q (q (q (w 0x16c4f387c114ce 0x23da3e0c44d0222 0x26cc3b58a1d1696 0x1f06226805b0f82) (w 0x376400b800f1051 0x2d542cf87570dd2 0x1c242fd83930956 0x32544d2875d0ebe)) (q (w 0x16c3b5844d0222 0x26e2533c7c113cf 0x4445338aa9992a 0x1f0471d87c1089a) (w 0x11345cd87c1889a 0x6245838df094cf 0xffc1ec88f7156f 0x14c42683910002))) (q (q (w 0x19dc5d28a8f0e1e 0x299c4d789a30c56 0x444293815b0716 0x11343e0840f0372) (w 0x2e8455b4ac580b6 0x23dc55e83d903d2 0xe441f483ff125a 0x103c1c58b1112ee)) (q (w 0x11343e08ac50222 0x299c75947c180b6 0x1f063e0844d0222 0x299e226862b1645) (w 0x1f045338bf71179 0x167c2554a67889a 0x2ade3b587530957 0x2adc4608ad912fd)))))) (q (q (q (q (q (w 0x1f04226805b14ce 0x3c00c885a94cf 0x17ec6e78ab7802e 0x1dac3ae875f0e12) (w 0x299c4d789a31366 0x2aa44f38a6780b6 0x38ec533844d0222 0x22e24f3c44d14ce)) (q (w 0x1f044f38b9b1786 0x20ca226c44d0222 0x1f0600780170032 0x39d24f3ca571355) (w 0x1c243e04a678ba6 0x1dc44d3875d1a92 0x2aa42e987769553 0x1dc44f3877114ae))) (q (q (w 0x2ea3bbc44d00b6 0x279e547850f0552 0x10b41d783451615 0x2b160308aa70282) (w 0x14062e685750a01 0x1424585cba10175 0x712591c5cd0c52 0x2e8405d8b4b8122)) (q (w 0x2e844f245378a6e 0x14dc45b49e59646 0x2b1407c81090a8e 0x27942ba861712ea) (w 0x265c2fc870f08b6 0x1d7c3ae89a71552 0x23d222dc77114ae 0xffc2168ba1160e)))) (q (q (q (w 0x22dc2fc82230722 0x2f0c3b88a570ebe 0x16c226845b0222 0x17344cb445b8eee) (w 0x116c0dc8a571552 0x11343b88777081e 0x1acc221445b80b6 0x88c2808975166e)) (q (w 0x325408480fd116e 0x26945c1825f0f82 0x35244328959134e 0x110e3b88a570ee2) (w 0x1ddc2218a571c79 0x16c226877108b6 0x17ec6e788d28887 0x1dac5c188d70ebe))) (q (q (w 0x110c02d88dd11c2 0x116e2358478889b 0x200459387f9087a 0x33742cf85b10b46) (w 0x14de2218d4c8a03 0x110c46c8b9b0899 0x4d42ed8db28eef 0x234c5d080bb0ff3)) (q (w 0x6245b48a6b103e 0x2d945c9893907b2 0x2ad41f488c3118e 0x2d8c46f49e59606) (w 0x235429b88db13ca 0x113469c88a10eee 0x1136221805b11ba 0x235c226877114ad))))) (q (q (q (q (w 0x1cf202dc05b0886 0x19fc16344438a42 0x146466a8746889b 0x1a441e845378ad6) (w 0x24ac6f783d887a3 0x1b8c3e0477787ba 0x115453482950da2 0x10f414a49e58c56)) (q (w 0x1ba436a863d0f82 0x2c0447a87550d4a 0x22dc2ee89e5134a 0x19fc1c880f90212) (w 0x279610189a700b6 0x3e4593843d1c8d 0x2b5c4d283910b3e 0x279423789750df6))) (q (q (w 0x26a415182030eee 0x56c4d189a71356 0x2a8c51849e580b6 0x1cf2534c5190ad6) (w 0x294c5b28aa98c6e 0x22f447d89311d4a 0xfc41f98519137a 0x38a47154ab587ba)) (q (w 0x3e42a18ac58a4e 0x11b433f8a6912ce 0x146402d856b156a 0x58a534c20307e6) (w 0x80c1518ab59812 0x2e846c18e509647 0x2ca42f6875509ae 0x24bc5998c310bba)))) (q (q (q (w 0x2d5647c89791176 0x2c9c457859f15ad 0x2d54321843d1652 0x1dec57f897e96ab) (w 0x360c5ee4aff96aa 0x293c1d787550aa6 0x22fc47e89330bba 0x3e41c68aff137e)) (q (w 0x56c67082a31646 0xfc41ee851900b6 0x2794534820307e6 0x30ec5b2863694d3) (w 0x24c42ee8a530e7a 0x294e4de88bd11f6 0x1ba457fc191156d 0x17743aa83d916ca))) (q (q (w 0x26cc42f88f7125a 0xfc41ee8a5314d2 0x29a64f2851907e6 0x4246998ac5164d) (w 0x1c241c8836f01f2 0x19e43158a8f0cda 0x2d5602d82a302b6 0x34641c881091589)) (q (w 0x28c433789670c66 0x15ac236867f1d36 0x2e5602d82a30a32 0x183c4bc87170c79) (w 0x2b5c4f94b9b9862 0x145c0a3858902ce 0x7643d3881d0f72 0x317463183611736))))))))) (q (q (q (q (q (q (q (q (w 0x26da2c4c3290406 0x2c9c21e85891c8e 0x1ee602d82ad02b6 0x184445f84f7115d) (w 0x80c3dc859f0bba 0xd8412a8e888f73 0x25b44df89b912fe 0x1ee4194820318ba)) (q (w 0x3f420e838f18c6 0x108407c810d0212 0x80c5aa8b950722 0x10f42c4841c8f73) (w 0x2ada5aacb271876 0x18cc68c8b958bb2 0x157c33789670bf6 0x11b433f8e9b1462))) (q (q (w 0x26b25cdc5190ad6 0x2ca421e8ce11c8e 0x3e408488b90bba 0x26cc1518b9b0722) (w 0x146402d815b0f72 0x42452788bc8f73 0x2ca62b5839101f2 0x3f42cf8b551aa9)) (q (w 0x2b5c21080f9021a 0x80c594897b0722 0x1ee44de89af1376 0xab40ad89e514d2) (w 0xa8c3bb47b980b6 0x1d9c3a94777934e 0x29a62ae876493cb 0x19f43818671075e)))) (q (q (q (w 0x146452982a31653 0xfcc1f883dd0eee 0x2d5668e89aa94a7 0x1b7c0078293058d) (w 0x1cdc3988dc701ae 0x3a643ad83810bf6 0x15443b242938ece 0x3e40848ac50a86)) (q (w 0xa8c68686710722 0x19f4381815b14a6 0xe0602d8b550a32 0x22f239bc9e911f5) (w 0x1cda4f4c5dd1a6e 0x32943a789b50dbe 0xe044de876713d2 0x16c0ad87b914a6))) (q (q (w 0x1d646e78bd88703 0x34fc2af89670bf6 0x14642b5846d0cfe 0x2b5c0fb88a88e6f) (w 0x1d923dcc59f0bba 0x1b545ec89e98bf6 0x1bdc17b88e70dd2 0x1a9439087190c7e)) (q (w 0x24ec27b87b90eaa 0x33844a382a30e6e 0x25144a489430a32 0x13dc3fd845a85ef) (w 0x95421e893b0f1e 0x293c1c785470ad6 0x42407e88a90bba 0xbdc1c880f9021a))))) (q (q (q (q (w 0x251c4a2884f126e 0x250c28c894d19c2 0xbde1c0805b1292 0x343451383e50525) (w 0xbdc4a5867d0e06 0x253428c82a319c2 0xe2c1c089491286 0x11bc37d429380b6)) (q (w 0x12142a342f79ab6 0x176c3e043818a86 0x1cec1c0845b8b92 0x3434338866d08de) (w 0x3ae433e870301f2 0xbdc4d28b031352 0x16c1518d39116e 0x3a242c29307ea))) (q (q (w 0x17ec31987b51aa2 0x3a6c2af866f12ce 0x15ac16c846d0cfe 0x393239bc2a30a32) (w 0x10f42c489b712d2 0xbe42cf85a30a8e 0x318c3a2874718ba 0x43407e841d071e)) (q (w 0x3ab41c8842101f2 0x14641fa82ad0406 0x26b217cc05b0e6e 0xbe44d88b0319c2) (w 0x121428c829307ea 0x257c743841c85f3 0x2b5c21085b10b46 0x336c2aa83ae8b13)))) (q (q (q (w 0xa8c338851907ea 0x16c33e84850526 0x333a17cc2f90e06 0x1154755448587ea) (w 0x25ea3dcc5190ad6 0x2c0c4da87b90b12 0x26344b2887107ea 0x3e429b4589934e)) (q (w 0x14de4d383f51d72 0x167c2a389511a65 0x14642b385fb0e8e 0x20c4317873c949f) (w 0x26d43418d67149e 0x3e408680fd090a 0x26ec29b84711d72 0x269c10185190b12))) (q (q (w 0x26bc4b2898d0992 0x16c1fa82f910e2 0x1c6217cc2930e7e 0x1dec35984f7181a) (w 0x14de4a2873f1296 0x39141d785551a31 0x9a22aac3e9123a 0x348407e82550b46)) (q (w 0xe441c787450e8e 0xf94338866d0aaa 0x14dc33e8703144e 0x33844a38b491b12) (w 0x146415187371276 0x213c4a289491286 0xa4c17c893d126e 0xe9a134c05b055a)))))) (q (q (q (q (q (w 0xbe61518293876e 0x1556134853780b6 0x16261c78e6d0e89 0x23ec08483fd0721) (w 0x1dac5058b2b117a 0xdf2505c05b076e 0x1d1a1bec3b7074a 0x13dc1c880f90a02)) (q (w 0x25ec4c6896502b6 0xdf449883e90f72 0x26f44d3805b0992 0x155413489af1416) (w 0xb2c03f884c8a03 0x26ec1bf81490d06 0x24c41f487b90a02 0x282c4de84c906fa))) (q (q (w 0x9a41db89a702b6 0x10a203fc55500b6 0x2c0c4dd876f06fe 0x13241be893107d2) (w 0x1fc4da8a0b137a 0x16c1348555076e 0xdcc37489ee80ff 0x29bc13c887704d3)) (q (w 0xf645d088350322 0x24a41eb8b331726 0xfc41ee88b511e6 0x250a165c94107e6) (w 0x9341c945018eee 0x1556088805b058e 0x12541eb803f1cc5 0xdcc06c80dd05da)))) (q (q (q (w 0x2ec035808b0aaa 0xebc0aa81570876 0x259c337870f0c66 0xa8c33f846d1a7e) (w 0x156c39e468380b6 0x19e43158d008eef 0x25ee1018ab48f73 0x282e0888b2300b5)) (q (w 0x24ec61987b9128d 0x22a23dcc05b1416 0x292c1f3c91d07ce 0x15541b982ed07ae) (w 0x1a0c21d80bb00d6 0x18cc69f870f12ce 0x19bc1d7815702aa 0x16c151867f08da))) (q (q (w 0x1fc16587b91742 0xb2e0ad805b0a02 0x15564a083dd1251 0x1a0e4a083f51341) (w 0x4446fb811112f5 0x24d23dcc07f0d06 0xa8c3dc497b87ba 0x3a165c05b0596)) (q (w 0x64413c837315de 0xf6441887b994de 0x2da45b28b931742 0xf7445e88fb1262) (w 0x252473383f307e2 0xbb2165c05b0596 0x1d5431985bf0dd2 0x39ac33789670e1e))))) (q (q (q (q (w 0xa8c33f846d1a7e 0x7643d64a0b932e 0xd841a7841d1862 0x6445058e8f0842) (w 0x42445a83d907ae 0x260402d83c70722 0x1fc68e899f10c2 0xd1463d4a0b8406)) (q (w 0x159c21088f30876 0x1c3c31987591602 0x34fc735866f0ea6 0x265c151867f08da) (w 0x38941c74a4f833a 0x4341b0834f0392 0xe4458084211c62 0x25544c08ad70b3e))) (q (q (w 0x294e101807f10c2 0x3a3c5278d371169 0x80c4cf805b14a6 0x267a527c07f1252) (w 0x2ad6101807f1602 0x934747804f0899 0xd141c78a53149e 0x80c50589290842)) (q (w 0xb2c03f8941133e 0x29c402d82a31a3a 0x2c0c4cf444d8596 0x2a3c69f899b0e06) (w 0xd145bd82c69417 0x13dc479842104f6 0x11a4381899f156a 0x19e431586fb0cda)))) (q (q (q (w 0x43407e84851336 0x218450589731d72 0x26844cb898112aa 0x113474b820314e2) (w 0xb2c03f805b0546 0x436538899c81fb 0x3f603f82cb01fa 0x2d945d087b910b5)) (q (w 0x24b45c98b3307b2 0xf7445c89b311ee 0x25141f983f507e2 0x26bc4cc81110722) (w 0x3f603f805b01fa 0x2441842cb8a6e 0x1dac68b444d8022 0xfa41be8930890b))) (q (q (w 0x113424289bd0992 0x4441c883b71562 0x1fc07e82cb133a 0xf74453407f80b6) (w 0x140207ec3e707e6 0x16c0ad876914ae 0x9b416342cb80fe 0x377c01a80d7086e)) (q (w 0x197c05d89cd06e6 0x55c3b285d10e1e 0x1464151856102aa 0x3a6c2fa856913f2) (w 0x260a01ac5690a32 0xdcc0c880df0a12 0x29bc1ec809500d6 0x25341ee89350fb2))))))) (q (q (q (q (q (q (w 0x247206bce5d1caa 0x102c1fa813f1d0a 0x1c2438789cd01ae 0x1a0c2fa838b0eca) (w 0xd672a8e5d006a 0x247206bc97b1299 0xe2c06b840b07ea 0x14045d0803481af)) (q (w 0x1fc02d815b0596 0x1fc52c8e66806b 0x19ca01ac035134e 0x1c6a136c7090c62) (w 0xb2e35286e91ab2 0x273c1beca71132d 0x1bdc38487c10596 0x295c3ae8d491352))) (q (q (w 0x1fc3b480351a3a 0x11b45e4866e8597 0x28ca1f3c56f0cfe 0x269458189a90eda) (w 0x230217bc9ab05ee 0x15a407c8109141a 0x336c03f83910a32 0x1fc17b85690a32)) (q (w 0xb2c01a805b0546 0x56c6fc839085ef 0x2c0c088899e8817 0x39bc205c40b0722) (w 0x1fc1be8a011a12 0x1c5c210444d80b6 0x10f423e847902c2 0x1d1412686a50cb2)))) (q (q (q (w 0x19e47478391071e 0x29c44cf44c980b6 0xa8c37d84690992 0x1c0c737840b00b6) (w 0xdf42fa83e7089a 0x3a5c02d82a300fe 0xb2e01a82cb05ee 0xa0217bcd5314dd)) (q (w 0x170409d8d350c5a 0x1a144e185450b9a 0x11c40aa84551bfe 0x15a428c89f90ac2) (w 0x16c0ad838b021a 0x1fc4d385f5006a 0x2c0c4dd413b8596 0x26f409d89b5006a))) (q (q (w 0x4ee165807f0d8a 0xdb431085c10de1 0x4ec3b686870a1a 0x3a6c2b0847102ae) (w 0x16c2b4851913f2 0xb2c03f89a70bea 0xd601a82cb021a 0x295c4d3405b8a6e)) (q (w 0x1fc01a877100b6 0x16e2fd875e806b 0x221a03fcb3114dd 0x97c5f5410d948e) (w 0x26844dc897f0277 0xb2e1dd8b3e8503 0x1d921b6c35d17f1 0x2c0c4bf437d8c02))))) (q (q (q (q (w 0xa04470440b92f2 0x132610c8178889b 0x1322280c0770175 0x53c05d44c980ee) (w 0xe941d383a90552 0x26dc5f5897c829f 0xcd46d44537933e 0xac0828c148d0f)) (q (w 0x2922015c391071e 0xfd420246f1874a 0x270e5d980ba92f7 0x19ba4e7c00f10a9) (w 0x334c4004a0b854e 0x120c1394a0d99ba 0x2cf436b8c7708de 0x1e8c1ad8d9a948f))) (q (q (w 0x2932527cc430392 0x194a526c0771d3a 0x33ba243c657090e 0xeec3784a538bba) (w 0x23dc36a8ab68de3 0x2ad6172895a94e3 0x3c00b80191051 0x14c41c6864295df)) (q (w 0x2cae10c80ba9647 0x283259fc01710a9 0x28f25a4c7470b4e 0x17ec71f4a3d84f6) (w 0x28dc06e851496ab 0x31dc5d2872f0e62 0x1d6a28ac62b0cea 0x19f46814a378bf6)))) (q (q (q (w 0x89410980ba96f7 0x118414386568427 0x2e6e26a85e0850f 0x2252541c4611505) (w 0x1e8a5e1c0351d5a 0x72462187cd0056 0x2a5c27041c987ba 0x117c555804301ba)) (q (w 0xf640c8800f0dce 0x15c045888116ca 0x2ec42a824d04ae 0xaa415382b3056e) (w 0xe9c5d98155052e 0x72444283a91742 0x223c1ae8d2f10fa 0xd444a88371112))) (q (q (w 0x2cf453483a881bb 0x224c06e889d0e06 0xd444a88971786 0x29a66f2889288bf) (w 0x2aae01a88950c56 0x126405d806d10a9 0x2a3c4f382a9054e 0x554028846d0cee)) (q (w 0x1da450e49e782ae 0x221c1f8810d1102 0x32402f847e9767 0x1fdc3e2846b0412) (w 0xac6a28bc9839a 0x22341c88e691a82 0x20dc44483a913ce 0x117c3018035112a)))))) (q (q (q (q (q (w 0x344444e49e78a4e 0x117c5558bb313ce 0xab41c583c5110e 0x227222fc035112a) (w 0x43468e83a71962 0xe2c1e28887071e 0x279e5d18035055a 0xd422f8899055a)) (q (w 0x22dc62388f488bf 0xfd41f983f11356 0x294c69788b69557 0x17747544a5388aa) (w 0x2bac1c788b704ae 0x294e1ae89a314a6 0x356c4ba8c0d17f1 0xd7452989ab0ef6))) (q (q (w 0x2aac4d1845f0e26 0x3a7c6ad89aa94a7 0x265c5558a53178e 0x145636b851494a7) (w 0x38c2555c7030ece 0xfc41ee86831d6e 0xa9c22c4ba387e6 0x29ec33b8a8f12ce)) (q (w 0x13454f445988da 0x2fe40bb833500ae 0x7a40f882051a82 0xd741c8842101f2) (w 0x2a7c555899e953f 0x5444cc845912e6 0x162433a899e9557 0x18ac22c8973153e)))) (q (q (q (w 0x2e8c55589a102a2 0x117c5298ead1332 0x3ab44a044598c72 0x1f0222cc4591286) (w 0x30ec5b28b670bbe 0x26ac45b88f51256 0xfd41f983f107ba 0xdb44ba4a539286)) (q (w 0x93471783350fe2 0xe3c0e489eb0f5a 0x39a40f882051a82 0x25644c288650c72) (w 0x26a43b38a469557 0x10144d54a479556 0x250c4d18a53148e 0x28746e788f0948f))) (q (q (w 0x19dc5eb89670a3e 0x2aae0a8846d14f6 0xe345ebcb210565 0xd74754859f0a5e) (w 0x3942619c3f1182b 0x24ca623cb650976 0x1d9c45f88fd1892 0x38cc624c7510eaa)) (q (w 0x18e473d8aab1866 0xfc41f983f502a2 0x8640bb4aab87ba 0x31ee09380691867) (w 0x21ec3ec8ca594de 0x32c606b8e551cba 0x291c0a883f51556 0x2ef2555c45f08b2))))) (q (q (q (q (w 0x15c6a08c7f1006 0x7c410280f902ee 0xd74734839103d2 0x333e6ca8c3a977b) (w 0x2b6c32b88fd087a 0xe3c4f5824d1c66 0x5443158639177a 0xcc46e54cd58e7e)) (q (w 0x35040158803056e 0x7a407c817700ae 0x336e1ae8e690722 0x26c464087030a29) (w 0x33544ae886919b6 0x3964007451582a2 0xa9c2ff84390176 0x259c28f80530552))) (q (q (w 0xb6433b8a8f0966 0x33560a8846d14f6 0x9347198adb137d 0x18e41c789eb080a) (w 0x14540a88bbd19df 0x26c433a85889a03 0x257443489b319b6 0x54455585151a02)) (q (w 0x1164523862b08be 0xcee2cf833a8a2b 0x1a9437281450e41 0x159402b8b8a8b13) (w 0x3e40f485ed02ee 0x167c2978ad70c16 0x2b5427b85890eaa 0xc2c03f417782a2)))) (q (q (q (w 0x395472e81b91742 0x24ec0bb894d01ae 0x24ea555c45f19aa 0x251422f8cd502ee) (w 0x5de22c8a470a2a 0x2aac0bb84051299 0x11645238515128a 0x11665d0807e82ef)) (q (w 0x23d4495812b0bba 0xfcc1f883dd116e 0x26aa28ac25f071e 0x145612f85151b4e) (w 0x644555c5df001d 0x2e4c4198b8b80fe 0x2da45b28ba107b2 0xfc449589ab11ea))) (q (q (w 0x22dc1c78a7907ea 0x265c64a80f90226 0x117c4d2825f0a2a 0x1ba4623451582ee) (w 0x1554479875516d2 0x29ec504851f1d6e 0x29444574c4788da 0x3e403f4cdb92e6)) (q (w 0x3adc2aa88f3192a 0x32b22aaca511336 0x289c2aa88bb1642 0xd741b6868b0dee) (w 0x336c0a882ad0e26 0xfcc1f883dd188e 0x2d642aa4c4788be 0x347445f455582a2)))))))) (q (q (q (q (q (q (w 0xfc41ee8c470aaa 0x22e22aac45f07e6 0xfcc2aa899914a2 0x155628a817708be) (w 0x18325acca511d7d 0x15842f685430b3e 0x97c4cd4c478a32 0xe4407c838f188e)) (q (w 0xab45ac87b303fa 0x2d7c55b4b5982a2 0x15841ca85fb0bb2 0x26b44cc825f0a32) (w 0x117c2aa815116b2 0x1fa1cac51502ee 0x21ec0958b651c56 0x1a0c72a80d71cba))) (q (q (w 0x267a2aac3f507e6 0x266c4d08ded1d62 0x1a0e2368a09159e 0x24ba205ca9f0815) (w 0x1fc67180e507a2 0x262443689610232 0x9442cf85a30b62 0x1d1c12f8b6f04ba)) (q (w 0x3ad41c789eb0e8a 0x14640958e9b0722 0x6740a8840b006a 0x1ecc5928eb48233) (w 0xab43418ebf0232 0xf464ef89ac8233 0x117c1ca85550232 0x138208cc51502ee)))) (q (q (q (w 0x114c37485050bbe 0x2ec21c8e510116 0x24bc5358b691742 0x105c5ba439591f2) (w 0x3e4294860d03d2 0xe5412f8c951646 0x12cc28f85ed0bfe 0xfc40a88a7b05b2)) (q (w 0x49c619439587ba 0x2e4c65288288817 0x23e44978b691742 0xa5c6cb897c8aab) (w 0x97c5f583af1a3a 0xfc40a883950aaa 0x365c45f439587ba 0x222c1d78d1d052e))) (q (q (w 0x216a341c3f3055a 0x2da45d08b93194a 0x1a0c1ca88f7125a 0xe560a883f107ba) (w 0x2b3c1c78eb10521 0xa46156838b08da 0x293c08985551115 0x21b44b087830f02)) (q (w 0x27ac12f82511312 0xe4408a8105071e 0xe541e88151055a 0x46428a817708be) (w 0xf461fa8cb0872b 0x2ef414884050501 0x2cba140c1510a4e 0x25dc0c0867b159e))))) (q (q (q (q (w 0x97c4d88643087e 0xa044d989ad1606 0x5dc22f815107a2 0x4661ca81190a2a) (w 0xff45ab8b691ca1 0x22a407e85fb0bb2 0x294474d85611522 0xa064a181510a32)) (q (w 0x182c0f4871716e9 0x2c8c31f85290c1a 0x3ac44a58c9501f2 0x11b42598acf0bda) (w 0x97c22f894302a2 0x4644a28177128e 0x24ec21f8b228523 0x117c14089410522))) (q (q (w 0x5dc08c894704be 0x47c59684368503 0x14645048545025e 0x97c140838e823f) (w 0x4be0bb8119128e 0x2e845c98ca51089 0x395406b8e5d16d2 0x54412f812f071e)) (q (w 0x5dc08c8943128e 0x1ba43e0411988be 0x175c6c38e0b1a92 0x4be3b488b711ea) (w 0x5de1f983f114b2 0xe3c12b8a1d11e9 0x4640bb8e730ed2 0x174c0078bd082ef)))) (q (q (q (w 0x147c02a89f51b42 0x17d43b485610aca 0x1d6c384870f02a2 0x117c3b481770bea) (w 0x280c41941778232 0x1b4c153865708c2 0x195a140c62b04da 0xa4669987c10dce)) (q (w 0xa441cac51b0e79 0x95c47a862b0502 0x356c2378da7049a 0xf461fa8e7307ea) (w 0x2d221fecc2d0fe1 0x2f1c1c881050f06 0x93412e825107fa 0x25644c288651b4e))) (q (q (w 0x39cc1e8899707ea 0x2ee21e8c9ab07ea 0xf441fec5f502a2 0x5de22f81770232) (w 0x4640bb83fd1285 0x177c598411988be 0x3e4537800f02ef 0x2e4c5d088330322)) (q (w 0x2d945b483d9192a 0x22dc47a892b134a 0xfcc1f883dd14a6 0xf4601a88951286) (w 0x2bac71789fd116d 0x2f1c1c7835d04ae 0x18e452389970af2 0x268c1e88035112a)))))) (q (q (q (q (q (w 0xf4473981191286 0x1d1c343836c87a3 0x81435486b91a82 0x2f1c734874503e2) (w 0x291c4cb857912ea 0x219401a88950232 0xfd44d18959130a 0x39cc4a183d11356)) (q (w 0x250c1e889ab07ea 0xfc409789aa87a3 0x2f22097c3f507e6 0xe440898d410056) (w 0x4ec4d28bc71cd2 0x15ec4cb8975025e 0x25641e886030aee 0xd44a1889510ca))) (q (q (w 0x279c44c412f8232 0x19843748e5707a3 0x21540c88765001e 0xf640aa8553074e) (w 0x22141d48b6516d2 0xf14086887d1102 0x46415680350716 0xf741f883f3025e)) (q (w 0x117e1ae8bd687fb 0x39ec60a8bc11891 0xfcc31c8ba302a2 0x15cc2b683dd07e2) (w 0x1456097811907fa 0xff4097815108bd 0x117c68e853688bf 0xff42b985150ada)))) (q (q (q (w 0x1fa22fc12f0232 0x167c03fcba102e2 0x266c497852f0752 0x117c12f8b6f071a) (w 0x15b41ee81510d06 0x4bc08c83fd0a2a 0x13546c2804282e3 0x49c0078b3109a2)) (q (w 0x6240c88069012a 0x2d941ec87d914de 0x397472a887b07ae 0xfd41fe817101ae) (w 0x161429e8c3a82e3 0x220437287f10cae 0xd41c789eb049a 0xe3631581710232))) (q (q (w 0xcd421e804d08f1 0x13dc1b683fd8cae 0x23cc4b987cd0dca 0xcc415b445f9332) (w 0x1e043c987a300ca 0x145642c894f0efa 0x13dc1b6858907f9 0xd7463f87cd0a2a)) (q (w 0x82421e8a7287fb 0x1fdc3e2865708d6 0x23dc4bb802b0dca 0x4141fe895d10d2) (w 0x35040e6845f0226 0x27ac1c880351cd2 0xe3c128825d049a 0x267c66788fc84a3))))) (q (q (q (q (w 0x38cc32b8adb087a 0xe3c4f5824d04a2 0x4641c6856d0ae6 0x18e439f8171025e) (w 0xd41e842518c56 0x2e2c414425d855a 0x2da41ec8b931742 0x3694527892f16ca)) (q (w 0x44c082802b0f66 0x21b44b089ad1336 0xe3c12f8b6f1312 0x9742b6839101f2) (w 0x5c40978119055a 0x4ec4bb411384a2 0x26b42b685731332 0x4ba128c035112e))) (q (q (w 0x227212fc62b1bca 0x161406e846d1d62 0xf1444b825f1126 0x46415680350716) (w 0xd0a06ec62b025e 0x1f341b68cdd03e2 0x267a12fce691a82 0x168c2d8825f15b6)) (q (w 0x1d143a3824d0d4a 0x25544308973071e 0x97e4cc89a11302 0x7241b683350f59) (w 0x31fc4b6887912fe 0x7c41028d41080a 0x97c677835d1cd2 0x374097856d0ae6)))) (q (q (w 0xd0e08c81710226 0x11ac23c8a7309fd 0x132c2d38529141a 0x1d1c6d287f71016) (w 0x4141c7802b0e8a 0x26cc4bb838d8722 0xd0c4c3895d10d2 0x3742b6857304be)) (w 0x44c0b8812f0232 0x1bb 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66498742336053757865033769),(3,1338767792904755849467804898082820),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1080952980809744496),(21,118780098020900411351048198),(26,434201),(38,39035750039568),(45,17181663447),(49,9740061028098951421956),(50,9740205143287027277828),(51,9740205152083120300036),(62,756688309946753156),(63,66498926808007441309212825),(64,900812294652502148),(65,8707903660212402692269),(79,6815199145690284607920472865316880),(80,8117346603139205333137),(87,14942214005766452543494),(93,95668115996806),(96,8707732492637753811089),(99,1085494519158710445),(102,66498742336049359281422377),(107,1135012671696379957),(110,69823915700442467823689769),(116,1085494518957662409),(126,864793393506000949),(128,32988905840659),(134,9298023787845046935576),(137,76473081495299223122780201),(140,1040450274063720489),(143,8523368657785120653465),(151,1040449174552092713),(157,454910296507981865),(159,435807185773713844138603446325),(162,864785694038827049),(163,152834129715218),(164,1085473625417842848),(167,127005942292624),(172,963857191877664914),(182,1040449172606820510),(184,69823731088816723395518505),(187,76472122034904573683073169),(192,1040454672580345928),(193,508966138701799465),(194,10404391531424638001170),(203,8080516166485946712196),(208,436900844995321877),(220,995364242830393397),(228,18777313044666874084057513756182519814),(229,53332488216599),(249,184663529318678545),(253,508960090381066257),(259,1582186419313723367543556622385158),(261,2875671),(265,869290396399902854),(279,1008911880453062808),(281,15973703867),(283,7121258449753059196956),(285,292756517445337105),(295,15168397459),(296,68917036836778207919644713),(300,4169256927622238281753),(302,8523422688332170567721),(307,1026932878649893029),(308,76472122034911171491111057),(309,99516809453715),(310,129208120033446),(313,9445818463007362646217),(320,581901642379784147227936923812),(323,8707894651364685750405),(326,1026919682631073957),(328,579425157727641129870565941412),(329,12953395366),(330,1139531116543770772),(333,161631296610338),(341,1035923583082487970),(351,68010268698602296885641361),(353,6789163018732611969033),(354,108307264643142),(357,127004935659670),(360,815240603533221972),(362,140753663516767),(364,1040450275608436883),(365,283744370790965268),(378,55617266198335830102474780),(379,71333523218762343954751622),(380,15503728809),(383,66498742336053757865033852),(385,436883800551792660),(389,81922005672021),(393,1949791),(406,68727060529197),(413,14832672853),(419,8892375604547783336099),(425,68726255099945),(436,8707894651363544965293),(437,140754468823269),(438,4169459609948582846505),(439,15168397527),(446,1071979871247974558),(448,8117526774615044055188),(450,1080969475564863656),(452,1135039063399366828),(454,20771134755934644500001721580668657670),(458,15168397525),(466,1507463),(481,869292046204256390),(484,11073790020),(485,564532698138107373520033136656),(486,68725181472797),(487,61026049794084),(490,1139539363417579677),(498,130857454854307),(499,69823768117495332404011174),(514,68725986992188),(517,65287787225962336325009541),(529,8670987623278172209315),(538,887298196832829572),(539,109412279795844),(540,950348591616016516),(541,1022406185653944452),(544,153826074712310752356334116195437035700228),(545,15168364691),(548,11953868503918762827780),(549,11953940561512800755716),(550,76170739305892333002653749),(556,8117409660680814141588),(557,1053963823202607261),(561,954875284611965060),(562,1026932878649892996),(563,1026937276696404100),(565,2670663),(567,14362935495),(568,15436677319),(569,15436792007),(573,1468217463887396872),(578,139101174431878),(579,8707894651363880657060),(596,14942340130748496445506),(597,121501739556889),(598,923326993851793540),(601,8523395679932774949014),(602,986377388634980484),(603,1058434982672908420),(605,128657491853447),(608,53332622811168),(612,65289410679056260041703569),(614,1062975419295498403),(629,1080978822957408400),(630,89070240825351),(631,53331616079897),(632,1076457628526428294),(637,12396644407632368042000),(638,12396716465226405969936),(639,12396716473473078755344),(640,7416374830838089588870),(651,192420910940190),(658,981902380739747986),(665,436895897662758932),(691,122060220711059),(708,76473302878746108995698729),(709,563012082606809147),(724,68725584134173),(733,563012080996155421),(734,130304678666405),(735,1053962173800874068),(754,1135030266232471708),(757,1085493419445952713),(760,201218077835310),(768,1008928926708973726),(795,1053968771944571042),(802,563012082606833700),(842,18777576772942706645991899194510786566),(855,58830650449961),(856,68726657876013),(858,973055026759360682935169073188),(866,16980386005),(885,9777152703221035737092),(886,14698373267),(888,11342651536),(890,1153060608667246805),(893,1040457421292904614),(894,1085496718316232877),(896,76473007456051529895026728),(902,837725059920863261),(904,1080995317913796782),(917,1040437627063500934),(923,1040449725718405289),(944,123708011380760),(955,124259243974807),(956,184665178854596613),(958,14351864145614343290884),(959,6863004036023486423098),(960,14499438098204019703812),(961,14647012050793696116740),(962,6862945435895573422120),(963,14794586003383372529668),(964,32040039506528530462162974),(965,14610172612439680614406),(966,3318039),(967,15089733908562725355524),(968,15089787958356128956422),(971,3252489),(972,3350793),(973,188180185262301799816269766660),(974,3219725),(975,3350797),(976,14351918195407746891782),(977,14462598659850004201478),(978,3187055),(979,14794640053176776130566),(980,3219733),(981,1062976521022054601),(982,23576378033472625478598662),(983,3219781),(986,89070240841860),(987,3252503),(988,5132029042185923576855383879237765),(989,990912329042010260),(990,564567156804165031984178462917),(991,3219739),(992,128657491935436),(995,7822162666963474751634),(996,128654404575399),(997,8707903660214080577700),(998,508960088569380881),(1000,3252519),(1002,3350823),(1003,59380406231075),(1004,9298001281398225272956),(1007,837768495126552637),(1008,12953493525),(1009,436884902144081951),(1014,89070240825423),(1016,1062976521022021796),(1017,3252549),(1020,7859236319437289300101),(1022,14352044320389790793794),(1023,14499618272979467206722),(1024,14610298737421724516418),(1025,26391030816776),(1026,3318097),(1027,15053020595190753755202),(1031,900808995714924616),(1032,76473007690320084378886292),(1033,51989713908682455394680964),(1034,774708206148550700),(1035,9298212967625155387516),(1036,105785178617339358728527902),(1037,1062977070777917636),(1039,756693807639068712),(1044,1026909785281298532),(1045,729668911339962396),(1048,126454710026372),(1049,117658617004164),(1050,954852191243370580),(1052,9335119980317432561722),(1054,810737003167514676),(1058,864780198695960640),(1062,869290396399935622),(1064,815240603533221967),(1066,729666712316706840),(1067,1134996176338190460),(1069,1008895386771816544),(1071,7859015605118302519324),(1073,1157550456076796000),(1075,544758000333823975430472908932),(1079,8671001134076987064454),(1083,65894279507321682803384404),(1096,4169292959168036372505),(1110,58337570675921678262050950),(1113,1053962173263609884),(1126,62870636635070970534658181),(1129,1053962173263708200),(1141,67405547480326508163293320),(1144,1053962173263740972),(1155,1067470223769706644),(1158,140754468872421),(1168,837758600931737658),(1171,1053962173263855674),(1180,14698373277),(1183,2877899262524307783696),(1192,15772459218),(1193,981896881503576211),(1195,869289846576980102),(1197,129758144553130),(1199,170159960631519699615196763131395841441798),(1201,4612122903327317114900),(1203,129208187412678),(1205,837764099160416317),(1207,70126147164364328548991108),(1213,563003285440045109),(1217,1135035763589218428),(1221,9335119983066211024996),(1224,1080992568060772464),(1226,216197523877076997),(1248,508942496182009901),(1249,968375086632534150),(1250,508960089374457885),(1251,52594619603403980974112900),(1252,55531511914569),(1253,12148088995),(1254,1013405584475791494),(1255,70730204146695338711990296),(1256,2150158270771006118228631549427716),(1257,508966136890007597),(1258,120410953269398),(1259,1053968771944571045),(1260,1026915284316102803),(1261,436884902144081945),(1262,71335257271255916770336908),(1264,454910295165706265),(1265,425883413369146834369548369936),(1266,16980517084),(1268,15973703895),(1269,32988905971753),(1270,563003286043754525),(1271,8707655931444088512657),(1272,117110136406173),(1273,193140408490553001469529890820),(1275,68725181480989),(1276,999917878962200774),(1277,1058471818326024355),(1279,4169292952571235082265),(1280,1071983720276500646),(1282,436900846606229533),(1283,117110337872019),(1284,118211795796121),(1285,1044962122311188643),(1286,980486294215253666241117175868),(1287,972894631594459205),(1288,2150158270771006118235229424582662),(1289,1004422574141300882),(1290,815240603533221912),(1291,959351393092796563),(1292,567045152502920110435027959940),(1293,8412530542063915925548),(1294,140754468774061),(1295,101167217713299),(1296,959366236768223379),(1297,140754468872365),(1298,101167217844387),(1299,130857454854279),(1300,9335110950025413558412),(1301,101166412488854),(1302,8560320698775009566884),(1303,127008492806294),(1304,8523368657784919367830),(1305,17181843687),(1306,436884902143983641),(1307,140753462059223),(1308,101167217877155),(1309,110514274631720),(1310,9335097462319832473769),(1311,9335097462319832539309),(1312,99517413482644),(1313,1062977070912282820),(1314,1135001668459929653),(1316,92919001383046),(1317,837764093053476917),(1318,557133771993823531181525139509),(1320,9335025397028340605081),(1322,14429913235),(1323,17181712599),(1324,16980386007),(1325,1031425481885687956),(1326,9298167914030587977789),(1327,9297996750854388424749),(1328,999917878962077849),(1329,1062977070777532579),(1330,8523395679382683590806),(1331,1153060608197533901),(1332,1017931723486953496),(1333,12550791341),(1334,12550660253),(1335,842268248611356806),(1336,76473302856242410617045036),(1337,40136872591377),(1338,1085498367583789219),(1339,508966138030858257),(1340,35738087759908),(1342,8523368657785120694425),(1343,508960088569258013),(1344,1085495069049110697),(1345,8449581680390569140357),(1346,1085496718383685828),(1347,140754468692181),(1348,123709487546480),(1349,454889953395154949),(1350,1040457422299799716),(1351,1040457422434017446),(1353,12349333657),(1354,995382389537726610),(1355,121506639339669),(1356,16175186145),(1357,17614096571487847502423012084151386128),(1358,118209849376921),(1360,508966136889843753),(1361,83015275585556),(1362,8560320698774203957381),(1363,328785314464317460),(1364,1053968771944431778),(1365,9335106465120503701637),(1366,138554640294012),(1367,8449626716386507464867),(1368,12349415587),(1369,1153060607593390253),(1370,1062978720179380397),(1371,1053965472738410592),(1372,8117490725474308169876),(1373,8707903660214080315556),(1374,328785314934104084),(1375,567044848352607458511412502548),(1376,3578997135614385790996),(1377,14429913241),(1378,1053963823134769180),(1379,3726679198787327729689),(1380,436884899660742676),(1381,91812442480676),(1382,486444290798067748),(1384,292768064599203865),(1385,118209849376915),(1386,1139536612691935296),(1387,508960090381426720),(1388,3579051196402905620505),(1389,1085497268072390820),(1390,1031448573240443021),(1391,125906229502100),(1392,12148121769),(1393,15369412777),(1394,15905628196),(1395,53332018438164),(1396,12953493668),(1397,436884902009765917),(1398,15503655081),(1399,1053967671761666148),(1400,1947311891813782304172406491709446),(1401,2271830445472209030955562512285702),(1402,88515048603696),(1403,8707786535833684967581),(1404,117110337872029),(1405,13221273636),(1406,292766964148150304),(1407,70730425507637967457575008),(1408,508942496047669280),(1409,68727060865084),(1410,436899746758762521),(1411,869292046472691846),(1412,1008928926708973729),(1413,11678236816),(1414,140754400804976),(1415,508967237810782253),(1416,68725986992148),(1417,382835107532316680),(1418,68726725025851),(1419,584377824689863854081204355237),(1420,8301994210404001357972),(1421,990910129817329812),(1422,584378428746742609997659922589),(1423,16980344941),(1424,1228839),(1426,68725986787357),(1427,67707963425188350933532820),(1428,1085494518219088038),(1429,6420192104062886551686),(1430,15503868067),(1433,1040434329870999715),(1434,131403183644834),(1435,127007955886192),(1436,140752589430937),(1437,2292174757820739162940200003551238),(1438,132506655170758),(1439,70730204146695338711875608),(1440,75319298277412),(1441,68723033874473),(1442,508966138030923824),(1443,1135036313747824852),(1445,8117490718327281189009),(1446,1080989263283986477),(1447,14429986969),(1448,105564458917952),(1449,105563384447016),(1450,990912328974688413),(1453,6789122479188067115144),(1454,8560262142083443769353),(1455,15772475602),(1456,9445818462456063066285),(1457,16175128769),(1458,15772115117),(1459,14832853179),(1460,12550774947),(1461,17181843631),(1462,9298226489421435977940),(1464,102816082665626),(1465,436884902144073757),(1467,66498041337263707544330388),(1468,71334777610872354512281755),(1469,77380144857966264374894761),(1470,99515735253060),(1471,1085464828586475654),(1472,68725181423645),(1473,17181794535),(1474,1947304459941199242945950717706246),(1475,122053374869584),(1476,8892393620598915866800),(1478,9335106465118356217914),(1479,59243896047190635223023749),(1480,1818735),(1481,12550643859),(1482,76473192175779618567659616),(1483,55531041792005),(1484,990910679707459780),(1485,9298167940976811344069),(1486,122053374640176),(1487,12349464745),(1488,135),(1490,8781695141208057897161),(1491,101166747992208),(1492,15503966383),(1493,4169401049959085973529),(1494,995408229403304106),(1495,17181679835),(1496,12953264278),(1497,69219305072545384983076888),(1498,71636418769958504596865160),(1499,563003285439995957),(1501,127008694263961),(1503,1031417784297619619),(1505,1040457422299398197),(1506,130299711848496),(1509,71939646596774211337511113),(1510,1139541013222342768),(1511,544759510605740353169678114956),(1513,119687825596956837415600194),(1514,101167217746067),(1516,1053962173263904832),(1517,1053962173263806516),(1518,1139541012483776624),(1519,9335119983066211024940),(1520,184668477859241989),(1521,328789163828871193),(1522,436871705521192977),(1523,1153060609002799277),(1524,14094213283),(1526,91811972677640),(1527,109406776270916),(1528,70126220964796988389924912),(1529,123314344747336099095494722),(1530,4169419077551936348201),(1531,53332018438169),(1532,508967237542551600),(1533,101167217877125),(1534,1008892082800304153),(1535,6789216997048699789320),(1536,59380406263849),(1537,9335119980317432512564),(1538,2271892346101135253292025345753104),(1539,1677885447),(1540,1359895),(1541,319511),(1542,2097263),(1543,139103993372892),(1544,386269332112014665571836854288),(1545,1080969475564830879),(1547,8412490009117514285197),(1548,16174817455),(1549,8707854109071897624645),(1550,508967238213869616),(1551,53332421550100),(1552,62129588445220),(1553,141302344679536),(1554,831929559901816484800003047440),(1555,9297933700459605139497),(1556,8412553066102185599013),(1557,828761848849531013),(1559,292766964349345809),(1560,508960090515644448),(1562,52232909922324),(1563,427877700808679444),(1564,292768063391211537),(1565,139103590645933),(1566,5704802324),(1567,77378373727306169065906310),(1568,141304223629376),(1569,292766965087723561),(1570,292766965087592473),(1573,5704884244),(1574,508960090515742797),(1575,141304223359040),(1576,802215371406646180177395392537),(1577,15503483030),(1578,12953493670),(1579,34155733401252738070028296),(1580,106114550341789),(1581,7584186447),(1582,6510207008),(1583,11073847397),(1584,562985691710357549),(1585,2147688455),(1586,481919248948813850),(1587,56221729112648395598741562),(1588,15771983967),(1589,4169419062158102487081),(1590,140754468741333),(1591,328785315336847385),(1592,184665178586120197),(1593,508942496181854240),(1594,46734680629268),(1595,1139543212379906244),(1596,563003286043729945),(1597,7969700589106730508421),(1598,99515735310437),(1599,7583948848),(1600,141304223629408),(1601,436899747496984607),(1602,12953493652),(1603,831929559901807477600748306448),(1604,12147916837),(1605,140750441848992),(1606,19647332181198188591652885),(1607,8264956587270854148140),(1608,91820294275113),(1609,26391030841349),(1610,55528894308372),(1611,9335119974267567374380),(1612,436884902009765913),(1613,4169401045560368373785),(1614,1085496718316462281),(1615,9335119953372283437108),(1616,68725986779165),(1617,9335119974268373172288),(1619,62129185333289),(1620,382823562593116179),(1621,10846901713414849314824),(1623,26391030718472),(1625,1582188899425964725230934194978822),(1626,436865108451442708),(1627,216195324249841672),(1628,7383104138712895625479751568236588),(1629,495471731542720846064767895310596456087587),(1630,980472087565787576298069237766),(1631,32438411845655),(1632,2150173129678439523142843855552528),(1633,38052924355716082128416972541862060090),(1634,6174711875),(1635,125906430894253),(1636,6510313551),(1637,12349350047),(1638,140752387956903),(1640,68727060791373),(1641,68727060734029),(1642,8523427205130166542489),(1643,292766963879583761),(1644,8264956585624875040796),(1646,68727060914236),(1647,13466600604851732316226),(1648,15504023762),(1650,436884902009708561),(1651,15772475614),(1652,6789217054227264012312),(1653,119688268282783609597214780),(1654,68725987041340),(1656,118780098020886115820675078),(1657,68727060865092),(1658,68915634469841366122184752),(1659,81915763957768),(1660,8302007727800892956829),(1661,1393944954803470532306562123364968728857985028),(1662,563003286044188704),(1663,4612122919273994133529),(1666,132507191689274),(1667,8191345281055679832221),(1669,11953940565911115702281),(1670,1085496718383702182),(1671,207996898847158477818741964804),(1672,132506655138007),(1673,139104395829405),(1674,486444289657053225),(1675,140750441873542),(1677,982954919004746136508650536964),(1678,16980517095),(1679,118208842743961),(1680,68726658211900),(1681,119687235224564391571881990),(1682,11342758041),(1683,15503532185),(1685,436893148548169759),(1686,68727060865060),(1687,436884901540003869),(1688,8634058123378244501636),(1689,1053968221517553861),(1693,106115020038291),(1694,125906430894243),(1695,8781690628810659405990),(1696,508942496182009897),(1699,127005942374550),(1700,17181712603),(1701,117658147291287),(1703,544758907139085341769740632196),(1707,7822284272946888998961),(1709,8523427203479958954044),(1710,8412530538214551486492),(1711,563009332753956893),(1712,58035117792526344540799040),(1713,12349333651),(1714,990909029164441747),(1716,16040943826),(1717,828761847171481701),(1718,7084252354570109820987),(1719,68916741670855888258367620),(1720,579424855127228824541048578196),(1721,7785341243557791547526),(1722,64383085249239957564981382),(1723,1017933376916193426),(1724,9298023803244316696600),(1725,954875284611965077),(1726,8117409651884117090444),(1727,1071984270166532259),(1729,8191345281055680061597),(1730,36225682133948456856493475803564220549),(1731,1153060608600146093),(1732,55530236583941),(1733,140754468823213),(1734,941344691298836612),(1735,129205167038618),(1736,828761848581095557),(1737,828761848581136517),(1740,1035923583283822759),(1741,8032074386990134681119709544562694),(1742,9298244510966569345148),(1743,9297974259800998035580),(1745,2679049),(1746,119988322805682997972582406),(1749,563005483121025065),(1750,563005485268705340),(1751,23575750718060684598444038),(1752,8117288054694178070661),(1754,15906726075),(1755,6899875013320668119180),(1756,59380406591561),(1758,8707655931444424056965),(1759,563003285440069652),(1760,8117553783565672751244),(1761,129205166956698),(1762,1031441424804323485),(1763,9445818464106941358256),(1764,140754468741277),(1766,50583239335955),(1767,17181941965),(1770,1067479020399337635),(1771,959366238043398301),(1772,1139541012483776675),(1773,8855446054062535483441),(1774,8855247895676850700337),(1776,1035953270700711973),(1777,207998410152006948694886785030),(1778,15168364757),(1779,139104060285085),(1780,9777071615334374490116),(1781,128658297274572),(1782,563012082606809141),(1783,117658885513368),(1785,14832083052),(1786,39881424173539168864564062129809916044),(1789,15436292247),(1790,4612172460519162650669),(1792,144294678971646624732516993322805295824902),(1793,1035923583082446998),(1794,117110941851805),(1795,3578961117263801163801),(1796,16980517100),(1797,1153060608667295901),(1798,12147957908),(1799,101166211080339),(1800,99516809420948),(1801,68727060865116),(1802,828761848245592197),(1803,8449568168490229342342),(1804,12147990681),(1805,106114684526745),(1806,16979435613),(1807,68726725025837),(1808,4612194960922160373785),(1809,563012082002927676),(1811,4169401045560368406553),(1812,1139539363417989148),(1813,9298212976966775767068),(1814,218255071567890),(1819,8302025711408915816588),(1820,69219342056131922356371597),(1823,8191345281056015605917),(1824,8302034752697527656605),(1825,16980475997),(1828,990910679573217413),(1829,139104395894941),(1833,1053963822531305634),(1834,1135012669683114037),(1839,61963942288379895728021637),(1841,56220954281838906400981132),(1842,563012082607071317),(1843,1135033562819960885),(1844,508942496047636512),(1848,12913157752992712359966),(1851,76473192162267170082390080),(1855,1085495069049110694),(1856,117660294774935),(1857,8560329707622390669481),(1861,283744370790965256),(1862,1085498912440189062),(1864,633901773416916892264778932308),(1865,9335047913369357680668),(1868,1153054010187579526),(1869,118761685926023),(1873,77380587593335931865243849),(1878,127008962699477),(1885,14832083004),(1887,8412670106916073414697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2369356 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15cc22684051d7d 0x374128825d0ada 0x46415681710226 0x339c5ec40dd825e) (w 0x17b445485cb0bbe 0x14bc56b860b033e 0x13dc2c487550b3e 0xb1432b411395aa)) (q (w 0x1fdc27b86e508d6 0xac56a824d11ce 0x18ac089838f13d6 0x25044a2884f126e) (w 0x221c2b9893b0ada 0x3740978119006a 0xac09d89468057 0x15cc49d856d1282))) (q (q (w 0x4bc08c8035110e 0x1fc1d4402b81ba 0x2d0c454891d11ce 0x25340dc8b81176e) (w 0x15b40a889410056 0xd406e8887128a 0x227a015c12f0232 0x223452c810d071a)) (q (w 0x223c44488371126 0x180c2b885690ade 0xd408c812f0056 0x1fe1d28d168057) (w 0x1dac01a88950772 0x6459f40dd8056 0x16c6e78113801e 0xac3b580351706)))) (q (q (q (w 0xe94242405b81ba 0x16c08cc3b901bb 0x1fe4449405b8056 0x29bc4268b07027e) (w 0x2e84089818910aa 0x2da45b28b9314d6 0x21f4440893907b2 0xfa420083ff110a)) (q (w 0x1014449412f881e 0x2c0c44c813b9786 0x4bc44b8b63113a 0xd4015805b113e) (w 0x23d410d8956825f 0x26ac20083ff116e 0xee41d2805b169e 0x2c1a09fc02b025e))) (q (q (w 0x86c70d81bf0316 0x16d414088b70522 0xe3c3a3824d0b3e 0xe4407c832d11ea) (w 0xee41d28d5b08de 0x269431589a3025e 0x4fc0158b371606 0x265a0b8c05b1356)) (q (w 0x268c09f8171080a 0xac5a7805b1356 0x2ce43b0405b825e 0xac01a805b0ee2) (w 0xf643dc88548057 0x2ccc5b28b931742 0xf7443e8881110a 0x11e202dc3f307e2))))) (q (q (q (q (w 0x1d942348551141e 0x4be28c870904da 0x12042358da300c5 0x1764089413f88f2) (w 0x4fc21e8547052a 0x3e43e68d89025e 0x223444c839109ee 0x225428c873719c2)) (q (w 0x347444e82a3112e 0xd4015887f00b6 0x13dc1ac8bf0825f 0x2a3c51e888d1102) (w 0xb1a0b8c62b0cf2 0x215405d807306e6 0x2e841d7815502ae 0x19fc387866f0c66))) (q (q (w 0x62e151846d1a7e 0x223421f84f708f5 0x1fec3c980630316 0x954440878f0efa) (w 0x1f341c7824d04c6 0x22641c88115020a 0x16c097889302e2 0x20dc4448d1d113a)) (q (w 0x21fc1518897112a 0x221a02dc0350056 0xd443f805b05f2 0x349c46b405b8056) (w 0x5c602d812f8056 0x2e1a0c5c57319a9 0x195c30586a50bda 0x4fc126843d0a52)))) (q (q (q (w 0xe4408a87cd071e 0x23540c588cf09ee 0xd43158ead0e02 0x34740a882cb11be) (w 0x2814450419f8056 0x1c415480bb0816 0x17b42ff8ba1075e 0xb6425988d5103e)) (q (w 0xac51d85731412 0x6e60a88c530596 0x29bc093817711a5 0xf645d0881f0322) (w 0x230c4638b651726 0xfcc1f883dd1142 0x23542b6811e82ef 0x1f3409f843d087e))) (q (q (w 0x233c27b8d8902ee 0x23640cf88db0372 0x347462988c911be 0x54401580350596) (w 0x16c08c805b02e2 0xd4097889480b7 0x3ab420288d48233 0x18a08fc02b07ea)) (q (w 0x18ec3cb847d14e6 0xe3c6c4874519d6 0x25ec46a8a0908d2 0x6e4467811f11b6) (w 0x232c468803510fe 0x232208fc3f50056 0x23640a8811f1762 0xac01a887f11c2)))))) (q (q (q (q (q (w 0x225a08fc11900b6 0x16c01a889f0276 0x2c0c594889c825f 0x227c086812f1132) (w 0xa8c08c805b006a 0xa8c08c8d1f023e 0x47c1518293023e 0x47e0c680f680b7)) (q (w 0xd443f8bbb11ad 0x44a097c05b0056 0x18ac3b48a6706de 0x4ee1518a010e12) (w 0x29cc506879700c5 0x1d1c29485a708fa 0x3ab44498391022a 0x1bec234813b113e))) (q (q (w 0x2224447802b1766 0x4642fa83e7111a 0xd409782a300b6 0x16c52c81188057) (w 0x227c0868b0280c7 0xd4015889900c6 0xbe46888035113a 0x347c02d812f0232)) (q (w 0xae09782a30232 0x11c422a8a190e79 0x14645048a831d36 0xd444d89a70ada) (w 0x2d4155405b8056 0x95c47d8b6914de 0xebc5d082970566 0x34bc45e81c91262)))) (q (q (q (w 0x5444c6896510e2 0xd744d380351136 0x22f2031c02b11ba 0x37b469789bd14a2) (w 0x26742b6805b136a 0x226c4d3835d00c6 0x18e01588dd006a 0x1012086c7671219)) (q (w 0x267408689bd1cce 0x252403189bb00b6 0xb7c155405b8056 0xf5c47d8b69075e) (w 0xe3c53c83f11262 0xe2c46e805b1bc2 0x269c01a889b02a2 0xea202dc02b1292))) (q (q (w 0x226c02d81510776 0x2ec401589a7006a 0x269c01a889b02a2 0x8fc243405b8056) (w 0x1c4415589b50d2e 0x1d941d783411bda 0x2e0445e8a4d1492 0x267439d89491cce)) (q (w 0x26ec4de85610a32 0x11c452c8a570eda 0x5442fa856500aa 0xd444d89a70ae2) (w 0x1dc4015805b135e 0x269c02d89af14ae 0x4e43da402b8056 0x10424a4035824a))))) (q (q (q (q (w 0x18cc50540558066 0x18e0b983a880b7 0x2ea086c2a9075d 0x466086811594da) (w 0x9c4706811d1069 0x2b6a097c3990506 0x31dc36b84630082 0x4fe3c288c48277)) (q (w 0x35e3ef80d71235 0x5c62ef80970389 0x292c48083df11c5 0x23141fa88e082e7) (w 0x246c1fc88e282ef 0x5c21d419f948a 0x1cf425d800f0032 0x171c2ec853516be))) (q (q (w 0x13042d087fe8373 0x36941c742518c1a 0x18e0b7806284af 0x5be08e812d0f69) (w 0x216a12ec3fb1649 0x364421d425f8506 0xcf415542638c66 0x228a140c3af07ae)) (q (w 0x3f4480429187e6 0xebc12283d68527 0x13e02785008597 0xd061fb835115d5) (w 0x2aaa1a1c2cb0501 0x8340de438d8b96 0xcf619e8d988723 0x2ada1ddcb7f0641)))) (q (q (q (w 0x373c4d886cd0b96 0x2caa1e8c7510ea6 0x8640ba43e7841a 0x10e4433407580ea) (w 0x9bc13e883482eb 0x9bc13e884487d3 0x49c08d885a87fb 0x9bc13e885a87ff)) (q (w 0xf841ee88a48803 0x113611f87b48817 0x2bf222fce291169 0xf84149447187ee) (w 0x40608082568527 0x149212bc1890721 0x171c73b43918b36 0x35bc0208544890b))) (q (q (w 0x47e290811e890f 0x13061448275103d 0x2e6a280ce430c19 0x7140de80430b2a) (w 0x1b344694515812a 0x14de1a88c608a6b 0x11920a6c14d023d 0x18ac51f403b8076)) (q (w 0x5bc1cd453d8cee 0x15462e38b9482df 0x1b1a0a6c11b0299 0xa24418455599be) (w 0xa0c1cf457984ea 0x19664980648b13 0x5a04ec0b30139 0x16fa2cac18d1b1e))))))) (q (q (q (q (q (q (w 0x4b4615466f8d9a 0x155626185548d07 0x1a1e47f83e311c9 0x1b1e0fe83fb0839) (w 0xb1a12fc25f073d 0x41429846d784f2 0x20d41f48e14820b 0xfa61e08a25143e)) (q (w 0x1c0635b84f713a5 0x216a39bc7bd1731 0x4741ce4761943e 0x2a3470b85448efb) (w 0xa241d0478588aa 0x4a41d0478f825a 0x131c26586408f67 0x5a4161841e898f))) (q (q (w 0x19c0a18de88587 0x1ef637487548f73 0x13d430847c58bbe 0x172c6e047f98b56) (w 0x20de28587328ff7 0x16fa42cc6b11c01 0x172c5ec48679272 0x1b8c3aa486d8bbe)) (q (w 0x222e3748bd890e3 0x24362ef86dd0ead 0x38fa4a7c0b50461 0x1a344ee49578b96) (w 0x111c4f9816892c3 0xecc1cd49658a52 0x25ee35087c892eb 0x2da40908133103d)))) (q (q (q (w 0x6a4c6c8a11186 0x6a4efc1210266 0xe6a4f3c27d04de 0x27ae1d98a2519b2) (w 0x1842438c5df10e1 0x38b40b349f58986 0x28065b48a1493fb 0x31c2501c13310ad)) (q (w 0x6dc1904a09821e 0x28360248dae9417 0x2302507c3b311c1 0xb8c18f4a039406) (w 0x6ec2e583d51bb2 0x29bc1348bda9433 0xf645b288490322 0x28ee13a8a6284d3))) (q (q (w 0x1e8a51ec1b31b85 0x52c1d44a3f83fe 0xa0c138881e948b 0x9f440a4a479186) (w 0x291e523827704de 0x10e2260c27f0981 0xe641cd80ef007a 0x169c3a34a498e7a)) (q (w 0x9d4144801a9497 0x293e1fd89f6949b 0x10ea528c26f10ad 0xd645874a538486) (w 0x29ce50f8a4694c7 0x3da53cc5d30e9d 0x7120a9c153030e 0x2a0e0078a7b8baa))))) (q (q (q (q (w 0x2a462e285d50b29 0x2a7e02e806115e1 0xe7c1418b930035 0x18415b4aab93be) (w 0x2540c6883c959f 0x2b565b481c5037e 0x11c0b08c75153d 0x2c3e218863c95e3)) (q (w 0x6a591c98d073d 0x6fc0e2818d012a 0x2aae5b48aaa964b 0x280e46081211405) (w 0x32f2594c8031955 0x4cc4194b2b83da 0x35f404d8594965f 0x26345238a911663))) (q (q (w 0x2a4645088c31646 0x291c2e285231b05 0x2a464508b231522 0x2cce36a85c31165) (w 0x1d42559c5d31565 0x25ac55987531666 0x190c3488cb89667 0x28fe0f68a3e8d23)) (q (w 0x1d0a140ce810501 0x59a59bc5b70d7e 0x200c6784b399816 0x2d0e0338166967f) (w 0x23f2592cb691649 0x175455c4aab9556 0x2da45b28a03102e 0xd8420f48179182)))) (q (q (q (w 0x30d454d4ab983fe 0x42c0b14b49986e 0x7e42104b4f83ea 0x2ea5abc36103f3) (w 0x662028c05102ae 0x4b412084b51526 0xf5c52283a50732 0x2d661ec83b51c1a)) (q (w 0x28e41cc8a1f18cd 0x1c7c26184fa96df 0xd7415b4b758e36 0x12e023804b107e) (w 0x1d525acce1916b1 0x30ec4514b819806 0x2b844404b879176 0x136401d4b8b9106))) (q (q (w 0x136636f8d9c8077 0x1542533c76914cd 0x103c06b45518b9e 0x2abe3178aae81af) (w 0x3a0a5cac5cb1875 0x15ac53e4b9b8cf2 0x2e8e1e08d9294fb 0x2912149c19d0525)) (q (w 0xed41cc4a45876a 0x615680009767 0x2a7a2aac4e30aa9 0x31741284047808e) (w 0x2a7e0598d8484a3 0xa4a42cc3f910b1 0x138c0234293881e 0x9a65708268808f)))))) (q (q (q (q (q (w 0x216254fc4af153d 0x29cc1cc43498692 0xed45b74859876a 0x6741f0896b0526) (w 0x24240a884b294e7 0x22925b7c911122e 0x55408f40fd81fa 0x3c00c87b4823f)) (q (w 0xe4607a8390976f 0xe7a5dcc03f073d 0x1f241d64bbb84ee 0xea21d6cae10766) (w 0x3b425b4bbd8766 0xe6c51283a5007a 0xf641d983ad0732 0x92431b43ad87ae))) (q (q (w 0xf43da46378d42 0xe6c51283a502aa 0xe961d98bbd0732 0x2bb25e0c56f0965) (w 0x39c5064aed8766 0x9e441e4bc3839e 0xa8c1d7426984d2 0x26ac0a8889e978f)) (q (w 0x1f563ea882e9793 0x35ba528c27d14a1 0x2202037c07b00de 0x382a5e8c3f915be) (w 0x17540074bd78dbe 0x302e020843497d7 0x1d120fcc35b03f1 0x30b61fc8c158d82)))) (q (q (q (w 0x6a23ec63b08f9 0x20c2619c139024a 0x20aa61ac139024a 0x39246a74c478272) (w 0x31866cf88fe9893 0x216a633c4e30c1d 0x1ce2638c123026a 0xb4456f47398dc2)) (q (w 0x49442d4c7596d2 0x202427f4c938272 0x32bc0b24ca58f42 0x32ae073816282cb) (w 0x3122656c02b121d 0x562657c73b0c66 0x32c628e834314da 0x32e600d827111f9))) (q (q (w 0x231a65ec3b51585 0x2672667c93115da 0x169c2954cd595da 0x337e1f9891a99b7) (w 0x338e48b846d1221 0x1dcc4528bd711c5 0x339e2ea8aee97af 0x21f44408a011109)) (q (w 0x2f441fd83f907c6 0x2806207889f1af2 0x194a429c8530ffd 0xfe452f4653962e) (w 0x229a343c68714bf 0x2b7c50183e30efe 0x337a1a3c687068e 0x2f5c48c4b1787f6))))) (q (q (q (q (w 0x2f5e3b98be697a3 0x2404a82830775 0x1741ad82b88777 0x190c67d863c99bf) (w 0x6544594ceb99b6 0x2404680990176 0x33ee36688b299df 0x23fa5ebc5d717ad)) (q (w 0x26c4694d01902e 0x230c49c8b65038a 0xecc1d04d039142 0x345e56a88e29a13) (w 0x346645e8d11116d 0x23ea68fcae311f1 0x34a65dd8d2795da 0x21045374d2f81f2))) (q (q (w 0x1faa420c8a11186 0x59c20681470f1a 0x2f4697884100ba 0x388a3c6c0ff078e) (w 0x318c3d647eb8b6e 0x295a3c6c3c70f1a 0x23f447a8d358eda 0x34e65708d3791ee)) (q (w 0x1d2a68fcae11a3d 0x34e467986b30a52 0x8846814d1f9a3e 0x340e450884111b2) (w 0x26944318a571359 0x190c7348d3715be 0x167c2948d030562 0x59c68f874701f2)))) (q (q (q (w 0x75421087470b5a 0x291c591478d8f1a 0x2f469488409647 0x210c570883e9083) (w 0x349a420c8410f4e 0x21044c68d0395c2 0x1fa61e3840d0fd2 0x8ec3d6804902c5)) (q (w 0xb6c3c683c70fd2 0x1afc3a540498f1a 0x292c6908a110b6e 0x1fa619484208f1b) (w 0x1f92024ca4f0092 0x1f9620687ad10a6 0x25744ac8d3512d1 0x214e5718b4c9083))) (q (q (w 0x214c54c8ae31359 0x2a6446f498d8d82 0x2cd43a2898d11b2 0x21044008783046a) (w 0x43c35882f307ae 0x16dc2d68a4b01fe 0x1f9405381d502c6 0x1ac452583c70b6e)) (q (w 0xd641ab83510e8e 0x1263f484210092 0x1f22053c6c30e95 0x9c04343578d3e) (w 0x1cf2013c3050602 0xf5c2928b350492 0x21e49c8b930eba 0x2842053c5b7014d)))))))) (q (q (q (q (q (q (q (w 0x11ea182c95910ca 0x25f446f843d00c2 0x1aec42984e109fe 0x202c3cf80270d4a) (w 0x1ac43ff88070fee 0x3e42b78c3d1496 0x24428481c50c46 0x6405d84bd0baa)) (q (w 0xcfc34f8b350026 0x17d452b87650eda 0x24e41eb82cd05e6 0x36c223dc3d90312) (w 0xbb466c885b168e 0x3e4553897689ff 0xb2c1cf85eb0282 0x90417582490032))) (q (q (w 0x26b457188d909fe 0x9c35d86c11362 0x1ac405388070f3e 0x1eb419180bb1496) (w 0x11ec435895d10d2 0xbcc1e3873f0a4e 0x2e4c49c83d7059a 0x71227fc3d90312)) (q (w 0x1d74099808b0c26 0x2cd441980bb0eca 0x2e843d682cb0646 0x13fc43289a31a96) (w 0xf1c0ad8b930312 0x13fe1eb83d905e6 0x1aec403879f004d 0x22fc52586b1014e)))) (q (q (q (w 0x22ac45b8a570eda 0x7d40f484ff17fa 0x105410181ff03da 0xb361eb82cd0092) (w 0x13fe0998289073d 0x13b404781331505 0xb9453789391726 0x210c41d886916d2)) (q (w 0x202022c3d7008a 0x20631180df0ade 0x17542848091070a 0xe9c478800d0766) (w 0x2ec1ab869f166a 0x1c4c2fa8ba10eca 0x62447b8d3711ea 0x1f040998a7a89db))) (q (q (w 0x2fac59245eb9066 0x1ed2309c9df0036 0x339c0e246c38266 0x1c6c35986c315be) (w 0x17ac52b876d0c26 0xb945d08a6f011e 0x24e45c98b6907ae 0x145406a89ee8c27)) (q (w 0x216c0e2828316da 0x29bc047861319b2 0x2e4c2768b691742 0xf5c1ec873f1272) (w 0x32cc0308b7481ab 0x1ffc450880b0c27 0x292c66e87eb15da 0x1d943b688bf0e22))))) (q (q (q (q (w 0x22dc17285f514ae 0x3545fe88ab1146 0xf1c293840f02b6 0x80c02283d703fe) (w 0x284a3f2c1e903ea 0x1f92420c7650466 0x1143d68323066a 0x10540ff81ed078e)) (q (w 0x7a40fa8203059a 0x4c4e640458092 0x17d43b2833f166a 0x1d92024ca5d11ea) (w 0x13b42fa82cd867e 0xf64207804911ea 0x2e42024c93907ae 0x24e42f580d50bea))) (q (q (w 0x29bc0478ba1139a 0x2da417282df1742 0x149c207815b0092 0xf5c1fc83fb0e7e) (w 0x114c4bb40d59726 0x32dc02b80610086 0xa0c1d083b311b2 0x336442d8ab7011e)) (q (w 0x2da417282df0176 0x62406a88f710d6 0xfe41fd89391726 0x22ea06ac3d707b2) (w 0x1a9435988af0106 0x228465b871b00c2 0x1bdc38888bf15da 0x17d452b87650eda)))) (q (q (q (w 0x22e417282df116e 0x104c20880d51146 0x1141eb83f907f6 0x3562f68cfe8107) (w 0x13b61eb8b350eca 0x17ae0a080f902c5 0x13b412082cb073e 0x1141eb80830826)) (q (w 0x1f9637083ba89db 0x207a421cba10d85 0x1dea40fca471a12 0x1d943af84950e4a) (w 0x33f403085ed101e 0x34c06d881f196e 0x10d404785e1038a 0x10dc5d08a6f095a))) (q (q (w 0x24e4301873f0a4e 0x1d7a407cb691726 0x1f9406ac77b01aa 0x103c421880f001e) (w 0x2e4c49c86030e7e 0xb945b483d90312 0x104c20884ed07ae 0x13b6041804507f2)) (q (w 0x203e1418cef0641 0x3b40788bbb0685 0x1c8c394880f1056 0x1d943af877b0e06) (w 0xb9416f8cfd0bda 0x103c27688a316d2 0xfe41fd84130e7e 0xf5c1ec80830c06)))))) (q (q (q (q (q (w 0x4cc2c44045808a 0x2ec2ea8b4a8107 0xb9c1758019139a 0x214e2cc8a1289db) (w 0x1c761ac86bb0e39 0x23c4288a830fd9 0x1a7c05d89cd16d2 0xf641eb8189067e)) (q (w 0x214642e89391726 0xfec08585b90349 0xf64458817b03ea 0x263c38e89e310a2) (w 0x17d452b87650eda 0x2ac05284e909c6 0x1294251849d015a 0x13bc4c3471d930a))) (q (q (w 0x30ba022c0450e3a 0x33743f58a1112be 0x30bc50844ef9496 0x3a32358c6b10692) (w 0x1db43af875d0bf2 0x21467348cce8e3b 0x1d040b38dcd028d 0x1bdc38f871b018a)) (q (w 0x214449585f50eca 0x1edc38e893306c2 0x103405e81ff0fce 0x24944258ba10f5a) (w 0x214449940c5808a 0x3e456f8cf4881b 0x1034208868702c6 0x1db43b289330dee)))) (q (q (q (w 0x7544958a570bea 0x1036022873f039a 0x1ede3b68a571255 0x13ec1d28acf118d) (w 0x1fac38f87ff1016 0x247c4928a4b19ba 0x180c3db89331256 0x2774370892689f7)) (q (w 0x3524047837b0dfe 0x1f9e3b6871d0eba 0x21763598cc3125d 0x229c3f389330e36) (w 0xca427d83fb0d0e 0x28c19183350662 0x11439f840d018a 0x34143bd40c59742))) (q (q (w 0x33fc2f6875f0eca 0x1cfc20780c5125a 0x1c0c4d340c5808a 0xc8e3b68a570eba) (w 0x277c206c155103d 0xecc5588bbd1b7a 0xc6a27dc8fd055a 0x2734431833f050a)) (q (w 0x237c1ad80010f1a 0x22fc1a488fd09f6 0x180c5d0852712d2 0x2d0a27dca4b068a) (w 0x10c43c98a0d08f2 0x1e842198003000a 0xd842778e690e2e 0xe352815b09f6))))) (q (q (q (q (w 0x263c73483a511a1 0x167c2db8c630006 0x1d941e687470e8a 0xc8c1f18a570bea) (w 0x1673488d68007 0x10ce4d389a915da 0x13ee07c88d11535 0xa141cc839f0766)) (q (w 0xf8c00184328fcf 0x273400040038646 0x26ec5768ba911be 0xf8c0018420903f) (w 0x17142ea89908007 0x1d944dd881f0e12 0x25f629388bf103f 0x456f83a509f5))) (q (q (w 0xf2c2cf86bb13c6 0x1d1c3a28cdd0fd6 0x17d44be8b031496 0xf8c5d0852702b6) (w 0x7fc0fa81e90646 0x43f344fb8006 0xf2c2cf86bb13c6 0x1d1c3a28cdd0fd6)) (q (w 0x13ec4d48b031496 0xc8c00181e903fe 0xe1f1852702b6 0x2ef46de8cd90819) (w 0x22e415683b31562 0x282c56f432391ee 0x43c689ad191e 0xd1419188d906b6)))) (q (q (q (w 0x21a44ae89870a4e 0xc8a1e5c8f71172 0x7a400088d906ea 0x1ac447b83cb0842) (w 0x1a944c3895d10d2 0x1d142cf85ad0b6e 0x56c1e68a4b0e8e 0x268a191c3e30a4e)) (q (w 0xf8c19187470b5a 0x21a427789b08647 0xc8c202898712ba 0xf8c20384090006) (w 0x39a2001c045018a 0x2614182404583d2 0x1db452b8910818b 0x242c27743238006))) (q (q (w 0xdd60018905108e 0x2f6c41e85091199 0x24e45c98221011e 0x24045378b6516d2) (w 0x293c45283750812 0xca41ac8ddd11c6 0xc48c8849068a 0x238c13d82f686eb)) (q (w 0x1d1448a86a50d76 0x231217bc8491606 0x101c48082f70c26 0x7d445288470146) (w 0x33743ff880b0842 0x292c48589050fd6 0x1fac3ff8a3f0006 0xdd42108a4b19ba))))))) (q (q (q (q (q (q (w 0x24442fa87650dee 0x2414423890b0c06 0xbde00183231232 0xc4270830d01bd) (w 0x17542848ad5007e 0x24e44e68bdb107a 0x2d945b4808f1726 0xf5c4528a6b14de)) (q (w 0x1cfc1fd87df033e 0xc17b83239092 0xb6e0e682da85ef 0x2f1c1bac3c50751) (w 0xbde01582f6881b 0x142c3708a9f13dd 0x2f6c1bd883d09df 0x29bc5b48191031a))) (q (q (w 0xf5c1ec88a516ca 0x240420283fb033e 0xbdc48988490e7e 0xf8c3a344fb8006) (w 0x244c2d684fb0c27 0x103c06a800305ee 0xc17b89130e7e 0x142c1bd87388007)) (q (w 0xe015800281ab 0x1f0217bc6650e79 0x279436684fb8b86 0x26ac4d48dcf0ea2) (w 0x2ada358cc2314ae 0x1d746e785fb0dfe 0x26cc3b387398ebe 0x394c1ea85e28fcf)))) (q (q (q (w 0x1f024bec5fb0dfe 0x373c3a88b670d9a 0x26ac495876713ca 0x1d4c6e7897c931b) (w 0x25f63b3875f0eba 0x243637f890d17b5 0x8ec18187e90f59 0x1fa64c988790406)) (q (w 0x1fa44708aa31779 0x1f9c4be82030006 0x245a3f4c0030a4e 0x278e48d897d9a3a) (w 0x23fa3f4c0030fd2 0xe7c4708d9f15fa 0x282e4608b93074a 0x1bfc00c86df05d9))) (q (q (w 0x1d441eb85fb0e0e 0x1d9c3af875d1b9e 0x1c1e3f382031416 0x1d9c49c890d0eb9) (w 0x42c383891b114a 0x1c1e00187e901f2 0x1c1c49a8d1d1261 0x23f2383c003131a)) (q (w 0x237c3e287e795fa 0x24362d781a48fd3 0x1f9e46f8b650fcd 0x1fa43f38939176d) (w 0x42c48647e79726 0x80c3f388bf131b 0x2e841ec817b1362 0x24644d48933074a))))) (q (q (q (q (w 0xc3588707137e 0x1f9e1268be28e0f 0x1d4c1eb869b09f5 0x26ac3b48dcf0ea2) (w 0x25fc35287ca89f7 0x1c6c12086331372 0x32cc59a8a6300c2 0x7a40fa88171a02)) (q (w 0x2bb4470835d1cd2 0xf5c34f833f0e22 0x1bdc4c988790e26 0x205e57689bc8f97) (w 0x1d92505ce6911c2 0x295c2fa87690f96 0x14c23e5c00309f6 0x145c61889f30046))) (q (q (w 0x1e9c40e8c1f02d2 0xcfc57687109427 0x39a43ae88e10d3e 0xf5c389840f0ef6) (w 0x29ee00189b30406 0x2c8a541ce6911b1 0x39a44508b931602 0xf640bd8a83131a)) (q (w 0x2a5c3aa498d874a 0x1c6c12686a5073e 0x1eb419a83310566 0x261c43488d914da) (w 0x7fc101841517fa 0xf641d2898d03da 0x124c6c7cb14f6 0xf641018d4b075a)))) (q (q (q (w 0x56c3e5898d1346 0x8c473140058e0e 0x24b410188508f97 0x1449a892b14b2) (w 0x255a002c7070006 0x2e4c13448518bf6 0x1eb40ea8b4f114a 0x3264471832916d2)) (q (w 0x39a446287cd1c4e 0x240452c89130406 0x246c48588471222 0x163838003000a) (w 0x9a673483a511c1 0x280c4e1808b1cc5 0x2e7c0ab815510ae 0x21ec5de83b31562))) (q (q (w 0x2cfc55347079182 0x37345ba8a0d00c2 0x1c1c47082ff0b3e 0x105451f87a11012) (w 0x9a40f481f503fe 0x264c43c852702b6 0x1bdc52b8c2312da 0x26ac4d985f50eca)) (q (w 0xdbc26c42698006 0x314c19e82470636 0x215c07c8aa3075e 0x1c1e6cf8083073e) (w 0x1f5c12986910479 0x26e414b816319e2 0x5545068adf075e 0x209c38380e10242)))))) (q (q (q (q (q (w 0xd4405787a311fe 0x1024203834506b6 0x26ac4b6899310f2 0x1a4600188e1137e) (w 0x1a4411785e505fd 0x103c0ad88170842 0x80c30180030a4e 0xf1c203840904d2)) (q (w 0xf1c13482031416 0x246c0028409080e 0x17544d942698006 0x96c15946919182) (w 0x320439c89b0904f 0x5c5db473994b2 0x1d745d786ff12af 0x26363b38d1313ca))) (q (q (w 0x12dc65c8a191481 0x1a845bc49c391fa 0x484290873d01ee 0x2f7404187551386) (w 0x3de1a2835111fa 0x2f7404189c30ea9 0xd4407b88fd02aa 0x1fa446f89570842)) (q (w 0x270e04187b481ef 0xe7c32482430dde 0x1d542ce81ab031e 0x17ec28f836f05fe) (w 0x1fa407b84b90b96 0x2ebc2f140f7931a 0x2d3a324ca591b9e 0x42c11d81a51786)))) (q (q (q (w 0x1d9c4c788bf11be 0x167c1d285270c92 0x56c07b822f05fe 0xf1c0018527081e) (w 0x101c1d28ba114b2 0x3dc101873881ef 0xd845e1890c81ef 0x42c1018aeb02c6)) (q (w 0x317c0d5839e8c93 0x236c2fd851f0b3a 0x1f1461d86d512ae 0x1d543528b011186) (w 0x39a4293815b05fe 0x59c08789f28fd3 0x18345068b49121b 0x10841b08dcd0ff2))) (q (q (w 0x172c56b89570d1a 0x23443f4859f0bbe 0x192445047e99cd2 0xe944688a830fd2) (w 0x2e8452c80031cd2 0x200c0b0852e8c93 0x37344ca87e98f02 0x9ac50c86c2932b)) (q (w 0x1fa2361c28515be 0x23dc36189ad1516 0xbfc2cf8dcd132a 0x261c51f83a511b2) (w 0x10545fe895d10d2 0x2e8432481e90406 0xc293815b01ee 0x29642048407078e))))) (q (q (q (q (w 0x10564be891881ef 0x145c506890d183d 0x192656b860d1b9a 0x30c435389650c79) (w 0x2fcc61d8517122a 0x2084324859f0b42 0x1f34713879111c6 0x244c10184151cd2)) (q (w 0x3dc4858847120a 0x14204840714b2 0x1b7453c400584d2 0x3de3b38d490f82) (w 0x22dc07b8a051345 0x1d742f686ff131a 0x3de5d087670ebe 0x10ca20ac7691b91))) (q (q (w 0x3dc20a89a30406 0x22dc0fa84328d87 0x1448880f70d86 0x20c3ec400584d2) (w 0x1cf42cb852481ef 0x255a134c015048e 0x12ee3e284338976 0xcfc39e824905da)) (q (w 0xf5c49c83910d3e 0x1a5c21946c387b2 0x373c3a885cb0fb3 0x5923f4c75d0ea6) (w 0x1d420aec15f02ba 0x1d4c5d78dcf0fb2 0x165c39e415f8eba 0x1f664a781c48b2f)))) (q (q (q (w 0x26e2486c0031619 0x1c4453182410fe2 0x1a7c19f88ff166a 0x1c4c37b83d701ee) (w 0x2cec05a8960929f 0x10242788231019e 0x24d434382ff080e 0x167c2d086a5129e)) (q (w 0x25fc306860f0e36 0x56c48683a517f2 0x104c2088527081e 0x26cc4b6887b10f2) (w 0x1d7c2ff85ed14ae 0xc4d5875d0dee 0x2436001891b000a 0xb2c12485590e79))) (q (q (w 0x23ac590495787ae 0x9345f1897f0566 0x1ed41cf80330082 0x183c27989571406) (w 0x67443d87650bda 0x2ab45c983a511c2 0x9ac64883ae92c3 0x17fc5bf870702aa)) (q (w 0xe94470887b0eca 0x542908aa892cb 0x1ca437f83470e0e 0x1a1c4b287030e4a) (w 0x26fc61189b312c2 0x11a1a3c3a5033a 0x253c49a84070812 0x18435284c312fe))))))))) (q (q (q (q (q (q (q (q (w 0x1bdc65b871f0e36 0x1dec30185f50eca 0xe9447083470e26 0x104c2088003081e) (w 0x26ac48d8005121a 0x17b450240478006 0xc52b875f1366 0x17d450289b2868f)) (q (w 0x11dc29847078bda 0x1c445e0897f0e3e 0x1d9437b86b10eda 0x58c0a081651356) (w 0x1d9223bc9ab0bea 0x11dc3bd8707155a 0x104420783a511c2 0xb7c172810b0826))) (q (q (w 0xf8449a891b07ae 0x23041a383f711fe 0x1400189ab008e 0xebc4bd873c808f) (w 0xf6407b8d4b0722 0xf8449540f787ae 0x29646e484fb116e 0x387430843478ed2)) (q (w 0x26b223bc4f914ee 0x20c27f88f7194e 0x2e4c1eb824110b6 0x1fa464083a511b2) (w 0x58c0a082ca89f7 0x1ac61cf80f91086 0x1c82383cb9309f6 0x5c400d472989e6)))) (q (q (q (w 0xba417384331086 0x26340ad82310176 0x24e45c983d71742 0x36d44c5417194da) (w 0x167c29487550c86 0x3e41cf860d049a 0x1eb40ea81d902c6 0x21d44c78171017a)) (q (w 0x5c649c8ba1131a 0xc4401c87d905d9 0x9043aa87b51b6a 0x3e4306839f0b3e) (w 0x11dc3d6830303b2 0x56c0b88c6318ba 0x2e4c1eb8ba1081e 0x934358417194da))) (q (q (w 0x2e844c688df0566 0x10ca0eac3a51726 0x167c2ef860d18d2 0x75438d86a50eaa) (w 0x1c1c0b883350662 0xc1a384130822 0x1449c804707ae 0x756361837c82e3)) (q (w 0x149c49c8a6d02e2 0xc0028047068e 0x1bdc4f4883882e3 0x1a94321871b125e) (w 0x14a41cf8755049a 0xc0c30680f90b3e 0x28643bf437d83b2 0xbf43aa839f11ca))))) (q (q (q (q (w 0x1c6c15986a5049a 0xdf43d683350662 0x24cc1d288c708ee 0x24ac49689251096) (w 0x10445d0898d02e2 0x1402383470826 0x312c61241718006 0x3e460f837d8a2e)) (q (w 0xacc0aa8b208d63 0xe7c1268cb90d87 0x1e4440488210d62 0x32dc02e80610f42) (w 0x263c46f88fd0106 0x2e844c6873910ea 0x1a342f846b1874a 0x2dd437b89e90866))) (q (q (w 0x1e843c88809105e 0x32dc3e2805d00c2 0x318c1d288d911ee 0x1bdc4f4470798fe) (w 0x1a3435284330e36 0x1f142cf8bf30eaa 0x208446588c30c92 0x192663f8c630f22)) (q (w 0x1ed40a08c5311f5 0x3e4099812102c6 0x1a946f384328fb3 0x9b435a87d70b0e) (w 0x23ec27f846d11f2 0x58c67882350f6a 0xa5c1d7814102aa 0x1f641cf824d0566)))) (q (q (q (w 0x318c3d188e911da 0x1f6665b806118fe 0x1a34123836f0865 0x1ed40a087ff075e) (w 0x48461e8163183e 0x1b0c3da424781f2 0x91c1cf8a41049a 0x19243ec87c50106)) (q (w 0x1c1c3fc84770f46 0xe943588c6318fe 0x1c443b242479742 0x314c3468269054a) (w 0x1ed40a08305075e 0x3e40908163183e 0x26a43fc89850a4e 0x3cc5af89a684d3))) (q (q (w 0xa5c2c383af0866 0x20cc4d282b30d6a 0xe7c5208adf049a 0x235c23b87a304d2) (w 0x23d43e28ae10106 0x26144ac89a31352 0x2e844c6824710ca 0x5c41ef84070812)) (q (w 0x11c1a384130822 0x145a079c003000a 0x307c6e681470416 0x1ce45fb88be828f) (w 0x14c20b8c15f0ece 0xd0c29e89ad18d6 0x2af40a087ad12ee 0x23dc0b182db0476)))))) (q (q (q (q (q (w 0x22e446c83f70216 0xd1c2098869130e 0xbf4159420b8006 0x8ee19a83310e36) (w 0x1d941d7864f11d5 0x190c59a87c91176 0x1d5412682411b6a 0x13cc2cf8529073e)) (q (w 0xc0c307860d01f2 0xbcc11d87ad03b2 0x15c41d8c5d07ae 0x228465b8061115e) (w 0x304c407423b874a 0xe7c076813d152e 0xacc352824d0eaa 0xf6419a83310e36))) (q (q (w 0xf245c342479142 0x3e42cf8529073e 0x1eb40ec83030c1a 0x228c5b28a6b048e) (w 0x56c41d84770476 0x1d9c2088527081e 0x11c0b883a502be 0x2fdc002841318ba)) (q (w 0xe9407981710416 0x51a105c005008e 0x16bc50281630606 0x82c49688a70216) (w 0x3cc00183470826 0x22f20a3c005008e 0x12b4290815514ca 0x161c1cf85e30506)))) (q (q (q (w 0x58c11a851701f2 0x1e2c50687831042 0x22bc5048dcd0f22 0x184456b85ed09f2) (w 0x22fc450859f0c1a 0x20ec45888ab1172 0x101c204896b05fe 0xe940a383c707c2)) (q (w 0x56c11784130a4e 0x57c3b38ba1081e 0x11c0798003068e 0xbdc1d74147800a) (w 0x1d946a583910502 0x17b41ec8ae116d2 0xfdc502892b11ea 0x51c4d188b707c2))) (q (q (w 0x11c1a3852702b6 0xe0798003000a 0x177c3068c6917b5 0x1cc1e240f38b3e) (w 0xebc1d3883d11d6 0x1d9448487c912ae 0x13cc27b87c509ae 0x1c6c3908bdb0dee)) (q (w 0x3cc3aa86a51b6a 0x244c424898d1232 0x2e4c1eb891114b2 0x104420989011272) (w 0x11c0ad840f000a 0x256c48b40738006 0x2f6c36a875501e6 0x244452c89130f8a))))) (q (q (q (q (w 0x1bdc60e8914828f 0x161c4f48b951422 0x24643fc8477028e 0x211c4858849131a) (w 0x244452c8913120a 0xc4a0a3c3c702e6 0x1c7c307820b8dee 0x101c2048146846b)) (q (w 0x11c209841100e6 0x1e6a039c003000a 0x37343fc8029017e 0xb6c0b481a30a66) (w 0x5ec4be8919169e 0xfdc08585af07b2 0x1cc20588a51202 0x296448980050826))) (q (q (w 0xe00180471222 0x752002c4f90c21 0xa61ec81891272 0x2eda001c02b0005) (w 0xaf405d89ef0dd2 0xebc1a18ba10576 0x6245c9840d0752 0x11e1eb82e507b2)) (q (w 0x1d943ae87690c01 0x29b449c804706ae 0xea41e283af0542 0xb041e2404787ae) (w 0x2f9a039c3a9075e 0x292c1a441478ece 0x292c4af40a7814e 0x106c622817b8fd6)))) (q (q (q (w 0x7b40bd41d58006 0x2f3a11dc41d0836 0x270a123c5d50122 0xf5c5c9808705c2) (w 0x88412387c084d3 0x9a43ae871d0dfe 0x2e8429385f50bf2 0x2cba134c75f1a92)) (q (w 0xecc4ba89cb17aa 0xa9675d80008543 0xa844d48d4111ad 0x25d451289de8543) (w 0x91a15dc8df0766 0x295c1504247895e 0x231a134c00304d2 0x232c4688a9103aa))) (q (q (w 0x75600189c1107e 0x2f5415eca470731 0xaec4e081d50766 0x2f423d41d58006) (w 0xcfc1a889cd0176 0x180c53683d71556 0xc0ea8d41131e 0x207c2fa87651742)) (q (w 0x7546a0852702b6 0xa845d080030bea 0x75600182690eda 0x4f4134c155075d) (w 0xc6c1908037067a 0x1b6c063828515be 0x22841a5878d1176 0x5ec45188bf15c2))))))) (q (q (q (q (q (q (w 0x7b40ff8345014e 0x20ec458841d0836 0x56c0ea88b71156 0x2362053c0030a4e) (w 0xc4ed417b93d6 0xc840478e9883ab 0x1e344d68c8f0db6 0x7b41a2834b11ee)) (q (w 0x107420d8cd70a6e 0x21a44c3895d0006 0xf2a150c86b1172 0xc6c66c81bb05c2) (w 0x323c36d8adf0642 0xd2c47b878d10c6 0x335c29b81ed068a 0x26c4150841d0836))) (q (q (w 0x21a445c817b1a82 0x29c4d1895d130e 0x29e0ea800302b6 0x23845ea8a510731) (w 0x350454442a1941e 0xb044ed89b28583 0x2d844c142c18006 0xb044d542f78b8a)) (q (w 0x29e05388c10542 0x2da40418b931065 0xc0e37f84328583 0x2442182c02b122d) (w 0xcf6182802b1a22 0x241448c80030475 0xcf4015890b108e 0xac489423b814e)))) (q (q (q (w 0x29c11d81d5067b 0xd1e015891a8477 0x3462053c0a70476 0x8ee05387691b92) (w 0x228457083591145 0x8ec45f8d410836 0x29c3b48dc90006 0x167c58f8db88477)) (q (w 0x26da1a4c20315ae 0xf265e6898b0d9a 0x32021e5c15f014d 0x276c0bd440d93b6) (w 0xc1e5840d1a82 0x29a11dc23b014e 0x29e11d88a5082a 0x244a1e5c0030839))) (q (q (w 0xac11d80a703aa 0x7562b782be814f 0x29e05381f50795 0x1d9451786610929) (w 0x2b64470423b875e 0x1ac13c8042857f 0x134c26b88cd0356 0x25405d83731b7a)) (q (w 0xb7c1728bdb0312 0xf5c49c83d9107a 0x6ae5b488491726 0x1d9213cc7671445) (w 0x1b3447e43cb8bfe 0x2052206cbdd17be 0x4c43d841187f2 0x23d2004c0110012))))) (q (q (q (q (w 0x21a009c9ab07f2 0x21e52b82c10a4e 0x1bec1c4846709c1 0x24459686230a9a) (w 0x10cc388800d0a12 0x1a7c59a89cd0176 0x1d9419f83570312 0x17d472083d707b2)) (q (w 0xb341eb42c18eda 0x27340ea8114859b 0x4c2fa82c1059a 0x29c00480870a4e) (w 0x6cc6e187b4810f 0x4a08ac1330242 0xf6c350873d0a42 0x9f413784b7031a))) (q (q (w 0x17142198115073e 0x2b8400480870baa 0x10445014013814e 0x2ec2848080810f) (w 0x6240d883850866 0xf5c1ec876d05d6 0xb344e68e4114ae 0x1ed4207815b0bea)) (q (w 0x29c00481330242 0x24e41248d768103 0x4843da808107ae 0x29c00485270266) (w 0x1d942fa80f68103 0x24e42768b3507f2 0x180c1eb8a6d0092 0x45421940498012)))) (q (q (q (w 0x12404085d50b8a 0x29c004852702b6 0x1265d087b48013 0x2065b480831726) (w 0x6fa004c0130012 0xb2a009c1c3019e 0x48409980870bd6 0x297410180a7033a)) (q (w 0x309c1504087814e 0x80c001841f19fa 0x90459a87650bda 0x2974043839f07ae) (w 0x260048081014e 0x2448d8323014d 0x29c0d5819e8103 0x13bc5ed40878012))) (q (q (w 0x2e4c49c8b7f107a 0xf5c5368b65174e 0xf14639891914d6 0x244c101808702ee) (w 0x67c4248b690102 0xc207815b0012 0x1dec3ae4009814e 0x2601580088103)) (q (w 0xb0a043cdd50cad 0xe8407c877f053a 0x33e00182770766 0x31cc07bc7b71265) (w 0x1a1c00180cf118e 0x29c00483e301ae 0xe84558877e819f 0x3da08ac2770766)))))) (q (q (q (q (q (w 0x42cf874310ba 0x149c0ad80cf03d2 0x35c3438115118e 0x33e05383e30012) (w 0x24945648c371419 0x16b46e68cff1872 0xf8c0018a350696 0x72c50640f7814e)) (q (w 0x17bc35687fe83ab 0x11143c187a10fae 0x14ac406880b1012 0x31cc67f8061013e) (w 0x16b46e680030406 0x7540b3409f8696 0x3e456f892f013e 0x28246e6834b01ee))) (q (q (w 0x24b410185ad146a 0x45446380cf1872 0xf8c425891f124a 0x2406b86870006) (w 0x2b84343409f814e 0x33e053800901ae 0x144c066824705ed 0x1c74059822106f6)) (q (w 0x3de43d89bf1846 0x1c6c5ba846b08f9 0x1fdc40587a30666 0x200c15b89b919e2) (w 0x3e40b08c8d15be 0x21e44b689930a5e 0x7fc0f6835d0c06 0x3342cf800318e6)))) (q (q (q (w 0x238407b8c7303d2 0xc293815b019e 0x27c05380d70d0e 0x2a8c51540cf8012) (w 0xe8407c8a0301ef 0xdf208ac2770766 0x1e9c3d0881d1012 0x9420ffcc1f157a)) (q (w 0x2034405878318ca 0x30dc2d5860f09fa 0x2f0c0ff8ca90396 0xd2c5048c3918e6) (w 0x58c55e8003083e 0x9344f741ff8406 0x18f432182310d4a 0x167c29481c705fe))) (q (q (w 0x71e29381d5141a 0x1e043eb8cbb0479 0x91e3d087a31046 0x8f2124c5290c85) (w 0x20342aa878305ae 0x17bc25f84fd0c7e 0x92430686110a56 0xac41578061048e)) (q (w 0x71c0b3424781fe 0x3fc56f89b9048e 0xd141a581ff01f2 0x31cc20f8c391412) (w 0x26cc101811511c2 0xc207815b019e 0x35c34382f3033a 0x21e44b68993014e))))) (q (q (q (q (w 0x26004809f126a 0xa0204fcaed1179 0x1db452b875d0e06 0x314429640cf96d2) (w 0x1c843a086b30d72 0x29c51f8af10f5e 0x1fc208ac1ed06ba 0x1bdc388871b0d4a)) (q (w 0x2b7c14280ed1082 0x169c66041c796ca 0x1d0c0c187210b6e 0x4540e388bb0d66) (w 0x22ac0b28aa7115e 0x57461c88b11076 0xc45f8c7306ba 0xfe4451809f1142))) (q (q (w 0x1c6a08ac0a707f6 0x33c435987a30666 0x2b7c15b88031176 0x7b408a80f902c2) (w 0x33c45f8c7306ba 0x20ec455815b0c06 0x228461c8a6b1162 0xfe445183d9013e)) (q (w 0x45600180a707f6 0xd0c40780f11055 0x1d943af87030e46 0x33fc1a288bf0bda) (w 0x2ff445c841f18e6 0x2da404f88a1022a 0x228c5358b6507b2 0xc1fd83f9114a)))) (q (q (q (w 0x205c48d409f814e 0x19ec41b80ba822b 0x25fc0f1895309b2 0xafc3b288410466) (w 0x26f4460887b0e06 0x33c4d9841f068a 0x4544708c73137e 0xfdc47f8a6b07b2)) (q (w 0x56c04f88c103ea 0x103c0048e550006 0xf8c453409f814e 0xf8446040cf87f6) (w 0x2404f80cf126a 0xfc447e4009814e 0xb54306409f9232 0x284a08ac91317b6))) (q (q (w 0x32041e8415d98c6 0x71e1ac841e82cb 0x7b61fb83f11149 0x7b60f6829111c5) (w 0x94648c83f3117d 0x1f145b28e530ea9 0xd4447e840d16d2 0x57c3b382bb083e)) (q (w 0x71c59142819272 0xa41d2828118e6 0x57c3b4819d1726 0x1d9c0b889a88503) (w 0xc004828102be 0x2b8445141718a4e 0x352c1d642919142 0x284a150c3d9074a)))))))) (q (q (q (q (q (w 0x107c55c81cb069e 0x20fc157c5af02c6 0xa4408588d911a2 0xa040b88c73038e) (w 0x57c3b480030a4e 0x5c60ad80090542 0x2c7c4ab8b910e35 0x13ec1cf81b319b2)) (q (w 0x105c5fe81650052 0x1da40b881f50406 0x29c1ec852702be 0x25f404f40298012) (w 0x2eda0b8c2f307e2 0x1d5404f85df16ca 0x103449c8b93131a 0xa40048ba102e2))) (q (q (w 0x11a04fc0a71272 0x238a023c3d91a96 0x27c0e381718056 0x23120d9c0030052) (w 0x31cc0d9802b0356 0x27e0148003013e 0x254c078807301a9 0x16640f188530176)) (q (w 0x29ac1ec87670ebe 0x1d7c4a9885280e7 0x3563b48ab31a92 0x242c489810b055d) (w 0xc63988a5108e 0x1cc12880d50056 0x103c0ad809f03da 0x2405383d91742)))) (q (q (q (w 0x2d9425d40738052 0x296448983f111ee 0x103c0ad8939008e 0x80c0148009014e) (w 0x3540f6404780e6 0xa4039804717fa 0xa600480a707b2 0x11e49983df11f9)) (q (w 0x1b3420683df1719 0x1d9c4f287510b96 0x1b545a4850080e7 0x24ca04fcc5d0d1a) (w 0x6745e88bd707ba 0x244a06ac17305e6 0x2bca0d5c92d07ba 0x14ac0b381d7097e))) (q (q (w 0x2724123860d0c22 0x9344db834b0492 0xe7c56f841f1872 0xf7c0ff80f9021e) (w 0x263c43a82bb008e 0x594039893312d2 0x1054014873f0006 0x231a023c009014e)) (q (w 0xbd2039c8e515c2 0xecc4ba8a250266 0xf4a0b2c19d1186 0x50c3c086b50472) (w 0x19c4f98795039e 0x236c1a485310046 0x307c04f8433172a 0x1f14001816302d2))))) (q (q (q (q (w 0x1fe441f88cb11a2 0x184438b8c5e8367 0x2b7c12688db0492 0xd3c0d980f9073e) (w 0x594570841f1572 0x31cc0e3817b00e6 0x6740148003008e 0x3232023c009082a)) (q (w 0x167c29780f91912 0x80c20b817b019a 0x56c20a804703d2 0x1cfc05380030a4e) (w 0x11e0ce80290012 0x24cc3b384ab17cd 0xa402381731202 0x452066c0a70012))) (q (q (w 0x2f9c2cf85df0b96 0x3341ee89190ece 0xa402380d502e6 0x2402066c0a70012) (w 0x35245ed41158056 0x361c08a816587ba 0x5cc3b485d71566 0x8412a87b8822b)) (q (w 0x24bc6dc839302ba 0x2e343aa8c3b0d4a 0x247c4258c73013e 0x2c4c55c8163124a) (w 0x107c1a787f90222 0x5cc480892d0006 0x3cc18d4021814e 0x1b945ca8c3b04f6)))) (q (q (q (w 0x1ad411c8cbe81e7 0x27cc3ca81430f02 0x5a4298802300ce 0x74c1e9411182c6) (w 0x184411c87150d2a 0x18fc29480070c1a 0x44407f810f0c7a 0x1a9436a8bdb0b0e)) (q (w 0x2414485884705e6 0x1e542f787fe800f 0x7540b3806713e6 0x2f6c346809f021e) (w 0x167c2e58dcd0c1a 0x1f141a480070eaa 0x2ae4482890b18e6 0xf7420f834f0ff2))) (q (w 0x341a003c003014e 0x23c05d409f8bfa 0x1c48a40ff93ba 0x244c20f834501e6) (w 0x4fc08a802107ba 0x2400180cd18e6 0xa4053804702e6 0xf)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8117522257818525302825),(1,46733606772761),(2,508960090381090833),(3,707111875103686681),(4,138544169885721),(7,128657491853445),(9,990878240020267153),(11,128657491853459),(12,128657491853475),(13,1080952980809744496),(19,5435953191798937713921564965306384),(20,102810041983001),(21,53),(26,959366237305086086),(29,125357748953229),(34,725141666776186921),(35,815237849921626137),(36,10872832132),(37,92366560567303),(38,39035750039568),(39,905319193217540233),(40,118209178165392),(42,8560226109437932511365),(45,127558852591779),(49,14563942553),(50,653654103178505948025053118473),(51,9740205152083120300036),(55,564565947767651419570452988041),(57,837769040385900584),(58,55616823408919120069165201),(62,756688309946753156),(63,17181450424),(64,1135039063466442944),(65,99517413433477),(67,69219342083151319486726307),(78,918828892655034500),(79,990912328638914717),(80,8117346603139205333137),(83,46733606748185),(87,14942214005766452543494),(93,95668115996806),(96,8707732492637753811089),(98,64681442464492038264176656),(99,1085494519158710445),(103,837755300987019325),(106,626465668818755271662093475901),(107,1135009372758876221),(110,16980123832),(116,1085494518957662409),(123,6789163017074485960724),(126,7084387492801674715164),(127,4787228078621724427735860002398342),(128,119988322837214792702468102),(130,46733808017427),(134,15503581334),(137,1053962173263577112),(140,8523238021505861419142),(143,968376734759157907),(151,7822248249101699457108),(157,76473450461726245536760008),(162,864785694038827049),(163,139104395952301),(164,1085473625417842848),(166,968376734759198867),(167,127005942292624),(169,945843343459516563),(172,963857191877664914),(175,2097405),(178,633896030576515823008762798139),(182,1040449172606820510),(183,828761848111374470),(184,12081004588),(185,837768498280669245),(186,66498779121444518171295876),(187,9297969753445880012840),(192,1040454672580345928),(193,508966138701799465),(194,10404391531424638001170),(197,1040457422434017433),(203,8080516166485946712196),(207,1135006073687121981),(208,436900844995321877),(213,8264979113515059519549),(220,1139537714150580437),(228,18777313044666874084057513756182519814),(229,53332488216599),(249,184663529318678545),(252,292766963879616529),(253,508960090381066257),(259,1582186419313723367543556622385158),(261,909407),(265,869290396399902854),(279,1008911880453062808),(281,15973703867),(282,508960089575915552),(283,7121258449753059196956),(285,69823657373972798446420104),(295,15168397459),(299,6899798442230055862412),(300,4169256927622238281753),(302,68725986828317),(303,67706524398985722551484512),(305,571996911479325880785394876550),(307,1026932878649893029),(308,14429765779),(309,99516809453715),(310,129208120033446),(313,9445818463007362646217),(316,16980517037),(323,8707894651364685750405),(326,1026919682631073957),(328,815237297414144028),(329,837768491099987997),(330,1139531116543770772),(333,161631296610338),(338,64079931349030277864718377),(341,1035923583082487970),(350,828761847036739624),(354,108307264643142),(360,815240603533221972),(364,1040450275608436883),(365,34636696854548),(380,15503728809),(383,66498742336053757865033852),(385,132507191951564),(386,1884340),(389,81922005672021),(393,1949791),(406,68727060529197),(413,14832672853),(414,15033860192),(416,436884901003075613),(419,16912908412),(425,68726255099945),(427,131403183644839),(436,8707894651363544965293),(437,140754468823269),(438,4169459609948582846505),(439,15168397527),(442,864790095777169558),(448,8117526774615044055188),(450,1080969475564863656),(454,1139539363417530501),(456,117661972979867),(458,15168397525),(477,72846488310230849598759045),(481,869292046204256390),(484,1139541012483276900),(485,15973671071),(486,68725181472797),(487,61026049794084),(490,1139539363417579677),(498,130857454854307),(499,783714856385847430),(500,954862638147510356),(510,7084364968756828586048),(511,8264871014483444801632),(512,8264956589474239889504),(514,68725986992188),(517,810733699196231739),(518,1139541012483276844),(529,8670987623278172209315),(537,15705260236),(538,887298196832829572),(539,109412279795844),(540,950348591616016516),(541,1022406185653944452),(544,153826074712310752356334116195437035700228),(545,15168364691),(548,11953868503918762827780),(549,11953940561512800755716),(550,752191857279156356),(556,8117409660680814141588),(557,1053963823202607261),(559,9335106465116342353948),(561,954875284611965060),(562,1026932878649892996),(563,1026937276696404100),(567,14362935495),(568,292758717542432797),(569,15436792007),(578,9335106465120168443968),(579,68916741670855888258506900),(596,14942340130748496445506),(598,923326993851793540),(601,8523395679932774949014),(602,986377388634980484),(603,1058434982672908420),(605,1139539363216335005),(608,1031423831544315944),(611,55531578957860),(612,65289410679056260041703569),(614,1062975419295498403),(629,1080978822957408400),(630,4564081959202345858818721358971014),(632,1076457628526428294),(638,12396716465226405969936),(639,125906229371013),(650,41875225651914936720597174290861850757),(658,981902380739747986),(666,76473450488741795449864232),(670,9335092958718527447213),(680,1139539363417989216),(691,122060220711059),(700,1035953820524650642),(708,99517413359749),(709,563012082606809147),(714,8043699253277296402579),(715,15168430299),(724,68725584134173),(733,563012080996155421),(734,130304678666405),(735,1053962173800874068),(754,1135030266232471708),(760,201218077835310),(768,1008928926708973726),(777,68725651284027),(795,126459139874987),(802,563012082606833700),(809,71335183677961896250147016),(823,76473450488741795987030100),(833,828761848849571973),(835,1135009372222005309),(840,9298154421375527026716),(855,58830650449961),(866,16980386005),(867,563003284097843229),(875,70124191570778093303955589),(885,9777152703221035737092),(886,14698373267),(888,11342651536),(890,1153060608667246805),(893,1040457421292904614),(894,1085496718316232877),(896,4169419077551936512045),(902,837725059920863261),(916,114906549289008),(917,1040437627063500934),(923,564567156804174040833103331528),(944,67706635115478962163187808),(955,124259243974807),(956,184665178854596613),(958,828761848245592211),(961,14647012050793696116740),(962,571997517122971441599870042246),(963,14794586003383372529668),(964,32040039506528530462162974),(965,14610172612439680614406),(967,1031425481885556869),(968,15089787958356128956422),(971,3252489),(972,3350793),(974,3219725),(975,3350797),(976,14351918195407746891782),(977,14462598659850004201478),(978,3187055),(979,14794640053176776130566),(980,3219733),(981,1062976521022054601),(982,23576378033472625478598662),(983,3219781),(985,828761848245624985),(986,89070240841860),(989,990912329042010260),(990,139102986543277),(991,3219739),(992,128657491935436),(994,139101979648157),(995,7822162666963474751634),(996,128654404575399),(997,37222278565182998539026503336790720652),(998,508960088569380881),(1000,3252519),(1002,3006759),(1003,59380406231075),(1007,837768495126552637),(1008,12953493525),(1009,436884902144081951),(1010,72845344612098279606558853),(1011,743134073912107033),(1013,563012081533165628),(1014,89070240825423),(1016,1062976521022021796),(1017,3252549),(1021,9335038892430503157900),(1022,14352044320389790793794),(1024,14610298737421724516418),(1025,26391030816776),(1026,3318097),(1027,15053020595190753755202),(1032,76473007690320084378886292),(1033,51989713908682455394680964),(1034,774708206148550700),(1036,105785178617339358728527902),(1037,1062977070777917636),(1043,454889953663721510),(1044,1026909785281298532),(1045,729668911339962396),(1048,126454710026372),(1049,117658617004164),(1050,954852191243370580),(1054,810737003167514676),(1058,864780198695960640),(1062,869290396399935622),(1064,1139531116677914781),(1065,122606016749714),(1066,729666712316706840),(1067,1134996176338190460),(1068,99516070330408),(1069,1008895386771816544),(1071,7859015605118302519324),(1075,8634031101779809378388),(1078,9335106465118758871104),(1079,8671001134076987064454),(1080,139103590523037),(1083,65894279507321682803384404),(1093,76473302901278406086074432),(1096,4169292959168036372505),(1110,58337570675921678262050950),(1113,1053962173263609884),(1129,1053962173263708200),(1141,67405547480326508163293320),(1144,1053962173263740972),(1155,1067470223769706644),(1168,837758600931737658),(1171,1053962173263855674),(1180,14698373277),(1183,2877899262524307783696),(1192,15772459218),(1201,4612122903327317114900),(1203,129208187412678),(1205,837764099160416317),(1207,70126147164364328548991108),(1210,12148088980),(1217,1135035763589218428),(1224,1080992568060772464),(1250,508960089374457885),(1251,52594619603403980974112900),(1252,55531511914569),(1253,12148088995),(1255,70730204146695338711990296),(1256,2150158270771006118228631549427716),(1257,508966136890007597),(1258,120410953269398),(1259,1053968771944571045),(1260,1026915284316102803),(1263,8855252395984117997680),(1264,454910295165706265),(1265,132503231758388),(1266,16980517084),(1267,8855252399832945541232),(1268,15973703895),(1270,563003286043754525),(1272,117110136406173),(1273,193140408490553001469529890820),(1274,490945691871977504),(1275,68725181480989),(1276,999917878962200774),(1277,1058471818326024355),(1278,14646858926207812124680),(1279,4169292952571235082265),(1280,9298190421031528144920),(1281,9297974253752610160668),(1282,436900846606229533),(1283,117110337872019),(1286,2877899257575767162896),(1287,1135008823070654504),(1288,2150158270771006118235229424582662),(1290,815240603533221912),(1291,959351393092796563),(1292,76472712330718781350584469),(1293,8412530542063915925548),(1294,140754468774061),(1295,101167217713299),(1296,959366236768223379),(1298,101167217844387),(1299,130857454854279),(1300,9335110950025413558412),(1302,8560320698775009566884),(1303,127008492806294),(1304,8523368657784919367830),(1305,17181843687),(1306,436884902143983641),(1307,140753462059223),(1308,101167217877155),(1309,1062977070777671843),(1310,8670965112976415367317),(1311,118477608307068424572575750),(1312,99517413482644),(1313,1062977070912282820),(1314,12147957907),(1315,815242252061605928),(1316,1017914683003519110),(1317,68725584339004),(1318,8855468579212129091696),(1319,68725181521949),(1321,1022407834921386116),(1322,14429913235),(1324,16980386007),(1325,1031425481885687956),(1326,9298167914030587977789),(1327,1135009365041324077),(1328,999917878962077849),(1329,508967237810921517),(1331,139103590686925),(1332,1017931723486953496),(1333,12550791341),(1334,12550660253),(1335,842268248611356806),(1336,76473302856242410617045036),(1337,837753647693013021),(1338,1085498367583789219),(1339,508966138030858257),(1342,1040449725718405273),(1343,508960088569258013),(1344,1085495069049110697),(1345,67706044513387539006455840),(1346,1085496718383685828),(1347,140754468692181),(1349,454889953395154949),(1350,1040457422299799716),(1351,1040457422434017446),(1353,12349333657),(1354,995382389537726610),(1355,121506639339669),(1358,118209849376921),(1359,515045020690834944425465094277),(1360,508966136889843753),(1362,8560320698774203957381),(1363,328785314464317460),(1367,1031441426414936227),(1368,12349415587),(1369,1153060607928934573),(1370,1062978720179380397),(1371,1053965472738410592),(1373,8707903660214080315556),(1374,328785314934104084),(1375,567044848352607458511412502548),(1376,3578997135614385790996),(1377,14429913241),(1378,1053963823134769180),(1379,3726679198787327729689),(1381,91812442480676),(1382,486444290798067748),(1384,292768064599203865),(1385,118209849376915),(1387,508960090381426720),(1388,3579051196402905620505),(1389,1085497268072390820),(1390,1031448573240443021),(1391,125906229502100),(1392,12148121769),(1394,15905628196),(1395,53332018438164),(1396,12953493668),(1397,436884902009765917),(1398,15503630505),(1399,1053967671761666148),(1402,88515048603696),(1403,8707786535833684967581),(1404,117110337872029),(1405,13221273636),(1406,292766964148150304),(1407,70730425507637967457575008),(1408,508942496047669280),(1409,68727060865084),(1410,436899746758762521),(1411,869292046472691846),(1412,1008928926708973729),(1413,11678236816),(1415,7248584771),(1416,68725986992148),(1418,68726725025851),(1419,1135006066506440733),(1420,8301994210404001357972),(1421,990910129817329812),(1422,584378428746742609997659922589),(1423,16980344941),(1427,67707963425188350933532820),(1428,1324084681813336072),(1429,119686534126683053747281926),(1430,15503868067),(1432,66498963701488990584733843),(1433,633901772974077914509910450204),(1434,131403183644834),(1435,68726255427661),(1436,21442624430088),(1437,2292174757820739162940200003551238),(1438,132506655170758),(1440,75319298277412),(1442,508966138030923824),(1448,105564458917952),(1449,105563384447016),(1450,990912328974688413),(1451,508942496047538193),(1452,12550840473),(1453,6789122479188067115144),(1454,8560262142083443769353),(1455,15772475602),(1457,16175128769),(1458,15772115117),(1459,14832853179),(1460,12550774947),(1461,17181843631),(1462,9298226489421435977940),(1463,8191327245212867690548),(1464,102816082665626),(1465,436884902144073757),(1466,101553938307238249435103248),(1467,66498041337263707544330388),(1469,77380144857966264374894761),(1470,99515735253060),(1471,1085464828586475654),(1472,9335083946572611223604),(1473,17181794535),(1474,1947304459941199242945950717706246),(1476,8892393620598915866800),(1477,761191903399346200),(1479,59243896047190635223023749),(1481,12550643859),(1482,1139536614504374429),(1483,55531041792005),(1484,990910679707459780),(1485,1040457421158719657),(1486,122053374640176),(1487,12349464745),(1488,135),(1489,99517144965253),(1490,8781695141208057897161),(1493,4169401049959085973529),(1494,995408229403304106),(1495,17181679835),(1496,12953264278),(1497,12148048025),(1498,71636418769958504596865160),(1500,108314043383941),(1502,12148088982),(1503,1031417784297619619),(1506,130299711848496),(1507,15503532182),(1508,138548599554072),(1509,71939646596774211337511113),(1513,119687825596956837415600194),(1516,1053962173263904832),(1517,1053962173263806516),(1520,184668477859241989),(1521,328789163828871193),(1522,436871705521192977),(1524,14094213283),(1526,91811972677640),(1527,109406776270916),(1528,70126220964796988389924912),(1529,123314344747336099095494722),(1530,4169419077551936348201),(1531,53332018438169),(1532,508967237542551600),(1533,101167217877125),(1534,1008892082800304153),(1535,6789216997048699789320),(1536,59380406263849),(1537,9335119980317432512564),(1538,2271892346101135253292025345753104),(1539,1677885447),(1540,1359895),(1541,887299847174111366),(1542,2097263),(1543,139103993372892),(1544,386269332112014665571836854288),(1545,1080969475564830879),(1546,68726255222829),(1547,8412490009117514285197),(1548,16174817455),(1549,8707854109071897624645),(1551,53332421550100),(1552,62129588445220),(1556,8412553066102185599013),(1557,828761848849531013),(1558,68726255263789),(1560,508960090515644448),(1561,8855396521617889861744),(1562,1035945024431603861),(1565,139103590645933),(1567,77378373727306169065906310),(1568,141304223629376),(1569,292766965087723561),(1570,292766965087592473),(1571,64381978345502597952192540),(1572,66498890031626628634001542),(1574,508960090515742797),(1575,141304223359040),(1577,15503483030),(1578,12953493670),(1579,34155733401252738070028296),(1580,106114550341789),(1581,7584186447),(1584,9297974255401676275756),(1585,2147688455),(1587,53332622827552),(1590,140754468741333),(1591,328785315336847385),(1592,8265100700813488201824),(1593,508942496181854240),(1594,8449451058406706356308),(1595,1139543212379906244),(1596,563003286043729945),(1597,7969700589106730508421),(1598,99515735310437),(1600,141304223629408),(1601,436899747496984607),(1602,12953493652),(1603,831929559901807477600748306448),(1604,12147916837),(1605,140750441848992),(1607,8264956587270854148140),(1609,8265100711259184210016),(1610,55528894308372),(1611,9335119974267567374380),(1612,436884902009765913),(1613,4169401045560368373785),(1614,1085496718316462281),(1615,9335119953372283437108),(1616,68725986779165),(1617,9335119974268373172288),(1618,2271867584580155762065474714730502),(1619,62129185333289),(1621,144130033160716307),(1622,14228553812),(1623,69823841895464978548695174),(1624,569517103461887646851700859032),(1626,436865108451442708),(1630,14429888665),(1634,6174711875),(1635,125906430894253),(1636,6510313551),(1637,12349350047),(1638,140752387956903),(1640,68727060791373),(1641,68727060734029),(1642,116560380633172),(1643,292766963879583761),(1644,8264956585624875040796),(1645,68725584339012),(1646,68727060914236),(1647,292756518183575569),(1648,15504023762),(1649,110514274730036),(1650,436884902009708561),(1652,6789217054227264012312),(1653,170157966688113974223202846770516189036548),(1654,68725987041340),(1657,68727060865092),(1659,81915763957768),(1660,8302007727800892956829),(1661,76473450488741795449765916),(1665,12148088876),(1668,99517145055380),(1669,11953940565911115702281),(1670,1085496718383702182),(1671,207996898847158477818741964804),(1674,486444289657053225),(1675,544750141209182833666945351724),(1677,982954919004746136508650536964),(1678,16980517095),(1680,68726658211900),(1681,119687235224564391571881990),(1682,11342758041),(1685,436893148548169759),(1686,68727060865060),(1687,99517144072213),(1688,8634058123378244501636),(1689,1053968221517553861),(1690,16175079639),(1693,106115020038291),(1694,125906430894243),(1696,508942496182009897),(1699,127005942374550),(1700,17181712603),(1701,117658147291287),(1703,544758907139085341769740632196),(1707,7822284272946888998961),(1710,8412530538214551486492),(1711,563009332753956893),(1712,58035117792526344540799040),(1713,12349333651),(1714,990909029164441747),(1716,16040943826),(1717,828761847171481701),(1718,7084252354570109820987),(1719,68916741670855888258367620),(1720,579424855127228824541048578196),(1721,7785341243557791547526),(1722,64383085249239957564981382),(1725,954875284611965077),(1727,1071984270166532259),(1731,1153060608600146093),(1733,140754468823213),(1734,941344691298836612),(1735,129205167038618),(1737,828761848581136517),(1741,8032074386990134681119709544562694),(1743,9297974259800998035580),(1749,563005483121025065),(1750,563005485268705340),(1754,15906726075),(1755,6899875013320668119180),(1756,59380406591561),(1759,563003285440069652),(1762,1031441424804323485),(1763,9445818464106941358256),(1766,50583239335955),(1767,17181941965),(1771,959366238043398301),(1772,1139541012483776675),(1773,8855446054062535483441),(1774,8855247895676850700337),(1777,207998410152006948694886785030),(1778,15168364757),(1780,9777071615334374490116),(1781,128658297274572),(1783,117658885513368),(1785,14832083052),(1786,39881424173539168864564062129809916044),(1789,15436292247),(1790,4612172460519162650669),(1793,1035923583082446998),(1794,117110941851805),(1795,3578961117263801163801),(1796,16980517100),(1798,12147957908),(1799,101166211080339),(1800,99516809420948),(1801,68727060865116),(1802,828761848245592197),(1804,12147990681),(1807,68726725025837),(1808,4612194960922160373785),(1811,4169401045560368406553),(1813,9298212976966775767068),(1819,8302025711408915816588),(1820,69219342056131922356371597),(1829,139104395894941),(1833,1053963822531305634),(1839,61963942288379895728021637),(1841,56220954281838906400981132),(1842,563012082607071317),(1844,508942496047636512),(1848,12913157752992712359966),(1855,1085495069049110694),(1856,117660294774935),(1861,283744370790965256),(1864,633901773416916892264778932308),(1865,9335047913369357680668),(1873,77380587593335931865243849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2369356 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x249c2f987290c4d 0x1a940b2841703d2 0x2acc06a8d870eae 0x6ac0b987690bae) (w 0x29c02380070406 0x249a003c0290012 0x1d441f085c30daa 0x1da45598b330ea6)) (q (w 0x31cc039402192d6 0x25ac17980031266 0x31cc1484047814e 0xc02383e1117e) (w 0x2ff4053896b05e6 0x25ac00482790042 0xe0538029000e 0x1c001829301f9))) (q (q (w 0xe053840f0052 0x2ada003c2651a35 0x266a004c5db0b92 0x146c21940218d66) (w 0x11e367800e8053 0x1d42039ca07148d 0x387a053c7c51d22 0xc66a40cd8d76)) (q (w 0x356001802b121e 0x3ce28c856919f1 0x6f2088c1cd1d15 0xe9a08ac03d0072) (w 0x146c0cd413f847e 0xed42c1415d8a3a 0x192c39e4165873a 0x25d20bdc4af08ca)))) (q (q (q (w 0x63c21a41ab826e 0x27c11880b10026 0x10422780138866 0x381422d8b5f0a8e) (w 0x27c457c83b5026e 0x160c6b8409f96be 0xed409b8b5f013e 0x54c21a409f95f2)) (q (w 0x77470140b1816e 0x27c4d340b98172 0x2c642a2856b013f 0x7740ac41b3826e) (w 0x375c041843682b3 0x9d41448436838f 0x2c2451741cf951a 0x73c62981b30a36))) (q (q (w 0x56409b8b1908e6 0x34c11d41b380c6 0x8fc1cf40d381b6 0x6ac09b80d30556) (w 0x151a069c0b5075e 0x34c300851b0b22 0x4dc58c8e050462 0x1672031c06302b2)) (q (w 0x1dea069c51b0b92 0x74e2ee85db0606 0x2e424a800d00f9 0x2cc38187270e4a) (w 0x8fc18b8c1680fb 0x1dec4f887550386 0x74c2a481b300fa 0xebc06987650ebe))))) (q (q (q (q (w 0x77410681db03be 0x6ac09b8b191c0a 0x1d940e9875e80fb 0x146c069c6010173) (w 0x1f403185450a92 0x18e09b8b191c0a 0x36406d87330101 0x1a7435083d71cc6)) (q (w 0x2d7c39e86890d32 0x1774702800f0072 0x27c42ed85c90ba2 0x2c059813712ea) (w 0x4dc28c85450ad6 0x1f2a03ec9f10082 0x1a841eb807d0796 0x381428c873d0d3a))) (q (q (w 0x2c09b8e0d0ba2 0x172400789f10072 0x174405c407d8bb6 0x174406940b98b92) (w 0x1132069ce050b92 0x6f450b83af0072 0x2e40ef81e303ca 0x4dc70280d3016e)) (q (w 0x1f441840b793e2 0x17242198b5f12a2 0x27c405b851917d2 0x2dfc040407d8bb6) (w 0x1a6434e86a1063a 0x285c39e828f036a 0x54c00b815512a2 0x2fa403e800b0022)))) (q (q (q (w 0x27c44ba80b70a32 0x17442ee8e05026e 0x23d203ec5db0b92 0x250c4d289ab185a) (w 0x239c1f6891c8103 0x12205bc687129a 0x14740408dd70106 0x1a743b240b99c0a)) (q (w 0x6a069c6010866 0x2484513858b0e06 0x367c25a88451052 0x34c25c818f13ae) (w 0x71418783d70e7a 0x27c404f80b1037e 0x4dc2a38e051bae 0x113c247808100fa))) (q (q (w 0x151c2a1858308ae 0xed405c807d026e 0x10452940819c0a 0x27c439e8b931742) (w 0x27e03e81370a8e 0x2e8405a80d901fd 0x4dc0e2828f0462 0xed41d9807d1c0a)) (q (w 0x2c42588907073e 0x150c2b5803b08ca 0x27c03e81370a8e 0xe7a05ac0810a32) (w 0x4dc2a380b50082 0x2d6040851900fa 0x70c0e281db0335 0x540068465095e)))))) (q (q (q (q (q (w 0x15ac01d809f016a 0x20428c85470a86 0x2692040c07d026e 0x26ac07987450d82) (w 0x381405b808101e6 0x2d604080f311ea 0xeba05cc51d0091 0x185c00880bb199a)) (q (w 0x352c0cd82210c3e 0xec05881c3038a 0x2e42a38cf902f6 0x3cc1da807d026e) (w 0x14c13688308023 0x146c3da8433038e 0x113c2ba8cf90a3a 0x27c414180111632))) (q (q (w 0x20409b80b51bae 0x46401c8e368023 0x32c42768d4b02ea 0x29b449c809f1742) (w 0x27c41eb83d91726 0x4dc04080f30022 0x461da83b300fa 0x2e84029c2750871)) (q (w 0x27c45c9809f09fe 0x147427f87b48103 0x5542f98164813f 0x5ec0c78a170b3a) (w 0x115423084351a66 0x27c2a3854312a2 0x445d0807d026e 0x19cc19f82ee813f)))) (q (q (q (w 0xa9c237824b04da 0x14644d3862f151a 0x27c31782750e7a 0x460088dc50102) (w 0x21c460780291021 0x712014c9f1026e 0x2fa402083170026 0x12bc28d82950dde)) (q (w 0x27c44f28e05026e 0xa43a987690eaa 0x18c0e2401380fa 0x137c28c851d164e) (w 0xed409b890709ae 0xa43a987690eaa 0x4c219408180fa 0x57401c809c8027))) (q (q (w 0x2c9a01cc1bf038a 0xa43a9876900c6 0xf5c01c851d0a32 0x1b5434c873d0d36) (w 0x2043aa83b50026 0x18e09b807d13e2 0x104147823f075d 0x147401c815900c6)) (q (w 0x1a6c39e83d70a32 0x20400986d50d32 0x4dc4f887550052 0x441da83b300fa) (w 0x4e14480528023 0x4609b80110735 0x239a014c6c10c7d 0xe64a3894d182a))))) (q (q (q (q (w 0x2a02029c07315d1 0x4941cf40638cfa 0x1f61aa882680e7 0x31b2040c12507f9) (w 0x2e6204ec94b0ee6 0x10f4320409f8ad2 0x1b044a1809f0163 0x167c3a4409f928e)) (q (w 0x25343608403013e 0x2764a388a9013a 0x27e1f586c10e91 0x252a05ac5390e79) (w 0x16d404f40d393ca 0xf5c48e80d3129a 0x22a404e8945016a 0x17c204ec947026e))) (q (q (w 0x112404fc7ef0f4a 0x1c6c3498641097e 0xc0418382cf010a 0x23244438be30e42) (w 0x251c29383eb0d6e 0x239c04e88c9028a 0x9d413882410486 0x22a401e8125108a)) (q (w 0x9340988081026e 0x2041eb891c8103 0xf409288450482 0x21633e8e7e8103) (w 0x20404ec02b1205 0x2d61d98a5a8103 0x34e0fe83f70841 0xc72079cb711099)))) (q (q (q (w 0x220a07fc2e5115a 0x1ab43a141198056 0x1aec201874a82a7 0x57607683d882b3) (w 0x59645486cd10d9 0x25220bac6d51115 0x5d4473417b8c56 0x6ce01589108357)) (q (w 0x6d622b844f1a61 0x5620e3cd690eb9 0x18ac55d41d38b6a 0x2524074894283ab) (w 0x1ec33f82c881d3 0xac008890280f7 0x184406582b883b7 0x321a065c20100ba))) (q (q (w 0x1e0c60f880d02c2 0xacc15c829913a2 0x1e220f6c0cb1b9a 0x182c3088161183e) (w 0x203411e878283ff 0xc9c15a81ff09fa 0x373405481ed064a 0x321a054c5ad0196)) (q (w 0x1f743d0880503de 0x7bc0ff41ed8fb6 0x58464141ff8c22 0x30144048c1f0f42) (w 0xd8c15c81ff09fa 0x18ec06580a903da 0x2a62d68dcd19d6 0xe7c1358a3b1ac1))))))) (q (q (q (q (q (q (w 0x32e4a382850d02 0x24f449b88870152 0x76c4a0894d109e 0xac48182f30d4a) (w 0x1452054c94b1276 0x1c414183bb041a 0x4fc42241618252 0x7b61da8a450f66)) (q (w 0x76c30180a902c2 0x24ec01589030d4a 0x43c29840a99296 0x740f68447110e) (w 0x76c4a0802b1206 0x7435f80a8803b 0x25344a580cb0d5a 0x24ec352802b1206))) (q (q (w 0xa143f88948803b 0x24ec00e86b3128e 0xac48186a5129a 0xa14185839e803b) (w 0x240c0ed8941129a 0x16b44e440a98056 0x250400e80a9128e 0x2f8a00ec94d03b6)) (q (w 0x221c3a382fb05fa 0x239c0ed89410b5a 0x240c70c894d003a 0xb422540a98056) (w 0x24ec0bd80e88197 0x1aec4a3894b0152 0x253400e88e70d82 0x2a62d68742803b)))) (q (q (q (w 0x744a681db1282 0x26ec69a89a6803b 0x3a412e89ae81d3 0x3a64da83fb1606) (w 0x1cec28e80870871 0x58607981c0810f 0x5ee14182711061 0x29ca0edc35d15d5)) (q (w 0x386445e81db16b2 0x23744a489bb060a 0x9bc41841db935e 0x3a44de41ed9746) (w 0x76c69e876703ff 0xf40f68831117a 0xe641cd8a1f1c32 0x226c30183b51292))) (q (q (w 0x26d20edc9490006 0x5ec47d83530af2 0xd407b889a83db 0xecc43980f90262) (w 0x4445e81fd12ea 0x3de4a481db133a 0xd2106c25d1379 0xe7c47d893116d2)) (q (w 0x26ec73483f707c2 0x21cc12e89bd0ece 0x8c600888bd03fa 0x24c439e863707ad) (w 0xa140bd83e10a3a 0x26ec53f88fb1cd2 0x4445e81fd0ece 0x267407b88dd0462))))) (q (q (q (q (w 0x22f4106894903b6 0x25240ed899d0022 0x5ee106894881ef 0xed43788dfb00e9) (w 0x7b41ce40758252 0x4a403a88dd148a 0xed40bd88bd00eb 0x4445e417b937a)) (q (w 0x226c001899d04ba 0x5ee4a489bd02f6 0x5ea0edc1311c19 0x21a07bc0f702be) (w 0x34ca043c51b0a76 0x25442a185450b82 0x5ee6a48dea82bf 0x1db45578087038e))) (q (q (w 0x96423889bb11f6 0x20c444d857903ea 0x21cc09c8131024a 0x22f41fd80f7135e) (w 0x21e4a488dd0022 0x57e0af8569134d 0x1d7432b86ff1a65 0x26ec47d876d0db6)) (q (w 0x226c0fa825908e2 0x1474009839d076a 0x21c0af873b0a36 0x3dc4d7887311ba) (w 0x252400888bd07f6 0x2d45588c34810f 0x21e4de80870766 0x299c3a786d102f5)))) (q (q (q (w 0x26bc04385cf0ed2 0x1b144d7408781ee 0x22f404381ff01ee 0x3a2043c9490022) (w 0xed450f83990af2 0x21c4ce80031136 0x1d44de88bd1292 0xc44d83b5137a)) (q (w 0x1d64a48087133a 0x269a043c11d16b5 0x3dc4d7807514b2 0x3a609f839880eb) (w 0x57e03a80f78762 0xec401e8a551061 0x1d4574815f00ea 0x1d64d38075190a))) (q (q (w 0x57e184833705d9 0xcb20bdc1390741 0xcc06f41c787da 0x7b635d8aa08067) (w 0x1d3a0ffc5a30e85 0x4b41cf420d8ece 0x14642b685428463 0xb7c0d6831c8473)) (q (w 0xc12079c84d01e6 0x1dac3ae407580ea 0x13e41af8720835b 0x8f63b5875e8477) (w 0xf62080c1011001 0xf5a121c01510a6 0x1d743af8243166a 0x33742dd81008487)))))) (q (q (q (q (q (w 0x1f542f841018b52 0x1ae03586d6848f 0x1d2124c01905e1 0x1c0c03a425196c6) (w 0x996136807484ab 0x1d2136c5a70a5d 0x18ac03a42818cea 0xa8631880748523)) (q (w 0x1d2155c65d00e9 0x196c03a42af8cca 0xafe33380748577 0x1d2160c66b00e9) (w 0x19c403a42c38cda 0xb3633980748597 0x1d2167c67b00e9 0x19fc03a42d58cee))) (q (q (w 0xbb633c807485af 0x1d2178c67d00e9 0xa8c03a42f58cbe 0xbde31980748547) (w 0x1d217dc70b00e9 0x1c2403a42fd8cc6 0xc0e38780748603 0x1d2182c66100e9)) (q (w 0x11b403a43078e0a 0xa9e15380748617 0x1d214fc29f00e9 0xaa403a430f8cd2) (w 0xc7651880748553 0x1d2191ca8f00e9 0x2cb403a4325951a 0xcde5f88074864f)))) (q (q (q (w 0x1d219fc96700e9 0x29d403a434387ca 0xd8e5c480748693 0x1d21bec7f100e9) (w 0x60403a43898f56 0xb6616c80748303 0x1d21c9c72b00e9 0x28cc03a43a5967a)) (q (w 0xf2e63b8074875b 0x1d21e8cd1d00e9 0x343403a43db95b6 0xf9664e807487bb) (w 0x1d21f5cc5300e9 0x2e9403a43ed9486 0x31e063807487e3 0x1d21f9c6fb00e9))) (q (q (w 0x12cc03a43fd8dfa 0x5b60b680748823 0x1d202dc05b00e9 0x338403a44159736) (w 0x9ce1398074882f 0x1d2222cb8300e9 0x28bc03a42f985f2 0x116e5bd8074889b)) (q (w 0x1d2235cab500e9 0x53c03a418b8316 0x11b66a38074829f 0x1d2086c10d00e9) (w 0x4ec03a447394fa 0x11de29e80748277 0x1d2131c26300e9 0x1e1403a41b98372))))) (q (q (q (q (w 0x11f6576807488f7 0x1d2247cd7f00e9 0x2f1c03a44ab9796 0x136665780748967) (w 0x1d226fce7f00e9 0x21403a44ed96be 0x18e0318074810b 0x1d20e7c1cf00e9)) (q (w 0x75403a407b80f6 0x7561aa871a80eb 0x2ea277c56b0abd 0x397c19082df153e) (w 0x2540c481af160e 0x2ee5d084d109b6 0x2462010c021133d 0x2e844e344fb8056))) (q (q (w 0x14265d08a6e8a03 0x2dfa278cba109e1 0x2e8425645139742 0x14565d088ac895b) (w 0x12da21ccba10871 0x2e8425a44b79742 0x10ee5d0843a896b 0x2c1a21acba10869)) (q (w 0x2e840cb45179742 0xe4e5d08392832f 0x30fa294cba110dd 0x2e846a7452d9742) (w 0x14de5d08d728a67 0xd21e1cba10785 0x2e8410940359742 0x5be5d0816e8427)))) (q (q (q (w 0x35d2131cba104c5 0x2e8423d45399742 0x14ee5d08a4888f7 0x136229ecba11891) (w 0x2e8460544d99742 0xf9e5d083e68a9b 0x4a0dacba10369 0x2e8407f40139742)) (q (w 0x5865d0816081ff 0x2c2a079cba101e5 0x10ac19c81dd01b2 0x15e609882388aab) (w 0x10722d1c54b18f5 0xa520f5c40903d6 0x10040bd45a781f2 0x1d820bdca0710b6))) (q (q (w 0x10060158913025a 0x16de015847d1225 0x2c022ddc56b0639 0x5444d145eb87ee) (w 0x185e12a875a8bdf 0x18ae45c8bfd08e1 0x4444b80031331 0x18c601589131c32)) (q (w 0xfdc2db8afd11b1 0x18c4319cbfd1172 0x54456583aa8c6f 0x96c1a883ab9346) (w 0x225c1da85b711b2 0x18de01589130c6e 0x11b40098e150091 0x268c39e81510a42)))))))) (q (q (q (q (q (q (q (w 0xac48983b50522 0x192e1da878e8c93 0x18de31b86491359 0x18c431b8633112d) (w 0x18ce0ed89128c63 0xed47068a390801 0x8c2200c02b1226 0x100444b42318506)) (q (w 0x18c447b89990006 0x151421e8b7c8c6f 0x6e60dc87548cb7 0x16f43aa465d8daa) (w 0x323c32d865d0aa2 0x23dc09280730a3a 0x244c4d986370c62 0x290412f45518056))) (q (q (w 0xac489863111ee 0x196c5b48c928cb7 0x244c31888f70aa2 0x32022a8c6370056) (w 0x1d4232ec3e104b2 0x1d4c2ec85c714e2 0x26cc09b88b90cba 0x1d4232fc02b1226)) (q (w 0x171c45c8a710cba 0x19764d985dd0bb2 0x1974330cafb0a8d 0x196c1268c8f0a3a) (w 0x236444b865f073e 0x18dc01589130c62 0x10042a8892d0b6e 0x4f2200c63111ee)))) (q (q (q (w 0xec406e413d9432 0x26cc200894501bb 0x11ea200c02b1226 0x137a2a8c1cf024a) (w 0x34ca26fc2810522 0x134424d463186de 0xba4585449b89aa 0x196e1da83a88c6f)) (q (w 0x17be2f7802b1226 0x2a9232ec7450801 0xa9c125465f8d0a 0x26c4201832c8cc7) (w 0x2512332c40111ee 0xa9c4cc800318aa 0x244c33288b90022 0x19962f788970056))) (q (q (w 0x1d0a333c3b10741 0x1aec32e46698b72 0x197620089b111ee 0x19742018cd91909) (w 0x17bc44b8003128a 0x1004015891311ee 0x38144cc46658cca 0x251401589130cca)) (q (w 0x19742018a5d1172 0x197647b84010e7e 0x10041a982f911b1 0x15743b1466591ee) (w 0x1dbc12a83b10752 0xac48983a51346 0x199633289ad0cba 0x21617b829f0109))))) (q (q (q (q (w 0x244c47b80110c55 0x251400189990056 0x18ae2f788970cca 0x236404283b302f5) (w 0x251400189990c56 0x17bc44b865d0cca 0x14a042c02b1226 0xd94585405385e6)) (q (w 0x1d1c200417b86e6 0xefc3b7842886cb 0x27dc200437386f2 0x9444a245ef9332) (w 0x17be20085ef07f6 0x2140de80ff15fd 0xde43b7842c81ff 0x21444b8003128a))) (q (q (w 0x30644a2462b9332 0x22e43158c590006 0x266444b8003128a 0x1f9455b462b8bde) (w 0x24e45b2885b0312 0x2145b48b9307b2 0xcf41b980848cbb 0x197448943738c56)) (q (w 0x19762f788b90056 0x864050859f06c9 0x24b41f183b5029e 0xac48981290cba) (w 0x22e43158373128a 0x28604284010bde 0x23643d9824d0755 0xc44b83b50b6e)))) (q (q (q (w 0xd941e688b886cb 0x28420089991bb6 0x167c5bb43658b6e 0x22e466c874318b2) (w 0xaa43598b0307de 0x3dc6638c55135a 0x2844d884010762 0xcf40428365128a)) (q (w 0x2c2c5da8ab686cb 0x58401881890322 0xc60428095038a 0x3fa0b0c3090a29) (w 0x3cc0e281150176 0x21401e8161012a 0x2da45c9885b0b7a 0x2ee1b2892d010a))) (q (q (w 0x83c62c85171b6d 0x3fe28a831881e7 0xc34018893916d9 0xb9407984010e7e) (w 0x25405d80ff05be 0x2145b48b9310b6 0x1422018c365125a 0x21405d80310182)) (q (w 0xea2018c365125a 0x24b41ec81e1084a 0x1d7c042851706ca 0xd9449683d903c6) (w 0x1a0a05dc0850a2e 0xdc56f40c1877e 0x1a943598321135a 0x2ec19e82830e86)))))) (q (q (q (q (q (w 0x16e404280a11362 0x10044cc80311172 0x2ee1d88428806f 0x244c56f8e131359) (w 0x216c1ec80ed0056 0xc445c85b9006e 0x2664042840116d2 0xd9449680a11362)) (q (w 0xc32488968063 0xde4cc8031128a 0x10040508e131361 0x3b6606871a8143) (w 0xde01b80a11359 0x22e45b483ff08b1 0x21401b859f0b72 0x225c2008365125a))) (q (q (w 0x266401889450006 0xfd457a81c48063 0x244c004808f18e2 0x445b2850916d2) (w 0x2601880850802 0x38840158633112d 0x236420080091172 0x16dc3898ddb0062)) (q (w 0xde1f181008013 0x2a0a050c1db0061 0x244c050889717fa 0x257443488b9006e) (w 0xf8c2db88d9130e 0x262008009125a 0x2419e80110061 0xde1388ae88013)))) (q (q (q (w 0x324a050c1390b11 0x244a28085006e 0x321401589130062 0x244a2802b1226) (w 0x26c4063833c8013 0x26c201bc0850012 0x25da079c009075a 0x25145fe8349157a)) (q (w 0x225c12a80f30ede 0x244c0988c93026e 0xc42db88d90056 0x3fe07c80091362) (w 0x14746b782690b05 0xa0c15a885b052e 0x214520839f049a 0x236403080ff0062))) (q (q (w 0x25dc2db8037112e 0x122c24185448203 0x5862c88764822b 0x95407f80310a86) (w 0x151a15ac0091362 0x2adc15a848d02c2 0xc42818115067e 0x244d882cf04aa)) (q (w 0x1a9463e411581fe 0x3fc4d681150e66 0x244c1678255006e 0x45600489b10056) (w 0x28820b0c4750301 0x1543b2885b03c6 0x584165839f0746 0xc408a85130e5a))))) (q (q (q (q (w 0x29041cd82cf04aa 0x26c4079802b1226 0x45604280ff0012 0x290408a851d04bd) (w 0x244c07f8031010a 0x36ac48940318056 0x10044d688d90202 0x251401885b7006e)) (q (w 0x3cc00489b10ede 0x36ac70689128063 0x10043b789450062 0x26b400489b111b2) (w 0x3cc2db803701fe 0xc636a846a8013 0x332201bcd57133d 0x3c3f640858b5a))) (q (q (w 0xe22079c019002e 0xd7438f40ff8dc6 0x4562ba80088203 0x220b0c2230011) (w 0x1da400441818ee2 0x97e3b980088447 0x2215ac5cf0011 0x175c00443098aee)) (q (w 0x8861108008861b 0x2210ec21d0011 0x1db4004433d8ba2 0xd962e980088693) (w 0x221b9c5d50011 0x141c00443898b9a 0xffe2fa80088757 0x22200c5f30011)))) (q (q (q (w 0x17dc00444258bf2 0x122e30a800888d7 0x22246c50d0011 0x186400445038a1e) (w 0x143630e80088a0f 0x22287c57b0011 0x15c400445158ade 0x15c630f80088adf)) (q (w 0x222b4c5690011 0x170400442298452 0x15de30d80088aeb 0x222bdc5c30011) (w 0x85c00445898b8a 0x85610a8008842f 0x22108c2110011 0x89c004422b8456))) (q (q (w 0x16de3148008844f 0x222dec6210011 0x189c00445c18c4a 0x2631180088b87) (w 0x18022e2c6030bc9 0x180c11745cd8c06 0x173e301877a845f 0x17822c1c6030b05)) (q (w 0x180c2f145d18c06 0x175630185e68ba7 0x16122bfc6030afd 0x180c2be45858c06) (w 0x175e15a8e928afb 0x381a029c3b100a5 0xf840f545e187f2 0xe605b803883d7))))))) (q (q (q (q (q (q (w 0x1d4a05bc40f189d 0xffc3ad42b5856a 0x1b3462d898e8bc7 0x179605b87510d4a) (w 0x1d4c6e7857b01e5 0x182a2f2c0b70bca 0x139c27185e78b3e 0x2de05b85e50ea6)) (q (w 0x15122f2c56b1309 0x14f401a8591036a 0x146402d89f9067e 0x2ac05280c50616) (w 0x1294251849d015a 0x32f406245e58bca 0x127405680ab014a 0xc44784a50946))) (q (q (w 0x17944c080b7127a 0x17be1ff8a608bcb 0xb5c4c7810111a1 0x13a427185e5059e) (w 0x242a05bc0b7127a 0x223a05bc0b70056 0xed4080c93d0006 0x1fa2f2c39915d2)) (q (w 0x24f4627807f8762 0x1222f9c02b1216 0xed401e811d08da 0xc4478e0d02a2) (w 0x7d463345e58bca 0xe7c243888f0ad2 0x304414880351c1a 0x14640088de5064e)))) (q (q (q (w 0x3142f985e51302 0x2b405580a509ce 0x242c25284a3093a 0x31205bc0b70056) (w 0x36c2de448787fe 0xc2c27740db8b82 0x15d427680f289cf 0x3632277c5410712)) (q (w 0x124413f82890262 0x1154192847b092e 0xc9616a81150aa2 0x16f223dc5691309) (w 0x1cda248c3ab0712 0x9d43f645418a32 0x2ac05284868aa3 0x1294251849d015a))) (q (q (w 0x1acc38c44878ebe 0x2dc4c984e909c6 0x13b414886308be7 0x2c0c4c445f58a32) (w 0x13bc60885f507f6 0x11ec06285190022 0xd244c7802b1216 0x2b405580a5127a)) (q (w 0x121c25284a3093a 0x121c0c080b71326 0x264c2da8cc888f7 0x242c0088c11016e) (w 0x2b405580a50056 0x11ec25284a3093a 0x2dc042899288f7 0x24f2243c47b1302))))) (q (q (q (q (w 0x121c06281810bca 0x2ac052802b1216 0x1294251849d015a 0x1262243c47b1302) (w 0x11ac585804f0a06 0x62c4c2446b8ae6 0x147c22880f28317 0xffc352855f1036)) (q (w 0x263c04287190a2a 0x13a42718251067e 0x24f416a80b71326 0xc2c23d89810006) (w 0x128c0c5888f018a 0x29405680ab093a 0xfc05a4085894a 0x9fc4b78655014b))) (q (q (w 0x242c23d829105da 0x1542055c0850056 0x1a941b440ad8512 0x7b462d843d11de) (w 0x264c27284e308f2 0x2d6015890b016e 0xfc32586670201 0x11ec4c0865512de)) (q (w 0x1cba05bc02b1216 0x193c23184cf04aa 0x2dc144847b090e 0x234405a898f0502) (w 0xac48582910156 0x3ca062c08512e2 0x2a1432886d9049e 0xa0405b80ad018a)))) (q (q (q (w 0x2ac46880b5131e 0x2144b8802b1216 0x121c1d640858522 0x2b62d6860a8157) (w 0x262405585f3131d 0x9fc50d4085810a 0x220400188e68157 0x2b84000887e816b)) (q (w 0x149c19081b70376 0x48442a8b6904e2 0x2de09480030266 0xa92062c2dd1615) (w 0x22141f1842103d2 0x4cc090885516d2 0x149c43f80b7068a 0x1d5205bc0030252))) (q (q (w 0x227a079c2711432 0x48442a80f3016e 0x2b8400181290266 0x2da458a8884816f) (w 0xc099812110aa 0x40605b86a50252 0x27a43b281df02d9 0xbfc1ae871b0dee)) (q (w 0x376444e8b8b10fe 0x40444f8a19028e 0x9c45b480b70d4a 0x149c1c5800310aa) (w 0x4a405a81210266 0x4a457080b4816f 0x304c06c80c48203 0x4cc0798844818b)))))) (q (q (q (q (q (w 0x23c1c340d98242 0x108c1718339063e 0x2bdc06281c081e7 0x2c720a3c01915ba) (w 0x66c0a3416d93f6 0x9c40b68c1301e6 0x18bc1b7862f16d2 0x6400e8588828f)) (q (w 0x6ec26a832101e6 0x251c31784cd028e 0x1c4c06c894d0d66 0x484099884504e2) (w 0xdba06cc6a51192 0x484099884505ee 0xe8c2ff81e6828f 0x92c28981b70362))) (q (q (w 0x5b6352831b063e 0x62e2ef801d06e5 0x2c742898157075d 0xbdc0b6824505c6) (w 0x9c406c894b028e 0x1a940908133108a 0x51e108800081b3 0x62c0a387550039)) (q (w 0xb8c1248b1d0a26 0x250a0a3cb6905ba 0x31418f40d981b2 0x1cf2062c1b70642) (w 0xb746fa41578b36 0x6dc10882211616 0x62e1b7894282db 0x62a0d8c73f05fd)))) (q (q (q (w 0x484099884505ee 0x2da450c81b08317 0x144c17b816c8363 0x88458582dd0632) (w 0x4cc42282710422 0x720b6c1b70242 0x5d646480c502ea 0x746ec8147063d)) (q (w 0x149c0db816d02ea 0x4cc42282710252 0x51e0c588c90242 0x5b62938df30001) (w 0x26c609819b0381 0x5d65b48019163a 0x51c0d8816d1299 0x9c4094852701b2))) (q (q (w 0x484099884516d2 0xffc30b40d99192 0x40406c8398828f 0x2d405b884504e2) (w 0x36609081330252 0x16f2080c52d0855 0x54145416d8b02 0x2144f9418b8016)) (q (w 0x6c604287ac8337 0x20020dbc0850f15 0x2143d041bb810a 0x2be04280ae83bf) (w 0x1e9a0f3c0850f45 0x2143c84245810a 0xa9604288068493 0x12a216ec0850ff9))))) (q (q (q (q (w 0x21450842ff810a 0xc6e0428b848633 0x366a18fc08517e5 0x2141034339810a) (w 0xcfe0428a0c840f 0x28fa1b4c0851655 0x2146524387810a 0x11ee04289d088a3)) (q (w 0x2f4a243c0851809 0x21449f449d810a 0x21604281c88947 0x169a0e4c6f70581) (w 0x28f416844a5887a 0x12a408f89968953 0xe7c13a88350b7e 0x243c2df84ff0952))) (q (q (w 0x133670c890e8953 0x25cc1ef847711e5 0x224c1018ad71cd2 0x1d443b3899f099a) (w 0x12a42df89290da2 0x167c18685cb0bbe 0x167c30944a9921e 0x133425489a0899b)) (q (w 0x7c26280888953 0x13363d78448803f 0x19a26cc4d91bc9 0x1fcc0dd40678dd6) (w 0x146427344e38892 0x5f407d81a489cb 0x5f61548c5481f7 0xc2c2b282a908d5)))) (q (q (q (w 0x11ae28781510646 0x1d4a273c57b0b7d 0x11c1dd44e98bae 0x20c41a40478fca) (w 0x2da416889391662 0x1e603c82c68777 0x16fa163c3ff0ebd 0x20d2277c6e10d9e)) (q (w 0x14b650f864b1a7a 0x373c2734551877e 0x19ba273c2230ea6 0x1b542df45658dba) (w 0x16064d087511b9e 0xc8205dc5170175 0x2e4c26d88350506 0xabc39e459b8776))) (q (q (w 0xffc4cb45a7875e 0x25040c688b504ba 0x16640f185810176 0x13545c740bb87b2) (w 0x20d41dd82d10b36 0x24c5b480bb0332 0x16fc0f182df1616 0xf642cc83d705ca)) (q (w 0x160607885a68177 0x2ec141883501ea 0x1d741ec8b690eb2 0x85c1158b0a8177) (w 0x166e28987348457 0x40205dc0bb0ebd 0x28dc4cb41018762 0x266a277c4ef04aa))))))))) (q (q (q (q (q (q (q (q (w 0xf8c277899f1606 0x20d22ebc0bb1252 0x40445a45e5854e 0x24a4581810187de) (w 0x267c2eb89410176 0x2502277c99b09de 0xa1457485d7962a 0x13be05d892909de)) (q (w 0x962097c3b5025d 0x934574894107c2 0x235409788930c7e 0x267c05d892915c2) (w 0x22d4372899b0dbe 0x1d4427789a1014e 0x10ac6658516814f 0x2682277c3b10852))) (q (q (w 0x24a408080a70e8a 0x175c05389a10176 0x2ec49480a71342 0x4061ff855e814f) (w 0x175e10b85170851 0xa441be8e390cad 0x17d620487e28be7 0x166c1d584450b7d)) (q (w 0x1d6c12e8401084a 0xeae05386a504aa 0x2ebc1b7859702d9 0x5b623185bf0c96) (w 0xb32022c0450b85 0x11bc58582a90606 0x135402283ff084a 0x267c22284eb02da)))) (q (q (q (w 0x13542f4416d8522 0x14342b780008b37 0xdbc2cd80db008a 0x2bac0b6899707fe) (w 0x1d432b88d506ba 0x267c01082850522 0x1cfc05386a50756 0x22d405d892907c6)) (q (w 0x5b6142837c808b 0x84139825d0919 0x1a9445a804502da 0xeb40104045814e) (w 0x12bc0ba4021814e 0x118c07980c50952 0x195c19082d111aa 0x5b456f807504d6))) (q (q (w 0x31c14885f309fe 0x25040228021050a 0x1a9405d89290716 0x2682010c4ef014e) (w 0x29c35280210ea2 0x11625c85d28043 0x29e645817d18b1 0x235205dc3df1c4d)) (q (w 0xcd40d840c587d2 0xdc07640f38e36 0x266c01088f30d6e 0x1d3a01bc07f133e) (w 0x16442b240ed86ca 0xdc4f286170ea2 0x11f446a416d9342 0xe0c112814882eb))))) (q (q (q (q (w 0x111437941498726 0x235417883631b8e 0x266c479873f06a6 0xd4c46a426b84aa) (w 0x23cc135837f04e7 0x5b401b899b0042 0x23cc1a980c4806f 0x3164cd816d0042)) (q (w 0x31444980d504e5 0x266c0b680371282 0x20d201bc02111e6 0x197c03d877d053e) (w 0x1ee148827f0782 0xfc4494835707ad 0x15fc05d82d50646 0x22d470c88930b0a))) (q (q (w 0x23cc1aa829101a6 0x1a941be40c5933e 0x1bdc159871b049a 0xb5419183f1052e) (w 0x5b665e82910b0a 0x1dc02d80871069 0xe4c32582d5044a 0xec40b6857f0afa)) (q (w 0x23cc1aa80c51282 0xeb44cf80370042 0x1a5c1b785be80ef 0xbb432a84d70582) (w 0x235413f80750522 0x15f20b6c03700ee 0x23540b6857f00f6 0x250203bc03700ee)))) (q (q (q (w 0x195203dc0c50aa2 0x235413f82ed058a 0x25cc2c284f700f6 0x1dc23489970616) (w 0x267c01b82910042 0x2944b74077875a 0xa44176865508ea 0x12241f9407b84fe)) (q (w 0xbb432a82a30592 0x25cc1d9827f0522 0x265a03dc03700f6 0x1bdc4b982d507e2) (w 0xa44390871b09ee 0x23cc01b86bb06aa 0x267c03d88d50042 0xdac4d040a5875a))) (q (q (w 0x1cf2052c037014a 0x1d4c6e785bf0b26 0x29605280370522 0x31635d83551689) (w 0xed409484c9029d 0x25041fc8c991126 0x25cc1aa8077014e 0x235405289a1018a)) (q (w 0x23cc1d6899f00f6 0x74c45a40778042 0x23cc05289a100ee 0x1de1d6899f0042) (w 0xde01b836b09cd 0x267c010832d11e5 0x844798403075a 0xdc4d0407b916a)))))) (q (q (q (q (q (w 0x13a201bc07700f6 0x29c01b407b833a 0x29470f8940814b 0x268401088f30d76) (w 0x267c03b803700f6 0xde6568021875a 0x22d44798c751251 0x1de1fd83f907c6)) (q (w 0x1ee17882a307b9 0x1192022c4b10089 0x49429e8547022a 0x182a052c00b002a) (w 0x22a2053c60d0192 0x12342db401d803a 0x15ec4c840c9822a 0x15642d1416d86ca))) (q (q (w 0x89c10a8b0a844b 0x15a428c8100842b 0x89e2b785ee8203 0x2292135c2a31a49) (w 0x93405842738056 0x9fe1da8a928163 0x26aa14fc15108d9 0xb32162c3b51586)) (q (w 0x152c29242c988de 0x5a168c73d0b2e 0x1672196c6e30da2 0x4b440a41e183c2) (w 0xdfe0fe8ad686c7 0x13dc5fc820b0c15 0x281c09c88148417 0xc9c29e81708707)))) (q (q (q (w 0x171c27688f08717 0xeb21c5c38b0bb2 0xd8c70643938692 0x23d454e823f143e) (w 0x8fe1da8399076a 0x383205ac8e3016a 0x444714363825a 0x157a1d5c0b511e6)) (q (w 0x45428c83ff0616 0xeac451825d11ea 0x239c47f80b511e6 0x28941c189748757) (w 0x15ac1c543838766 0x23cc1d588f50a32 0x2ac401a438b816a 0xecc29b839d0757))) (q (q (w 0x8fc47143dd8a3a 0xebc1268bec847f 0x59c07c8141073e 0xe0c4618061157a) (w 0x228c0fa838b11da 0x2d447988e30022 0x2d611f888111ce 0x2d211fc5691731)) (q (w 0xe0e57480b58056 0x10a20eec1dd1615 0xe0c0b8438b8aaa 0xf407588148707) (w 0xac47183a9190a 0xe0e1c180b5027e 0x2d41c183b102e1 0x2ae0558074816b))))) (q (q (q (q (w 0x193432381c90e31 0x99c1cf41718d4a 0x320a0e4c547120e 0xc043b2426783de) (w 0xf7e34f82cc8707 0x1124016802302d1 0x19603282b687d3 0xe0a002c2050009)) (q (w 0x13e411a43f38bda 0x150a1b0c361040a 0x1732231c5190ad2 0x12262cc846583c6) (w 0x115e22b81390a89 0x2efa246c5b51609 0x12dc23782a707be 0x195c699845508c2))) (q (q (w 0x146428e851b0026 0x392c43e43df8e76 0x115644e889f1126 0x8160f8820503cd) (w 0x118644985691129 0xa92254c47d04e5 0x132604484af8f3e 0x220a1bcc3790169)) (q (w 0x139e48784d78006 0x3342274c6f706d9 0x2d945ed44ef8b62 0x45427345379272) (w 0x167c23144e78a1e 0x154635d871a8a97 0x15564c1830d1165 0x15562aa83650d21)))) (q (q (q (w 0x124a2b2c4031abd 0xbd626a849b05ea 0x126e4ef8c2b0035 0x12b625684b50ba1) (w 0x265a13dc27b0169 0x10ea2b7c8950006 0xc44c457d85ee 0x32e065852a8aff)) (q (w 0x5a2cbcb950169 0x342c23c459b8712 0x344409447988fe 0x18a068c1bd0a2e) (w 0xcac38c40638522 0x2041cd432b8e42 0x163425740818732 0x184405f801f098a))) (q (q (w 0x5a40d481a50c1a 0x1b6c05a401f83ee 0x69661d80b4817f 0x10120d4ca390169) (w 0x1adc4e9447f87f2 0xa0c02a80b509e6 0x2ee424a405590aa 0x1b4185871f09e6)) (q (w 0x215402a83af00a2 0xb2c37b830304d2 0xd7419188990616 0x11f443f8c55110e) (w 0x1560158883112a 0x114c249854f0e79 0x1b41b781130a0a 0xaec18183af00a2))))))) (q (q (q (q (q (q (w 0x15444a830b04ca 0x2d425d887c80ab 0x224c653836f940a 0xffc2a985cf08ae) (w 0xebc3ae87650bda 0x154166873b13d2 0xc2c132887f0e26 0x2254191889908fa)) (q (w 0xac4418c55110e 0x9a6134889480ab 0x156134805510a9 0x29043aa8de50279) (w 0x15f435286b3113e 0x2d438d885504e2 0xd7444c813d94c6 0xb3444382d50dee))) (q (q (w 0x15f407b805b054e 0x21fc18582d910aa 0xac441889508fa 0xd7437b813c80b7) (w 0x3dc1538887059a 0x11f443f830b002a 0x5644a802b1106 0x5409ec44310a9)) (q (w 0x1f41b74015912a 0x399444f81ad110e 0xa5c15789d50bda 0x15f402a81550ace) (w 0xc2c00a82a105ee 0xac441847d10fe 0x16c28a856b1126 0xa9c09e4015912a)))) (q (q (q (w 0x5444c83230522 0x141424a4015912a 0x182c3cc831e80b7 0x1a34443835d00ca) (w 0x14141828113035a 0x2224249849709e6 0x11f443f830b08ea 0xa5c0158883112a)) (q (w 0x1b405e800d00aa 0x15341cf413d802a 0x34005813d007e 0xfe0158883002a) (w 0x4f614482d51549 0xfc44f8e651132 0x2c2c6f2889305a2 0x17b41ff85ff0bf6))) (q (q (w 0x2c0158883112a 0x5400680550552 0x140c1828498807f 0x1044028876500da) (w 0x146154830b0a2a 0x20c07c8ae710f9 0xacc05a824d073e 0x8f4443835d00fa)) (q (w 0x4f444c8e65113e 0xac441847d10fe 0x1540288893052e 0xfc2728015001a) (w 0x114c02d403f912a 0x17ec585800f00da 0xabc15587650bfe 0x154154803f0542))))) (q (q (q (q (w 0x22541858015001a 0x4e42f38546802b 0x2fea01fc02b1106 0x2fd42b180b50746) (w 0xac44188950b0a 0x223414888990e76 0xa8c43f82bf002a 0x14422e803e80a3)) (q (w 0xffc27b85ed0e76 0x17ec0898015111a 0x173a01fc8950542 0x1d741d483b10372) (w 0x158c2c28125120e 0xabc01f857d02aa 0x1c4c0158883057e 0x44c1ff873b002a))) (q (q (w 0xfe15088950bf6 0x21fc34584e90595 0x5444687130766 0xac4418c55110e) (w 0xebc2ae83a700a3 0xa4444a83ff007e 0x14417e8764807f 0x14601f8291074e)) (q (w 0x33ca02ac2af0ec9 0x157c44f8461087e 0x1d9416382fd0446 0x226401f805500a2) (w 0x223444a873b0522 0x2b7c44c403f802a 0x21f405a86b3016e 0xd7452785510e36)))) (q (q (q (w 0x88c0c0889f110e 0x225408088930ebe 0xac441847d10fe 0x1ddc1d740518dee) (w 0xfc44a8051061e 0x7b43598ce880a3 0x8f41d8889f0e32 0x14427b836d110e)) (q (w 0x21fc00a888d0dee 0x1d94015888308fa 0x1a2c27f887c80a3 0xdb437b82c1140a) (w 0x15643f888d0e26 0x215402a80dd110d 0x155c5de83af054e 0x379439e88930ab2))) (q (q (w 0x5401588830886 0x1441ff85ed007e 0xa1405a4055912a 0x29a427b80ac80b7) (w 0x17b41ff8055113e 0x54446803f00a2 0xb3c1f84015912a 0x1465698262807f)) (q (w 0x21f4128825d110d 0x220c00a889d0022 0xd240a340558056 0x227444a80550107) (w 0x9543b24055802a 0x15f2056c015113a 0xf8c02388851726 0x21fc1a98747016a)))))) (q (q (q (q (q (w 0x224c2d682911132 0x97443e85fb0bfe 0x9444438055015a 0x225400a889d0106) (w 0x142056c02b1106 0x285405683b30546 0x221c041825d10fa 0xac44182f704a2)) (q (w 0x14600a889d112a 0x2262056c3490bc5 0x16b420289c91402 0xfc44680ad0e7e) (w 0x5444e825500a2 0x14602a8893112a 0x31543b7838b0751 0x14444380558762))) (q (q (w 0x5444e802b1106 0x1441e8889e80a3 0x298a00ac015113a 0xcc40d840518be2) (w 0xce41a781b6816f 0x1e2089c7cd0bea 0x5742be4079849a 0x32141d8853b0506)) (q (w 0x1d920aecb6915d2 0x6620d6c23308ca 0x39c430741b9832e 0x8ce010890e83db) (w 0x1512131c3bf0855 0xb7c05a4269886a 0xaae4f383a0850b 0xafe5128a1f0035)))) (q (q (q (w 0x108a168c4cf07d9 0x364c15f42d98c6a 0x30cc15542bf8782 0x267c1d98a25140e) (w 0x246415f889d0006 0xaae17c894b0056 0x27da15fc181058d 0xe6c4ef88bf0806)) (q (w 0xc4a583b11a7a 0xb7c1a989b685bf 0x109a16fc2ab11be 0x2c6b180f101a2) (w 0xaa424d89df18b2 0xec41d48c5501ee 0xc4a582df016a 0x50465a40d1933e))) (q (q (w 0x42c4d483a9057e 0x252c1d880d1117e 0x252a068c99f0006 0x26fc4cf800301ba) (w 0x178c4d440d181a2 0x1d443a9816d0d2e 0x28e400d416d8446 0x6e1df8d3b0182)) (q (w 0x14aa060cadf0169 0x32f44d442bf8b5a 0x2d2068c0d1113a 0x9dc05a42df86ee) (w 0xa0e14180b484ef 0x2d2138c2710169 0x1b7c05a43058dca 0xce637080b4861f))))) (q (q (q (q (w 0xa32190c3210169 0x1ba405a428d85e6 0xdbe37380b4869f 0x2d2049c0930169) (w 0x26c05a40998132 0xdde17985008137 0xa2a177c2f305dd 0xbcc147428b85e6)) (q (w 0xdc61b880b4851f 0x2d2170c2e10169 0xbcc3774095812a 0xc4618880b48717) (w 0x2d21d1c6d30169 0xc5c05a44118daa 0xb8e17180b4862f 0x2d2172c2e50169))) (q (q (w 0xdec05a436786ce 0xc5618a80b486f7 0x2d2046c08d0169 0x290405a408f811e) (w 0x117653580b48847 0x2d2230ca290169 0x144c05a446596ca 0x125e1798b348927)) (q (w 0x2d224cc2f312d5 0x145c05a449b975a 0x131643b80b4895f 0x2d20a2c2f30289) (w 0x14a405a44e9998e 0x140617987c889ff 0x2d21c2c2f30709 0x2da405a4503953e)))) (q (q (q (w 0x116622c80b48a27 0x67a28bc5950169 0xbcc0b9419f85e6 0x14a63e280b482e7) (w 0xd5a29dca1d0169 0x363c05a435785e6 0x12ee25d80b48a9f 0xe213cc2790169)) (q (w 0xb6405a403985e6 0x154e17989d885b3 0x2d2121c2f30485 0x11dc05a445b88b6) (w 0x31e06380b488ef 0x2d21fec3fd0169 0x1ac05a45579b16 0x105620a80b480d7))) (q (q (w 0x2d20c5c2f30315 0x5ec05a405380a6 0x28605080b482f7 0x2d2179c6830169) (w 0xc405a42318462 0x142628480b48063 0x2d2143c2870169 0x1ef405a4047808e)) (q (w 0x4be09780b48ab3 0x2d21ddc3bb0169 0x14dc05a455f8bae 0x5760ae80b48a6f) (w 0x153200dc01b0169 0xf8c6b640b584e2 0xf3406c88a88a9b 0xf362bf894681b3)))))))) (q (q (q (q (q (q (q (w 0x108c1cf82830171 0x28428980b88ac7 0x15fe2b185468acf 0x161602d827711b5) (w 0x195a1e6c3cd1335 0x14ba2c6c05b060a 0x93468441038206 0xf74193863f006a)) (q (w 0x18d417186a28b2b 0x167615588de85c7 0x168e446800312e5 0x16c644f80031341) (w 0xe641cd85530f8d 0x16de1fc8afc8aa7 0x3022ddc5190b75 0xd9c21445c3824a))) (q (q (w 0x84e1dc842b0426 0x144c1798a930371 0x22941da83d9148a 0x21e1da80868373) (w 0x8c450f81a91055 0x22a424c80fd076a 0x11b40a888b681fb 0x383450f812d0092)) (q (w 0x8c6001887d076a 0x1d446e7859119f5 0xd9e3b3861713ca 0x16442e983ff116d) (w 0x1d4c6e7875f0a4e 0xc135887c88db 0x8c404288a48933 0x21645388ab1076)))) (q (q (q (w 0x88c04284991141 0x2161b388bf08da 0x149c2e985910479 0x15ec22285548463) (w 0x373c3b5873f0462 0x4a118c76b0ea6 0x2ba4642873d01de 0x8c445440ef8522)) (q (w 0x1ac5854085810a 0x1ae0ca819702f6 0x81e0268bab040d 0xec40ae8b590aa5) (w 0xc5ac887c82bb 0xbe40ae4231810a 0x21429382311152 0xed469e816e810b))) (q (q (w 0x3bc454800310fa 0x22da042c273010a 0xfe12a88af007e 0xfc23a8cbd08dd) (w 0xc43e8291074a 0x101405688b6807f 0x21446088bf04aa 0xc0dc887c815b)) (q (w 0x23041a980ad019e 0x22a401f88bb010a 0xfe45f802b114a 0xc84167804108cd) (w 0x142c049873309c2 0xfa020c33906f6 0x22fa01fc8bf04a2 0x1264454409384a2))))) (q (q (q (q (w 0xfe01f88a10126 0x602049c425095d 0x229c35d82430152 0x214460803f038e) (w 0x21446080cd1152 0x24c21640ad807e 0x60411580938ebe 0xac1d888a481df)) (q (w 0x13a470988ba82bb 0x3bc0aec5ad02ba 0x230401f83d7050a 0x2b401588a5010a) (w 0x5be359823681df 0x2b4015815d1149 0x57604288c1007e 0x2b4015816f1149))) (q (q (w 0x5be04288c1007e 0x8a60c0822904c5 0x228400083b10abd 0x8a40c085270952) (w 0xac45280ad02ba 0x3bc0b787430b3e 0x922077c0851182 0x2f46a08c430812)) (q (w 0x2ac1da814f1142 0x2c0c35282a51176 0x2c546698a4b19ba 0xfc455883b07c6) (w 0xac45280851182 0x22a4001887d015a 0x6e4453403f81de 0x22a4001887d007e)))) (q (q (q (w 0xfe056802b01de 0x22d415380350735 0xc62042c3a7007e 0x10241c98ced19ca) (w 0x2c542658c431076 0x3042055c8ab0e8e 0x2c5426585f519da 0x106c1ad83930e8e)) (q (w 0x31c45d8d210156 0x112431e40ab9886 0x17c445d84a10d1e 0x1644578b75064a) (w 0x20b44048b2900c2 0x2bc0ef87af0fa2 0x326466b838706d2 0x310c20483b510fa))) (q (q (w 0x22d441d8e690836 0x183202cc35d007e 0x1d542cf845f07e6 0x1ebc224863d0d4a) (w 0x13dc27a84f903ce 0x76c43e8a8b046a 0x101c204841310be 0xd7401f88b51076)) (q (w 0x3f443e40ad9182 0xfc45a885f146a 0x229c2a688a906ba 0x21445488a700b2) (w 0x21402c854d015a 0x20aa056c8a71152 0xa1c0d2853f0846 0xa442e183050b1a)))))) (q (q (q (q (q (w 0x22ea057c03f116a 0x153446080af015a 0x22a404288a700b2 0xf64289819680b3) (w 0x1d542ac84111166 0x230401f88b50142 0x2b4018845e815b 0x22fc02c803f1182)) (q (w 0x15f41708662815b 0x2841cb8125006a 0x384c2638de2815f 0x1acc39087d70c8a) (w 0x3be1888754818f 0x2b406080c71175 0x93441582b901c2 0x284057839f0846))) (q (q (w 0x22d441d835d00b2 0x22a445f8085007e 0x2b61d988a080b3 0x22d202cc08500b2) (w 0x22dc17b803f1bca 0xa2465388ba815f 0xa3c05c8416818f 0xfc45a88a1018e)) (q (w 0x2bc01a839f0766 0xfc45a88bf00b2 0x17841c94059810a 0xc9401488ba815f) (w 0x9345f18203115e 0x16dc1da839f10fa 0x22841a883671182 0xd402c80850766)))) (q (q (q (w 0xa601f88b51152 0x1cf416782af0e65 0x2c2c637850b115e 0xebc0868493052e) (w 0xe7c12680f10326 0xfc45a8563120e 0x285c0aa88b6818f 0x31e01f88b5018e)) (q (w 0x31c459819707b1 0xd41fe80a11056 0xed443e803f116a 0x229c06780aa818f) (w 0x21445480c70157 0x2b4460802900b2 0xa413c40c7810a 0x2792014c059018e))) (q (q (w 0xb8405588c1158a 0x228415382d90496 0x22d445482710766 0xbdc02c8085007e) (w 0x2bc43e40298052 0xd9c46040ab876a 0x16404288a90156 0x9cc04280ad0052)) (q (w 0x28c02f8b288053 0x17e27b848080b3 0x311a042c9cb0069 0xfe01f88b5024a) (w 0x3212051c1d702cd 0xac45280f7007e 0x2fbc0b840298052 0xfbc3a3403f887a))))) (q (q (q (q (w 0x1f5c123829a8157 0x96c03e83cf0d5e 0xd942ac407d8d6e 0x2be0b08028815b) (w 0xa2063c1f50bd5 0x9341be40cf867a 0x3de095802881c3 0xa207ec21d0051)) (q (w 0x4401441259c32 0xc12e88d50023 0xec4464412b90fe 0xa2095c8e10256) (w 0x744644137826e 0xd440a2894a829f 0x57612f875c828b 0x5862bd83650f81))) (q (q (w 0x24ea0b7c56f1285 0x10043af41718b46 0x232400188d48373 0x57612a815c843b) (w 0x2312114c02b17b5 0xa5c5a042318056 0x8de65e8942846b 0xe9c1d482a903b9)) (q (w 0x8f6259837483bb 0x4260858109121d 0x2532121c3070e69 0xaa416142478b62) (w 0x98e2e4802884bf 0xa2139c0d109f5 0x4e414742858b96 0xa1e70280288273)))) (q (q (q (w 0xa6e31782751459 0xa215cc3e30809 0x158c2a14311838a 0x1c4c1e48e088673) (w 0xd9665e89a4867b 0x2d721b3c02b122a 0x504307816709e6 0x1394185831d0bda)) (q (w 0xc2e2b58519059e 0xc7625f84c30c81 0x2af40b380e3067d 0x33dc1cf40e380c2) (w 0x243a19fc24d0562 0x5a203bc3f500ee 0x335c06188d51a5e 0x34846768dad0632))) (q (q (w 0x218420484071932 0x8cc1a4820312aa 0xf8c4cd802b121e 0xd2410183e3083a) (w 0x20d2061c02b0466 0x24e45368b93008e 0xa406189290a26 0x8cc487834904ba)) (q (w 0xdcc1dd40478056 0x11f412c88d48187 0xac487802907f6 0x30c262416984e6) (w 0x243c1eb81691272 0xac119840f0b9e 0x162c49440c38e7e 0x266c02382730186))))))) (q (q (q (q (q (w 0x1fbc1f4863c808f 0x101c27a80c383be 0x28d43908b450812 0x5a653b820306ba) (w 0x23540158d03121d 0x88c494886102d2 0xe0c25d4233806e 0x32641f080290b96)) (q (w 0x183430885ed0e2e 0x80c49487550b3e 0x8cc35280370446 0x340c46a42339342) (w 0xac487820318e6 0x7640d082da84b3 0x137460983208343 0xe7c3aa8e53152e))) (q (q (w 0xacc38d824d0d4a 0x6840d88331066a 0x11f446a835d1936 0xd841e38861081e) (w 0xf5c172851307b2 0xa429488668363 0x9641eb82e50362 0x9cc119802b121e)) (q (w 0x88c01b41b19342 0x6c64d081b10467 0x6c401bc767006d 0x11e4cd80471342) (w 0x13220d8c26b1125 0x9662d48d211b5a 0x11c449812f1959 0x4be0698124808f)))) (q (q (q (w 0x266c16dc07d14c5 0x3540d84361808e 0x6c61b088d501ab 0x235401b83531341) (w 0x266c0d8827301aa 0xb4c0134037808e 0x310c10283190f3a 0x9e21081f119ca)) (q (w 0xf6a023c3b50a59 0x13543aa41b18db2 0x6c42e786e30cae 0xa4420782b3049a) (w 0xb4439941b1806e 0xd4413980bf0502 0xb4601b834506ba 0x11e4199868f013d))) (q (q (w 0x11a427b836d168a 0xa5c26f82cd04e6 0x27e01b82910c72 0xb4404f81b10eb9) (w 0xdb4139409f897a 0x182a0d8c6f704aa 0x173c3aa859f0626 0xd745a286a50eba)) (q (w 0x6c4207827309ee 0x2d5401442d192e6 0x34c2df89290b3e 0x1dc58a874b06a2) (w 0x268435280bf0d96 0xa0409d846f0ca6 0x6c404f82d1074a 0x27e4b980370522))))) (q (w 0xdc04f806311a9 0x105401f807480c7 0x13dc19b835904f6 0x2354176806304e6) (w 0xfe4b98037013e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8117522257818525302825),(1,5704785945),(2,508960090381361169),(3,119989614136321549866778630),(4,8191345279406278180960),(7,128657491853445),(8,14295670812),(9,1031440325292630162),(10,1245208),(11,128657491853459),(12,128657491853475),(13,8855306449624738168876),(14,9298023757608678400028),(15,2150175606162427520306108589875220),(16,140751716917332),(19,9866217760640004529395024832960152304634499923974),(20,1277980),(21,53),(24,139103993028652),(25,62870636617056572025176197),(26,117110136389781),(27,125358553333825),(28,9298185939430253527085),(29,125357748953229),(31,954873078675570753),(32,596759038434526569028840988716),(34,1058467422695293025),(35,1031440875048345684),(36,10872832132),(37,92366560567303),(38,39035750039568),(39,905319193217540233),(40,110620881936336318045208621),(41,959372835649060904),(42,16174817461),(44,1324098425842901009),(45,125906229436460),(47,508960089106317320),(50,79791760641907464358526992),(51,207996898847158481117142654980),(53,4706061302308096830037340319866924),(55,564565947767651419570452988041),(57,117110136406163),(59,8449563617605091598397),(60,70125113921492577663721509),(61,16175161513),(62,508967787566571561),(63,17181450421),(64,959372286095695936),(65,16174997600),(66,117110136447125),(67,815239503753142408),(70,79724056453164),(71,86321394720812),(73,1153027618217132076),(74,86321126219820),(76,112709405286444),(77,112710479093804),(78,12886376512),(80,117110136152108),(81,427859558866821128),(82,564567156693471053442960220256),(83,53332622934033),(84,68726725288021),(85,68725651234845),(86,139101979017260),(87,106113677393948),(88,108312969183333),(90,887308643468460076),(91,2324550983508281131014),(92,117112149655684),(93,4169401045560301297689),(95,132507057823788),(96,125906229297196),(97,147018765717202796134146932037802533191686),(98,4612194978516494032937),(99,508942495040905241),(100,77380144776888824685133920),(101,97926681151977605124653077),(102,68727060570157),(103,121510329843740),(104,131955623895152),(105,436884901204434973),(106,116559574630465),(107,1135009372758876221),(108,475423684476616318183826481196),(109,9445732885817342435424),(110,16980123829),(112,129757741654053),(113,22064593493086942638841872),(116,12349513891),(118,1153060608667132000),(119,1139531663480758316),(121,279807092200176525571002597382),(123,117108257234972),(125,27807507726155288311701523),(126,88520954478620),(127,139103590523081),(128,118211795796064),(129,50583239368723),(130,46733808017427),(132,954862078995406869),(134,1433750),(136,34636696854536),(137,119687825542893848664432646),(138,119311307448416),(140,12080840728),(143,968376734759157907),(146,12147957788),(149,76169152746272812272721960),(151,6678410458756521787437),(155,117110136283164),(156,564565039892505934498391826477),(158,1031448572972146821),(159,12349382819),(162,1080969466973888553),(163,140753663352928),(164,132504104665241),(166,968376734759198867),(167,9298023796643555967004),(169,68726658211932),(171,15168397467),(172,563012082002665501),(174,16980516960),(175,1053939631060721826),(176,1139539363417997408),(178,76473450488743443911147548),(180,18777536190792338571290302114036916230),(182,139104327958624),(183,117661972824216),(184,954873085051469896),(185,837768491099988013),(186,116560379936808),(187,9297969753445880012840),(189,97318121750572),(190,12953493679),(192,17248559200),(193,508966138701799465),(194,10404391531424638001170),(197,810740302977589293),(203,986391133604241540),(205,21762362033678585266511876),(207,1135006066506440749),(208,3578952110613362614297),(210,139103590645804),(212,101167217795116),(213,9335119974268372779052),(214,1071974371608977505),(217,1753268),(218,1053962173867958469),(219,1783450743219552262),(220,17181663328),(221,1783483732595408962),(227,68727060521005),(228,586852495510515058780119933076),(229,53332488216599),(231,8449568162993879294098),(233,563012082338209821),(234,508967238280519721),(237,14295670937),(238,12349350032),(239,1751925545827958790),(240,8191345281055679832215),(243,1765436344710070278),(245,35738087579677),(246,1576313201262592030),(249,184663529318678545),(252,292766963879616529),(253,508960090381066257),(255,68726725288027),(258,14462684238689358585862),(259,153823748218487448886164458060663511711750),(261,508960090381426736),(262,139104396083420),(264,88521357631584),(265,140750441619500),(266,95668317397088),(267,106113677910112),(270,954868685393428505),(272,88521223315552),(273,17249050720),(274,67405547493813114903863429),(275,118210788794464),(276,128657491853492),(277,106114550341728),(279,864779649611399265),(280,12080971816),(281,139102448779348),(282,91818415169572),(283,105565264224320),(284,990910129816936596),(285,508966138030661649),(286,105565197107350),(287,990910129817288800),(289,9445818463005818880175),(290,1805968741356404742),(291,1135023667216056444),(292,1841997538375368710),(295,15168397459),(296,1974465),(298,1974511),(299,6899798442230055862412),(300,20771236197689596444029681873815969796),(302,68725986828317),(303,130857454813359),(305,121510733455388),(306,15772205222),(307,436899747496976409),(308,65289853518010367826083972),(309,1384601),(310,68725584338964),(312,99516876611628),(313,16107864176),(315,99517145063468),(316,16980516908),(319,12148007065),(320,16175145189),(321,99516876365868),(322,139103053766684),(323,117110941851676),(325,6641584561993418833965),(326,1026919682362613805),(327,8412471993069535789101),(328,1876195),(329,837768491099987997),(330,1139531116543770772),(333,8560320691627378516131),(335,118209849352345),(336,1925347),(337,1384615),(338,1837526928123854914),(339,1368227),(340,1433767),(341,16107511920),(343,16040878247),(346,140754468642912),(348,563003285440045115),(349,16040927459),(350,828761847036739624),(351,68725986992196),(352,130857454813382),(353,130857454813350),(354,138550613057660),(355,17181630560),(356,1071980970491052198),(357,130857454583974),(358,130857051930790),(359,16175145161),(362,15638241481),(363,15638012073),(364,1058437182904361004),(365,508962287592513577),(366,1751958535203815490),(367,106114751537196),(368,102815814148140),(369,1071986469458173996),(370,129205167022124),(375,1053944579064422445),(376,16175145129),(377,828761847507230764),(378,72241472155746555290787976),(379,1859747),(380,1581225),(381,16040943791),(382,16040878279),(383,1824016129241743426),(384,1958123),(385,1958063),(386,139104127590444),(387,16175194287),(388,119311307055200),(389,72845713691110330941571097),(390,139103053258848),(391,139104396091436),(392,990879888884989980),(394,97317853175852),(395,130303202009132),(396,262470491963644309505084358662),(397,237703832053155936910962720774),(398,55530773651492),(399,15053020599040051159106),(400,1062946280089681964),(401,125908511432870),(402,1031441426146566240),(403,1720483),(405,62129655382063),(406,1139541013222342803),(412,8117540287061851013164),(413,14832672853),(414,139104395935844),(415,6677942053607070498841),(416,436884901003075613),(417,15973810339),(419,16912908412),(420,17248952416),(423,139104127393836),(425,68726255099945),(427,131403116503085),(433,12147957893),(434,125356473524324),(435,15302074468),(437,140754468823269),(439,130307497500716),(440,106114751733804),(441,121509793472608),(443,6420237143906712584237),(444,132504104607788),(445,132503030603820),(446,129757741654180),(447,4169401060404647960605),(448,8117526774615044055188),(450,1080969475564830765),(452,121510330736736),(453,8855504637150434525229),(454,1139539363417530501),(456,117661972979867),(457,1974368),(458,15168397525),(465,130307900350508),(466,16175112390),(469,959367887847760021),(470,2097393),(481,106114751733918),(484,1139541012483276900),(485,139104396026052),(486,1026937276159164516),(487,61026049794084),(488,2072817),(490,1139539363417579677),(494,117112149811369),(495,1062975420436734133),(498,132506923491529),(499,95668317429913),(500,97926090784102505085403161),(501,1335446),(502,129757943210180),(504,1071984269831364809),(505,1925215),(510,132506923261996),(511,14967038048),(512,14967070816),(514,68725986992188),(517,810733699196231739),(518,1139541012483276844),(520,139104127639596),(523,1876178),(529,99516742271020),(530,14966579296),(537,15705260236),(538,108312768168068),(539,109412279795844),(540,116009349562500),(541,124805442584708),(544,153826074712310752356334116195437035700228),(545,15168364691),(546,2097387),(548,11953868503918762827780),(549,11953940561512800755716),(550,14899798166),(552,277327586008310771481005129734),(554,5608368706339786162200),(555,7969952822025367494789),(556,8117409651884452642860),(557,9445818464107209498668),(558,12550791212),(560,9335110950024809381932),(561,990910129816895584),(562,15772114988),(565,8560320692726889914464),(567,14362935495),(568,292758717542432797),(569,118211795820697),(571,1139536613296480300),(573,262470491963644302907209203716),(574,1482921),(575,563003285440045101),(578,9335106465120168443968),(579,277330608654923735874344075280),(580,122609909063777),(581,122610378874976),(582,563003285104205849),(583,130857454346403),(584,77380144785897674012991584),(585,132503030710316),(587,131403116462125),(589,995408229403279404),(590,14610330273066020192322),(593,207187025617731600),(594,1139531116542730261),(597,8781695136259584483529),(598,76170481051454408871673953),(599,106114751643692),(602,120407396073604),(603,129203489095812),(605,1139539363216203820),(608,1031423831544315944),(614,14499519186090680950788),(619,810731501515186228),(620,990910679707459765),(625,262470492258837264976979705860),(626,122060220833993),(627,8006792250477536354356),(628,125906430894124),(629,1080978822957408400),(630,1925330),(631,68727060832333),(632,131403519107230),(637,16107602032),(638,12396716465226405969936),(639,1058471817587605548),(640,128654337433645),(641,515045020690825933926333194284),(643,122609573568608),(644,102814874468396),(646,119311038685280),(647,119310501748832),(649,12550692908),(650,119311441666144),(651,8043699253276222578732),(658,981902380739747986),(665,66498890031626628634001540),(666,76473450488741795449864232),(667,7527113854170398359596),(668,7859263336088862007444),(669,140754468773932),(670,8117540287063797440674),(672,68916889258322026468835528),(677,968391027805913181),(679,129205166882860),(680,563012083210649645),(683,140754468823084),(684,139102986543148),(689,959382731254562860),(690,563009332753834013),(691,959382731657486380),(692,119311441764448),(696,141301808111712),(698,121510733455456),(699,141302076547168),(700,990910129817165977),(701,139103053766752),(703,8117526766917120065580),(704,131405733650579),(705,977398780306587745),(706,815242248974598184),(708,121510732996704),(710,9335083949869669720108),(714,959366237774512229),(715,1139536614504243244),(717,8634071641874781855840),(718,16107044904),(723,16040738966),(724,68725584134173),(728,1135023664531472449),(733,118211795820694),(734,9445732885817342951520),(736,9445732885817342558304),(738,1135028616360591457),(743,1157563658807017569),(744,9298154428528259072097),(745,8154442781860312612961),(746,9298154428527721807969),(752,4612122903328390979609),(753,140753462026336),(754,954854940022440020),(762,436884902009856031),(777,68725651284027),(779,17181843678),(795,1058448728246173840),(802,563012082606833700),(813,12147957910),(816,8117526774611486482468),(817,124256223789219),(819,106115020128404),(820,68726725189661),(867,563003284097843229),(886,14698373267),(890,1153060608667246805),(896,4169419077551936512045),(902,837725059920863261),(956,184665178854596613),(963,14794586003383372529668),(971,3252489),(974,3219725),(980,3219733),(983,3219781),(989,990912329042010260),(991,3219739),(998,508960088569380881),(1003,59380406231075),(1007,837768495126552637),(1008,12953493525),(1011,743134073912107033),(1013,563012081533165628),(1017,3252549),(1021,9335038892430503157900),(1025,26391030816776),(1036,105785178617339358728527902),(1044,1026909785281298532),(1049,117658617004164),(1050,954852191243370580),(1054,810737003167514676),(1058,864780198695960640),(1064,1139531116677914781),(1066,729666712316706840),(1067,1134996176338190460),(1068,99516070330408),(1080,139103590523037),(1096,4169292959168036372505),(1129,1053962173263708200),(1141,67405547480326508163293320),(1155,1067470223769706644),(1168,837758600931737658),(1180,14698373277),(1201,4612122903327317114900),(1210,12148088980),(1224,1080992568060772464),(1250,508960089374457885),(1255,70730204146695338711990296),(1257,508966136890007597),(1258,120410953269398),(1264,454910295165706265),(1265,132503231758388),(1266,16980517084),(1270,563003286043754525),(1274,490945691871977504),(1275,68725181480989),(1278,14646858926207812124680),(1279,4169292952571235082265),(1280,9298190421031528144920),(1281,9297974253752610160668),(1282,436900846606229533),(1283,117110337872019),(1287,1135008823070654504),(1291,959351393092796563),(1295,101167217713299),(1314,12147957907),(1315,815242252061605928),(1317,68725584339004),(1318,8855468579212129091696),(1319,68725181521949),(1322,14429913235),(1327,1135009365041324077),(1329,508967237810921517),(1334,12550660253),(1339,508966138030858257),(1343,508960088569258013),(1347,140754468692181),(1354,995382389537726610),(1363,328785314464317460),(1375,567044848352607458511412502548),(1376,3578997135614385790996),(1377,14429913241),(1379,3726679198787327729689),(1382,486444290798067748),(1384,292768064599203865),(1385,118209849376915),(1387,508960090381426720),(1388,3579051196402905620505),(1394,15905628196),(1396,12953493668),(1397,436884902009765917),(1399,1053967671761666148),(1405,13221273636),(1406,292766964148150304),(1408,508942496047669280),(1409,68727060865084),(1413,11678236816),(1415,7248584771),(1416,68725986992148),(1418,68726725025851),(1419,1135006066506440733),(1421,990910129817329812),(1423,16980344941),(1428,1324084681813336072),(1435,68726255427661),(1436,21442624430088),(1437,2292174757820739162940200003551238),(1448,105564458917952),(1449,105563384447016),(1451,508942496047538193),(1459,14832853179),(1461,17181843631),(1463,8191327245212867690548),(1465,436884902144073757),(1472,9335083946572611223604),(1481,12550643859),(1483,55531041792005),(1486,122053374640176),(1487,12349464745),(1493,4169401049959085973529),(1496,12953264278),(1497,12148048025),(1506,130299711848496),(1508,138548599554072),(1516,1053962173263904832),(1517,1053962173263806516),(1520,184668477859241989),(1521,328789163828871193),(1522,436871705521192977),(1531,53332018438169),(1535,6789216997048699789320),(1536,59380406263849),(1537,9335119980317432512564),(1539,1677885447),(1540,1359895),(1542,2097263),(1543,139103993372892),(1546,68726255222829),(1549,8707854109071897624645),(1551,53332421550100),(1552,62129588445220),(1556,8412553066102185599013),(1558,68726255263789),(1560,508960090515644448),(1561,8855396521617889861744),(1568,141304223629376),(1569,292766965087723561),(1570,292766965087592473),(1574,508960090515742797),(1578,12953493670),(1579,34155733401252738070028296),(1584,9297974255401676275756),(1585,2147688455),(1591,328785315336847385),(1593,508942496181854240),(1596,563003286043729945),(1598,99515735310437),(1602,12953493652),(1604,12147916837),(1610,55528894308372),(1611,9335119974267567374380),(1615,9335119953372283437108),(1616,68725986779165),(1617,9335119974268373172288),(1619,62129185333289),(1621,144130033160716307),(1622,14228553812),(1626,436865108451442708),(1630,14429888665),(1634,6174711875),(1641,68727060734029),(1643,292766963879583761),(1645,68725584339012),(1646,68727060914236),(1647,292756518183575569),(1649,110514274730036),(1650,436884902009708561),(1654,68725987041340),(1665,12148088876),(1668,99517145055380),(1671,207996898847158477818741964804),(1674,486444289657053225),(1675,544750141209182833666945351724),(1680,68726658211900),(1681,119687235224564391571881990),(1685,436893148548169759),(1686,68727060865060),(1689,1053968221517553861),(1696,508942496182009897),(1701,117658147291287),(1710,8412530538214551486492),(1714,990909029164441747),(1717,828761847171481701),(1719,68916741670855888258367620),(1725,954875284611965077),(1750,563005485268705340),(1754,15906726075),(1756,59380406591561),(1759,563003285440069652),(1767,17181941965),(1774,8855247895676850700337),(1778,15168364757),(1780,9777071615334374490116),(1783,117658885513368),(1785,14832083052),(1790,4612172460519162650669),(1795,3578961117263801163801),(1796,16980517100),(1798,12147957908),(1799,101166211080339),(1800,99516809420948),(1801,68727060865116),(1808,4612194960922160373785),(1811,4169401045560368406553),(1813,9298212976966775767068),(1833,1053963822531305634),(1842,563012082607071317),(1844,508942496047636512),(1856,117660294774935),(1873,77380587593335931865243849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2369356 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18e1d2808308dd 0xda03ac2271125 0xcc42514047808e 0x18466b82b71006) (w 0x39a46a081cd06ba 0x6ca03bc03700ee 0x1dc4498075008e 0x18c13980d511aa)) (q (w 0x11e4b9803f006e 0xfc02382331341 0x1cf42ad844c808f 0x11c23783ff0522) (w 0xc8a01fc037007e 0x1cf44cb85210bca 0xa4401f890f027a 0x140a01bc02b006e))) (q (q (w 0x1a429b804309a2 0x144c22c883d011e 0xa408f83d70a12 0x3e421e87df07f2) (w 0x2c44295840504ba 0x16b401581b3002a 0xe3201fc0370006 0x11741f38d170062)) (q (w 0xdc0018883024e 0x1d94112873c8063 0x1a8417481ad1616 0xe341eb83d9092e) (w 0x246c12b8031001a 0xc4418127007e 0x9ac1464047806e 0x242403884530086)))) (q (q (q (w 0x2f6c3b382730e02 0xf5c24b82e90eba 0x7145c083e7122a 0xc449c800d008e) (w 0x220c093803f1236 0x18da006c0370006 0x2f6c1ec83d70312 0x24e400680970116)) (q (w 0x20f40a68910801b 0xc006888305d6 0x6ca018c3d7006e 0x246c0188bdb10a2) (w 0xc65858091007e 0xf5c5c982e71079 0x10c53680308087 0x29b45854031801a))) (q (q (w 0x37c1358384808f 0x11c20786dd09a6 0xbac3fd8bdb0a26 0xf5c0068b93107a) (w 0xc44183e70062 0x18e01b803f1236 0x242429885051835 0x1d5c3b382730e02)) (q (w 0xdc48a803f1236 0x13c380890880d3 0x1a436e806304e6 0xf545ed81c501f2) (w 0x2e4c41e851305d6 0x1fec48a800d07ae 0x11c059803107ce 0x246c01b80031106))))) (q (q (q (q (w 0x10e0068043007e 0xf5c49c82e917b5 0x2e4c1bb404790e2 0x14ac21e865707ae) (w 0x18b45c0859f1806 0x21c41f387fb17b6 0x118428b84fe80c7 0xf9c3fd8bdb00c6)) (q (w 0xc40218871008e 0x246c0018883001a 0x2422006c037007e 0xcf4139837f01fe) (w 0xa42d78b6717b6 0xdc0d280450c72 0xc6006803f1236 0xd641398c9f1c11))) (q (q (w 0x246c31c802901a6 0xc60068031007e 0x1cf417e82bb0929 0x1d9417a85730a4a) (w 0x2641a7845309c2 0x65441e8bdb00e2 0xf5c1ec82e50326 0x220c139837f1212)) (q (w 0x18442798a050bda 0x3401485af03fa 0xc289845d1616 0x9e401f891b006e) (w 0xf62021c03f1236 0x2e059800b152a 0x3c407a85a70ec9 0x144c005883d07b2)))) (q (q (q (w 0x1d540148a050bda 0x10c006803f1236 0x9ac441400b806e 0x1102022c0370006) (w 0x2e5c3eb871b03b2 0x1144628ddd18e6 0xd3c2088bdb0b0e 0x9cc4e2800b0d4a)) (q (w 0x241402180bd04f2 0x40c01f891b108e 0xa450281fd0b5e 0xdc0188915001a) (w 0xc63b3875e8017 0x2c069835904e6 0x340148a050bda 0x2e01b803f1236))) (q (q (w 0x3601f89e304e5 0xc7c013c6ab004d 0x92406985a10b56 0x1f341ac841b080e) (w 0x9c18c40438bea 0x101c06987cd0bea 0x32a013c3590836 0x9c2538c1f00a2)) (q (w 0x92441781130fe6 0x1f341ac841b080e 0x1c82013c0430bea 0x82c01386bd09ea) (w 0xd6413588c50086 0x211c4828173001a 0x240401b80031106 0x127c40c400d8016)))))) (q (q (q (q (q (w 0x10e13c8272804f 0x3401f891b004e 0x17d46218245103a 0xdc672800b1202) (w 0x39408b4027908e 0x307c295858f005a 0x165c4388bda808b 0x1a9c3eb84a2808f)) (q (w 0xc643468047122a 0x24141058065008a 0x77c3c982450f62 0x1c82028c029108e) (w 0x182418f871f0d1e 0x17b43038b9c80c7 0x39a4575806300a2 0x9c13c82731bba))) (q (q (w 0x17d46728c430492 0x246c42389050006 0x2c4808037007e 0x2452013c8c5001a) (w 0x14634686a7008e 0x2424488857316dd 0xc44185ed0416 0x7c4204841e80c7)) (q (w 0x246c031804280d3 0x10e0068037007e 0x3402182791bb9 0x2e72021c03f1236) (w 0x181413c82731bba 0x246c00685ed0086 0x128c0324043807e 0x1a9c3c987d700c7)))) (q (q (q (w 0x30c427c8b3b03be 0x1c620384130c1e 0x31cc3048b1f0e41 0x16840d2891500e2) (w 0x211c48280030b3e 0x12ea038c069118a 0x338c0a8826513aa 0x1e5c03282971222)) (q (w 0xaca03ac9091106 0x18ec07287870532 0x14ac2c7802d0f62 0x1272016cc1f008a) (w 0x211c482802d00ea 0x1163d48044805b 0xb403bc2050632 0x211c482800300a2))) (q (q (w 0x29c3068c4d00d2 0x18a016c60b09ee 0x1a400181df0f26 0x14630584f7014e) (w 0x1940dd80450f29 0x14437c833300ea 0xc01687d70e36 0x29c6268847120a)) (q (w 0xf3a016c60b09ee 0xc03b404581c2 0x1b2403a882480a3 0x1a3402880450e36) (w 0xb448a8305008e 0x29c30584f71212 0xc62680710c1a 0x102c1f08847120a))))) (q (q (q (q (w 0x3774034891b118a 0x9c021827904e6 0x240401b803f1236 0x220c135800d0016) (w 0x2e01580370006 0x52006c89112fd 0xb601b80278006 0x1062021c5d90ab1)) (q (w 0x582022c34b080e 0x11e3a987510822 0xb22028c15d02d9 0x2502031c291064a) (w 0x9040af4069806e 0x1d605c853280e3 0x29203bc2910279 0xb5423540838a3a))) (q (q (w 0x8e01180668117 0x138a033c5af06fd 0x81c18d40918862 0x2660c68028812f) (w 0xa204fc18f0051 0x62401440a5830e 0x2ce0d78028814f 0xa205ec1910051)) (q (w 0x176c01440cb8bbe 0x26e04d802881ab 0xa2070c1290051 0x48c01440f58242) (w 0x45e08d80288227 0xa208dc5dd0051 0x864014411f8436 0x48e10f80288243)))) (q (q (q (w 0xa2094c1330051 0x49c0144133826a 0x25604a8028824f 0xa2047c08f0051) (w 0x16240144135841e 0x4f61b980288277 0xa20a6c30d0051 0x844014415f8442)) (q (w 0x5b60df802882c3 0xa20b9c1c30051 0x6f401441878382 0x6260ce81988053) (w 0x8ba0c6c19d0b89 0x674116418f833a 0x64e0ce85d48323 0x2f620cac19d0ba5))) (q (q (w 0x3d44224199850a 0xbec3ad419d8252 0xb341ff846e835b 0x1cf41c883d8835f) (w 0x6f604c854e8363 0x1d6a0ccc0cb0331 0x12120dfc6f70bda 0x98c3dd41c18542)) (q (w 0x71607b82388387 0x77e0ce808f0621 0x6744228283073d 0xa8418082e30886) (w 0x1d5414280cb17b2 0x61e047818683e3 0x14642b483ff0ac1 0x81e289891c840b))))))) (q (q (q (q (q (q (w 0x782065c0cb0ead 0x1dd41d641e183ca 0x5c21c826883cb 0xc24098800f0032) (w 0x178c46b40178aea 0x83e0fa80ce8417 0x35ea01bc003006d 0xeac1cd42118a7e)) (q (w 0x86e01d83108433 0x166a10fc3e90c85 0x119442b8075032e 0x45405083d90a26) (w 0x4dc067833880eb 0x4dc0678b1a832f 0x896137839e8443 0x89e08d81371635))) (q (q (w 0x150c01d85710621 0x12fc048422d8a8e 0x8be08d87528123 0x49e04a81270621) (w 0x37a119cc610741 0xc82036c06d0a0a 0x23426d84d10066 0x17e030805e8067)) (q (w 0x23648484f703d9 0x83a06fc56b08ad 0x103c00180690406 0x83e07083a083db) (w 0x382211cc1f70c19 0x12e425881930d9a 0x29e05383d88327 0x373c208828515dd)))) (q (q (q (w 0x5ca122c7510ea6 0x2d418b809f813e 0x38341e68295073e 0x2bbc122874d081e) (w 0x9164dc834f0822 0x95e07081370799 0x1d5408d8e0d0799 0x26e42078257048a)) (q (w 0xf5c72980ee848b 0x39a41f0892f08ca 0x7d4021839f0b0a 0x108c7068899079a) (w 0x26e413c89b7081e 0x144c49740ef848a 0x22640fa8e6907c2 0x99468188da84cb))) (q (q (w 0x9e44db8131006a 0x91607782451372 0x47441483b50351 0x3bc12283cd025a) (w 0x287c41440ef881e 0xf341da82f304e2 0xa7c4d2412d881e 0x4b41d0811d1052)) (q (w 0x103c1e683b505e6 0x1d1c07c854a825b 0x6a6102814102c6 0xfec0fa825d134a) (w 0xd9444c812d01de 0x2c2c2498242848b 0x2940af89b70487 0x8b40b983111122))))) (q (q (q (q (w 0xec48384cf12f2 0x65c2bf8083022a 0x158c44c88db019e 0xe7c1418049049a) (w 0x91420782570846 0x38a041c365025a 0xd2c1ad83e3188a 0x285c04c8be3125e)) (q (w 0x236c4bc858302aa 0x2692052c8990406 0x93407780a50ad6 0x108c1cf82830092) (w 0x4b4122840f04ae 0x24ba041c3650106 0x167c0da81bd0c26 0x70c29e85451ade))) (q (q (w 0x1242b180ef0106 0x95c211839f0506 0x20e0968245081e 0xe7a052c09907b1) (w 0x20c13b824504ae 0x4840ee4083881e 0x21c154804e81c7 0xe9a027c3b51c1e)) (q (w 0x3be3b283d706ae 0x4b620782571c19 0x6d613e826f1051 0x26920dec4631349) (w 0x6d41d982a315a6 0x6d620782571a12 0x89c0e1c5011bdd 0x24bc1eb8db507b2)))) (q (q (q (w 0x26dc5f180bb12f2 0x1d4c12682230ece 0x26e408d839f0eaa 0x4b41e6889904ae) (w 0x236c041840f06a2 0x381c0de41dd836a 0x4b444c83cd04ae 0xfe40da88db081e)) (q (w 0x2bf20dec1dd0106 0x7741fc81bd03da 0x4b444c81b511b6 0xd04041412d8106) (w 0xd44ba41b5825a 0x2bbc1ee873d0c6a 0x9744dc85c70bb2 0x6d609681b511b6))) (q (q (w 0x2bbc4d2851909d9 0x6d60da85750712 0x6f60da85791349 0x77628c83270069) (w 0x26e45808031136d 0xfdc0ee846304ba 0x22640fa81b50106 0x832018c12d037a)) (q (w 0x26e406389b70792 0xc41ff85fb04ba 0x22640da812d0106 0xf32018c9a5037a) (w 0xc6207803106ca 0x20e018807f128d 0x251a096c1231615 0x20a20dac031190a)))))) (q (q (q (q (q (w 0xf41d4813f01d6 0x32d46ae403d836a 0xa9c1d480f90282 0xe74018894718aa) (w 0x251c0418181007a 0x26c188403d8062 0x45410d408381aa 0x4dc0cb80cf0afe)) (q (w 0x3ae28387348137 0xc44a383b10079 0xc41b388988063 0x2b5c10080968063) (w 0x17f4257842c807b 0xc40158914812f 0xdc41db84268063 0xcc17084ac827f))) (q (q (w 0x2f404c85d10936 0xa604783110052 0x852019c1510409 0x8dc48141518606) (w 0x36e448441b58056 0x6f601886b30056 0x2c2a0eec6b31599 0x248c0f6c45d014e)) (q (w 0xc4458a808f03ba 0x7763598e130b3e 0x3840ee824d1c21 0x2dba0dec031037a) (w 0xac0eec1b307fe 0x20f2106c50f08ea 0x6f210dc5130132 0x6d42938273041a)))) (q (q (q (w 0x1174495420d81fa 0x2421283ff1616 0x2c54390808f09e6 0xd74709859f0622) (w 0x143c10680e10d66 0x6d407e8273037a 0x261c980310a4e 0x23141c78105000d)) (q (w 0x49441f88cb02ee 0x336c6dc86ad0376 0x1cfc467843f166e 0x2446581b50062) (w 0xe840278a46800f 0x8c407083b504fe 0x1e004800701fa 0x65c004c0330365))) (q (q (w 0x30b400380690612 0x246a003c031036a 0x5343a94105858a 0x1c082814d8446) (w 0x88c15a40078056 0x90a0bbc91b020b 0x77c0f641978392 0xe7a0dec0010a26)) (q (w 0x2c2c22e891d01b2 0x9340de816102be 0x149c3a1859f1a5a 0x19120dec9030d66) (w 0x15fc1cf843d049a 0x6f403480cf026e 0xc44a5802b1206 0x178c4a141bd800e))))) (q (q (q (q (w 0x65a0e4c34904aa 0x65e286816102be 0x5344a681c90379 0x7260948048837b) (w 0x61c18881330435 0x29c585808f02be 0x61e58a890108ba 0xac06784fb0d66)) (q (w 0x5cc078810c83bf 0x57c01d80b51616 0x15fc1cf811502c2 0x77c09b83390136) (w 0x6f40138069019e 0x3201dc031000e 0xce41cf8115049a 0x33c4df891b026e))) (q (q (w 0xec015801500d2 0x6f40138069020a 0x4540cb400d800e 0x4dc19c809b0ac6) (w 0xe9a01dc349019e 0x220c637809b852e 0x33c1a480c91212 0x50410281b2821b)) (q (w 0x120208ac0f9154e 0x311435f863b08a2 0x30a466b8b151886 0xc4404a821b01ae) (w 0x184086811502da 0x41406780c91212 0x211c1a4871300d2 0xc4013802b1106)))) (q (q (q (w 0x1a9407587628193 0xc1c22e8901162a 0x5840af84931616 0xd1c01583490192) (w 0x414006803b078a 0x1c0de802700d2 0x252c03e8550801b 0x96c566403b828a)) (q (w 0xffc255407d8d82 0x24ec16789430a2a 0x1f6034825500fa 0x240c09b84631285) (w 0xec03e80cf0056 0x253201dc031001a 0x242201dc03b029a 0x1f601584fb1122))) (q (q (w 0x32612d88911351 0x118c064810512fd 0x33c12d807d026e 0x13ea03ec00300d2) (w 0x26aa064c03105b6 0x1f40648221020a 0xd4c00a800300d2 0xec0038031001a)) (q (w 0x4dc23189aa80fb 0x33c03e815d1236 0x54015800300d2 0xc4006803b06a6) (w 0x414470400d800e 0x4dc23188d68077 0xac10e88c5019e 0x1e003800d10fe)))))))) (q (q (q (q (q (q (q (w 0x14ba006c223058d 0xc203ec5b90216 0x120c27540c99c26 0x15a411f85bd01b6) (w 0x167c4a183ff0202 0x1f4034894b0192 0x3ae00381b5110e 0x642080c6ff0bc5)) (q (w 0x15d40f085c101b6 0x15a424881010866 0x36e1ff82050a32 0x1f403480eb1286) (w 0x3ae00381b5110e 0x2a9c080c4e51275 0x814231814101f2 0x3242cf894307fe))) (q (q (w 0x1a407583491296 0x1c0da888700fa 0x326006894280fb 0x2532075c2c71285) (w 0x1a203ec07d0192 0x3448d40c9949e 0x1c0d980c90056 0x293c003400d80fa)) (q (w 0x26aa064c06900fa 0x30345314047808e 0x11e65e8031008e 0x14413981471355) (w 0x3403e80c9008e 0x32f452789aa808f 0x1f400380470446 0xc00a800d00d2)))) (q (q (q (w 0x5a006c07d00d2 0x2400640178712 0x1466218318808f 0x11e00681db008d) (w 0x6ca064c3fb1605 0x32427d834901b6 0x4340158176821b 0x4567108014821b)) (q (w 0xf6428985810091 0x51e3ae80a10ace 0xfec0afc1a91351 0x45400a83ad03ea) (w 0x1c03e800d008e 0x11c40fa801482c3 0x22740fa815e82e7 0xfec08a81610692))) (q (q (w 0x1f40068047000e 0x24d41f08e68822b 0xad40a3815f83ea 0x26fc06d89aa828f) (w 0x1c08682b5028e 0x45400a807d001a 0x22420a3c031008e 0x1244bf8073049a)) (q (w 0x57c05080750a26 0x51c1118349137e 0x1f40068007021a 0xc40238115002a) (w 0x1c03e804702e6 0x11e20888d2801b 0xcc46b40758af6 0x23240038a4f00d2))))) (q (q (q (q (w 0x1d43a94033801a 0x23841118751015a 0x235a019c00d0066 0xc4581859d01b6) (w 0xfec019887f043a 0x1d600688c9000e 0x1d41a48b030b39 0x2324003803107f6)) (q (w 0x21fc10e803b001a 0x2322003c00d0066 0xc4003800d185a 0xe2c34b820a8067) (w 0x57411187511b9e 0x1c006803311c2 0x3612a845a800f 0x272019c6b30cd1))) (q (q (w 0x1d6003803b9a06 0xe203ec6c10e85 0xac48183b301de 0x1d4003894307fe) (w 0xecc0404039829a 0x1b042b28069013a 0xe40758223129a 0xe6003803100ea)) (q (w 0x5203ac02700d1 0x1a4001808184d6 0x6b2056c0070072 0x5c10a85770916) (w 0x14e4037854302f2 0xc2400383c10262 0x540568009015a 0x5e1d982188013)))) (q (q (q (w 0x32037c0cf030d 0x1a9435982ab0692 0x2b40038d0300de 0x1be01c802b0062) (w 0x1bc01c8c2d0061 0xd2406d891080df 0xac0ad80c90556 0x9dc0428d088193)) (q (w 0x1bc1fd8c150192 0x2401880ad000e 0x5c48d40098072 0x2b4003802b0012) (w 0x622003c0ad020a 0xf6421284010a3a 0x260c0875f0e7a 0x13c201cc40117b5))) (q (q (w 0x1be2158429042e 0x6ca042c70d1201 0xec40038181058e 0xc0c3ae40ad800e) (w 0x604037875c8193 0x2152003c0ad000e 0xa407a812901c2 0xa60f6851306f6)) (q (w 0x1f5c23d406f84ba 0x2f6439985870d4a 0x24dc42783fd059e 0x124c58585110082) (w 0x78c1ec40418062 0x95422e80410eca 0x1acc49d891d01a2 0x10fc08181531942)))))) (q (q (q (q (q (w 0xd4c59b8743088e 0x6342dc809d057e 0x1c034894d029e 0x342020c8c90062) (w 0x2482037c00b00de 0x3841d08271009e 0x248c20283fb05e6 0x9fc15f843f00de)) (q (w 0x399415c8353076a 0xfec014404f8016 0x3440278885080a 0x2c73283530572) (w 0x21c11a8e0e8053 0x2ecc1da824d18c2 0x96c04d82b2809f 0x91c1da804f06a2))) (q (q (w 0x1c018800b0052 0x2162014c04100d2 0x238443f800b08fe 0x10403480070052) (w 0x13e3608dfc8053 0x3832037c12103d9 0x21e1da83a902d6 0x26405e84e1139d)) (q (w 0x10f43af87230166 0x1d9423283d9011e 0x22140f68513057e 0x13cc2f68087031e) (w 0x34415c86110c1a 0x16b4027803f1cca 0x1a027c1e900d2 0x291463040878016)))) (q (q (q (w 0x38a04cc2471766 0x21c1da809908e2 0x1c018804f048e 0xa6020802903d2) (w 0x106470803f000d 0x21fc0208c2d10b1 0xc401488c911c2 0x1060da88868053)) (q (w 0xf6404180bd17b5 0x13e07b806f08ca 0x258c0d3802504b1 0x36b41a5831903a2) (w 0x16a40a9842119ca 0x16d40fe83fb0d8e 0x310c2fa8318804b 0x33946908dad19da))) (q (q (w 0x9402780d71202 0xac482884706a6 0xa408c80070062 0x76c01440258082) (w 0x1982012c015004a 0x13e29384ed1c56 0x9444f81db068d 0x2f41ec40258052)) (q (w 0x76c012823080df 0x96014802510fe 0x2cdc13681f3090d 0x54c0858ad90066) (w 0xa62da81f70c22 0x1d943af82550b9d 0x1c0a78c790bda 0x24431e4083804a))))) (q (q (q (q (w 0x2460ff861102a6 0x26608981330091 0x141422788eb09c9 0x15c03084331212) (w 0xf640b380bd1a96 0x7b41d484650282 0x14202bc02b02b6 0x33b46908dad188a)) (q (w 0x15c06b890119ae 0xac0ad83c5120a 0x318c1a9800300d2 0x2ce463740518406) (w 0x934101805780c2 0x24aa056c39f0137 0xf8c49989230616 0x2ce101863f0d66))) (q (q (w 0xd2c2438d2b0631 0x108420e8cd719da 0x1acc35686bf0166 0x2ce1018c630c7e) (w 0x2b405984310c85 0x9341418049014a 0x14409b839f0846 0x1a4003803106a6)) (q (w 0x14601280830006 0x20c028825d000d 0x20e04d800680a3 0xa5c1d781551355) (w 0x87a04dc35d0566 0x26c27e880d0fe6 0x80c0018611063a 0x167c57d857e8137)))) (q (q (q (w 0x1c63080830136 0x246c09b839f049a 0x93466f80310056 0x56c1238137073e) (w 0x20e4a6802b1236 0x352c147851901bd 0xf5c1ec83af0482 0x2f8c159897f052e)) (q (w 0x96c2108a5f073e 0xc409b808306a2 0x1c101815b048e 0x944a6802b1236) (w 0x16ec244408380a2 0xabc637876512fe 0x1cc1d7824d052e 0xf64289843b01e2))) (q (q (w 0x1c05085670e7a 0x87c2d989f480e7 0x1fcc02bc63f00ae 0x335c62181b7067e) (w 0x24d41f081eb0842 0x80c001887900e6 0xac48d80070062 0x80c001805680e7)) (q (w 0x56c039824680af 0x20c0288025129a 0x1444a680830682 0x97409b4051800e) (w 0xac462812b0736 0x14446488e1043a 0x96003802502b6 0x31043a981650ea1))))))) (q (q (q (q (q (q (w 0x17ec4a140519296 0x1d4c142840c80e7 0x21c02040838ea2 0x3d40e440878a4e) (w 0x21c09280148137 0x1941298de8810f 0xf840ec80b70566 0x31cc0028b97198a)) (q (w 0x2bac502810300ce 0x12c04381fd0b5e 0x149c13c827306ba 0x10401280070062) (w 0x46c0e281b2800b 0x1502033c11900cb 0x171c0d984730ada 0xac1a7841117b6))) (q (q (w 0x171c2328bda810f 0x2bac14980430eaa 0x1c015835d010e 0x17640c98bda810f) (w 0x1bd43a7802b014b 0x21c27d830f0ece 0x104003811900ce 0x21e012800500d2)) (q (w 0xc5c05a809f0865 0x15fc3aa839f0822 0x27e021811b026e 0x1a404381db0029) (w 0xb3c7514005800a 0x19c005408784aa 0x34c0208025000e 0x1040028351000e)))) (q (q (q (w 0x1d9c572875080cf 0x383422a40ad84e6 0xb6c0568527026e 0x1412d80410e7e) (w 0xd0401280670062 0x160038041000a 0x36d41eb81c307b1 0x18fc0ce8c888083)) (q (w 0x1a940d5851f064e 0x2784481894303e2 0x94018800500d2 0x14003806917ee) (w 0x34542528c9480cf 0x15fc058839e815b 0x6ac0568903026e 0x2b608d87550d4a))) (q (q (w 0x8e456b85ed0201 0xd7c02640b183ee 0x59c390832b03ae 0x18427b8bab1862) (w 0x17ec4a184e51276 0x167c3aa86a50356 0x2b40fb89430162 0x1c018802500ce)) (q (w 0x1bc4804067800a 0x1a94208816917b6 0xac04f811b0eaa 0x1c01880430096) (w 0x14033800300d2 0xfcc21940ad804a 0x2c62cf85c70472 0x1d543528a7701e5))))) (q (q (q (q (w 0x2b40d083e10162 0x108402580690086 0xc1018c7306ba 0x14003802500ce) (w 0x19e13c894a8097 0x1bd43a780a50105 0x20e27d830f0ece 0x92419f87f500ad)) (q (w 0x1146228aeb03f2 0x1161018c6307c2 0x144c02486ed1321 0x11449980a108ca) (w 0x20c13c809f0086 0x19c015800300d2 0x9400380310096 0x164430b4045800a))) (q (q (w 0x1d6c2fd84328097 0x250c12a83e5010e 0x252c0288ad91276 0x1cc3ad40519882) (w 0x31044a58ca304aa 0x1d3c222848480af 0x3104028806900ae 0x1d543528c0080a3)) (q (w 0xc1a080690236 0x140228ca700a2 0x1601280070062 0x2312022c34f008d) (w 0x1443f802b10b2 0x1461ac812e808f 0x373c366804b11a5 0x16743b387510ea6)))) (q (q (q (w 0x12e464800b00a2 0x21fc01581db1189 0x1d446e7853480a3 0x1440254057950e) (w 0x94003887f008e 0xbdc01a4047800a 0x18fc39e824d073e 0x87435280450a36)) (q (w 0x27f2022c02b118a 0x101c69181070336 0x311421080fb003e 0x119446383e115a2) (w 0x2b5c0fd88d30d1a 0x1143aa859f0b8e 0x9e404f80430b3a 0x80c41f88cb0062))) (q (q (w 0xac462821d004a 0x144648007008e 0x233c58d8040808b 0x231c4e9875509ee) (w 0x2ec35b811b026e 0x231410e815b14fe 0x15a020c8c90056 0x114020859d0ece)) (q (w 0x940028047043a 0x1c62002c0070062 0x9627b8c31037e 0x1201dc03b0009) (w 0xb5c03c40418102 0x94484863f0546 0x240405381ed02f6 0x9742e78d03162a)))))) (q (q (q (q (q (w 0xac00287130d66 0x1c01880410406 0x98c21940258076 0x157411e404581aa) (w 0x56c23a846f0eca 0x24240228380808f 0xb2c39d8099008e 0x1ec15182c3091e)) (q (w 0x1a401582f104aa 0x340c022c25d0006 0x1c00280250556 0x862012c03b0082) (w 0xc03482ad141e 0xec015891b000a 0x3022012c041004a 0x3e404c8163053a))) (q (q (w 0x10cc31e843d052a 0x1d5410186a50822 0xb408d80430232 0x14018826b1a06) (w 0x10601d8007004a 0x1d9415d82af00d5 0xf64219859902ae 0x11e232851308ba)) (q (w 0x7c0d381070111 0x7e15285a502fe 0xbc22484750119 0x7c353863d1842) (w 0x9243f9879d1042 0x2d5c19481b703ce 0xa4c5b981eb0842 0x149c0218047010a)))) (q (q (q (w 0x271408c8905108e 0x9ac005802b03fa 0x1c01880411a06 0x7e01d8025000a) (w 0xaac18787670019 0x360028025003e 0x1f200fc26b0009 0x9601880690b5a)) (q (w 0x240c012813718f9 0x3435b894d0056 0x220a012c031000e 0x13a017c19f1c4e) (w 0xee126827d0172 0x16c409b839f044a 0x94015802f019a 0x340028007003e))) (q (q (w 0x11f448140258062 0x52017c0050056 0xec1cf4041808a 0xbc412a848f026e) (w 0x30b42d8802b1236 0x94155802f003e 0x7e00680050062 0x1c00f80650015)) (q (w 0x141568b53024a 0x2c3b3822e804b 0x444011863c8077 0x107c53183350186) (w 0x274c27b84f909ea 0xd6444188470406 0xec2ce86b70056 0x14156800b0a4e))))) (q (q (q (q (w 0x94018801f001a 0x5c03a401f800e 0xbc0128005003e 0x7e1e882aa802f) (w 0x1041a34023800a 0x29fc155802304d6 0x5c0068005000e 0x8c23e80048047)) (q (w 0x100c2da874a8047 0x1c00f894d0d82 0x8c00b800d000a 0x2fdc443401f8062) (w 0x70439e402596a2 0x250c28c856b09b2 0x94034802b1206 0x940e9894c804b))) (q (q (w 0x340028007003e 0x1652012c023002e 0x221c56380690d6e 0x7c5a8802b1206) (w 0x5c01180251276 0x1c0188005001a 0x3d409484b6800b 0xf0c09a842a801b)) (q (w 0x4b200bc3bd0852 0x15441a2842d026a 0x7e3ae80c90dee 0xac00282f91189) (w 0x1adc60681d48047 0x963b581e51232 0x8c01283531235 0x960158031000a)))) (q (q (q (w 0xbe4418ac31221 0x9401dc0dd0009 0x11623e80248083 0x321457482a70271) (w 0x1b0405488d518aa 0xc4020804511c2 0x1060128005000e 0x143b7807f0049)) (q (w 0x11406e89be808b 0x102012c025000a 0x9401886c11802 0xc46538040804b) (w 0x17f40964025804a 0x941094041812e 0x2f6a022c0050ed6 0x102023cc970196))) (q (q (w 0xac02340418ed6 0x1d7c22280c90082 0xd1c01280050ed6 0x1d7c2f682388083) (w 0x143b585af002a 0x1040228cad000e 0x2a1c1144041868e 0x143b585570086)) (q (w 0x1060208347004a 0xec44f8bc91761 0x280a021c0050082 0x29544d54045854e) (w 0xec40228233008f 0x3e41cd404598aa 0x50402281f702c6 0xec02183b10752))))))))) (q (q (q (q (q (q (q (w 0x9400280070082 0x4641dc80048077 0x1dbc1bc84288083 0x104015802e8087) (w 0x48c5b58b0a805f 0x1dbc1bc842d026a 0x25410d40419232 0x2c2a022c31102da)) (q (w 0x4fc09a8123173e 0x9401588c5076e 0x133431e404b800a 0x1824195804f83ce) (w 0x39465540518402 0x11ec197833507a6 0x13c1a681830e36 0x2a4696826100a2))) (q (q (w 0x13bc11d81ff0fae 0x28a027c6b30e86 0x7bc390860f0562 0x15242b581b280a3) (w 0x343c0a1816301f2 0x18fc130863d087a 0x1d0c2cf804f03de 0x1acc3eb80a909de)) (q (w 0x23c091806c80af 0x7b45ed821b05be 0x2404037846507b2 0x2a4487890900ae) (w 0x10442389050d66 0x1acc028863e80af 0x2eac195804d09ee 0x12c11d805709ee)))) (q (q (q (w 0x9400280410d66 0xec015802f0062 0x1dbc3af4041800e 0x13656b80908097) (w 0x17b402589190d66 0x8c3bc802918f2 0x241402085b503ee 0x14003802f0056)) (q (w 0x2272011c0310076 0x1402a801b8036 0x109a014c0250046 0x37cc188402f862a) (w 0x384107811f005e 0xa43598015077e 0x9401180050062 0x384c00d40298076))) (q (q (w 0x542da83bf0292 0xc401d80070052 0x6e00280250046 0x1dbc02180170255) (w 0xa61de812a802f 0x1acc054805302e9 0x9401880170b3a 0x1cfc011801b02b6)) (q (w 0x5e00380050076 0x1542ce803302e9 0xbc50382bc805f 0x1c0188029002e) (w 0x94011803b0e7e 0x5e00d815b000a 0x1fc3b7828701a1 0x13a014c0050046))))) (q (q (q (q (w 0x24a4553816303de 0xec41d485130282 0x3d40948c07106a 0x2a458780f9026e) (w 0xec46b5402f8d66 0x8c014802f0d66 0xc401d8005004a 0xa600d8007002e)) (q (w 0x612017c05501a1 0x1efc04481a301ce 0x1afc27e880b0f3a 0x2f940b181cb0122) (w 0x16d405587791582 0x1f8424681f713da 0x132017c02f0a4e 0x1de401786b30066))) (q (q (w 0x5c01485b503ee 0x9401d80230036 0x160188007000a 0x2ca2003c0d11231) (w 0x1f3c0f3805d06be 0x48c0be8b0a802f 0x18e4002401b826a 0x762f0801c8047)) (q (w 0x7dc2da8ad71275 0x9612e894b04ba 0x1cf4237851d039d 0xa0412a82c11bca) (w 0x6e2014c0050522 0x37940d9402f8302 0x1302018c0050522 0x2ba4019c005140e)))) (q (q (q (w 0x2fc002403b8762 0x10e32c80048083 0x12025c6570009 0xdbc002404d8dc6) (w 0x8e011844a809f 0x12028c2750009 0x195400240538512 0x15e368800480ab)) (q (w 0x1202ec3a30009 0x303c0024065957e 0x1ae1e5800480cf 0x12036c0c10009) (w 0x1304002406f9a66 0x1d6500800480e7 0x12009c0130009 0xc8c00240798502))) (q (q (w 0x1f616a800480f7 0x12040c37d0009 0xfb40024083949a 0x21e1488004810b) (w 0x12044c0ff0009 0x22c002408d8a76 0x23e1ef80048117 0x12048c36b0009)) (q (w 0xcb40024095882e 0x1de03b8004812f 0x1204cc4e90009 0x16c002409f834a) (w 0x28623b800480b7 0x12051c58d0009 0x18c00240a58536 0x18e05c8094800b)))))) (q (q (q (q (q (w 0x100c3a340a780ee 0x2ae2da83b10132 0x199c1c48d650105 0x20e0378c331322) (w 0x2ffc03081c71245 0x11141a28083002a 0xbc004822b085e 0x26404380ab0302)) (q (w 0xea4014803b050e 0x315415382a90762 0xd8c0a580488013 0xea415380a70012) (w 0x2601883b118aa 0xd5444f806117fd 0x25fc01d8029137e 0x26462a82a7014e))) (q (q (w 0x52c42b403b8762 0xea4153803b06c6 0xc41d8800918aa 0xee1d9812a8013) (w 0xce01d80330731 0xee03e80a5014d 0x1bc219804f0095 0x17404784ec8093)) (q (w 0x9400e404f8092 0x18a00ec03b0066 0x9601a839f00a6 0x122019c0870729) (w 0x3a041f5403585b2 0x8fc002830305de 0xcc00c806f0712 0xa9c04380510496)))) (q (q (q (w 0xc046f280048077 0xd4014801d0076 0x21c0198051054e 0x160ed8025002a) (w 0x4200ec05b009d 0x744df889f018e 0x21c4a680290066 0xc40048005058a)) (q (w 0x10f45e2804a800b 0x2627b805f06aa 0x252008c76b0119 0x15c219401d811e) (w 0x6040494025809a 0x19c02684328053 0x21c6f240318eaa 0xcc012801c806b))) (q (q (w 0x1601a81b3000a 0x1cc200ec0910331 0x1e43b7804106f2 0xa145ed402584aa) (w 0xce6e780910ea6 0x1b201ac3f10361 0x28404f84d50422 0x65201dc0870146)) (q (w 0x135c48140418b26 0x4ec09e8bda8093 0x49c08b883c8097 0x1b2022c513008a) (w 0x134076404f81f2 0x1d7c2228038809b 0x17040a8875a8073 0x146111857b0802))))) (q (q (q (q (w 0x2f8202bc0051959 0x1ec1268023052e 0x6ec48880430fe6 0x11d46df8c1f087a) (w 0x5a02ec90500fa 0xb741598267069a 0x10c3f787af049a 0x1ec21e8023052e)) (q (w 0x17408781b30a56 0x334c05486a50d52 0x211c44188c51232 0x94403e8475120a) (w 0x5e01585ad05f2 0x60448c801f0051 0x5c015801f815e 0x315a00bc25100ae))) (q (q (w 0x2b5c0f7803d069a 0x211c20780251232 0x1448785ad00c2 0x31412880068047) (w 0x7a003c0050046 0x242446280070726 0x5c01582f91106 0x424297890e800f)) (q (w 0x16e400bc883000a 0x1c0158005121e 0x21c181825e800f 0x1e0038346803f) (w 0x122011c21d10fd 0x1400380690056 0xee456181b2800f 0x772014c007004b)))) (q (q (q (w 0xfc23a803d89ce 0x1641044043800a 0xb7417f87c30fa6 0x337452587eb039a) (w 0x112024c41b1cd2 0x1243ef84650096 0x24140ad80431212 0xe4c6ee80fd118a)) (q (w 0x10e1358005007e 0x67c024803d1211 0xe4c1398ddd0086 0x246c48188c5007e) (w 0x14034815b120a 0x1c014802b04d6 0x16e458b8746800f 0x14034891b1206))) (q (q (w 0x1e01480070056 0xe7c04d80d9040d 0xa6002806900b6 0x1cc25683d70001) (w 0x3d4006818100e2 0x1fc074842700a6 0xec400d8ae9190a 0x9c0a74001800a)) (q (w 0x11f4000800500d2 0x1bdc01a400d800e 0x71c0a2891d0aa2 0x11f401180870052) (w 0x1a4013807d000a 0x34123839301a2 0x6e00280070002 0x1bdc14b81af0ec9))))))) (q (q (q (q (q (w 0x1840a28551056e 0x5c404388870052 0x14011839301a2 0x2224024402788fa) (w 0x9c001807506ba 0xe4c068801b02e2 0x1a41238023001a 0x1c002847d0002)) (q (w 0x1592000c007024a 0x60406880210d76 0xec404c80ab0726 0x2fdc00a4003800a) (w 0xc002800d80d2 0x27da00dc0070002 0x13c2dc874300ca 0xe4c068815900b6))) (q (q (w 0xc03485b90036 0x1c0008005010e 0x1dc02388568007 0x6e1d883a7054e) (w 0x50400d8aa712fd 0x23841d8810b0752 0xc4d08247113e 0x4003800508fa)) (q (w 0xa9c0a588328007 0xd8c65e8c551762 0x861da80988037 0x9e1a184370581) (w 0x9a014c15901a1 0xa4043825500f2 0xd8c2dc8021148a 0xb14002801b00d2)))) (q (q (q (w 0x600380010006 0xe145843500a9 0x2540408523012d 0x3c00140078316) (w 0x27fc4cf40038032 0x3e487897311aa 0x43b5802b0065 0x15c2d780168033)) (q (w 0xa00bc02b0032 0x1dac2228017005e 0x1f40448011000e 0xe00082f9010e) (w 0x3a003c0110001 0x8a2007c2390b5e 0x17b4007802f009a 0x1c3b584450ebe))) (q (q (w 0xbe40f280190006 0xe0008015000a 0xf5c1f8835700f5 0x1f400280870362) (w 0xb4001809c800f 0xe2001c025000a 0x240c0058223009a 0x4001802b000a)) (q (w 0x1ac19d89e48007 0x3e00e87528017 0x12d417780130cc5 0x21c0188067049e) (w 0x4603b80a1012a 0x1d34295843d0109 0x1c00f80110b3e 0x1f400a8037001e))))) (q (q (q (w 0xc06e80690142 0xc09280050002 0x1406e800c800f 0x3a450f84b4801f) (w 0x10400783b50062 0x1dc0448095000a 0x1e00380030002 0x3e11182c702dd)) (q (w 0x52c0094011800a 0x149200bce110cb6 0x22c00b811d00a2 0x1400380110a1e) (w 0xc000809501ba 0x5143f38008800f 0x1406880870076 0x8c0b8800b029a))) (q (q (w 0x3740348125002a 0x4a004c47d000a 0x32005c399143e 0x2540038009002e) (w 0x14000800301ba 0x3407c852e801b 0x1406e80690b5e 0x400180070012)) (q (w 0x1406e800e800f 0x60018001000e 0x404a83b50015 0x6) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h44 h52 h59 h60 h64 h89 h91 h94 h95 h122 h125 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2369356 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,(R u1 Z5 1),(R u1 Z5 1)⟩,Z776,Z1519,Z2430⟩,⟨⟨Z191,Z3941,Z191,Z191⟩,Z906,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2685⟩,⟨⟨Z446,Z4018,Z446,Z446⟩,(R Z1098 u150 150),Z2048,Z2836⟩,⟨⟨Z618,Z4114,Z618,Z618⟩,Z1227,(R Z2273 u124 124),Z3319⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3757,(R u1 Z38 1),(R u1 Z38 1)⟩,Z799,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2482⟩,⟨⟨(R u7 Z304 7),Z3960,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u91 Z948 91),(R u37 Z1876 37),(R u101 Z2745 101)⟩,⟨⟨Z472,Z4052,Z472,Z472⟩,(R Z1128 u94 94),(R u121 Z2106 121),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z671,Z4138,Z671,Z671⟩,(R (R Z1340 u94 94) u122 122),Z2330,Z3382⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3900,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u65 Z843 65),Z1727,(R (R (R Z2564 u49 49) u52 52) u178 178)⟩,⟨⟨(R u7 Z339 7),Z3978,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1005,(R u37 Z1907 37),Z2771⟩,⟨⟨Z493,Z4070,Z493,Z493⟩,(R u71 Z1174 71),(R Z2164 u122 122),Z3178⟩,⟨(R Z702 u94 94),Z1434,Z2356,Z3446⟩⟩,⟨⟨⟨Z161,Z3921,Z161,Z161⟩,Z880,Z1758,Z2627⟩,⟨⟨Z387,Z3997,Z387,Z387⟩,Z1054,Z1957,Z2795⟩,⟨⟨Z557,Z4091,Z557,Z557⟩,Z1202,(R Z2219 u123 123),(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩,⟨(R u71 Z742 71),Z1503,Z2376,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,(R u65 Z19 65),(R u65 Z19 65)⟩,Z780,Z1556,Z2450⟩,⟨⟨(R Z270 u5 5),Z3946,(R Z270 u5 5),(R Z270 u5 5)⟩,Z910,Z1848,(R Z2697 u124 124)⟩,⟨⟨Z452,Z4022,Z452,Z452⟩,Z1103,Z2052,(R u127 Z2843 127)⟩,⟨⟨Z628,Z4120,Z628,Z628⟩,Z1234,(R u37 Z2278 37),Z3324⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3818,(R u1 Z42 1),(R u1 Z42 1)⟩,Z803,(R (R Z1654 u94 94) u95 95),Z2487⟩,⟨⟨(R u7 Z314 7),Z3965,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u91 Z961 91),(R u37 (R Z1888 u5 5) 37),Z2755⟩,⟨⟨Z478,Z4056,Z478,Z478⟩,(R u7 Z1137 7),Z2135,Z2894⟩,⟨⟨(R Z678 u142 142),(R Z4143 u43 43),(R Z678 u142 142),(R Z678 u142 142)⟩,(R (R (R u91 (R Z1390 u89 89) 91) u95 95) u123 123),Z2339,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3904,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u65 Z856 65),Z1734,Z2574⟩,⟨⟨(R u7 Z343 7),Z3984,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1020,(R u37 Z1911 37),Z2778⟩,⟨⟨Z520,(R Z4074 u51 51),Z520,Z520⟩,Z1184,(R Z2169 u122 122),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨(R u7 Z707 7),Z1449,Z2362,Z3488⟩⟩,⟨⟨⟨Z178,Z3925,Z178,Z178⟩,Z887,Z1765,Z2639⟩,⟨⟨(R (R (R Z410 u25 25) u41 41) u137 137),Z4003,(R (R (R Z410 u25 25) u41 41) u137 137),(R (R (R Z410 u25 25) u41 41) u137 137)⟩,Z1064,(R u37 (R u7 Z1974 7) 37),Z2799⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4095,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,Z1212,Z2250,(R u127 Z3293 127)⟩,⟨Z758,Z1507,Z2380,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3696,(R u65 Z25 65),(R u65 Z25 65)⟩,Z788,Z1608,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z288,Z3950,Z288,Z288⟩,Z914,Z1865,(R u37 Z2710 37)⟩,⟨⟨Z456,(R Z4026 u43 43),Z456,Z456⟩,Z1109,Z2056,Z2855⟩,⟨⟨Z635,Z4125,Z635,Z635⟩,(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3328⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,Z809,(R u37 (R u1 Z1666 1) 37),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z319 71),Z3969,(R u71 Z319 71),(R u71 Z319 71)⟩,Z982,(R u101 Z1892 101),Z2762⟩,⟨⟨Z482,(R Z4060 u51 51),Z482,Z482⟩,(R u7 Z1146 7),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z2907⟩,⟨⟨Z683,Z4149,Z683,Z683⟩,(R u91 Z1421 91),Z2343,Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3910,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z866,Z1750,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z363 71),Z3988,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1028,(R u101 Z1933 101),Z2784⟩,⟨⟨(R u91 Z529 91),Z4080,(R u91 Z529 91),(R u91 Z529 91)⟩,Z1193,Z2201,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨(R u7 Z719 7),(R (R (R Z1472 u25 25) u61 61) u157 157),Z2368,Z3501⟩⟩,⟨⟨⟨Z182,(R Z3929 u51 51),Z182,Z182⟩,Z895,Z1814,(R Z2645 u123 123)⟩,⟨⟨(R u65 Z424 65),Z4007,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1075 u69 69),(R u101 (R u71 Z2000 71) 101),Z2803⟩,⟨⟨Z588,Z4103,Z588,Z588⟩,Z1219,Z2256,(R u127 Z3300 127)⟩,⟨Z768,Z1511,(R (R Z2408 u43 43) u63 63),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3746,(R u65 Z33 65),(R u65 Z33 65)⟩,Z795,(R (R Z1627 u28 28) u160 160),Z2470⟩,⟨⟨Z292,Z3954,Z292,Z292⟩,Z918,Z1869,(R u101 Z2732 101)⟩,⟨⟨Z462,Z4030,Z462,Z462⟩,(R Z1123 u94 94),(R u121 Z2093 121),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z647 u69 69),Z4133,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R (R Z1336 u89 89) u94 94) u122 122),(R u101 Z2317 101),Z3359⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3896,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u1 Z817 1),(R u101 (R u65 Z1703 65) 101),Z2541⟩,⟨⟨(R u71 Z330 71),Z3973,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 Z1901 101),Z2767⟩,⟨⟨Z486,Z4066,Z486,Z486⟩,(R u71 Z1161 71),Z2150,Z2911⟩,⟨⟨Z691,Z4156,Z691,Z691⟩,(R u91 Z1426 91),Z2348,Z3427⟩⟩,⟨⟨⟨Z155,Z3915,Z155,Z155⟩,Z876,Z1754,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z368 71),Z3992,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1046 u5 5),(R u101 Z1938 101),Z2791⟩,⟨⟨Z541,(R Z4087 u43 43),Z541,Z541⟩,Z1197,Z2209,(R u127 Z3245 127)⟩,⟨(R u7 Z725 7),(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),Z2372,Z3524⟩⟩,⟨⟨⟨Z186,Z3935,Z186,Z186⟩,Z902,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2677⟩,⟨⟨Z440,Z4011,Z440,Z440⟩,Z1089,Z2031,Z2810⟩,⟨⟨Z598,Z4108,Z598,Z598⟩,Z1223,Z2264,Z3310⟩,⟨Z772,Z1515,(R u127 Z2418 127),Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3666,(R u1 Z7 1),(R u1 Z7 1)⟩,Z777,Z1520,Z2435⟩,⟨⟨Z247,Z3942,Z247,Z247⟩,Z907,Z1845,Z2686⟩,⟨⟨Z447,Z4019,Z447,Z447⟩,(R Z1099 u150 150),Z2049,(R u127 Z2837 127)⟩,⟨⟨(R Z621 u5 5),Z4115,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1228,(R Z2274 u124 124),Z3321⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3810,(R u1 Z39 1),(R u1 Z39 1)⟩,Z800,Z1649,Z2483⟩,⟨⟨(R u7 Z305 7),Z3961,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u91 Z952 91),(R u37 Z1879 37),(R Z2748 u125 125)⟩,⟨⟨Z473,Z4053,Z473,Z473⟩,Z1129,(R u121 Z2109 121),Z2887⟩,⟨⟨(R Z674 u142 142),(R Z4140 u43 43),(R Z674 u142 142),(R Z674 u142 142)⟩,(R u91 Z1375 91),Z2332,Z3384⟩⟩,⟨⟨⟨Z87,Z3901,Z87,Z87⟩,(R u65 Z847 65),Z1728,(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z340 7),Z3980,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1017,(R u37 Z1908 37),Z2773⟩,⟨⟨Z494,(R Z4071 u43 43),Z494,Z494⟩,(R Z1177 u95 95),(R Z2166 u122 122),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z703 u94 94),Z1437,Z2358,Z3469⟩⟩,⟨⟨⟨Z162,Z3922,Z162,Z162⟩,Z882,Z1760,Z2632⟩,⟨⟨(R u1 Z389 1),Z3999,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1056,(R u37 (R u7 Z1962 7) 37),Z2796⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4092,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1206,(R Z2220 u123 123),(R u127 (R (R Z3262 u95 95) u123 123) 127)⟩,⟨(R u71 Z746 71),Z1504,Z2377,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,Z782,(R (R Z1578 u27 27) u63 63),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z284,Z3947,Z284,Z284⟩,Z911,Z1849,(R Z2699 u124 124)⟩,⟨⟨Z453,Z4023,Z453,Z453⟩,Z1105,Z2053,Z2845⟩,⟨⟨Z629,Z4121,Z629,Z629⟩,Z1288,(R u37 Z2285 37),Z3325⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,Z804,(R (R Z1655 u94 94) u95 95),(R u121 Z2516 121)⟩,⟨⟨(R u7 Z315 7),Z3966,(R u7 Z315 7),(R u7 Z315 7)⟩,Z966,(R u101 Z1889 101),Z2757⟩,⟨⟨Z479,(R Z4057 u43 43),Z479,Z479⟩,(R u7 Z1139 7),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z2903⟩,⟨⟨Z679,(R Z4145 u43 43),Z679,Z679⟩,(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2340,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3907,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z859 u89 89),Z1735,Z2577⟩,⟨⟨(R u7 Z344 7),Z3985,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1021,(R u37 Z1913 37),Z2780⟩,⟨⟨(R u91 Z522 91),Z4075,(R u91 Z522 91),(R u91 Z522 91)⟩,Z1187,Z2197,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z710 7),Z1450,Z2365,Z3491⟩⟩,⟨⟨⟨Z179,Z3926,Z179,Z179⟩,Z889,(R (R Z1791 u43 43) u51 51),(R Z2641 u123 123)⟩,⟨⟨(R u65 Z415 65),Z4004,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1067,(R u101 (R u71 Z1988 71) 101),Z2800⟩,⟨⟨Z573,Z4096,Z573,Z573⟩,Z1213,Z2251,(R u127 Z3294 127)⟩,⟨Z761,Z1508,Z2381,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3742,(R u65 Z26 65),(R u65 Z26 65)⟩,Z790,Z1609,Z2464⟩,⟨⟨Z289,Z3951,Z289,Z289⟩,Z915,Z1866,(R u37 Z2716 37)⟩,⟨⟨Z459,Z4027,Z459,Z459⟩,Z1112,Z2057,Z2859⟩,⟨⟨Z637,Z4128,Z637,Z637⟩,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R u101 Z2307 101),Z3351⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,Z810,(R u37 (R u1 Z1672 1) 37),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z320 71),Z3970,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 Z1895 101),Z2764⟩,⟨⟨Z483,Z4061,Z483,Z483⟩,(R u7 Z1148 7),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2908⟩,⟨⟨Z685,Z4151,Z685,Z685⟩,(R u91 Z1422 91),Z2344,Z3422⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3911,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z868,Z1751,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z365 71),Z3989,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1032,(R u101 Z1934 101),Z2786⟩,⟨⟨(R u91 Z531 91),Z4083,(R u91 Z531 91),(R u91 Z531 91)⟩,Z1194,Z2203,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨(R u7 Z720 7),(R (R (R Z1473 u25 25) u61 61) u157 157),Z2369,Z3505⟩⟩,⟨⟨⟨Z183,(R Z3930 u51 51),Z183,Z183⟩,Z897,Z1817,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z428 65),Z4008,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1076,Z2011,Z2804⟩,⟨⟨Z591,Z4105,Z591,Z591⟩,Z1220,Z2258,Z3304⟩,⟨Z769,Z1512,(R u127 Z2411 127),Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3752,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z796,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2477⟩,⟨⟨Z293,(R Z3955 u51 51),Z293,Z293⟩,(R (R Z943 u27 27) u51 51),Z1870,(R u101 Z2736 101)⟩,⟨⟨Z467,Z4032,Z467,Z467⟩,(R Z1124 u94 94),(R u121 Z2096 121),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z651 u69 69),Z4134,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R (R Z1337 u89 89) u94 94) u122 122),(R u101 Z2320 101),Z3372⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3897,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u1 Z823 1),(R u101 (R u65 Z1704 65) 101),Z2560⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3974,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z998,(R u101 (R Z1904 u69 69) 101),Z2768⟩,⟨⟨Z487,Z4067,Z487,Z487⟩,(R u71 Z1165 71),Z2152,(R u121 Z2942 121)⟩,⟨⟨Z696,(R Z4158 u51 51),Z696,Z696⟩,(R u91 Z1428 91),Z2349,Z3428⟩⟩,⟨⟨⟨Z156,Z3916,Z156,Z156⟩,Z877,Z1755,Z2621⟩,⟨⟨(R u71 Z369 71),Z3993,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1049 u5 5),(R u101 Z1939 101),Z2792⟩,⟨⟨Z546,(R Z4088 u43 43),Z546,Z546⟩,Z1199,Z2211,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨(R u71 Z733 71),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2373,Z3545⟩⟩,⟨⟨⟨Z187,Z3936,Z187,Z187⟩,Z903,(R (R Z1841 u52 52) u164 164),Z2679⟩,⟨⟨Z441,(R Z4012 u51 51),Z441,Z441⟩,Z1091,Z2033,(R (R Z2832 u51 51) u63 63)⟩,⟨⟨Z599,(R Z4109 u51 51),Z599,Z599⟩,Z1224,Z2267,(R Z3316 u124 124)⟩,⟨Z773,Z1516,(R u127 Z2420 127),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3668,(R u1 Z16 1),(R u1 Z16 1)⟩,Z778,Z1526,Z2437⟩,⟨⟨Z264,Z3944,Z264,Z264⟩,Z908,Z1846,Z2689⟩,⟨⟨Z450,Z4020,Z450,Z450⟩,(R Z1100 u150 150),Z2050,Z2839⟩,⟨⟨(R Z625 u5 5),(R Z4116 u43 43),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1230,(R Z2275 u124 124),Z3322⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3813,(R u1 Z40 1),(R u1 Z40 1)⟩,Z801,Z1650,Z2484⟩,⟨⟨(R u7 Z306 7),Z3962,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u91 Z954 91),(R u37 Z1880 37),Z2753⟩,⟨⟨Z476,Z4054,Z476,Z476⟩,(R u7 Z1132 7),Z2112,Z2890⟩,⟨⟨(R Z675 u142 142),(R Z4141 u43 43),(R Z675 u142 142),(R Z675 u142 142)⟩,(R (R u91 (R Z1388 u89 89) 91) u95 95),Z2333,Z3385⟩⟩,⟨⟨⟨Z88,Z3902,Z88,Z88⟩,(R u65 Z849 65),Z1729,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z341 7),Z3981,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1018,(R u37 Z1909 37),Z2776⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z4072,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,Z1182,(R Z2167 u122 122),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z704 u94 94),(R Z1446 u124 124),Z2359,Z3470⟩⟩,⟨⟨⟨Z163,(R Z3923 u43 43),Z163,Z163⟩,Z884,Z1761,Z2633⟩,⟨⟨(R u1 Z392 1),Z4001,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1058,(R u37 (R u7 Z1971 7) 37),Z2797⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z4093 u51 51),(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1209,(R Z2221 u123 123),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩,⟨(R u71 Z749 71),Z1505,Z2378,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R u65 Z22 65),(R u65 Z22 65)⟩,Z785,(R (R Z1579 u27 27) u63 63),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z285,Z3948,Z285,Z285⟩,Z912,Z1855,Z2700⟩,⟨⟨Z454,Z4024,Z454,Z454⟩,Z1106,Z2054,(R u127 Z2847 127)⟩,⟨⟨Z631,(R Z4122 u51 51),Z631,Z631⟩,Z1305,(R u37 Z2291 37),Z3326⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R u1 Z44 1),(R u1 Z44 1)⟩,Z805,(R (R Z1656 u94 94) u95 95),(R u121 Z2519 121)⟩,⟨⟨(R u7 Z316 7),Z3967,(R u7 Z316 7),(R u7 Z316 7)⟩,Z970,(R u101 Z1890 101),Z2758⟩,⟨⟨Z480,Z4058,Z480,Z480⟩,(R u7 Z1143 7),(R (R (R Z2139 u41 41) u44 44) u170 170),Z2905⟩,⟨⟨Z680,Z4147,Z680,Z680⟩,(R (R (R u91 Z1392 91) u95 95) u123 123),Z2341,Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3908,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z864,Z1737,Z2579⟩,⟨⟨(R Z360 u136 136),Z3986,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1023,(R u37 Z1915 37),Z2781⟩,⟨⟨Z523,Z4077,Z523,Z523⟩,Z1189,Z2198,Z3198⟩,⟨(R u7 Z713 7),(R (R (R Z1469 u25 25) u61 61) u157 157),Z2366,Z3495⟩⟩,⟨⟨⟨Z180,Z3927,Z180,Z180⟩,Z891,Z1799,(R Z2642 u123 123)⟩,⟨⟨(R u65 Z418 65),Z4005,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1072 u69 69),(R u101 (R u71 Z1997 71) 101),Z2801⟩,⟨⟨Z578,Z4099,Z578,Z578⟩,Z1215,Z2253,(R u127 Z3298 127)⟩,⟨Z764,Z1509,Z2382,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3743,(R u65 Z31 65),(R u65 Z31 65)⟩,Z791,Z1614,Z2465⟩,⟨⟨Z290,(R Z3952 u43 43),Z290,Z290⟩,Z916,Z1867,(R (R (R Z2722 u49 49) u61 61) u181 181)⟩,⟨⟨Z460,Z4028,Z460,Z460⟩,Z1114,Z2059,Z2869⟩,⟨⟨Z641,Z4129,Z641,Z641⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3352⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,Z811,(R u101 (R u65 Z1692 65) 101),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z321 71),Z3971,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 Z1898 101),Z2765⟩,⟨⟨Z484,Z4063,Z484,Z484⟩,(R u7 Z1149 7),Z2144,Z2909⟩,⟨⟨Z687,(R Z4153 u51 51),Z687,Z687⟩,(R u91 Z1423 91),Z2345,Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3912,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z873,Z1752,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z366 71),Z3990,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1034,(R u101 Z1936 101),Z2788⟩,⟨⟨(R u91 Z535 91),Z4085,(R u91 Z535 91),(R u91 Z535 91)⟩,Z1195,Z2205,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨(R u7 Z722 7),(R (R (R Z1494 u89 89) u94 94) u95 95),Z2370,Z3506⟩⟩,⟨⟨⟨Z184,Z3931,Z184,Z184⟩,Z899,Z1818,Z2674⟩,⟨⟨(R u65 Z431 65),(R Z4009 u43 43),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1083,Z2025,Z2805⟩,⟨⟨Z593,(R Z4106 u43 43),Z593,Z593⟩,Z1221,Z2260,Z3305⟩,⟨Z770,Z1513,(R u127 Z2414 127),Z3641⟩⟩⟩,⟨⟨⟨⟨Z35,Z3754,Z35,Z35⟩,Z797,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2479⟩,⟨⟨(R Z296 u69 69),Z3956,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u91 Z945 91),(R u37 Z1873 37),(R u101 Z2738 101)⟩,⟨⟨Z469,Z4050,Z469,Z469⟩,(R Z1126 u94 94),(R u121 Z2100 121),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z652,(R Z4135 u51 51),Z652,Z652⟩,(R (R Z1338 u89 89) u122 122),(R Z2325 u125 125),Z3373⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3898,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z833 u25 25) u49 49) u145 145),Z1712,(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z334,(R Z3975 u51 51),Z334,Z334⟩,Z1001,Z1905,Z2769⟩,⟨⟨Z488,Z4068,Z488,Z488⟩,(R u71 Z1167 71),Z2154,(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R Z699 u94 94),(R Z4160 u51 51),(R Z699 u94 94),(R Z699 u94 94)⟩,Z1431,Z2353,Z3430⟩⟩,⟨⟨⟨Z158,Z3919,Z158,Z158⟩,Z878,Z1756,Z2624⟩,⟨⟨(R u71 Z370 71),(R Z3994 u51 51),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1050,(R u101 Z1940 101),Z2793⟩,⟨⟨Z547,Z4089,Z547,Z547⟩,Z1200,Z2214,(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127)⟩,⟨(R u71 Z736 71),Z1501,Z2374,Z3550⟩⟩,⟨⟨⟨Z188,Z3939,Z188,Z188⟩,Z904,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2680⟩,⟨⟨Z443,Z4013,Z443,Z443⟩,Z1094,Z2034,Z2833⟩,⟨⟨Z605,Z4110,Z605,Z605⟩,Z1225,(R Z2270 u124 124),Z3317⟩,⟨Z774,Z1517,(R u127 Z2424 127),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3670,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z779,Z1555,Z2444⟩,⟨⟨(R Z269 u5 5),Z3945,(R Z269 u5 5),(R Z269 u5 5)⟩,Z909,Z1847,Z2692⟩,⟨⟨Z451,Z4021,Z451,Z451⟩,(R Z1102 u150 150),Z2051,(R u127 Z2841 127)⟩,⟨⟨Z626,Z4118,Z626,Z626⟩,Z1233,Z2276,Z3323⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3816,(R u1 Z41 1),(R u1 Z41 1)⟩,Z802,(R (R Z1653 u94 94) u95 95),Z2485⟩,⟨⟨(R u7 Z311 7),Z3964,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u91 Z958 91),(R u37 Z1885 37),Z2754⟩,⟨⟨Z477,Z4055,Z477,Z477⟩,(R u7 Z1135 7),Z2117,Z2893⟩,⟨⟨(R Z676 u142 142),(R (R Z4142 u43 43) u51 51),(R Z676 u142 142),(R Z676 u142 142)⟩,(R (R (R u91 (R Z1389 u89 89) 91) u95 95) u123 123),Z2335,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3903,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u65 Z853 65),Z1732,Z2573⟩,⟨⟨(R u7 Z342 7),Z3983,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1019,(R u37 Z1910 37),Z2777⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4073,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,Z1183,(R Z2168 u122 122),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z705,Z1447,Z2361,Z3475⟩⟩,⟨⟨⟨Z164,(R Z3924 u43 43),Z164,Z164⟩,Z885,Z1762,Z2636⟩,⟨⟨(R u1 Z398 1),Z4002,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1060,(R u37 (R u7 Z1973 7) 37),Z2798⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z4094 u51 51),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1210,(R Z2222 u123 123),(R u127 Z3292 127)⟩,⟨(R Z754 u95 95),Z1506,Z2379,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3694,(R u65 Z23 65),(R u65 Z23 65)⟩,Z787,Z1606,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z287,Z3949,Z287,Z287⟩,Z913,Z1858,(R u37 Z2703 37)⟩,⟨⟨Z455,Z4025,Z455,Z455⟩,Z1108,Z2055,(R u127 Z2850 127)⟩,⟨⟨Z632,Z4124,Z632,Z632⟩,(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R (R (R Z2299 u41 41) u61 61) u173 173),Z3327⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,Z807,(R Z1657 u95 95),(R u121 Z2523 121)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3968,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z976,(R u101 Z1891 101),Z2760⟩,⟨⟨Z481,Z4059,Z481,Z481⟩,(R u7 Z1145 7),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z2906⟩,⟨⟨Z682,(R Z4148 u51 51),Z682,Z682⟩,(R (R (R u91 (R Z1393 u89 89) 91) u95 95) u123 123),Z2342,Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3909,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z865,Z1749,Z2586⟩,⟨⟨(R u71 Z362 71),Z3987,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1025,(R u101 Z1932 101),Z2783⟩,⟨⟨(R u91 Z525 91),Z4079,(R u91 Z525 91),(R u91 Z525 91)⟩,Z1191,Z2200,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u7 Z716 7),(R (R (R Z1470 u25 25) u61 61) u157 157),Z2367,Z3500⟩⟩,⟨⟨⟨Z181,Z3928,Z181,Z181⟩,Z892,Z1813,(R Z2644 u123 123)⟩,⟨⟨(R u65 Z422 65),Z4006,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1073 u69 69),(R u101 (R u71 Z1999 71) 101),Z2802⟩,⟨⟨Z579,Z4100,Z579,Z579⟩,Z1217,Z2254,(R u127 Z3299 127)⟩,⟨Z765,Z1510,Z2386,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3745,(R u65 Z32 65),(R u65 Z32 65)⟩,Z794,Z1620,Z2468⟩,⟨⟨Z291,Z3953,Z291,Z291⟩,Z917,Z1868,(R u101 Z2729 101)⟩,⟨⟨Z461,(R Z4029 u51 51),Z461,Z461⟩,Z1121,Z2060,Z2875⟩,⟨⟨Z644,(R Z4132 u43 43),Z644,Z644⟩,Z1328,(R u101 Z2313 101),Z3353⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3895,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u1 Z814 1),(R u101 (R u65 Z1698 65) 101),Z2537⟩,⟨⟨(R u71 Z327 71),(R Z3972 u43 43),(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 Z1899 101),Z2766⟩,⟨⟨Z485,Z4065,Z485,Z485⟩,(R u71 Z1158 71),Z2147,Z2910⟩,⟨⟨Z689,Z4154,Z689,Z689⟩,(R u91 Z1425 91),Z2346,Z3425⟩⟩,⟨⟨⟨Z141,Z3914,Z141,Z141⟩,Z875,Z1753,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z367 71),(R Z3991 u43 43),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1041,(R u101 Z1937 101),Z2790⟩,⟨⟨(R u91 Z538 91),Z4086,(R u91 Z538 91),(R u91 Z538 91)⟩,Z1196,Z2207,(R (R Z3210 u94 94) u122 122)⟩,⟨(R u7 Z723 7),(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),Z2371,Z3521⟩⟩,⟨⟨⟨Z185,Z3932,Z185,Z185⟩,Z901,Z1831,Z2676⟩,⟨⟨(R Z436 u89 89),Z4010,(R Z436 u89 89),(R Z436 u89 89)⟩,Z1087,Z2028,Z2806⟩,⟨⟨Z594,Z4107,Z594,Z594⟩,Z1222,Z2262,Z3306⟩,⟨Z771,Z1514,Z2415,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,Z798,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2480⟩,⟨⟨(R u7 Z303 7),Z3958,(R u7 Z303 7),(R u7 Z303 7)⟩,Z947,(R u37 Z1875 37),(R u101 Z2742 101)⟩,⟨⟨Z470,Z4051,Z470,Z470⟩,(R Z1127 u94 94),(R u121 Z2102 121),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z664,Z4136,Z664,Z664⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2329,Z3380⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3899,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z840 65),Z1726,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z335 7),Z3976,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1003,(R u37 Z1906 37),Z2770⟩,⟨⟨Z490,Z4069,Z490,Z490⟩,(R u71 Z1171 71),Z2161,Z3158⟩,⟨⟨(R Z701 u94 94),Z4163,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1432,Z2354,Z3443⟩⟩,⟨⟨⟨Z160,Z3920,Z160,Z160⟩,Z879,Z1757,Z2626⟩,⟨⟨Z386,Z3995,Z386,Z386⟩,Z1051,(R u101 Z1941 101),Z2794⟩,⟨⟨Z551,Z4090,Z551,Z551⟩,Z1201,(R Z2217 u123 123),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127)⟩,⟨(R u71 Z740 71),Z1502,Z2375,Z3551⟩⟩,⟨⟨⟨Z189,Z3940,Z189,Z189⟩,Z905,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2683⟩,⟨⟨Z444,Z4015,Z444,Z444⟩,(R Z1097 u150 150),Z2035,(R u127 Z2834 127)⟩,⟨⟨Z609,Z4112,Z609,Z609⟩,Z1226,(R Z2272 u124 124),Z3318⟩,⟨Z775,Z1518,(R u127 Z2427 127),Z3663⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
