import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2226918 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3539287) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1035927981531652230) (lf 5436448781) (lf 7315742763)) (node (node (lf 14027071633) (lf 10469212167) (lf 14027071633) (lf 14027071633)) (lf 16174686353) (lf 12544200348022960848916) (lf 13577312604388730732592)) (node (node (lf 31337759301641) (lf 12482723884) (lf 31337759301641) (lf 31337759301641)) (lf 35738356211759) (lf 6510321755) (lf 141304358904001)) (node (node (lf 12819112095) (lf 16107044931) (lf 12819112095) (lf 12819112095)) (lf 1613893) (lf 123709890961569) (lf 3375405))) (node (node (node (lf 1237127) (lf 3457381) (lf 1237127) (lf 1237127)) (lf 32438747488291) (lf 778319) (lf 62129722712109)) (node (node (lf 1220629) (lf 14227767303) (lf 1220629) (lf 1220629)) (lf 1548437) (lf 1540282755446259734) (lf 203416228479026)) (node (node (lf 972861642219094152) (lf 12214362166) (lf 972861642219094152) (lf 972861642219094152)) (lf 106115691405487) (lf 123709890928845) (lf 3326211)) (node (node (lf 35736342732825) (lf 14228774996) (lf 35736342732825) (lf 35736342732825)) (lf 98531217785703672605851654) (lf 6913024035) (lf 3359035))) (node (node (node (lf 42334217805837) (lf 3375473) (lf 42334217805837) (lf 42334217805837)) (lf 7449485359) (lf 101553901283135817486237712) (lf 69826572574827)) (node (node (lf 14295441557) (lf 100065759117336) (lf 14295441557) (lf 14295441557)) (lf 104465887019174) (lf 136903762043081) (lf 17114816699)) (node (node (lf 981886983952621714) (lf 12482895930) (lf 981886983952621714) (lf 981886983952621714)) (lf 9371810785588751483038) (lf 105784551419033653416149022) (lf 3260687)) (node (node (lf 88521223381137) (lf 131955623329876) (lf 88521223381137) (lf 88521223381137)) (lf 12101532526851584983048) (lf 13208364209916567142438) (lf 3227975))) (node (node (node (lf 1695903) (lf 3375485) (lf 1695903) (lf 1695903)) (lf 8781505959783715651750) (lf 5704933395) (lf 140203773485231)) (node (node (lf 100615985504407) (lf 100066027552796) (lf 100615985504407) (lf 100615985504407)) (lf 7010609527555859234970) (lf 9150562459341049888920) (lf 141304358985951)) (node (node (lf 8117414157133615939732) (lf 123158187999296) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 141300197728417) (lf 53332555735073) (lf 3195163)) (node (node (lf 2886000675) (lf 139654083887216) (lf 2886000675) (lf 2886000675)) (lf 876623) (lf 7584161865) (lf 3244369)))) (node (node (node (node (lf 872488965) (lf 3277151) (lf 872488965) (lf 872488965)) (lf 15637815463) (lf 100344827939109294114897932) (lf 13355938164705535475754)) (node (node (lf 1543675923) (lf 12214255623) (lf 1543675923) (lf 1543675923)) (lf 3959873587) (lf 121510599237829) (lf 141303419347177)) (node (node (lf 84626873552489231146975240) (lf 13422362668) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 69823350956063) (lf 6510321749) (lf 141303956119745)) (node (node (lf 14966579355) (lf 17046683715) (lf 14966579355) (lf 14966579355)) (lf 4899512325) (lf 141302345375905) (lf 3178801))) (node (node (node (lf 13745036271621) (lf 3408231) (lf 13745036271621) (lf 13745036271621)) (lf 129205167055019) (lf 1827023) (lf 925805)) (node (node (lf 46731190542357) (lf 15033171975) (lf 46731190542357) (lf 46731190542357)) (lf 34638441930775) (lf 999917878962176198) (lf 1859795)) (node (node (lf 32437673631771) (lf 13893025846) (lf 32437673631771) (lf 32437673631771)) (lf 106115691372703) (lf 1008927827197264028) (lf 3449251)) (node (node (lf 53330676293661) (lf 15034081376) (lf 53330676293661) (lf 53330676293661)) (lf 8486430125394151096454) (lf 1603340847951921220) (lf 3277119))) (node (node (node (lf 13691486349) (lf 3482023) (lf 13691486349) (lf 13691486349)) (lf 4228243495) (lf 132506252353741) (lf 69826438324327)) (node (node (lf 30238247673875) (lf 13087473688) (lf 30238247673875) (lf 30238247673875)) (lf 855784546461073558) (lf 136904298930389) (lf 25502253148)) (node (node (lf 10478164982626875818004) (lf 123157785346106) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 35738356228129) (lf 140202833862875) (lf 3522835)) (node (node (lf 123705863938193) (lf 126458199326806) (lf 123705863938193) (lf 123705863938193)) (lf 119311039013061) (lf 131407143526599) (lf 3408201))) (node (node (node (lf 5435957261) (lf 3473789) (lf 5435957261) (lf 5435957261)) (lf 62126769446959) (lf 14430150867) (lf 9372022478413690945710)) (node (node (lf 118209782145171) (lf 13087506460) (lf 118209782145171) (lf 118209782145171)) (lf 9224218816401005428890) (lf 6241869907) (lf 141304358756543)) (node (node (lf 2214846487) (lf 139650862661696) (lf 2214846487) (lf 2214846487)) (lf 1153027620231151776) (lf 12986944728738600452128) (lf 3473693)) (node (lf 6644129827) (lf 1679555) (lf 16175145191) (lf 3277139)))) (node (node (node (node (lf 4630683653) (lf 3408225) (lf 4630683653) (lf 4630683653)) (lf 127555161342088) (lf 14832738501) (lf 15906726059)) (node (node (lf 5570224147) (lf 12885426183) (lf 5570224147) (lf 5570224147)) (lf 3959840787) (lf 972894631594852500) (lf 9445818464107210014896)) (node (node (lf 10330428900450345598984) (lf 14362001452) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 69823216705583) (lf 6510321693) (lf 1157561459784024256)) (node (node (lf 1318945) (lf 116561655005256) (lf 1318945) (lf 1318945)) (lf 5704818693) (lf 9445746397716005126304) (lf 3408183))) (node (node (node (lf 10268844169) (lf 3228009) (lf 10268844169) (lf 10268844169)) (lf 59926672416811) (lf 62127843418185) (lf 62129722466349)) (node (node (lf 10182981046450943836164) (lf 16107044871) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 34638307581975) (lf 999917328870719638) (lf 141303956185305)) (node (node (lf 10404369013426501148690) (lf 126456051843126) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 105015911309487) (lf 69825498701915) (lf 3178761)) (node (node (lf 53330676293649) (lf 16107823216) (lf 53330676293649) (lf 53330676293649)) (lf 40136939708425) (lf 195720318353476) (lf 3408193))) (node (node (node (lf 647215) (lf 3391859) (lf 647215) (lf 647215)) (lf 12819243183) (lf 132505178546321) (lf 110621361578709332299202606)) (node (node (lf 47832447000599) (lf 116558433779736) (lf 47832447000599) (lf 47832447000599)) (lf 171528109367320) (lf 136903762026649) (lf 25502253148)) (node (node (lf 103914654638235) (lf 139650460008506) (lf 103914654638235) (lf 103914654638235)) (lf 1441187619047669808) (lf 140202699612375) (lf 3227927)) (node (node (lf 123708011454617) (lf 126458870415456) (lf 123708011454617) (lf 123708011454617)) (lf 7969930299079227113608) (lf 1071984270166999206) (lf 3539273))) (node (node (node (lf 5436088337) (lf 3383707) (lf 5436088337) (lf 5436088337)) (lf 62126769446929) (lf 14430134419) (lf 62129856913489)) (node (node (lf 7896026205551489900678) (lf 116558702215196) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12685107357) (lf 6107586587) (lf 1153061709118554302)) (node (node (lf 4228112411) (lf 14227767363) (lf 4228112411) (lf 4228112411)) (lf 565315) (lf 123710025212113) (lf 3178785)) (node (lf 56628540137507) (lf 1794243) (lf 136905372803273) (lf 3473749)))) (node (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (lf 58827026571307) (lf 14832738445) (lf 15772442795)) (node (node (lf 10403111059) (lf 13422362631) (lf 10403111059) (lf 10403111059)) (lf 12550856883) (lf 1540282755446358086) (lf 9445818463007429755056)) (node (node (lf 119307280507017) (lf 2031660) (lf 119307280507017) (lf 119307280507017)) (lf 96114251527134608856825886) (lf 6241755165) (lf 3252619)) (node (node (lf 35736342749209) (lf 131954818023496) (lf 35736342749209) (lf 35736342749209)) (lf 116561924366530) (lf 843875) (lf 3522871))) (node (node (node (lf 900803498022609030) (lf 3260783) (lf 900803498022609030) (lf 900803498022609030)) (lf 1351139265060642828) (lf 53331750363153) (lf 7315497005)) (node (node (lf 10537312403) (lf 17046683655) (lf 10537312403) (lf 10537312403)) (lf 11437260579666835849238) (lf 119311441764505) (lf 16712007896)) (node (node (lf 120409073901723) (lf 105565599039546) (lf 120409073901723) (lf 120409073901723)) (lf 140200551866527) (lf 69825498701855) (lf 3195149)) (node (node (lf 123705863954589) (lf 17047347326) (lf 123705863954589) (lf 123705863954589)) (lf 44535120437257) (lf 61029808136231) (lf 3522881))) (node (node (node (lf 1433745) (lf 3252619) (lf 1433745) (lf 1433745)) (lf 16040452267) (lf 8855446076609906966672) (lf 140203907735783)) (node (node (lf 84023517546408279781031942) (lf 131951596797976) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1414164371814563866) (lf 136903761928345) (lf 210015244632126)) (node (node (lf 121506572181645) (lf 12885549120) (lf 121506572181645) (lf 121506572181645)) (lf 1441187618644951072) (lf 1843297) (lf 3424537)) (node (node (lf 8265006124671624773784) (lf 131956831289446) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 8560262142083443753096) (lf 1908841) (lf 3260747))) (node (node (node (lf 11879456909) (lf 3506559) (lf 11879456909) (lf 11879456909)) (lf 16174686383) (lf 46734814781461) (lf 13577312605488510992432)) (node (node (lf 13745439023113) (lf 131951865233436) (lf 13745439023113) (lf 13745439023113)) (lf 35738356244535) (lf 14967070875) (lf 141304358969585)) (node (node (lf 6375858207) (lf 15033172035) (lf 6375858207) (lf 6375858207)) (lf 1614019) (lf 123710025113761) (lf 3227943)) (node (lf 12282355879) (lf 1679437) (lf 1117024664621465800) (lf 3408215))))) (node (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (lf 1450151) (lf 6241755205) (lf 7449960547)) (node (node (lf 14027202705) (lf 10470088732) (lf 14027202705) (lf 14027202705)) (lf 132504104607889) (lf 1531274456545656852) (lf 141303419363561)) (node (node (lf 31338296188949) (lf 12885426220) (lf 31338296188949) (lf 31338296188949)) (lf 35738356211743) (lf 53332555816989) (lf 141304358772929)) (node (node (lf 14966595743) (lf 16107724912) (lf 14966595743) (lf 14966595743)) (lf 46734412161093) (lf 123709890896033) (lf 3391789))) (node (node (node (lf 1368199) (lf 3506533) (lf 1368199) (lf 1368199)) (lf 58827831894059) (lf 909391) (lf 893035)) (node (node (lf 15944596496403) (lf 14228185172) (lf 15944596496403) (lf 15944596496403)) (lf 12617924756) (lf 12617996332616565440534) (lf 2056419)) (node (node (lf 972865490711134344) (lf 13087719478) (lf 972865490711134344) (lf 972865490711134344)) (lf 106115691405471) (lf 123709890928797) (lf 3350935)) (node (node (lf 53328528777241) (lf 14362001487) (lf 53328528777241) (lf 53328528777241)) (lf 98531217821735768159698950) (lf 7181459491) (lf 3391803))) (node (node (node (lf 9887797112474236461060) (lf 3408241) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3154468903) (lf 101553901350691461298487312) (lf 69826572574823)) (node (node (lf 14295474325) (lf 102264782405656) (lf 14295474325) (lf 14295474325)) (lf 104465887019158) (lf 119311441666201) (lf 16846250171)) (node (node (lf 1286173) (lf 13893058618) (lf 1286173) (lf 1286173)) (lf 9371806279240076607646) (lf 105785658228184424664121374) (lf 3293455)) (node (node (lf 106113677893785) (lf 16644735060) (lf 106113677893785) (lf 106113677893785)) (lf 12101532530700077023240) (lf 13208364209366475784230) (lf 3260743))) (node (node (node (lf 927837191354318982) (lf 3391869) (lf 927837191354318982) (lf 927837191354318982)) (lf 1450033) (lf 6107619411) (lf 140203773452463)) (node (node (lf 118208171548823) (lf 102265050841116) (lf 118208171548823) (lf 118208171548823)) (lf 9224227824150620029098) (lf 9150593986187843141784) (lf 141304358985919)) (node (node (lf 8117414155484147122316) (lf 126456722931776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 141300197630113) (lf 1585320401457348688) (lf 3244315)) (node (node (lf 3422871587) (lf 17047683198) (lf 3422871587) (lf 3422871587)) (lf 876635) (lf 1621357445551800392) (lf 3260753)))) (node (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (lf 1450121) (lf 14027432133) (lf 16040960235)) (node (node (lf 1812111379) (lf 12214919222) (lf 1812111379) (lf 1812111379)) (lf 3691405347) (lf 121510330671253) (lf 132507057660081)) (node (node (lf 10330320810210796666888) (lf 647212) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 34638576148527) (lf 53332555767837) (lf 141303419248833)) (node (node (lf 12819095703) (lf 17047249022) (lf 12819095703) (lf 12819095703)) (lf 5704884293) (lf 9445746397716005191888) (lf 3260721))) (node (node (node (lf 40133852209157) (lf 3424615) (lf 40133852209157) (lf 40133852209157)) (lf 15704899755) (lf 1958095) (lf 7584194605)) (node (node (lf 46730922074117) (lf 15033491552) (lf 46730922074117) (lf 46730922074117)) (lf 31339772698647) (lf 999917878962176150) (lf 1859763)) (node (node (lf 32437539397651) (lf 116560447045686) (lf 32437539397651) (lf 32437539397651)) (lf 140200686117047) (lf 995415378645057692) (lf 3514795)) (node (node (lf 35736342700049) (lf 15435874383) (lf 35736342700049) (lf 35736342700049)) (lf 8486466157489704943750) (lf 195720318353506) (lf 3326271))) (node (node (node (lf 385041) (lf 3506545) (lf 385041) (lf 385041)) (lf 7449468967) (lf 123709085556881) (lf 69826438291503)) (node (node (lf 47830433718291) (lf 109961363914776) (lf 47830433718291) (lf 47830433718291)) (lf 35737953558553) (lf 123709622493337) (lf 3113068)) (node (node (lf 10478164982626875817996) (lf 126456320278586) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 35738356162593) (lf 140202833862871) (lf 3195157)) (node (node (lf 123708011454621) (lf 131955757547606) (lf 123708011454621) (lf 123708011454621)) (lf 128107668906181) (lf 127008828350631) (lf 3424585))) (node (node (node (lf 3288473609) (lf 3506557) (lf 3288473609) (lf 3288473609)) (lf 35737416605713) (lf 14698586323) (lf 1974385)) (node (node (lf 118209782210711) (lf 109961632350236) (lf 118209782210711) (lf 118209782210711)) (lf 9224227823600260169882) (lf 6241869851) (lf 140204578824415)) (node (node (lf 4228128799) (lf 13422362691) (lf 4228128799) (lf 4228128799)) (lf 9445602264933595480224) (lf 1585320401457250336) (lf 3522845)) (node (lf 10699552943005631823907) (lf 1794253) (lf 136904835915977) (lf 3375445)))) (node (node (node (node (lf 9592613174099549683717) (lf 3440993) (lf 9592613174099549683717) (lf 9592613174099549683717)) (lf 1400875) (lf 15906480325) (lf 16040943843)) (node (node (lf 82814444134824463330082835) (lf 12886007872) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1499315) (lf 990909030104334484) (lf 8892402629997261095088)) (node (node (lf 10330428900450345582600) (lf 15033172012) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 69823216705567) (lf 6241820749) (lf 3187075)) (node (node (lf 18144022470681) (lf 117661166649416) (lf 18144022470681) (lf 18144022470681)) (lf 97926090784102505085681668) (lf 9445746397715736690848) (lf 3424567))) (node (node (node (lf 110511187435657) (lf 3359083) (lf 110511187435657) (lf 110511187435657)) (lf 59926672416781) (lf 62128917192781) (lf 893005)) (node (node (lf 86321931657363) (lf 16107233392) (lf 86321931657363) (lf 86321931657363)) (lf 11437260579666835947558) (lf 123709622509781) (lf 140754200363224)) (node (node (lf 87421711769747) (lf 131953610063926) (lf 87421711769747) (lf 87421711769747)) (lf 105015911309471) (lf 53332690034719) (lf 3227913)) (node (node (lf 87046200935750735069642768) (lf 2031695) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 57729796874311) (lf 1892455) (lf 3440961))) (node (node (node (lf 9961593105864873607174) (lf 3424627) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040468655) (lf 132506252353681) (lf 110621361574202983892762670)) (node (node (lf 47832446984211) (lf 117657945423896) (lf 47832446984211) (lf 47832446984211)) (lf 1531963) (lf 136904298930377) (lf 2089087)) (node (node (lf 103914386186381) (lf 12885450816) (lf 103914386186381) (lf 103914386186381)) (lf 1441187619047669792) (lf 8265145767599913156766) (lf 3277079)) (node (node (lf 123708011454609) (lf 131956428636256) (lf 123708011454609) (lf 123708011454609)) (lf 8560226109437932765320) (lf 1044962122311188646) (lf 3162443))) (node (node (node (lf 5436219409) (lf 3408255) (lf 5436219409) (lf 5436219409)) (lf 11216124826914795126800) (lf 14698569875) (lf 62129856716849)) (node (node (lf 7896026205551422750854) (lf 117658213859356) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12953559197) (lf 12765570287955625000986) (lf 1153061709118423230)) (node (node (lf 6375596059) (lf 14228676692) (lf 6375596059) (lf 6375596059)) (lf 581699) (lf 123710025212065) (lf 3359011)) (node (lf 56628540203047) (lf 1925315) (lf 16712081641) (lf 3490133)))) (node (node (node (node (lf 319495) (lf 3375461) (lf 319495) (lf 319495)) (lf 32438613270563) (lf 15906480269) (lf 9224444023324234498218)) (node (node (lf 12013723795) (lf 13422878792) (lf 12013723795) (lf 12013723795)) (lf 12282388627) (lf 12617996332616565440534) (lf 811091)) (node (node (lf 88520954912905) (lf 17046683692) (lf 88520954912905) (lf 88520954912905)) (lf 96114251527134608588390430) (lf 123709890978005) (lf 3260675)) (node (node (lf 53328528793625) (lf 16644636744) (lf 53328528793625) (lf 53328528793625)) (lf 1630279) (lf 876643) (lf 3211577))) (node (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (lf 3288719403) (lf 62127843385361) (lf 15906717900)) (node (node (lf 14295408787) (lf 17046757502) (lf 14295408787) (lf 14295408787)) (lf 11437260579116744491030) (lf 123709622509769) (lf 140754200363224)) (node (node (lf 837756402579759250) (lf 12482797626) (lf 837756402579759250) (lf 837756402579759250)) (lf 140200551833775) (lf 69825364451415) (lf 3162383)) (node (node (lf 106113677910169) (lf 117661971955796) (lf 106113677910169) (lf 106113677910169)) (lf 57729259970569) (lf 13208364209916567371846) (lf 3547567))) (node (node (node (lf 1302663) (lf 3449251) (lf 1302663) (lf 1302663)) (lf 12819226791) (lf 1728595) (lf 132507192058031)) (node (node (lf 87421443301523) (lf 16644243480) (lf 87421443301523) (lf 87421443301523)) (lf 1414162721943142426) (lf 9150593986187843240136) (lf 210015244501054)) (node (node (lf 121508719730829) (lf 13893107776) (lf 121508719730829) (lf 121508719730829)) (lf 106115691421857) (lf 53332690051153) (lf 3473689)) (node (node (lf 8265006124671624773776) (lf 16644882534) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 647245) (lf 7584161895) (lf 3342667))) (node (node (node (lf 10805715081) (lf 3539327) (lf 10805715081) (lf 10805715081)) (lf 132504104607919) (lf 1531274456545771588) (lf 111225344864161882050265136)) (node (node (lf 31337759301653) (lf 16644276252) (lf 31337759301653) (lf 31337759301653)) (lf 35738356244527) (lf 9224371956933029675162) (lf 141304358969569)) (node (node (lf 86441664369572614550798358) (lf 15033983072) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1630403) (lf 141302345490593) (lf 3326247)) (node (lf 15503581351) (lf 5436448837) (lf 1925227) (lf 3424599))))) (node (node (node (node (node (lf 1597587) (lf 3490139) (lf 1597587) (lf 1597587)) (lf 1368201) (lf 5167947789) (lf 7449960491)) (node (node (lf 7674638256168252833928) (lf 360455) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1080969475564880016) (lf 121510599237843) (lf 141303419363537)) (node (node (lf 31337759285257) (lf 548908) (lf 31337759285257) (lf 31337759285257)) (lf 69823350956087) (lf 6241869909) (lf 141303956250849)) (node (node (lf 10671579287) (lf 2031683) (lf 10671579287) (lf 10671579287)) (lf 5167980613) (lf 141302345474209) (lf 3457325))) (node (node (node (lf 1630343) (lf 3539301) (lf 1630343) (lf 1630343)) (lf 58827831861283) (lf 1712335) (lf 7315742765)) (node (node (lf 46730922074131) (lf 14362001415) (lf 46730922074131) (lf 46730922074131)) (lf 1499191) (lf 122610110881943) (lf 2056403)) (node (node (lf 972865490711117960) (lf 109963377180726) (lf 972865490711117960) (lf 972865490711117960)) (lf 140200686117051) (lf 123709890863261) (lf 3416479)) (node (node (lf 35736342732817) (lf 14362992726) (lf 35736342732817) (lf 35736342732817)) (lf 127008023060679) (lf 15772475619) (lf 3440955))) (node (node (node (lf 9887797121270329483268) (lf 3441009) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228243499) (lf 123709085556937) (lf 62129856897071)) (node (node (lf 954848893111279762) (lf 105563317338136) (lf 954848893111279762) (lf 954848893111279762)) (lf 100617260679318) (lf 136903762043033) (lf 16846119099)) (node (node (lf 18143888236565) (lf 116560715481146) (lf 18143888236565) (lf 18143888236565)) (lf 1581121) (lf 105785658228184424395685918) (lf 3326223)) (node (node (lf 123705863938201) (lf 139652204838996) (lf 123705863938201) (lf 123705863938201)) (lf 12101532530700077006856) (lf 131407277777063) (lf 3342663))) (node (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (lf 35737416622125) (lf 5839151123) (lf 8855513644349823500462)) (node (node (lf 118209782161559) (lf 105563585773596) (lf 118209782161559) (lf 118209782161559)) (lf 9224227824150620029082) (lf 9150593986187708924056) (lf 141304358887647)) (node (node (lf 1302559) (lf 131954281152576) (lf 1302559) (lf 1302559)) (lf 869299194305052832) (lf 12986944728738600452128) (lf 3277083)) (node (lf 6644097059) (lf 12175328519692063703106) (lf 136905372803303) (lf 3342673)))) (node (node (node (node (lf 1409392645) (lf 3342687) (lf 1409392645) (lf 1409392645)) (lf 1908913) (lf 14832771277) (lf 15906726115)) (node (node (lf 5570207763) (lf 12482723847) (lf 5570207763) (lf 5570207763)) (lf 3691405331) (lf 990910679573217476) (lf 141303419117745)) (node (node (lf 10330428900450345598996) (lf 1695788) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 34638576148511) (lf 6510321741) (lf 1157564758855778496)) (node (node (lf 14966579351) (lf 13422420040) (lf 14966579351) (lf 14966579351)) (lf 46734412128261) (lf 8302034753247350751392) (lf 3309873))) (node (node (node (lf 40133852274697) (lf 3457383) (lf 40133852274697) (lf 40133852274697)) (lf 15704998059) (lf 1712209) (lf 7584194637)) (node (node (lf 46731190509573) (lf 15435874311) (lf 46731190509573) (lf 46731190509573)) (lf 34638307680295) (lf 972895731106496662) (lf 1728691)) (node (node (lf 50031738724379) (lf 117659958689846) (lf 50031738724379) (lf 50031738724379)) (lf 140200686117039) (lf 1826911) (lf 3522821)) (node (node (lf 53328528744465) (lf 15436734566) (lf 53328528744465) (lf 53328528744465)) (lf 1646665) (lf 195720049868868) (lf 3350935))) (node (node (node (lf 647185) (lf 3539313) (lf 647185) (lf 647185)) (lf 7449600047) (lf 132506252353737) (lf 110620845065368920025317422)) (node (node (lf 30238650343447) (lf 10201194520) (lf 30238650343447) (lf 30238650343447)) (lf 171528109367350) (lf 136903762026697) (lf 3113052)) (node (node (lf 10478164980977407000588) (lf 131953878499386) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 35737953509409) (lf 123710025162911) (lf 3227925)) (node (node (lf 106113677861009) (lf 16644751446) (lf 106113677861009) (lf 106113677861009)) (lf 119310502109321) (lf 131407143297191) (lf 3457353))) (node (node (node (lf 5435957257) (lf 3539325) (lf 5435957257) (lf 5435957257)) (lf 62126769446957) (lf 14295916691) (lf 62129856946257)) (node (node (lf 6715326495144419672198) (lf 10469629980) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12953559227) (lf 6376087635) (lf 140204578824383)) (node (node (lf 6375612447) (lf 13423370312) (lf 6375612447) (lf 6375612447)) (lf 1153027620231053472) (lf 1585320401323032608) (lf 3440927)) (node (lf 1368103) (lf 1925325) (lf 16712016103) (lf 3391829)))) (node (node (node (node (lf 1105927) (lf 3473761) (lf 1105927) (lf 1105927)) (lf 25841543503907) (lf 13758931085) (lf 16846282987)) (node (node (lf 10134659219) (lf 1105987) (lf 10134659219) (lf 10134659219)) (lf 1532083) (lf 990910679573102740) (lf 9445818464107209818288)) (node (node (lf 88520954929301) (lf 15435874348) (lf 88520954929301) (lf 88520954929301)) (lf 69823216672815) (lf 51132995575837) (lf 3195139)) (node (node (lf 35736342749213) (lf 123158724870216) (lf 35736342749213) (lf 35736342749213)) (lf 117111747322053) (lf 9445746396616225063072) (lf 3473719))) (node (node (node (lf 13490069641) (lf 3457387) (lf 13490069641) (lf 13490069641)) (lf 1351139265060642858) (lf 53331750395921) (lf 892973)) (node (node (lf 10268876947) (lf 2031623) (lf 10268876947) (lf 10268876947)) (lf 11437260579666835947542) (lf 119311441764553) (lf 17181909224)) (node (node (lf 102815008792731) (lf 16644489270) (lf 102815008792731) (lf 102815008792731)) (lf 140200551866551) (lf 69825498701911) (lf 3326217)) (node (node (lf 88521357631641) (lf 2031823) (lf 88521357631641) (lf 88521357631641)) (lf 44535120453641) (lf 61029942616103) (lf 3473729))) (node (node (node (lf 1187975) (lf 3506547) (lf 1187975) (lf 1187975)) (lf 11745452199) (lf 8855446076609906966728) (lf 132507192090855)) (node (node (lf 47832447049751) (lf 123155503644696) (lf 47832447049751) (lf 47832447049751)) (lf 1414164371814629418) (lf 123709622395033) (lf 69826438225983)) (node (node (lf 121508719730843) (lf 13087801408) (lf 121508719730843) (lf 121508719730843)) (lf 1441187619047604256) (lf 9371954918371161129118) (lf 3375385)) (node (node (lf 7084274890716363292816) (lf 16644833376) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 8560262138234951729288) (lf 1071984270166769830) (lf 3195211))) (node (node (node (lf 9731940489) (lf 3441023) (lf 9731940489) (lf 9731940489)) (lf 11216124835161333678096) (lf 1744981) (lf 62129722499121)) (node (node (lf 1253401) (lf 123155772080156) (lf 1253401) (lf 1253401)) (lf 105565801365660) (lf 14967087323) (lf 1153061708313116862)) (node (node (lf 4228112407) (lf 14362001475) (lf 4228112407) (lf 4228112407)) (lf 680003) (lf 123710025179345) (lf 3391779)) (node (lf 10846928735012479320070) (lf 1925339) (lf 16175145161) (lf 3539285)))) (node (node (node (node (lf 581639) (lf 3391845) (lf 581639) (lf 581639)) (lf 58826892337187) (lf 663631) (lf 1941613)) (node (node (lf 14161207443) (lf 1105999) (lf 14161207443) (lf 14161207443)) (lf 12550824083) (lf 1540282755446358038) (lf 811059)) (node (node (lf 720660063086346376) (lf 102266795671606) (lf 720660063086346376) (lf 720660063086346376)) (lf 96114251522628260181950494) (lf 123709890977949) (lf 3285391)) (node (node (lf 53330676293663) (lf 139651399532616) (lf 53330676293663) (lf 53330676293663)) (lf 56630687899719) (lf 811043) (lf 3227961))) (node (node (node (lf 24740957921293) (lf 3309935) (lf 24740957921293) (lf 24740957921293)) (lf 3288719399) (lf 62128917192721) (lf 1957999)) (node (node (lf 10537345173) (lf 85772107743256) (lf 10537345173) (lf 10537345173)) (lf 105015642742935) (lf 136904298930391) (lf 17114816747)) (node (node (lf 981871590655615122) (lf 13087752250) (lf 981871590655615122) (lf 981871590655615122)) (lf 140200551833759) (lf 52232909938719) (lf 3211535)) (node (node (lf 123705863954585) (lf 123159530176596) (lf 123705863954585) (lf 123705863954585)) (lf 57729796874249) (lf 13208364209916567371814) (lf 3227973))) (node (node (node (lf 1433735) (lf 3187075) (lf 1433735) (lf 1433735)) (lf 16040452263) (lf 5839167571) (lf 140203907735727)) (node (node (lf 100615582834835) (lf 139648178307096) (lf 100615582834835) (lf 100615582834835)) (lf 11584834533905444192282) (lf 8265118743802991411352) (lf 1720444884026638398)) (node (node (lf 6936696433977169445004) (lf 116561118134336) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 141300197744829) (lf 53332690051105) (lf 3490073)) (node (node (lf 8265006124671624741008) (lf 139653412798566) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 745549) (lf 7047274569) (lf 3457357))) (node (node (node (lf 14026940553) (lf 10200743943) (lf 14026940553) (lf 14026940553)) (lf 12953460881) (lf 1531274456545771540) (lf 13577312605488510795824)) (node (node (lf 18143619768329) (lf 139648446742556) (lf 18143619768329) (lf 18143619768329)) (lf 35738356244511) (lf 1810525) (lf 141304358969537)) (node (node (lf 10805829787) (lf 15435874371) (lf 10805829787) (lf 10805829787)) (lf 1728707) (lf 123709890961617) (lf 3244331)) (node (lf 15503646887) (lf 6241787981) (lf 7449976939) (lf 3473751))))) (node (node (node (node (node (lf 13020315782) (lf 3211615) (lf 13020315782) (lf 13020315782)) (lf 1908903) (lf 7315628109) (lf 7181459499)) (node (node (lf 1204243) (lf 1105964) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 117112149942421) (lf 141303419363505)) (node (node (lf 31338296188937) (lf 1597484) (lf 31338296188937) (lf 31338296188937)) (lf 69823350956079) (lf 53332555767885) (lf 141303956250817)) (node (node (lf 12819095707) (lf 2031811) (lf 12819095707) (lf 12819095707)) (lf 5704851525) (lf 123709622460577) (lf 3522861))) (node (node (node (lf 1122313) (lf 3359079) (lf 1122313) (lf 1122313)) (lf 10994736874783114616866) (lf 1695943) (lf 7315742765)) (node (node (lf 15944596496389) (lf 14362402902) (lf 15944596496389) (lf 15944596496389)) (lf 34638441930791) (lf 119311441649815) (lf 2056371)) (node (node (lf 1269787) (lf 12214460470) (lf 1269787) (lf 1269787)) (lf 106115691372719) (lf 121510330736797) (lf 3424517)) (node (node (lf 53328528777233) (lf 15033172047) (lf 53328528777233) (lf 53328528777233)) (lf 7896134315035445444742) (lf 128658297348290) (lf 3522875))) (node (node (node (lf 112710479126669) (lf 3457393) (lf 112710479126669) (lf 112710479126669)) (lf 7449468971) (lf 114912724066449) (lf 69826572574767)) (node (node (lf 1237015) (lf 10201096216) (lf 1237015) (lf 1237015)) (lf 104465886920854) (lf 123709622493385) (lf 1144052309766652090)) (node (node (lf 51129237069845) (lf 117660227125306) (lf 51129237069845) (lf 51129237069845)) (lf 35738356228145) (lf 105785658223678075989245982) (lf 3358995)) (node (node (lf 106113677893777) (lf 123159664394326) (lf 106113677893777) (lf 106113677893777)) (lf 119310502125705) (lf 128108608413863) (lf 3375433))) (node (node (node (lf 1140957193) (lf 3441021) (lf 1140957193) (lf 1140957193)) (lf 62125695688749) (lf 102157552558725185994768402) (lf 9372026984762365821102)) (node (node (lf 100615985488019) (lf 10469531676) (lf 100615985488019) (lf 100615985488019)) (lf 9224227824150619963546) (lf 6376104027) (lf 141304358887615)) (node (node (lf 2214846491) (lf 16644571200) (lf 2214846491) (lf 2214846491)) (lf 1153027620231151792) (lf 1585320401457348640) (lf 3326235)) (node (lf 3422904355) (lf 1695949) (lf 132506789404873) (lf 3227987)))) (node (node (node (node (lf 4630618117) (lf 3375457) (lf 4630618117) (lf 4630618117)) (lf 1908873) (lf 15906513101) (lf 16846266603)) (node (node (lf 1812127763) (lf 12483354682) (lf 1812127763) (lf 1812127763)) (lf 3959840803) (lf 990910679573217428) (lf 9445818464107210014928)) (node (node (lf 10330428896601853558792) (lf 14227767340) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 69823216705591) (lf 53332555702301) (lf 1157564758318907584)) (node (node (lf 14966841503) (lf 13893173320) (lf 14966841503) (lf 14966841503)) (lf 5167947781) (lf 9445746397716005191840) (lf 3359031))) (node (node (node (lf 9740205138888510980100) (lf 3506535) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 26941055131661) (lf 53331750395977) (lf 7584194605)) (node (node (lf 10182728842672787832836) (lf 15436144742) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 30239992635415) (lf 999917878962077846) (lf 137454121795762)) (node (node (lf 10404368998033204142098) (lf 123157516910646) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 140200686117023) (lf 53332690034775) (lf 3547567)) (node (node (lf 53330676293657) (lf 16107044943) (lf 53330676293657) (lf 53330676293657)) (lf 44535120453701) (lf 195720318304324) (lf 3375425))) (node (node (node (lf 647199) (lf 3359091) (lf 647199) (lf 647199)) (lf 11879702699) (lf 123709085524113) (lf 110621361578709332567638062)) (node (node (lf 47830836387863) (lf 13892780056) (lf 47830836387863) (lf 47830836387863)) (lf 171527639580696) (lf 119311307448473) (lf 25502253148)) (node (node (lf 10478164982626875768844) (lf 16644522042) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 11806208975238511067168) (lf 140202833862815) (lf 3277077)) (node (node (lf 123705863905425) (lf 139652339056726) (lf 123705863905425) (lf 123705863905425)) (lf 8560262142083443769540) (lf 1071984270166999238) (lf 3490121))) (node (node (node (lf 3288604689) (lf 3359103) (lf 3288604689) (lf 3288604689)) (lf 62125695672337) (lf 14698602707) (lf 62129856946225)) (node (node (lf 7895918115861830975622) (lf 13892812828) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115557187741) (lf 6376087579) (lf 1153061709118554334)) (node (node (lf 2080595991) (lf 1695939) (lf 2080595991) (lf 2080595991)) (lf 1153027620096835744) (lf 123710025212121) (lf 3522847)) (node (lf 30239724199971) (lf 1925327) (lf 15638257865) (lf 3424597)))) (node (node (node (node (lf 73735) (lf 3490145) (lf 73735) (lf 73735)) (lf 32438747504683) (lf 15906611405) (lf 16040943787)) (node (node (lf 10403094675) (lf 1597575) (lf 10403094675) (lf 10403094675)) (lf 1466515) (lf 1761367) (lf 9445818464106941382832)) (node (node (lf 119307817394327) (lf 16107044908) (lf 119307817394327) (lf 119307817394327)) (lf 69823216672799) (lf 6241820701) (lf 3227907)) (node (node (lf 53328528793629) (lf 126457259802696) (lf 53328528793629) (lf 53328528793629)) (lf 112163609419970) (lf 1859683) (lf 3506487))) (node (node (node (lf 13490135177) (lf 3211631) (lf 13490135177) (lf 13490135177)) (lf 1351139264859291660) (lf 62128917192777) (lf 7315497005)) (node (node (lf 117108257235091) (lf 2031751) (lf 117108257235091) (lf 117108257235091)) (lf 11437233557518980268054) (lf 136903762043093) (lf 17181909208)) (node (node (lf 102814874558611) (lf 139650191573046) (lf 102814874558611) (lf 102814874558611)) (lf 140200551866543) (lf 53332690001951) (lf 3178765)) (node (node (lf 106113677910173) (lf 17046683727) (lf 106113677910173) (lf 106113677910173)) (lf 57729796874309) (lf 61029808365607) (lf 3506497))) (node (node (node (lf 1302673) (lf 3539315) (lf 1302673) (lf 1302673)) (lf 12819226795) (lf 8855378520966094717072) (lf 140203907735787)) (node (node (lf 84023517438318590189256710) (lf 126454038577176) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1414164371814629402) (lf 136904298930329) (lf 210015244632158)) (node (node (lf 121508719763613) (lf 109964048269376) (lf 121508719763613) (lf 121508719763613)) (lf 11806208975238511067168) (lf 9371950412022486253726) (lf 3408153)) (node (node (lf 8264866511433774596240) (lf 139653010145376) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 8560262142083443769480) (lf 1071983720075411622) (lf 3244363))) (node (node (node (lf 10805715085) (lf 3473791) (lf 10805715085) (lf 10805715085)) (lf 12953460911) (lf 51132995624981) (lf 13577312605488510992464)) (node (node (lf 18143619768341) (lf 126454307012636) (lf 18143619768341) (lf 18143619768341)) (lf 1564735) (lf 16846151899) (lf 1148555359906676926)) (node (node (lf 6375596055) (lf 14362894422) (lf 6375596055) (lf 6375596055)) (lf 811075) (lf 123710025179297) (lf 3457315)) (node (lf 10847144907794593103878) (lf 1053962173398220994) (lf 16712016073) (lf 3359063)))) (node (node (node (node (lf 1122439) (lf 3424613) (lf 1122439) (lf 1122439)) (lf 58827831877675) (lf 647239) (lf 7584194667)) (node (node (lf 7748434236364146507923) (lf 1695879) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1548467) (lf 1540278906820018198) (lf 679987)) (node (node (lf 972865490711134356) (lf 105565330604086) (lf 972865490711134356) (lf 972865490711134356)) (lf 106115691405495) (lf 121510733455517) (lf 3293443)) (node (node (lf 18143888220177) (lf 14227767375) (lf 18143888220177) (lf 18143888220177)) (lf 98530627489893313900199942) (lf 7181492323) (lf 3277113))) (node (node (node (lf 24740957888517) (lf 3342703) (lf 24740957888517) (lf 24740957888517)) (lf 4228259887) (lf 101553310987325458780586000) (lf 62129856929895)) (node (node (lf 117108525703317) (lf 10200907800) (lf 117108525703317) (lf 117108525703317)) (lf 855784546461073558) (lf 123709622509721) (lf 17114816731)) (node (node (lf 981886983952629915) (lf 109963645616186) (lf 981886983952629915) (lf 981886983952629915)) (lf 7084410014100092207262) (lf 69825364418591) (lf 3244303)) (node (node (lf 123708011454623) (lf 126458065109076) (lf 123708011454623) (lf 123708011454623)) (lf 12101532530700077023300) (lf 13208337187768711561254) (lf 3211591))) (node (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 6107603027) (lf 140203773485287)) (node (node (lf 118207768879251) (lf 10469343260) (lf 118207768879251) (lf 118207768879251)) (lf 138001528627387) (lf 9150593986187843240088) (lf 1720444884026638398)) (node (node (lf 8117288054694580748428) (lf 117660629778496) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 141300197744801) (lf 53332689952801) (lf 3522841)) (node (node (lf 8265006124671490523280) (lf 16644964464) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 745551) (lf 62129454243913) (lf 3178833))) (node (node (node (lf 11879587985) (lf 10201653272) (lf 11879587985) (lf 11879587985)) (lf 16174817457) (lf 1531270608053633044) (lf 13577312605488242360368)) (node (node (lf 31338296188951) (lf 12214255660) (lf 31338296188951) (lf 31338296188951)) (lf 69823350956091) (lf 53332555817045) (lf 141304358904033)) (node (node (lf 10805829783) (lf 15436636262) (lf 10805829783) (lf 10805829783)) (lf 1859779) (lf 141302345474265) (lf 3326251)) (node (lf 127005875364007) (lf 7315529805) (lf 7315742819) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p2226918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa241a78a09170d2e962f884d30d752e8e06680c914012d6e0f682c4903f18a45ad899d0d96219c42d881f16c52d6e31486cb10422d6a5b5c38716d52e8629684b0973f1b3c5cecb0d08f92e6e48d8b998c6a1b3a5cbc8bb1316001a5cac709172712f435b4b91886e2e2a5c7c707140d2e362f9862913c12e2e3658b8994b61a025c3c0d105692e161ce85be970720842d44b81886e2afe0d1856c955f1b24410cabf10411d76557875c8ebf18a4365475990b61d62397c72f0ebd2dfe26486b68e7b1cf40294b7d873a2dee2cc85ba96f3030c1514b7788822dd602987df10ba1cea5b9c09505452dc621b856c96df03a416247d78fae0f9251ac1a106a51fb651a87ec96db117423d4b6b8b3216a25b4c0e509592d9e2fb8b6589b21ae25adc5d90bd62d6c2d54b63870e17842d84b61835e04320a0c09902812d7e26286b896bb142c5aa4b5b8b3227725acc52d0ac92d5e1c38a9e96ab0e1c2414b53898a1ada5a8c4d70d6d2d3e07282c28fb309fc34c471d87ca1c743ec4141830a05025a6c8190eb92816502875896970a4c1624a2d837a28b25a4c0e505892d1e136862f16852d161878ae195c21b2a5a1c2f90d96285c1a84b418a6a142459fc6db167b2b7c3664b3b835e2ce653386ca8fef21c43fb4b3785320c7c1724b35839a09f41b6431d80a60c74599c74110761ea2598c183165f01fc0314b2d8caa16942e74b2b81c2018a474c30506a1220e4748883000d28ce51987a096531e3c4304b278c2a1aba592c27900c52c8e35186f0964317d434c427b850609ec03147d380fe094c03147138e261f4c1f24b1f856a0acc06981f303e2280258ec43d0d01077e1d585ef074d07660ec805703bd2c6e0c484f90aa92c6622e849c962f0f0403683be962b16642de4b138cba09e434b4b1184ba094c1084b0f85f21b3450b8354961b219c3f7c85b0fdd16260bf858896170c3c15a4b09826a0ccc1724b0789fa124a582c27706ca2c0e12d82109603117c282848095ff190c33b4afd874a12c257dc7d507c9232646488bc95f30a2417c82d695ef0a4c15149239246001a57ac3370672018a579c54b0de52bc635284aa86470c841914aef8a6a1b6a12bc17d05ca0ba40c08256949722dc4c38a4b05452bb619a82c295d717dc56948c9919221fc5258ae995ca2b9e05c82a295cb21fc464800695c70a8c05c800695c31b6c56fca5310c12b76196832f00c529e6284856c904f29e44134adb863e0b0a56cc1f900c52b5e26880bf02412b5613c821095a7136435d4ad1853a001a12bc25700c507562c5859503060752567c33d05851f0e41d87c2959b1b041754acb874a12b2564c6350d952b1e2368490958b28342df4ac3941a16b255ecabd154116262c481da958308e43c286ca957f21244344abd87ae0f541ca84589577074426b812295730cac3784ab7800e2ad61bc837b07a90c8e19180629567208442487f0956307e419382c6955f20644354aad84a22aae0c080629553109421383d68ed71cbc3b5478590d221243c24aa784ee018a552c843103b219440e47698c6a145c3b482388e4b1c94408856c954711ac2474aa187ae0f5420583988e531ca44094a9f88ba11fa3b4c14f0f0a21243b44a9d8a9612aa3b0c85f0ec11e0e4328782953702ec5474a99852e02d41514a1b9436207254bc81d0e4a210c340497392e6001a54ac44d07ad2a4e26c84cf13852a4645189a100c52a3e236809e951b216c40f4a8b927a223c0034a898e521fbc2414a8784fe0842542c9bd138a1bec4e14a8389b2130c4e64a8184fe1a5a53fc6d714fb294c4074a7b896e1ada53cc871108129de18786da94eb191431f8a7380a60f9439e8a7190be1f52537c2c1058a062c077496d913625b40034a6d87021242535c4c914d3148c2474a67942e0d62532c7b7102f206440b4a6389a21ae2530c56714bf218c432881094bb11a42564a5b942a210a52cc6d714af294c4204a39852e02ec151486f947221ba415c85b10551e66397879894ab142c0d4856694a721c44374a519056216c43a4a4f85260b0a526c46d0d5d292e14b80069493061404c80ec948f14d42b34a458536001a521c8750f27216c3c94a41852607f416085d30baa169412f8666947f21d451ec85b0ff528ee23586ae947321c43d74a3788d212a251ac8650ead213e35086cd109e28ce4388860946302dc236848e945f145c3664a2d839e018a20cc419009128ae42786a08e63014c017873b10ba1cc2514c289056d1d163e2872380a61c8c3a24a278a22159a512c1bf03a6018a511c2d50d9608c41a84a21850200c410847f3898a264a395c72b0fe5287e0d78a18943b285c1a94a1b90ca1ec250cc3530d9a285e3d88a1590ca218a509c4d10d6d28462298590941f11cc3574a0d9036282e438882694131ebc3c7c8710f1d281e2f986b4940b216c3d94a03829e052401f812b0252280600080530e2a217c39e471980021c5e38c871693ff212441047b98e5e1ee24fec0c7056927ee43287ec93f316642d549f780020f9438b88590fad27d622982810d2d27ce392881d0b5527c602982730e7621743c441c98d7a1afc1fb41b9839206e403149ef8bd207f410849ed927e25141c3847a87e70fcc00349eb81a2127a4f4c0d50a6e0c0c24e869f0569279e219850f0ad92796281852f0acd) (ReplayFast.packedGroup 6 0x20b25f3c0b910612f7e3158b6295f713043594acd8c0a2af6029883d0c99261e3e6875a930720cc4bfc29715cd25ee2198a7292ef179435a4973800a20124b7c3a50b9e1aa4254495594a61b62491c00510611d1610b8a008747107c3a283a2920f09b4340489f8c0a29ca44bc51103520522438c185013203ca432c979134e22a4500485f88a61bfc2ca485d84d2187c539485b88a61bfc34c48598e46203242bc6c509f5215614c83351599214e20b8413092521462cd8762909316743b141358646018c09a82e0908f001441a483b86f2124a030c05b00c1001e4598006906722ac4194831916e20c241cc88b124520b6449882c906b228c4b94819914e2062405c8af10152016443880483bf109c0ef43f7913e0fda1bdc02506f5080601182008757109c1d543a7884e0e9a1d4c42707511eb644f87ac8747107c1d143a1883e0e821cfc41f073d0e8e1b983a287430dcc1d0439f86e60e7a1fbc89707ed001600283f6800f260c003483392f6001a418c987000d20b64aa8006903325dc003480b92fe001a402c907000d1eb64b7800687e30fc4003437b86f6001a1bec37d000d0fa61f4800686f30de4003437f86fe001a390c7ad0e411eae3d687aa8eff1eb43bf477b8f5a1dea3b3c7ad0ecd1cd63d6873480a7202c02940019016000238dc83b0e35200e41d88388fc720ec3f1446790b2119a3ffc85910611e7642c879c8ef321643bc475190b21d423a6c8590e991f0642c87c08f77217c57d471590be1c523a5c85f0e951ce642f87388e5b2174396417b8f7605ea049c7bb0125004e3dd80128f0f1eec3c3477590b61dd238fc85b0e3d1f2e42d87ca8ee721943b9476d90ca1db23a1c8650e851e8e43287a289e7206427947e990321ffa3e7c8190f9d1dbe424876e88132124204474790921d1a3f3c849108d1f76424882c8f9b21243e6460990e218220f5c87103d51cee438873a8d432154350477790ae1a823bac8530d411dce42886a08c1320cc304476f906a1822279c80509e51db640184f288cf1f9c23347498fd2119a204c7dd081107ae3b981ea8e8f1ddc0f547438eea07aa0bdc76f02f51cfe3b6817a81271d24049473b8e8e024a029c74300a51cb639d80528e4f1cfc02940138e5a004a38fc7270025000638f80008e371c6c00047218e42000255acab515792eae5ef8be6974700645d147d588461f5212bc37717550186030825695432ad45504731802e1cc25ebc5f517ad077e1bd81de8b1302042c44b0b85122c2a328c4230ca107d600d81f483ef006c0fb446786ea119a327c4230c9d110620e84408c9b108c32646538846194a2a3c4210a8d150621085408a8710842a1439386e20e4a017c017005d0e8e00e83a2874300741d0439f803a0e7a21fc41d087d110e20e84428a8b10842a240d98032036206bc01901ad305619a8c14974b1c145d247d388561f4a598c429166100e600f803888af109422b4459884a116222ac42508a903be01080ee81e7008407940ed804203b2078c02101e1080612a82008ccb10ac3324bd9804608022aac4290aa90e5e1bc83968ccf10ac33345a786fe169a2abc4290aad154e214855287570dec1d543a786f60e9a334c42b0cd10ea61bd83a884b309645ec4b1b88522c6a524c02114913076195870106d9306e3218b1498330cac381836c982f1174068849c8e831d040294c158d821bda538c3d3131d09860fd826087cb0f945388806982703444a347158e2a0002608c7a310ca21ca3d3c7bb0f4d1e8643887a0955b01fc5564c0f8d461742606c0e90585302e2a58a2b889a12ec2c5476390e228aa38bc12f00021c5c3b147d587ca19343ea885f106d106620c8be0981314b42544c0781d60b0a602c6a70de50b2601080230591300e2a586f698032e743664bff81ca12ba5fec0370249186e35486a50c352fee29f853b14e52fe60f682108ee31dc402943af8ac60ebc24c478b90761e2a3b8c73b10ba1dc2599c05900ae0d0a591c3a5095d0c6618c8b3300a51d0641d874085cf19645918bc685c30b9c35382e097db25244a88535128d2f9e5f38bec87330de41cc4bf78bce196434b452b828614aa578c54b09762bc43794bf581be12aa5f9c21f05a92fc622e847c97df10ac21385d495b30b0c16080e115b12fb634b8699082e182c1fb4beb8c7a1b625f4c329064e018a5f3c37906f60f3a553c27d154d185637a86f308561a9c30a82c103fa19925f2c33b067a018a5f1c0e502452f86018808497bf10ac212869697bb09f40314bdb88ba127a49ec4370d010726360893d03912f6630b822a97af0a045eac03504212f4e231852f09311ef642c87bc97a31b9c1604bcf806e08425e6c0c7093d1cce42c8732979713642fb803707b12f2643386c8978f19642e74bc58bbe0e745e1c3bf09321fdc3e347fb8ace1ca639487fa90c712b4257846f0aa91c9639288629783282c4304bbf90ce1b32571c5110d991f6e3ed83e494132e1c504835295a3134c35c498b931622ec56882f115c52ef6305869697771ae435b85f10e1d2ee60888a0506b12ede061848e948b22ec4c58a44976b10e41e14aab858a0b0c12d8aaa857f081415f4bb397522ec658686cc966f1b0c59b4baf88ba0e1c23f8ab30b512eb626c85f707ab00dc1ea4bab8b3e16844fb4ba98a1211f25d3c2cb05f2)) (q (ReplayFast.packedGroup 6 0x309c26b84d10d6225244a284370a1235541e18027023a02846a6852d17da0cac602cc05058535564a2850908ba35543e44c27873a1adc09187090dfa009c4a48951086e190c1e18c271a05364e2628943111e1adc5ca86fd1ae6361a69fcd3f0941364621b856a9b1f12b4254818d012a03b26c6c4110731362e33986d89b131e4c43a8aee9b0f12bc25688630d5a063c6034d8581d22a2a6c1c3ab09820ea239bc88f074e129c26288c3059624740fe8b4a80871cb439b80429b0317b435c4b5b824a02540794287850e2d6a6bfc45d093135f6234848c9af70e142d443a38a6a30941d18385077d35e634d85ba9aef16943574d7585360dea6b9c5f7075135c64a585d907362dea6b7c29b151525ee21e897a9adb03446b5cb870d3e12726b4c3051ac5359e34d85ae9acb206c2cc8a0b0b75358e64a87af14a62bba6b0c5f70d69357e2fb8aeb0d76230c2668c171289357613689009ab717b435a4d598c5619e26abc64315fe209e41385ba9aab27ec4f6482b8b7620ac43a8d029aa717cc4a6862b120135460e38d4f84fa0dba6a6c45d08fa12646a5c9fb0ff103e649f8d470bba166422e80f9070e13f42d48d49956611ea6a3c5ed129503e61ce845d0b320e1c5d785a91036208c3fb87cf093e12641df83c10a5a10b407c858b09ae230a6a2c45d08ea27b261dc50b086e06a461d4c3d893a30f40864d4381762a2a6a0c1a3021934fe3f4882e9a7b11b45454d3b98b6340a61dc56d18761a0240ac7cd102934e62478411072d34de4a484b717da159a69ac4cf092134ce3ba88669a630c0c0ce83529a5f17dc35c4d2d84da18bc1aa86811a571f9c3da4b9d8152145c5ce8a2e9a5309b431783551a4f285c3654d258f1e0aca691c4b7146d348612d825d0de1347e37d8b9284ab09541154d1d853a04dc1724cf3970e33cc60b4b2585022c9268dc3870b320e745d78a9f0fd61fc450587cd0b7619b41df4d1985260b0256dc29915b5345e38a8c8c9a2b05240a78171008a1ce439e4d13873e1f043eb4d1182fe03b2687c44d07b11e563ee87949a1b0e5c246409b813603ca595cbe905820b0c0ff8b2a8a7b127c25084650e321f5c29e87269a170a2c14687148ff71fec60b4a6794ce1b42684c2f311c5295e36b8a570ced341e3658a5b0cf134164ff88690d95340e29a86d69a031b2c52d867699ff120c630838314e52a260548517151228ba67ec2890fee117460b8bf10a5e1d8c23d80a50156166c1c5884899f721ac40b88670fde21843fb850908ba338c5f88c3711fa028417982a299f312f435947ed8fda043a300c5a90d3611ea047c2d7011e0b5416b8601025e1d9c3ed4cf788be141467accd70d9933ce3f4879694ff29fc2b14cf193a22e544e44cef91be25fc4024acb81d211c45654ced8a1233ae54486c899cb28bc52f8ce499d310f40d68a7899cf04a40c9814899cb10dc53ac1a314f110ce3408679087a10cc53a4ce38a12117429a8ba9093a03dc2b34ce1861e0a245778a43170d337e37e86b4878b142421b86c9078a1f2c4334cdd951a16c250fc509143d0c36186830b0e4d336e14b86ae99b328543664a899512219a66bc8670fde11ea659c9a71965335647b80b91015334e0d785090ada11ec1fd844099a305a40bb856682cf0bf40b38352999f20dc3264ccd8a2223c2665c0b910693326147859d0ee5059e0b382d6998f09043ea4cc58cae1af43774cc383da0b02660c7d70b3a1c62638c7bb191a31c45394cbf852e2b9265ec30f0db132ee3b0812e9973117c23d4cb7917226245394cb5916226045394cb3915225e45394cb1833603340884caf8c821b62656c2f311bd05be0b782d6995723d405c88329953144c653c62d0d91314e20e84210ac5242e1ba837108f524166298c7d14e522164858885120a29ca652c1ab0e4d328e20187da994306641a94c9f8c0a089a64ec29306560b0264dc29319330cac1614c978a5a1b6a64ac1af06a5211e4d08846992711242c84c91889a1642647c0c70585323618b83150e79322e0d3856c991302e457244ff89fe159a643c019002e044233fc41d084619fa1fec3fd07f6120a642c37d06fe1aba424c7db0e420a3c4244c83883a10842b54c8188061eea63fc4330a0e158a201c47d080611fa63ec37506e211fa63dc19905fa0d4a63cc19902ee043263bc45f09ce11f263ac16b02da1b6a639c42308421b5a62fc53918bd31c632386d898df21dc3ee85ba98cf134c6334c6d818e31ae17b8a4e96e70a4c16082c514de0d745b94c698bd6130435c4c678bd61ae2632c6430dad318e2cd85aa98c3117c27f847c98bf0c4c36d4c5d8b2e16aa62dca570cf1316611882d485b704ac16d4c57847208d4021821f0e261cda62ac9d118aa272260fc95b183d315622e8c3698a7006400b810e81d703ac2564c51860e0c243934c4f88821c4c3ef4c4d903a1f22625cb55070e1fc44ff85ac989320942d64c4785fe2bba622c2c1058a062c621c09501dd31060d781a111e930fe24e8c3d8fee1d52075c0eb0aaa12a261dc817109530e605c882c986f02a4285847c986b1b5c619ca3f0931094e1298664986310e42178c24985f190c36c4c2d8e4e1f041d04c2b8f962112614c5990b7d309e3e58874984b14c429c8a729847086c2d081ea8e771184064873a9843118423e4c1f800a) (ReplayFast.packedGroup 6 0x17cc4a586431299377e26284d717d937761d68d3d1b43371435b4d3d8df61be44a4894d0c521b44284894509a234f46d04ddb8386376605f811e9baf252426284d117da251428485629b8b131426b84d1128e25246e28944880f1b3436584070a021f5a273c7b1142a1ebc52986db0db21b2c36684e70bfa101c3ed4a5b8d92296c57f4dd586a20d646988301036229ca6e9c509128a11a46d04d6f892e135c2688949128a11744f6894d0bca1ad437c8d6e9ba31bf45094dcf8dfa1ada613cc270ac5373629b852f14e5372e2cc8d450b7e34b63ee87f0877b0ef45038d2d129937265598dbc9b8f14445c44dc58a123512696c3bd1ab6252c35a85f7127e18a42ec8d2d1b3a25126e1c39d093d34b61de86b50bee24fc2ec86b70526284c53d84c91186251c4a484371436254410382c112020bdc696832b127134b60d78d2c83931a0433c842d0c7a165437885210391171635386bd0d7e0b042a986f50b8a17cc3324c0582fe060c6024b8997121b424f6c3ad0c5211d428489ed1b831fbc5e44dbf898224fa6deca9f0906251c28484bd129135c625282c29813294c505894b0c861b5c6b88c0881f317dc07c4dbb8df625426d4c5d90bda36a26dcc5f71b5d187e30f86ca9b6f21743654daf899a1ae26abc6470c8229ca5d9c45d0a122eca530ca610d99350e52986da940b0d4c502811094bf297c3664a1b8c5217642f685f7129624fc2cc8437073a355a2e3c4370bbe2bfa1deca1b12721bf41de84970e122fb44a48707129a171c46186290d960a4c4358cfb102e25146a18af705e6238c6d1c1a3144d366e3658a598c6a240250dc293143629641624a1b943629660fe894b040e240431a859914b21be44a685db18db34142d54a598b321b2c4308867151a16ac2ed85dd129a24fc3828c6c9437171c46183bd092e29641498345111e29bc16080e705ee240431a8d831b0a252c50d89510d96218452986db185e2fb4382894c9437166431a86f90df625344a4826d0bb606bc2d58a1b06a936162f685d49b071b9c12f834094b30a4c44783ab074e077c0fe8c671a5e0f1c16082111292133417b8263035e25141aa89010c6a142439bc7b1142a1b421dec5c71186251c52c894d0e0e1c1449c8949035e366c1de85f30d7212dc4a285090d9a21ac40b85670a5a1cdc6c284b108e22a2a39bc88f0e6e360a082c3b9020a120a1decd9b127e29644a686f912a21c1c49c85c711861c144a481af128e0a9444689411b461ac425b89450a12287c366830910c221b44358a0b0f721cbc40b83590ada159c13180730daa31443a88daf004e0ed41de89ef0422252c0f685c09b5f044c08880a501b1368e52c8da31299366e52c894d128e13042f886b894b329646d78944878b18a41c385e119da04141e24a59928e366c49c86fd12a21c244a4888f096e1ae42ec8db1127e10dc2f6894b075218a43218a3715fe14b452c4db59b6224fa6d9c6290bc22e2a6d8c4c11a5d36be4a38d9b12721c244a485090dfa254436688690fce219c5468861141618a46d7894b0bb616645bd8b6b15fe16a41cd893f085a0e0426085f7079d36be31485ed0d7213045b1893e9b37366c2e388c30c5236bc4a481af0d72130425b893f128a10dc2848a7914be1b426d7cd9b1b5b12f435c4d9b8b8e230c3588d9b12a21bec4a481af0bda36ae4a585d9111e17dc49f83a90c5216646d28945146e11a42968d911022207450a85a90da20e0427e848c9b4b18a421b8b6b14f2205c4114d9b8d621b4c1a2866b0e1e17dc6c28d9a9b3b1b2c4108b6a9b370d146cd45c78b8e1c2437d84d70d7217dc6ce85c70e0a253426b86b90bee24fc2ec86fb12a236946d4cbc11295369e52885c0978318a45be8bc10d9536962e38d8789ae36022e3c9490b8e13444a28509098a251c26c893f1ade1be44a68d8710ce364e31486d09b0f14243f78d449ae7177c1ce83c29adf251c22e89490a122fb4366886110ce21ac3fb87ef147f205c374c3af08f5171e4a1888f0d7228fc07285ed0b8e253437c85f10752361a2e3c6b9147e171c2f6888f0cd61c3c6b980e516d212bc35686e90585171e07289430dfa361c6c985c71ade0b1251fc6b9147e351a6cfc6c914be158a51fc9471b4628fa613c729093128fe4a686b90bb225242fb893f086e28fc1ce89391b4a309c4a28da10d9a219c43587cb102e0efc2b683810352367c2484c278a1211746134da5929225342fb893f073a10dc2ec845b184e14246d28944984f1b34430886710d61fdc3e58817093e0f0c2b680c7004e309a6d2c4fd1292144447180bf092a0e0422d86ad129a17644a1888f086e28fc1ce83bf0e1e1f1c3fb849f018e2b5c161811f00f62f926d1c5f30d71368627e8511091e367e05f88e296f7176c3218b7a9837176c60d4d9d928e03946cdcd9b095a12bc356854d05860b1412d83409b37223c2f683a896fb190c5be4d0d8aaa0fac27a8d0c98db25244a88a530fee1ae426084cd128e2fb44a2845d15de31b424e4d998b32365e55785aa976f13f46cb89491a0614242888947128a238c23484b7176d365e384836705ee1b62613c191024528fe2ac86fd184e254432180c701ca251c5f6839d1a0628fc2504d958d960c1450e4d55870216a2613c5f71286223c61381cd05262aaa613c5b31b26251c49f839d0bb2))) (q (q (ReplayFast.packedGroup 6 0x356c6fd894b0bb217cc6a98abd129934f638481cb06dd27e6382875f129909c62ec85ed1aa617dc4a58b6b127d064e0c9894704e236c44fc8a01127236ec4a4893f08ea0ef448e8d3d1bd225341828ddf12a11fb62f987ec9b7736c449f84bd0d7217642f68d531b3a252a4fcc6e904e2064c4a38dbb127227e43ab887302260d2c0d78949097a2e4c35c86fb12a2378436c49f9903a37d44a484bd0d72354c4fc4df5942a37ce28486cc9b771ba41388193128e36c449f8263172a25242848d5d02261d5c4fd8b549abb1ba40c881a311c60bcc1b787070fdb34f44a6419384e2098c37483bd123a03440c9893914021fb40b6ca0108ba2fc45d485171292238c38481cb02d9280637480a10152238c1798df30545064e6ae894d04e21ba41de891d01a2064c446893b1282377c4a883051ad62e94382893f1ab6252c6f188010f721cbc3cc8353021e0ad415c81ab014a02ac145823d140129ae37d86b51aa603e2138c94504e225242648a6b12a225144a487d1128e132435c8da98be617dc4a68da9127d3026480826d12991f46264846914f61ae438285ed1aa6253460488610d951576339856a84e3223c1de86e901ea1564138893910ba36e43748947077a2474068893f1b761bf46ef8cdf1ab625346a9894b086e0e746b987c70fa21f243fb872f142a1284088855d0da136ee13185590dd2251c49f888f074e0ef448e80d1032603d4446893b128225445f68d6b047e36ec4a585ed1ab61c1c4a68df51bfe127434f82b703da08442e98d850b4a199c02c80389bff1fe451e8a1510ea1b2c3378d029b770e7425088010ff228f43978a1510ea04443668d03035a1404286864914e536ae50a8d9a94371adc35c86fd0e0e254450d894c90bb12dc53d8db90d721bf42f683a91bd509c62ac86e9035e36e449f8271128e12dc6d542718dd206bc0c983bd123a223449d894101a204443ab8759142a1ecc4098353060a25446ef894d04e23644365852f10b921be4378c9490bb18b442e419384c6064c4a48dbb02d6251c260893f096e25141de891d0dd203340cd81110eb2204c2848def0ada14e421b89511bfb377c4a64dbb8dd2098c0c98949033605ac4a38dab92921ae461fc5ed0be636ac4a6419382d6251c0c98b930e121c1437d8939129a25441de891d0c5236520b5c3bd123a05ac34f86e9019a30fc4a481931bfa044426484d30eaa251449f87f71bc612744a5853f1b76356a61fc19b0a6e30fc0884dfd877a24740b5869f0dd203340c981110eaa1fdc24e853f12a229ae37d86b683271ba40c88199032624e4471870902db0bcc1b7416b877a247437480cd1abe1d540b58b870f2e1fa408781110142066c0c9816d1292238c679849d128a116c5354dfb8e121aea0b5c3bd123a1ba4066816b0221357e1de891d0dd203343c787f7170e0c0c18b81791272254437e8d5f127e356c4a5839d094137e61968a249bef044434087e70eb537d63cb8793169a1fa440b88750222127468181ad08c619046ab897b0a1a158a076c18d01d91e56068839d1bea127c34f869b056e1e542df4df590021ff43cc87dd056e1a742df4df3852e2a2a6f8c1af1bdf14242b34b7599a614dc5ba4d6b8da60ef448e86e901a2125c4a48bed15de21ec43c87990fd235aa6f6c69f093d29f636d8a7d0acd37ae23484b71a4629746c7818d091e13d42aa4de9928a287c3744de78db2290c15c4de381a20e745ed4dd3818629a26e5c6e9077a247435c8351099212dc3d98949128e1d640d780d10221316e62d86d89b43029405587149783152c25e84ae957b30bc3218c5a8dd31ba449f8b6711851ba646186e9157a252426b86b90bb217b42f98d53129625345e089471a3e25446f08b510e121b2c683893910c20d1c5298c2e97832af44a484d70d7217cc4a685ed129617646a38bc112a135be56f8c2e957b2af44a585ed1b42251c6b786b89b432af44a585ed16bd351637c86b4957b0ef448e83ad0bba2af45af8947073a298c4a285091a8a372c3f582ab158f1fdc5ed4abd8bba16642f98d53129a10dc55e8947073a31341c08387128a13440608ac715152af626284370bba0eb444785b3075234f44a28d231ba614b43688b8914b621ac4a888171ba215a41a689388dd3230c3748abc989b16a462683be9a7b178431483870a1227b45c1c6d10d362e0a55ecabd075a377c4a68d3d1272337c6e886290dfa17642f689451b42252c5598b6a9bbf1be45034d478df62d4269ecd47157a34f46eecd530d9534f669e86b49a8f2af41d6886710d61fbc54688171b421bec37c8949129a10dc3148d4713f237741a58dd693f317642f689f9129537765318a791289375e21b8db29a8f35741a84abd877a24744a88abd14b21b2c4308d4714a624e41828de29b8b17cc38386ba9a8f21a43f38d46957b0eb46e284c5128e13444a2845d09ae252428489511bbe0ef448e888d12821fac3f787f714a6219c4098b1909321b6c36b86c91bae33441ce83150cda17f421c8abc8dd3230c3d787b10f6a1edc3fb8a5313f628543f38817075a377449c86e90dfa3682374c9511a8e131426b84d11bbe251c4a489450a1211743744d478d6e1ae46a387070e1225344a484370bbe18a457f4de592a2378e6f186d89bbb0ef448e8ddd12a20c1436d86d91bbe378e35c8de18bda) (ReplayFast.packedGroup 6 0x247447489390e121c1c4a4894d166625146718509128e28046d88ced127e0ee41dd8b888fdb098c10847898f1221846cd47d1899225223c4cd5b1296072407c8a0b0d6a17642f98d530bee37844a6893f16f60ed4680475b9ab6252c131827f129a18a43218d070633176435a41c992a2072449c86fd0632373c6ef86b5129a17646a985f7127e1d6c4a28a0104e20e1c6e4475b89922e444a4431992a2072449c86fd0632251c68f87ec8633254449c86fd0d6a356c4a58599077a24742fb893f1aa6176437480d1073a16ac40d87f71bda1e3c07c806b0dd20ef448e888d1282357c5c3823f063107260e48ddf18111d3618083030e461cb43c486cd0a0214346db87db04e6187e31386ca8ac32fe415b41c98ac21ec40e489490c3e37d44a2461f8392252437481af0ac21edc40b87b30eb21ec450a87af0fee1e3c07c83bd123a223449d894108ea1d6c25b84cd128e24fc06889e9005a00ac0868dfd035e187c21b8d910ada14bc288850d0fae29cc3a68301170e0a34058475b8392252435c85d90be6354c2fb894d171610dc49f41c98ac21ed43f387b1103a03e40e489450992043c2ec85ed0be6354c2fb894b129a24fc2cc8681077216a22b0c6e909ce252437d81c91825139e0d783588393347c535894683270ec439840f98ac203e44a381931b7625120c9c0f9128e158468f87d112a1043e37d86b281f30ef448e86e901a2158407c893903262ee40c881a111c6072408780a109ce2514264852314d2125422d83810eb6254437d86b30b1e16542f685f30bee14b4216894b129a2f1449f475b877a247437480d1032603e449c8bb90322072408784e7128a0c146d48dca89cf0ef448e856101f224e40c986e9111a24ec4a080a5015629ac4a8830506a2139c3d787210f1e0a2c5c341c98ac203e449c8193077a24743ad87590fce1ecc1a882f7060a25440e48a6b1289072637d894309921acc2ec85f31aa607244a6456181f224e40c986e9077a24744a481af06b21ecc3ac884d01f224e44a486e9035e064c2b08945096e30fc374819301f224e44a48561128a2c1625b86b88ac306bc1ac8df50f6105ae38e88090a8d03e60b589510dfa2c142b08d531726251c07c8c1396fe2512582c16b12a21bf40c989490fda251c35a85d90bda17cc6a985f71296253449f839d086e0f0c61586808fdb252437480f5077a223c42e89450d6a36c43f6893e82d729640b54a8b8f1e1fdc529849d0942340c34f839b0c7a0adc0f685b90baa252a2b0c6e9077a24743848dfb097a13242698947128a24fc0688a011ab6043c4a587550fee378a0b5c16b129215845ca89468ac305ac4a487090d9621b439786e9077a24740688da90d7613240878a01128905b6264894702da25120b5c6cb10da1cbc37483bd123a32c40b58b8f129905ae0b586cb0da61ba42b08a8b03463422545c55910d6205c2b3856d17da10dc6da45618ab21b2c43487e710da1cbc0c986e901ea0ef448e888f111a24ec4a085090a0214344a2856110ba2136609811082d71ba407a83bd123a250c447888d127625040b5827f04ee09f44a6890100c618bc0b2834312a22a2c3848949160a251442e894717da034463f8841109a210c3fb8a530e5e285424e8d0302221b242318641035a14346384c7f95162c144a2816b04fe2534480862f03262cca2b0c1ad0ac2355c33e4b338e1225246dc893f086e17843404b0595161c244a4816b04fe253444789430686254413e827700c60594480862f03261ba4446893b12821424364886110da219c434886b14a61cbc3f787e7102e33a45828a010226318459986d718fe355a599c6d50abe19f2582c16b04fe25343748a8b0e122524447894306862544480862f0a121b24435881719d22184529827d04ee018c0b2888d1276250458286db0db214c432386411aae25ec53c80f7071633b2545ca8b02d6223c4a1834312a2064c1b482f71bd21ad2582c6e910da1cbc500810e951705ac13f894d111e250c1a189010c5e09f413b80630dd203d41de8191037e06dc4a488e30a221b24530886d17da1cbc42e8113015225121a1c27d04ee09fc37e8add06d22cc437986f50d7a356c332416b83261ba407a83bd123a223c69e89490686251442e894701a205ac4a886fd19be377c6dc836f0bb2354c4a6893f032210dc6fb416b911e0ef437480f51a7a0d0c4a2885d128e05ac48e80d11292223449d89410a6a35ac17b831506ce0d943838191129a04443aa87590fee294c409849d1a0615ac231835f8c8225ea1a1cd3d1292064c28483430e0e25341af836503221ba4500862902261d74364435f877a1bf44a88707129a252437480f51286223c17b8d6b1bd2251c599835f00c6063c0c58b0517b22a2c23884b1140218a46768387074a24fa582cdff04210d7e1de86fd1666254417b8de906be1ba407a8b051bff36c401c43439a7a25240c986e9077a24744a1888f06ce0dbc17b819103020d0c56e8d5100f6238c05481130eaa1d5c3c789fb103a2ea434f82b303da09c4108434385ee1ba407a83bd12a20d0c6b5805904b6251c6f486bb0422130401c4de98bb217cc6a98de118b6253269ec1930dd2250c44787091a7a0d9c1b788e305ee06440e98add12a237a44a280a90a2e044c3ab89fb103a2fc44a384bd04e237ea6f4c7090992)) (q (ReplayFast.packedGroup 6 0x236269ecc7f11ba17dc52c8cdf118934de6dc88d0999b28546664cf98c5232c2666cac9117d3236646873d198314e436d44798d92219c54685af08f2213a658c5990bb616aa63fcd611b72234469784d30982235446985090cde236438388c5068e2d0233ac5090cdf14d433a8d030ce619bc6cf467590e621e450a88170d9219d42b14b158c522c5262dc6fd0e0e278261fc9610e0e274a61ac5350a122bbc53e8873020627ec5f84c2b92ba1c1c4e04c13937a23c429a851114f9302605c8ccc97731ae45dc86b497f3362c2b64bed942a28ba52dc29b14b52c5658a86c894b72fa452d4bc585e62e7447e4bb989a61c3a5dbc62f1205296e52d8062971314445c0c1a314c12dbe0eb836c966728545644b2f8a122c9e67d86c8962b190c4308a0b14d12a2e144830f057529ae3218d0314a229a62cc85db0b79296e07382c294b309b445f4a1b91fe09b44994a0186ea0dc424049f98e821d9409782d693db061407742238fae088c39349558a921afc379493f8c861b2c6838861068e2552343c51717e117266ad81fd0bda172449f888f0d0e08424f4c51114c1250e14d82c104be1b9c162809d127e2c9c333494185362dba49fc6ab0b4a0b043738666927707f42f68d850ba2129c35582c4911f007c0fe85ed06fe174a42ec5ed0d7207f414982c50042217447184a7111d238e0fe8293058a00842f68a6f16ca0e9c447c5d30d46321242ec1fd05260b04162818b004217b435c8d5b17de025407480dd05462dcc471888f042224ec6c2885d1b0524ee1e383a690bb17b40fe8293058a00845f78d5b01ba03a45b982c1012a0a8c471888f042202740c586b905be0cc435780630b2e00d41d38d85148218f438284dd10ba24fc46e89d7123626740d185110c6a365c49d86d0927f0a4c16082f712021b6249dc86710d62a3440b85af076e15b2480c873142a2b2436685111225217646f88f515922b7c42e48e3866a0bd2447c29303fa0b04162818b164a03a46ad85ed14820e9c633870e911b18a42f08c5b0c82191c3658db310c210c421d8a5317f61b6a415c39d0a6a20ac34d8c3490bb17cc50386f90d7223f425b8d0311e521360be8b2e88e711cc04b84fa8fa3188c365478988fe1a6c2d4475b8b363302392c27d04ee2fa403180e1058d1ba6092817f0241195611f856d0ace01cc0bc87268abb152c25443bd848208f42de43bb83fa0b021afc1c706bd0d8632a85a50ba10d7e0db8062854f152c37f86ee84e31964377818f0de1072634a86f508a6153c031416d8bea1a5a07cc03507a5002e15383bd123a1ba407c82cb127205b417988e30016254466f85f7127e354c6ef894d1b9e072440886d110ce2a34138894509922e044a442a7877a247437480f9059624e40b682f311c6002c4a88dcf0a22145c4a484c9128907261de891d0dd203e4165893902da0bcc471800b12a2337c6a98dcf103a285413886d1128a14443e8416d877a247437480f9059624e4005895119be17dc49f8d531bbe253437e8943111e0d0c1b3836f065a2b740c88a251aa225244718511086e059639286d080170ef448e86e901f20b2c49c888d127625040b28317062a002c131827f0eb624044a687090c5e2524365886110ce21a443587f70fde1f9c40b8b33128a14245008ce319d2251c6d8893f086e33fc320867c80170ef448e80f902ca0a9c6d58829001617642f68de1162a252a005c6b9077a247437480f9059624e4369816505ee36ac40886b50e122524383894d00160d9417988e3034614446d1856d17da10dc6df400b877a247437480f9059624e40b28dab1022296436588670fde1ad438489490e0e253443988430eae0c5418b82a9128206440b68945140236f46748a790216002c21b873082db0ef448e86e901f20b2c49c836103221c244a48707129a1b4c07a888f10ba34dc5998bed0aba2eda0b2c165039205b20b2c1650d3e0ef448e86e901f20b2c49c827f0eb624044a6862f0d96285443983bd123a1ba407c82cb12721c244a486d30db637945f68db1096e24fc4f6894482cb05940e4cde11bba2b7c36c416582ca082c0b6cd9b077a247436986e901f20b2c49c886110ce21ac52987ef102e1b6c36c8de5039225243848cf902d9072636983bd123a1ba407c82cb1272223449d89410ab214e42988bed096e130435a8945127e1c1c2848d5d129a15b4323835e82cb0ef448e86d30dd203e416589391b5629643c88811108621cc36586db0db2379443387ef02ca08440f682bb01a203ec4a38b95096e13041dd894882cb1b4c1de891d0dd203e416589391286223c446893b1282098c13b827d04fe1d6c031894d0e1205943238641166625245f68db1128a24fc2848a0119d233fa07cc1c90da60ef448e878901f217642f685f31aa617dc358894b129a24fc42689390e1e0c146b789f8909b1ba407a83bd111e1c244a48a1b086e251c52d885d0a1225121ddc945127e0e1c67640f994b20ef448e81c901f2009c37486cb10c21e3c1dd8263042207b44268939060a365407e82b8909b0eec13187890d9621ac40b88610dd203d41de888f0e121c1c4a4894d13d221744a2884d1b6927a64a481c90da61ba41de891d128e2fb40688a8a909b10dc6ae8a7887771e240e486cb10d6205c43487e710ce1fbc43687b910c21fdc07c86e9077a) (ReplayFast.packedGroup 6 0x1004697829309a6271c0d788e303fa0b0417b8d291221238e6d88d2f09a6271c447c5091c0e2722128c29f0c5209d41288509035e1174368886d10ce21ac3dc87ef102e0d5423d8a7905ee0e042168275053e0b2c2fb8251111e36c447f888705260b040fe820507560f4a447c509035e11743178cb30da2219c43587ef151a205c4858ba908f633a46418a791be2028405583fb0a5e223c005829511c62cbe17882a291c7238442e8cb111ed223e284862f0da221b43c38c5684a32cbc2fb86b50df611741658345053e19ac6d88275125e22ac4d48293122618bc65988f516ee31fc43689d10f7207f444788e3058a0b041288aad050a02e404c82f700f20d540af810309fa3002659c0a91b6d31fe5bb8b8190ce2a346584b778d9618bc4894b7589a634ba597c345053e2b9e33585f71771227e4bf8838853f17dc14f86b48f172b9c41a429f853e1e2c6fe8df7187e14d444f8707118a03fc6dc8c2a95a31b2c1c0847990ce2a342d740ff88ba11e408180ff1bd22ea244fc78b053e23646fb8dfd0da61c3c61f8535000e245c14b8635165e30ac26680bb147211b424782f309fa2e0447c478b853e09d43c58ad111b222c44d789e10df636e44e989c1035e1174284889f122d2b463c5829f04ea2e946ef88dd13ae36e44e2850908ba06bc45c89b71236227e31a86d110da219c43587b90f0e1fbc40b8355047208d45d48c3708f637bc2b6824500d202ac1c5853700851e2e14f86d3068a09d42fb878b16ea0b2c568870f125e22ac4bc89a9134e22a41498db9137a20cc489845d0c6a2b24560886110da219c01d8a530f721e1c3f78235113e0d5417b82ff149e0b04005809501ce08140fc82030546018c178845103b2021244fc3490356040c63a86db0db231dc2018247113d2dd646c8ba511a91e2e29a878b0a122d04593c34914c11e2e69b82cb0da636c46dc892b106a243c6af82930c6a02e436582a310c20bc45298c47001519d657785e3999a21ca23cc5090f150a7e6d8827511a636c44e58ba51bbe0a7c4e74401859636c4496429f875a36e46d889c71bca26ec48888a5134606bc284863515922984560886d10d614e43dc881706aa15b4183806908022dda13ac5f7075a31fc6b0829f054a36e435c8db109a619d413a89c71bca272c4dd8911114a268c40c834d1bbe09941358087139e2b24284863514c2219c43585390fde205c393872d0ea21f7c06c8cd31b961a7c34d847884eb17dc35c84d31b720eb42f182751bfa0d345938ddf138222c44d7891708ba142431a826504d61b443c5886710d614dc3f7881716e71cb43ef8cd2964f246c4db88b9138a18d4132826b08ba1424368886710d61fbc40b8b751bdd1e2e2b3880f10221fdc4fd8b1901f62fc213ac6d3075a36e42fb86b909a6178c14982751382245c3878509164d09d62fb82631b521ae414983ad1b72134c2f182a50e0e2dcc17b823f068e293c16082cd1b7e256c07381f90f3e018c3c5806504e90e66209839898c718f42ea4b738a6a30d436d8b33921e1ffe59988728bc7269c45489bd187e274c48983471bbe099413589d70c6a2b24430886714a62a3436c86db0a7614fc39380530ffe20f45b985e318c619325b9c5990c9216bc1c58cb294d72574136890e8ceb098c6b0829f0cd6223c2fb86b909a636c46dc8da91c122dcc0f686fd04c619ac44785f70d72134c6d88db90cea38344e289bd14d626ea706ce070a12145c47a8cab1bff0bcc57b46758dfa19ac13189dd1bfe274433a89c89c133824705c96304da2452704c6290b32176c67c8a8d10ce38244ae89610a12365a704c62904da1b444898509121d381e3148dc89c0b18a4701cd0519f13806177835f06c937fe6dc89bf111f17dc35c81fd04220f1c2ea8943111d37f662d89690df225926fbc7050e1225926f9c9d90e0e258a6f4cd4b163137964af87071395372e43688670e5e1fbc085848300d60e44398429f98fe0a7c6e582cb1bc336e44954dcb853e35842fb8c7f1b961bec3828709177137764108cf89b971ae426684c1106a25744de82970dfa2b9e5738d5e9b932abc67c4dbf905a1c1c0034dbd891e123405d837899db2a344338ac8853f17dc14f86b897f3142467c8635155d0a7e6b08c7f09a613046768bf908ba0a7c49782cb12c20bcc5ce88f4853f0a7c2848cfb0d9a2ecc430886710d602a43fb87ef102e338c4858c531aa6377c6d5891f1122239467e8c39001536ae1658a1a9aa725a4165893699f7142437e8cfb0d992fe649689c712220b2c284863512be1b4437e870705e60bb4430886b139e272c479800b14a6205c0d1830f17f133b66d58975114a268c49689c71032244416585090c6a021c14b895f05461bf438380a10172273c4e588f31aa609bc13381a30d9a33b461b8c6114c22404430839107161a6c29c8c8d14e6355c6ddc715043a18226d5c45d1b56244c41982970c6a0a8c0508cab1b6f145c5cf4dab9b5636d414b882d059620e26d5c6fd1b5536d615180a1176536ae2848bb30d9a040c67d8a61052e14d45cb4c3985e20a5461c4da9803e008c1084d9b901e1fdc58c4d6b938e26f447a89131a7b117405485171a79357e4e289bb11e2357629a8b88964f18d45934d538fde219c6f94d3d8c6a2e7a61ccc3905452b9e1798ae698ff31fc46e8d3d1bbe)))) (q (q (q (ReplayFast.packedGroup 6 0x18a4365862910ce35ac6ee89be9ad72a343f7838701521e226a8c9911326357c47547ad9ab62efc6ad87ad15bb38144e84743851216640f8821b0b7e1d0c41448ef893e1a863f486a08f5b18a46ad8d390f5a0bcc70188f68f5b18a469c8add11de25fc3d64add8c5234e46ad8add1c0a23da56ecd5115ba38144574add95ba0d0c1b34cfd9a7224344438cfd11be0dbc1b3832d06bd357e22e8cb29a77257c165892c983324bc1658960980b24ac165895c97bb081c16244a585260cec52784a50c292dbe10382c095731fa44114a3b8b4e28ea2e2c39d01a234fc2dd420986560824214c02100460b1a104c32b0d6e2dbc30a84290d6a2ae42e2835f04120db25b7c32b00be2ac419d86a705361bcc25280ee95731adc5c98ab900be2ac419d829b01dd2ae61958615085215dc2a78bdd183117161958ab90c2a10a42e24ab980b2017c13b8b6e8b8b0cac35a86150b8a082613e820900c6063416345c58656185435b86b506da301455c86a71ae2171255cc32b06da301430a8d5b0d6e2ae433283f50aa612945274d39886e30e269bc5170c031b3c43387ef151a180267ec887068533ee28e84fa99a70d0c1b38df906dd209e4138676966f1b8c50388d90c52356c70188d6955f14245578b6a8dc71bf437c86fb0dc6231446c88d5042a232c21b8b37117d32fe5738c1388da0df20b2c51103520592573c491091e0e0427e8aaf0b51223e69c84908dc7223c10a86e315cd2f16010802305891b8e37185ed17891b8e14985ed0bb21bec37c89d313b2166410382c5000e245c07486350dc6365c28489c095cf223c2f686fb0df21bf43698c131bfa0b2c499488f8df61be437e821515ce223c10a8bb9182632fc1658dab1bae24ba65fc6b912c2224c21b86290bc20f1468086cb12ba18f443384b7151a0e9c2d585970b9d30e60d1851102c9304e10a8bb91a2e0b2c6d5892f126210dc31485e1152e33e25e8cc3911c92ee64ab82cb1249223e37d86fd05262f441628021177203a41d3888f17212f460fe8bc58df61bf45c8cb91177f38144cb4b918c5238142f089d11c162e425dcc82d12da20cc4028b41886e2cde1368db2867707e419d82c095cf1be436982151bfa0b2c573893295d302ec0034ae78df2266445986b915ce270425b83a71396223c4ec85990bba0e7437181ed0b7e20a450a8ac9122d1b8e37c899913b217742cc8293116629bc16080bb08da1b8c35785a7122e0fb431a8397160e365a573c2930df2266437d89d308ea137453f89d903fa2f4449d4a7f8a122efc4f6c5dd0b320e1c54685ac911f1be40fe85d50ba6250c33185c8821f134c087479b83fa0b123b4c2ff035e0d523a5c62f0d9519b604c89ec86270b04162818b1b0504d614c831f05de0b0c16081f91c0209f40318135030a2cdc115429f8bb6190c69d4275860e192c36c425188261a6210ac251042a2dd446a421584a2085446e8db111a60a7c69b853504ea28f458c80c716820bdc1548a4f11810b3665f82a284eb142429a8867102621d436485630cda340a10acdb104a2234c14f82750bee0eb466f8db90d6a231446886fb11aa0b34460850908ba231c43e88cd15ca22fc04386290da22184436886710d221ac3fb87b90f0e1fbc54687e7102e08e411a8ba908f633e4007838b042a1efc1d08bdb09320aa406a83550352157c0d8867d048e010a10ac74b0e2a02bc10a821d0352289c01e8dcc859b0a9414982cf0f360c4c1668ae88627142442e8e0711ad0b36284845d118e21f417888bf001618bc367886d10ce1e1c3f78ac115ca08d423d800f010e086c38a4251853e36c413a85f704a21da415286b9059a36e4269879b06262f144af8953112225744b0850915ce36d40548da111ca0bc4481800b0c52086c36787858f0a08d2189c5f7053e19ac369831317711f0e416897f11c90c4e1288769054a0b343cf87c30bee1ae426986b51b720a4c14f8db1075a223c17982ed06ba217400582c103da35ac66989bb133e22844df88f1182614d4321851106220c4c53f843d0e81334e1798cfb0a1224444e488f3073e1b3431786431966218434d8a0b0b8530d622e8b9c911f17dc3b486d30d72134c6dc829f1b622bdc669885d018a02545278d5f05ee223c70689d0911f30d44474cd395ee050c6658cd301fe32aa3b4c76904a20a7c6d885f71b722f144af8953112225644ae891f12d21ad437d89610a122b9c6da80a911ca0bc4481800b0c5e1b4443088670fde33f26dac50917e21fbc4338bb70da12b9e573882c978b36c42fb8cdf18fe273c4e289d708ba2f145cb8ae7852e36d23c5ca39172d1da61288db10ed2247c4968c7f125e03fc6f04769853e1da43c58ae698ff17dc63f4c1391e226f40d18c128f171b4c6d885f71b721ad441a8709052e1e2c4de4d5f899a357c4de4ae78da62b9a68bce0512c51da6369829f0cd617dc5dc85f71b620a7c13a8c7f0ed2271c22e8b9d11ea240617989828ed3142407f8975114a268c66988f30152068c488862f0ed220643658b9f14c22404020803d007e021c430869b08be14e46ab8c710db2182410e8d1699a70bcc666c97f103103fe29a80fe98ff134c6fd4401861e2bba128c29f059609446dc8d2f1256134c4de81af1b721004471ce05137d10061498db903fa0b0417b8d29121d094614f8db104a2) (ReplayFast.packedGroup 6 0x32224b9c90d12e5248e4da892283bf00940ef43ab804a0eaa1d4c0250751253e005894e85bb086c16e4d0f89aa343a6e5c2f31b951dde5c387990eed34b61c3899c88ff166422e839d070e16fc696847e9c230e7422e85990bba0e1c2d6881b10461fdc3e7872b093e0f0423f80c7004e02840904e0f903616b2706c9e11bfa17cc35d4e09887206b41e18987930e0442079c6e901e5162601b812507ae16240904d4181a23502701c4370bbe0efa700c5f30e0a1aea6fcc057006203cc0914de18e4620342a14dd7937200145cb4dcb92fe2e5a6dfc40b08ad36de4e18469139936d62cc85dd0b5536ae1748321045535e62ef839d1a771fdc5058d79093d344e14d8830977322dc01a83a91ad620c2323c31f05320b02320c5350a62344a1d1c5e1086e18a43648d9f10ce21a443585390f961f9c40b86770ada190432381ad07452e4617b8aee94df2f1453743a7804a0e9a3d6cbe9180e018a198c29903f20cc416047698582178e35684a884ef0d9c1b4827706bd03ee16f8209042a2ee46a985e30ed2356c3d680fb183220ac69d8a7b172103ee2ef8b931a762df41ce80fb16fe301207dc38701f520ae2ef86431055228e0548b5c8ed30b7c10482150ed2228c3874c0990e62d5640e8cf891470b7c2f182151772240c3148ac910ce2a347028b630f5a30142f684c90d711da65dc82cb0bc623fc31586c718322b24702886712622a342f68b630d72132460246c78ab21c3a2f1c9330596259216fc209042a19ac2f98b8f140e1c142f182df1772354c60c8c09180a1424366886b102e314c43387ef10da1ee443087a1070e2d5467b847b020602a4052869f14c215b4451853908721da44bf86c68ed3228c178800b0ed2224448f8903061e0b54614c21713f11da616582ff0ed2222447f826513f130265828d3b0a6a2e2445186c714720bc40058c090596311c3ff88fe9813247c4818a7f861e297e5648a3b95be2bba451c8e105962392363c839059636fa1f8c5dd18510c4e10f860885bf228c2f18a070e0a2e3c2f98209042a1ae426e8293178a0e9c2f986b90e0a19ac53f82a305be0bc418983f107d611ac28f839709250fc614983f109fa121436385fb181236ac0d78a3b14be107453086cd0a6a21844c989751392229452982751861297e4ce891b14be27726d5c9571206297c4b14c09932a244c4e88a5f8c6a29362ee8d98947706bc52f856c8d8f1b1c334c5a70d5d0fc61f886690d8e2934642466987da0fcc1cb846d09250fc635485a709260fb41cb431383fa0c4c2ea42df978a17cc42e82f507e211b451d866909260e5c1f6841308160b7a334c6690a5128ee1fa86c5147519a61f68853081a0b7e2d386af05be0b040fc82030cd21a4a1f8c37907d20fc41be8529092529fe05d80c3172e20646df88331882220c29a89e89147178c50387050be619ac1048215160a29fc4e28c2b137a228c0d78293106a11c407482c5058607f417b83a91ad614b458d8a7d1812027a53fc5e3140e1c145c78209042a29fc4b4829313ae22ec5cb80e9058a07f41d48d6b1b2f14b46f88c979bea204253fcc9705ee281c38282150526293c16080e903fa202c4b68a7f1065325e2f18a070e0a2e3c10a8c97113626544ab82930a1206bc4b680e9058a07f41d48d6b0a5a29f264bca070e0a2e3c1048c970526365c28b88f519560a8c178883308e203a416282c3013e07e46cec1870681365e5038705192e08542f988ab0d9a218452986d90c7a24ec1d486db0a5a35ac4194c978a122cf42f982150db218f449d8d97000611c407483a9192e12c26cbc5f30db218f449d8a7f101535c61c184829ad711c407484b09a6f03a4405493b92761ae2669c439036215b25c2c729094127b62ee85991709178e66982a5041223745038b8f118a0854167879d1a6e178c4f64d378526233c43f887d119a0bdc6288a4f058201940fc806301ce2b924f6c5f30d721c1446a88cb15de234c25b88d10a121b34433829315ca03a44f682c503fa235a669c20911ba281c38288d5171e231410a88cb0be6230418286b918da23441c385090d9a219c3f78a8d08f61a6c45f86350b5d31b625b86758cea234a5dfca3d10ea1b6a5bbc385071227da59bc5990bba0e1c6f18ab90b592b1e1c385ac8dc70b140c582c081f720a441789fb0fd22a7c07d8bda894b17742cc8c4c878b18d4636420984121b8c6ef89170c6a356c4ec85990d6a1764636420984121b8c35b86b50bb2356c3358b37042a2b1c25e84b717220f144ca8957094a06bc17b8d2912110f1631483c513a226f45b5882116ed0f1621b83c514d636ca5c8cbb9180a0f1460c4ac784121b8c56382150d6e13246ad8b90958f1b8c6ad8215177e085459b86e31ab61ad42ec86b7041218a466984dd1ae2238c31486b50bb2356c5638d9d13912b1e1c386290d6a17646ad8ac7135a0a4c69b833b11ee06e470586cb0c0236cc430886709fa10b43fb87ef0b222a7c29680fb1631354666a82a299a72ee469d8c05158e1eb64b182cb1261082637186b70d6a17646ad866b166e085410486290f5a13245c98d511ad635c466989ad13422b1c4d24d71915e228c56388a69ad7263c44d8cd2958f2dac68d839d103603ec5634d518c520bcc176800b1aa235ac47988e111ee23c4068839d08ba0a242cc88ee9ad7)) (q (ReplayFast.packedGroup 6 0x13144e484c509b2264c75289110b5b16642ee838719da16b2758c82b13813abe06e883282df05bc4ea4eab86a60d440378265036538fe5298e3e82df259c74a8e9f02de2a4c0388a8282df0ea40b789cd12321ffc755416f9d2605bc4184ead80e226fa71fc7f71416126434d86db1c7e16fa755c535188e1b6c4a782f705320b0a73fc3f304a920ee1be883a838300c40e0811c836b06d473f416f853605ba754c6d904ea192455a4d498b320e1c6a485ac9c6b167c32487731c693a9e47d84d111e13a964e684d113753a8e1b9837512ea14d424c4ea1803200742504033803e00ca74fc293178a07f45a582c10dc6039406e81191cfa0dfc0ef825f07e6199a74ec53513d306a44f44c2d883e30b274dc019003a2f6c4524e99833a159a74bcb4b1d2b03744184e93816a20c2737c1fd1c5e17b47374a3f88ba21cc43c89fb0fd228fa748c13702b92c6e0e08aaa82df11c4074809f163635aa047c16f011d3a3e35c86b70bca1c3a5f7c29b08e203a45f7809e9d1b02ec6424e8b826e027a567c0e1159d1c960fe87249d1307340dd806280f301e40af4e878d7e15443774e8581be0482741c4c50d753a0608f812501c600c40314e7f8382018a112c6f90df6274a000c0011079088e0e0811d016620c2110c405001e088c38c8221044a29ca73ecb2513dd39ee2908922980f018c5f28c069cf32f145f28ad89cef0bdc73ac63d0a5a1bd2019c03300c539ce2a986f69ce317b42fb83a89cdf174c2ea86ab058a0b0406e825f0b9139b627e8511091e02fc47d4c638736318a735cd13181a20c2607c9f517c9174632c85e9181d077e2eb81df0ba139a62f486590ba9303e60782a68c8f05e418e4135826a008c3234e678d5607f46ba85d29ccb0bdc37b4e638d7a195c37b407782c2058c0bf807703b9398623886ae9cbf00144194e5d87ee00141bc4aed85322bb272dc6c105321aba72cc021004a12b272bc65d00c539562fb899c9ca72dac4e84e299ca638a26e0c3811b81394e38486fd13ad38fe0f682f7058d380e13684e69b8313f424a40ed81da12a21f3c3e71c7d2a9e1f38aa6909b0f9c426472587ce1c9213bc3e704ed04d61f3813494b70f9c52d47ad87ce1eb21a1c3e7068507261f381c886bf0f9c1af4b2b87ce2caa592c3e7164900161f3800497d30f9c5f44aad87ce2ab25f2c3e717c92bd61f38af495b30f9c56c4aab87ce2aaa431c3e710c509ee1f3827a945b0f9c5164a2587ce2892191c3e7064529061f38a4080c70f9c03141b987ce06e2645c50912192fbe58d84aa954b12ec041cacb106101f603e8083042129c639787b9058a0b0406382f702220d5c01387ec93730a6416249b593b617cc4ec49b18bda298a4d6cb6b154a19da4d0c39d1c0510ae21e8c8a87cf0f9c4da44279826223a212c20f02490f9e1f38629084e109421589a1135a36142f685cf040a165c3658867151a16ac2d785e114e126a63148aae934b09b43178d06934338141f3498f8bae176462e495b873a1262257c4c5095d02c638d874f016124a614a8b78921b0e1c31488cf9b8211ea0f5c59d03d50f9e4d889b5085610941f388cf12b61c1c2f9868e919f26d41f389b1084a10ac4d085f30d261a3c13187050df224344d489b90c6a38e45648d2705ee0bfc4308b3b1252253c50588cf17de0a644d682c1058607b4072898f13492d7e06384a0934326d44d885f3136a26c4215842507ce1a3c37c89b90e0a26a416f89a116be26924d0c07114c626825f7c1fd17dd394606e82c49c9f0a545974e4d8c6a2b244338e4b951a36d2724c493091e0f2c1cb4e238512388a6ffc0c31bfd391e38386b4958b16641ce8ac516d5263e03889a11b7227b44c74a71870229c21f7c26b14e50f9e1f783e70c7539163dd826504d61cf2721c1a1174d2fbe2f48bee9a4f349c4744a978bc210dc54b4e41960a36bc1d34e3f8dc60cc40314e3d89a612f41d34e3b8a12299a71cc3511c6f285c5644e3590e61b62719c62913bd1636291858c9c6318a42d84e2f898a13641d34e2d92321bec48d4e2b91721bec4544e2992d21bec4b04e27926e1bec4974e2593c6275437f89de9c470c3c1594e21852a0a8a610c0a51841103e34b840f0d21387e1d484b09c3b14242414e1b8e02195c37a4e198db6093436b432180a620f2114c6c3064208a41714e178c6a36ae1c386009a8736ac1724bf588e22fd264acc951a861eba70ac511035214d453e4e138a2e382622e8c00965f02f45974dcd8be236ba3b8c70916fd06ce3b881b29b1f1b044a74cff88d2363c4474c7189ae380249dc03102391cee0168e088c830dcc32045638bda24ea1d7c0a50e7501c628486cd10c2294c68187f708ba14d424c88670fde11ec4358817075e2bbc1268b1902ea108c00c85670ac601c439387c107420fec39687df0c861102424c371109128066398c708cff280467f44338cfe10ca32acc830ca936962ef8da483931bfc0e44b7786e22dda618c42118612abe2ee8aae9aaf108c6ab497b883a25ea612c4211b992fee2108bfa956b10846124aa995522ad2320c4210c81296e0018a5a9a37177c68d4cb7936e32da65ac9af19692aae5e28aaa85bb0a3c16e4b7d8bb62df2611c28f18451cee146873a96d717745b540fb81ea03ea030c05700c130fe6fb8c3e9997030c6654c89817a) (ReplayFast.packedGroup 6 0x1174608886110da219c3c78a530f721fbc36d86d90a7614fc1188e8f13a20eac617827513a617cc2db840711ea145c4de845d08f62b0c1c083d4880f393c4a48289080d16de324845d060a22a44bc89a711d20d4c2db806f0a2e1cf45398b1f071b0e340568480963f342c58f4231925e0c144de8c1110c2294c36c863d10ce1fbc22e84d91c5e26541188ac313a217b42e785970eea0a241c389491d9211ea608cac912252b0e4ca839d137a24bc3fb8bdb05562b0a118c4d9132a38bc18282310f1e294c64686d913a218f46c281ed1c4625241c38e4f122623d456486350a2e32ea118c3051152269c07a87af10c223a41a986cd0d96145c47a89131c9e3aac118894918ea0a2460882d4991b13644ca839d08ba0c144548979134e1e3c3fb8a5317b61b6413a80d501a616dc28b8e13143202b40d28b1f051621922dbc3051152269c07a88f51226393c75589490f620a2471185b70ee5316614b8832880f16643b14357953220ca006c00d080e224c0608c130bc6257c62c848f09fa0d5a2c4c3ab0b12223a1abc535018229840c8835698b313444b34407801a05bc2f18407167b284c7618a628b132bac01b85f70b12055c0924407926a101c18288b7139a304c5778e6d1679101e23a84cf060a31644d989851d4a266c29a8e1515de1e3447d887b10e621e428685011c9e1e643d38a150fd2253c48c86cb0512023c30f82d505761284203824303c20e747634c59860a2cfc75288fb15de393c43d8873129e24643dc87a7142a0a24511470d98b21b2a2f1c0c1097211a4248848f0706104438681570a5213d42f1470d88d2124451c870c9667030475c8ebf08da223a2f1cbf50bc51c3672c83788bc73ae475f438381820d5e75c812484e70e5c6be400d801a25740b7892b060a270c52589bb16662bba006c70d001a01c4525895e801b1c345b3870d06ae05bc07a8e99060a292c284807101121b3445289751346264c3c6886110ce21a443585310a721e8452987ef102e1b64669827311e6178c1788e8f1222002c4e4828905ae09d43248ea905aa3234618867f0c720e0c204821b0116003438a42738a121b344308a530db221ac40b8867151a21b43dc853900e2268c4ba88a503520d542b68241186209cc3138603070e16ba2f1c3050db23a9c178800b05120b5416b82470c0a178a74cc16f00e224b4525c4c51d891c361ab816f0e1a259c0388e991496273401b8ecc9d3301c45418a4b926a1424366886114a60c1436c863d0db6219c3f7890b10d6205c43687b9149606a41aa856d116a266c48c826300e609b4216842f13be3aa434b85e913b5292e28486cd10c2294c18286db0a6221ac40b8e9918e6219c3f787a1116a266c48c88fb19a60bc44a7828905aa0b5c10b821f0bc50d5e1ab8a4a9977359c433435794863b7476f83050a120d5c0d489e900e22b8c2968ed910c221b44358a530f72205c5fa86d906aa15b433986dd8d7217cc00343579db6290c76e83568bc719fc646808b19750d5e2f18edf060a0d5a2f1ca9911050d5e28486cd10c2294c36d852d17ea02f4151837b0bc5022628486cd10d6205c74c88670fde242c182886114a61b6436e886d0f721e3c55588e906ae0904044873d0d3e342c5d4801108f53b7e0b78a991071359e54687ef1ace11ea76ec4c51db701c476cca9910313b5e5fa88309dab037c4184ed380e22732768cdb112ad241e2f0862b086e241a767c8eb1b6223ca766c83105423a12044c2b301120ad274cc5391d310d5e0d8835700e615b2532ca991069292e54c882c94873a4c525475396e229941aa40d792fe20c2044c6dd011211f43a98a4281131b7404480d70ea71d4c3a0824b0db11b7621184210db92a5e315826d152e2f7a765c47101be1ae473884ac9d93145c72788f49b1706a41a9443592f619343ea883f086a1c8a59fc1a90a222862521c45d08c2035a507ce2314861b6a14ec29d141d2c9e2f58b648f1b2c9c59f427380e6014c6c5878d04e51d3e059874e9d4f238475388f311d60c1451f4aab8032006c15c474f853a037c55540af8e361d3c0574a3f8a6a142451f8aee9d8f1de40fb4e8b870e242248ec30505fe2472555c4711d1505be0b78aab1d8b1ae435b8ec38be61c3a760ceb91d6a3afa75cc037003e03042134aab9d7200c4149816f106202d406e8aab023d3afe060812100420df41bc84909d7b17744cd4ebb83b6048a75cc16f1d6f20c475ac0b501ba0482756c5f3164a08424dcc5f51d590d06010802300b6017421489b906813ace1498a4f0582031c0f68d3e9c7f21845afc7f716be38fa69fc9ed073a34fa756c45107ad3a7e48889091056245a6bac0e50242047c03d8aaa99db14c427f4b2f8eea1e92522c6ad1aea2da20b7ce9f02de275c4ee8b2f139e33b475684d1138a117426c899d0bba3524522850b11f9291626c899d073a13444e28a45018e3abe5ed87f916372074563c5990bba2b1a522ca45172e0a6c10282c4948b04745228b1a9d5b02d45cb4ced82de278a597c4c513c505be74f816f098a13642688b2f13a2271c4ca89bd1d5e2d2c0f68ac38b3217741c38ac313d92cbe0b784d11d3e33b4597807112b92cbe2688ead0a6a134426c8b2f00e2264441a88f1073a177406e81a91c7e203c5134b2f85262cbc038800b121e1ffe3ff8c4699db))) (q (q (ReplayFast.packedGroup 6 0xe1c36588670fde2a343c441e78112079c36e887d111a22dc0448be7133613542f78037118e23ec517886d0f721fb474981248fdb0644516835503f61fb25f3c38714b216cc4c28919159218d4430886d10ce33dc5298787151a359c36c85af0a26166c3ea8cc7048e08d252cc5e117cd231e0e280bd0249223604481e70dba361c43ec87d118e233446d82df0bda085446c86b9119612f44698a5911191b766ac86dd13b632ec4cd803701121ccc4ef85990bea343c48c8381159218d423c4cbb8b5a246236ecd5903ce022463884d70dba34bc628c9970e66266236ec08918e21b7465d8c5113b225f44d588ad068a382c4464c518112135c70846dd8112135c35c85d90dba314266eccdd10cd1b7604484d71d961ccc36e4dd58b5a245a65dcc71197627226acc8d711b60b7c39988d89a0b09b46ac4cbb8e66272a143ca0b0b320fc41438762992f144c5fd403389aa28b408f812501c200ca644c08918c70a4c63189db03fa3a541624c6389ae1ae46c085d918a32f9c4da4c198a2e335c5174be7870e18a46828e308a2b14545e5c38b08f52cf60d2826b06a92a562fa8a949293266c26a80371d6d24fe564891892171b2c4338a8d16d51cce2ed87328f1b144c3dd475188ba256a399c629127d1c3656488610fee294c5ed8c630db1178e0fe85ed1b0212f471e8d851286399c53744e78bda360471e8a4088ff141436643078e0a25da167c5dd08fd079e2738347060a02242f182cf123a222449389211072021c05a8ac90c6a21b45608787007608d40f388e105e2071474841e786120c1c28b803f008200f462887190b3a08740f38a7308be213a167c5e3059e2bdc54c80bd0e1a220a167c5e306120c1c18282f701120a84399829313660b3a399c29309ae10a456c8031039e0492167c429116a0b3c56c879f00ca1d02386c5170d9a219c3f7829305ee028405a8bf10586039440c45e391b60bfc461847509ce178c17888bd0a2e1b344338a8d05be085446c8bdf119519ce27884610261178e17f88c3060a230417b8a4f15ee025464480c489cf0c1445f88ff05ee293c06e8804820b1e8c50a870c811302244898e370da60d140448105001a235427386730bc60bc44a48143122625e445489a706a231ec132826b0e4620344198087159218d4430886d10ce294c3c38a8d0db61b643998cf71ace16bc2a085130c062fea399c8a9134e0e441c588650086086c11b467385ee0bfc1828949125e0a5417888f51882145c05486cd10da1cbc59e44e7868a275410a82df132a244c4e986d30c5e1c3c3658d5b10ce2a347294105820a139c04486d3068a003446a86731306178a339c8d5068a30644ea82df1796274c0d08d28820b022417b8305020a24ba273c08912250fee0d5873c86331ebc3c787a1011e2c2a082ca4f15ee025441940d997ce23ea044c6d3068a32ec00685090112036403886cd11a621ac5dd881711960b7c46c8b71086e0d346d940d9811214243698345197600340d7878d084214e406c86cd10c221b4433886b14a61ee43f788170db20d54485856d048201cc33982df11620fea06cc34501f60a4c07f81af0a121b4c17b834705fe1b54161894f0d9a031c436886710d221ac39787ef0fce205c2b680d9020a19ac31786790e1e0c62082c4e7020a042c05080a905460bc416f88f889cf085416f899881b30d143998b7105be245a044c6d3068a003404482f705fe0c144a7829501b2230416180711baa234a06cc0890a1206bc64b856d01b201cc273473392222eec48440d99be214d428481af0ada320c1848307060a384c366886d10ce1cbc3c387ef190e242c6108c510e7a1ccc3a880d916c2044405480ab1b4200bc2178c310b7a189c10e82369c2737c429a82ff129e0a5418282f7122223fc16180e910092eee2608bba89cf1b3450b84e68113142436983451976003450f80710d9a234c4308db114a6022436d86d9118214b431e8563075235ac5724de7847a09046f34c8f8d2e1a6431e861d191e1b62644c2f119122bda6cec47101d212aa65dc00d1976367417b83051c2624d407f8e159cd62732709c8c100e20a4c46982c31bab03a45724d9d923236740d789b3130a22d42848a7d1a521b3429c886d10d61ee440b835504ca09ac1fd4d9d801a236a65dc00d19760bdc18289351cd63b4a696c0e9106132ee50f88da991f2b7c36443fb8e461f942848ced0ada0fec53984410c4632361c38bc999761b221fdc63307f62f22608c21304692f2e1498cab05452e6e14988311cd603a42388941013e096c6ce4b3d991e0432525caf7012e292a561c8f301722062525c3411909286630c822a8f7f028415145bd8012010a1ffc13710610fee1fd83ff1acd092612485bc87df187c1f745e391ea31042dbc517143116261c58482880f1c8440640118a621b6a006c00d13c62cf400840af9a62101a008c00d13c627144eb850912d205bc49b858910c2219c43587a10fde205c52589cf08ba2ea423d83810022246c05788fd035215b42168bcb1a5902be4c488b901ea050c727895105f20a2416a82d70436022c05745898a122e6a203ce451ba90e8654c8b9686af0fe4220423197b61efc1d0400d801a22ac11880c10bc6304c4ea84d113620d5c2c4848e87ab18d46ca4231801a25840b7892f060a26f44ea8a4b138e) (ReplayFast.packedGroup 6 0x6bc1d8892b07aa243a1d8c5f3001e03d416f8789121e0a4c3c4863515922184436886714161ee43978a71151a0d4c0f681fd05ee26fc52785990bba0fc406385a907620442302c4e70f121c144c88d5b137e16642ee83c5121d139e00783450f122704273892b180a0c1464b890e89cf1e244e086d3068a139c47141b38a3639ea05bc0b71061069636a85ba82df369c36c400f834a003c0d989c302de24d418286d3068a003426580c1116e304c24784fd03fe049436681910b0a160c430886d14a61ee436c83550c7a098c30289df191e1a542ec85e9136a18742cc8ae68c0b34a448c41b3834a06cc301c4d11b722cca0ffc037111d06ce00781a50da60d1400684d718e2360447189c0834b05bc00788d111b606944608305036623642f98e01160a19d446a41a591820c142648c6d11a905be00786d3068a06940ff89c31d82132c0b741ff801e06940ff838d89a23b020ffc6d3068a1c3c4df800d18e238144e041a5801e234446d81a50d7217cc46c81b39c0a360446b41a58526132425b88d511a614d44f488bd16f20bc446187ff117d06563828b7e82cf02f405a8882829b037440c401d803a006c2df41058db21b6c32683e30c0a180c2a082d508ba2cba019c2890f1e1e845298e2305aa1b641258605142e19343bd883e801f003c4a78789006624d414489b3116a02242ac81e71bce05340ca89190c6a38e45648d9504d60994082886103661ec43d08166832b0a240f38c9f0b6e28bc0ca81a510c221b43c787a114a61ee471182d50db223a411e8acc829b1e24019893511b602246f381ff11f62464463838c801f1e2401989351bce0b4c3c489b3130a22d4044855903ce1d3c2d9800f123218d471c8ac91b2a09ac13288610366294c63a400f811215640f38c9f0b6e145c5178195034a2184436886714a61ee43b587ef0db21b6c47482410e82014c39e88090eca20f432683e30c06150422e884f051a342c09880ad0902003c0a6474f8f12236c64f89df0112276c0ff88fb0e9e0eac48c85ad133600dc26a8a948e9f1d3c41841ff8f1226cc4c288b511b602240f385b70a2e28bc0ca81a510c2219c3c78a530fde1b6436d82750c9214b40ff89cd097e3b5a1c6c5ad133507fe39e845d14960e345fd40338f12236c4a48789011216cc644899b1d2e22dc0ff8e93006525263c489db11b6022465d89489bcf0bfc4a7878911b6379c47d82f11485379e3c482ff129e0c1449a88db05ee0a545a789cd011211744a48387183110a6161842901d232126eac6190b4d3526314890d0a261d6a3a9c50b03521d4a387ce6f1b01139e273870f1ab5285e1448a171c452c7e52981730db513ce22f84f287df09941f74013814e004a555c5dd1a91019e00b806694972aac58f40138712004a21ac4230869283e1498a4a935b177c4d645e3860e178a2dec30f141d019e03385bc958b177456244e7860e139a099c29b026535662628eca985b00746164b0985322c224dcc035137131e625e8e00913f0bcc44f493b839a24ea63bc415072d01160078044918f1354463490598f231dc4824c9f83ce356464f4d87877624526acc30505fe0bdc3c4894f126a0a541dd8d0f9c0a276a652c26d1231327e3c48919192f09b471c48c7806e231a56cc42915b1318e28986330d912c2e5948b0a98a318342d347d588ba0e1c2cc82871c1d1df618281e70efa1ebc3d8878f14a6285466c82b90db21f4428987d48efb0c1447483531bce1df23f6c931122a17f631a85fd033236523c4c7890fd92f363828a068f1317cc04487050d690a1e1ce87f7179a0a1a3adc3870bc21e242d480a501561d6a2f1c5e31ab50fee0cc83fa98931de40fa47ed8fda31244d788b103ce022436989170c6a31444ec84e71b0224cc25e8d95139606642fe4c51811216b45ba89989893079c0448e0516ea1b4c3148a59132e139c484892504da349a3f6c1e70fda02225f3ca150ebd1fb65ba8be71892360462887ed133131461a28e05132e382c3148c631a4e24c2624c6d31196236445f862904da16b469388d709ce23025f3c4d71196296446c477d835627c22fec0d1060a38e45648de704d62184393878f0ef22e1c15c828b03ed01be18281e71bc620043fc8a3d0f72285443a835106a61b2c36686db0db209d403785fd192d1c5e38c87170efa0b641238c9e8fab092c3ea4aa5834202a43998a2e945b06646524a1785aa07860f081f690fb0dc41bb85a88ebb10fc33e47338eba0432386c1a10b6d0f9e50b8a2e802700fc01580131891079e43e81e70e66277c165893505260f9c2f481fd05820b1417b80c71062250448c870d13990f9e516887d01121ccc4ef899b089a17d41f389188267039c099809e9483347441843e783ce21f44ed8ac910c2294c13a8867151a18d42cc82cb126a0a4c04488310b5e0e2c1c88381010e294c4cd89db14820bdc36c86db0c9214b41f384bb1b390f9e1c0899b136622d44c288b7139a0eac22e853b17f60f4c4248065040a0f9c4a74a41858239ac10283ab07a528b643e893f9976276a399c87d03ce29644cd866b059624d414980890da61ccc4ed81fd0bde2a941628a41139a031c1cd8bdb0ff2223650a893e90fb0d140f380fb0da603d404482df042a139c62886d30112079c1a280fb01ea0b7c2738a590fdb37544ec46dd8c52)) (q (ReplayFast.packedGroup 6 0x87c6d08ca286133004427828f1b410a660298db100a636e42d68789137624ac14c8053001e03d410a8c6706310a6614c833300a616b400780f5042a0c22199c5ad0532014c00780f5042a0ccc5d28a391072001c4028305192d0a663c48299137d0ffe29a83fe853316b43c4892b1376014c00780f5042a0a6418ccd6906310a660298ba51c0a0a622d6c78900a636e41998b75063216b457b4717872a3972022c73900891b5658480ee8b5b26ec66586d48667014c2fb8daf00a6003c07a82151b6216b40078789137626f4199894f05e21b5674e88f08ceb11344dc81d48bfb09b471b83588b7b0bc446f45ad96ea014a199c2ff06650ffe6c48bbf1ad90d3606183ff02c10cce4378c4686331e244de42998f12270213ac7291b2108f650389c0834b287c1a98351033206ac13287410e462024075854115c103ae31c86270fb501be282845f1801014e075800f00a627540d7806f02df24d416583d5123101be075805313aa01bc4a782ff02de06944e180eb0da60d143ff8b9a834b003c0f38a1e82df03ac037894f05fe003c4cd805313aa22dc07a89cd09c63a7451f88fb1386030c213406f81d6014c4ea899b034a01bc0b78b3f11f61d3c29e89c282df0a6445b88b5130a079c735833113860ccc03a806305e2019447d891915c627a431a886102ca294c21786d51d52276a037c1a50ce9014e0758053129e156403789c3068a09d407589cd047a1564029894f00de270c17f899b116e26141a2807512320bd431a8ac9192e38e429180c310c2219c6098a53151a124c36d816f0db108f60758345001e014c4a782ff0ab201bc4e18275123218d45648867151a01d417a8523018622dc6098493070216bc34e8831010e21b43c3886114a61e844e689b3116a08f40d0819903560d3436d82350a7630a213ac07508d212cc6e982f4847b03ac2ac8053129e01bc4e1807505fe266c45b8985068a273448c82f50c6a2b2469485230186218443688671826294c3dc8a8d09261b6c36c835502df0e041cb85af1b6a14ec1fc859b198d01d651c883080df03ac17f899b136622d44c2800f193e0e1c5448cf700ea24d4165806f02de06640d5823d1a4e23a431986230f5e29cc5298275006508f664f82ff0b5a00cc4308ac918c61f444f8871d047a20242a085bc82df0a2417f8d9506a618cc18c406f85960e1c67b8a89193e0bfc068806f0e2e17f463d877c80eb01d414980eb03ce266c00782ff136622d40b78c7b06a60d440d588150b5b327c2cc85dd0b5a27c413a8a51077905be44687b080eb0a4c07581e71336003c1c38a8911f633dc64f89df05fe26cc45a898501ea273422e8cf509fa1c5c63d835306a206440d5826302de276c3cd81fd13de19b4622803900ea057a0b7cc9f0bba16b41ce89f10c9608f40b7471788ba1ebc3d887a114a627ec50a8cc90db61b6454f8ac90a7e02940558716902b1b544ed405381d6266c40a89350ab22464182800f059626cc45a8ac907aa325c71c8861033206ac1328a5300a61d0436d86d9107a202472685fd0c9a0f8c2a0481581d6266c0d28675092e1d3c4e18db70966223c3ffc0bb10611fb62cc8d548e9f0a6449f86d59a5a1e6a33ac0eb13360e9c48c8635159221844338a53151a1b6431e8db513b607f44c785d4834b03ac4cd82f71c2a0a6417b83bb13b617742cc839d12322b244308a0b034a2d7a221c72d0fbe110a2cfc59f0b7514f614c853c876303443c787f7076118161a280fa89eb07b460d44e7877627421d8cded170d0d062b58815078509ce51c888281d70ec400780eb04e603d427384b71ce21ae2139c0eb0762003c1398341068a03ec2648d81115a26ac3f689c884e7003c1398341868a003c07d830986120d0462081af1306271c49782f1122603444a78b0b15910d06302834501f613d46b183408c0b0c1448e88e10bc70a5429ec2f116f113d649683d512210c261a280fb03420c2474e8341925e0f544894309925a271c1828b3e84e7381426482731c022662139c4c91c0a09cc0d084c91c021d3c236800684e738141a280fb1c0216642ee82730c0a272c4998981116200ac01680d1073a0c146ca879506a618cc31181f103e61ebc3fb853c81d70ec400780eb074e0c241a087ff132d0d0614989930da6003c07a83451c0a0d044cc899505be14d44f48c9511d60bfc5bc82f1129d03ae369834501d613d407a85e3096e0ea469b8a5c81d716cc70283a9096e297407486d301d6065400343098762003c1d388c3061219d436a87ff868a0a4c6ad879b077621740fe818b16f236141788d828dab272447b89d105262de4178894f0ffe245233ac14310ba272474e89d0861303d4369834506820c240d085e3099222bc47b843b9826374a184c0f50bc622b44e489150bc218a43658867151a21f443087f704da26946948db305ee0c2436a84310876293c6ab80c70ce9230e00786d3068a38141a085dd0b32381446188c711c6252429a8eb305ee32524a4c3c51221238e07a82de918f0f1448948c38bba274c4e58917073a14d471f8ac8868313241a0819515d2109a3a7cdd311f119d6231849c8c0b24cc4e5830501a2281227ac4b701d63a3c1d444e7896e33fa139c4230842268c2e2892681d712dc2348d2301d60fac27a82728763181400780f50f12139c4c889bd05be) (q (ReplayFast.packedGroup 6 0x4f401e831c812f30d428b80a902860b4c17b8305012e18bc368886d0ed605240a78171007a010418e813d82e2145c36888690fce219c3f780a91966120c33982330fc61d9204bc295046e2bb4160809703ca0bac0c28099027a13e437982251c49079630b8254812f07943264043852a0b24021829905ca0b8c71082c1012e39fa14cc2f111fa082447d423f8596181449a404b809609343ae42338096093433e8679076e10fa021c6c10d861b1414c88bb11fa375c05c83e88033010c05485171c12010c28b800905a6003c1f38df50a762a943d8817900320d64135823f0466100a1f3c04307ce002411f826b0086145c16982f7001e0c14119840302ea2a92119c23f0a2e02a4436876b0292053c0b882330e7a1d843398cb28087002402183590f6228543a5853c8e1b003c1818c1701a2150c5ed880706e61eea279c98512f213cc4c4464d93aa300c4e6410585a60bc408288fd11ea10ec47d4647949e24822d1ce250a8b2bcc4e6453d8012010c1ac87b1142a187c3d787f70a7a151431a8e3a8a8b285423f82f7001e0d1406c8303182e03442a18bdb100e0dcc3dd851319b114f602183590f6237d400782f7063308dc14a82ff08ee0b8c12c81e50325010e00482d305ee003c1a2826d04d608fc021831901b214242a2840302ea05e46cd8df081b30bfc14a847705ca0b8c06c8a0f126d0c660218009047e09ac13682d3001e14f418c86cd0a8b21b4435872f102e321c3238dee86330bfc14a82f708ee08dc17180d9863209640f280d88a7b08fc16982f70a120c1418e8175159208dc18c80a10e650c6614a82ff08ee0b8c12c819315ee389c3784193948223ea021c009047e09ac136800f06060c64201886110da219c3fb872f0fde010c22e80d117e2127c23d81110156064a021c86b102e219c3f7886d0e5e0bfc14a8043190e37bc391880d0a8e1efc630440388fe19341d7c6390da10bfe17888fd11f2377c47d42b78a7e272a021c86b052a0bdc23b83050a7a0bfc39182e5101a049c2a2840301d6010a0f2c2250de1019e0f282b680870a5417b84770a7a0b8c182886d00ce010a11bc9cf13ae278463c89e280cf0a5417b84770a7a0b8c109886710da1e1c11b84051acd010e10987870e5e019c0558043046d0c661818009047e09ac136800f0a121414289864d10c221b443387f70e5e1e1c18c8c17190e378218cc50908ee0a5417b83050a7a0c641728127075d11de36089d713c22f344f143198e461cf428985050a120a5417b853d05fe0b8c3ed80eb0632019e109811300ce08da18cc0ab08ee368418c85a30ee91936135826d0c3e32dc65a858d07de16b66ef88b48b1b377c4c2453f9bbe273214cc6c1126e0a6447e42ff92f226244ba82ff130114f616982f1020a23f447c82ff11e9002600780f500120cce48d8209123100261998bed0f62002411f835880130ccc00483e787ce0d62004caa50032145c0548a2f10da219c397876b0fde044c0a7848300d600242028d148a7737d44088dee89e725d421dc6fb15e5100e28284f287ab01bc2018a72866716f467743198516342c4328985131225d418c8980860b22d445c88a91c560c1445243198df20c163608af285ff1bfc57942dd9b0e23fa14cc2f115ed079e147821b05a9069601a808482df141465c413180062b92082c94705e223ca044c293169d020e15982b503e607c45d140539b3a20c2007c299001e02244ea81af02de0a6448c8053053202244ea80830da62b244308a5300ea041457789cd10620a845f74105853202244ea808305ee0bfc4a7853d11f63a7470a4053853202244ea808300a6003c25a89cd020a24d41658d68820b0a6448c8299011227540418053096a273474e88fb15922184529853d188e253a044c2991232022414c80530106131c0078ac910c2294c0828935060a0f5464b86db032206844ef852d11f611342c6410585322b2443687b90112014c04184c7116e003c0828353034210ec47d410585260a645648867151a18d40418053098e0bdc03a83bb13b6166441882a10b5e11b453640898532246414c88b70106014c263843b00ea0d1417a8299001e020c03a8ac910ce2a34436876b0f722184529863501120b2c49a8053098e0b4c29e88fb03422cf41aa826510620a84043846d091e124427e81b3070217ec2d78105159616644ed4105936622d44c289cd0db614ec29f87230e7a1d84098814b00821f6a044c299001e0b2c49a82930106014c26382f7077639ac4ed83ab0b32381448c89df0c6a2b2422685f510ce0f3c54683810b5d020e14c89c301120a644e18105092e0b7404189351232003c1658c9f053226cc45a898507aa2b2471c8265033206ac1fd886110da219c3918a530f721fbc41f86d9034a0f8c282845f0c9a1664427828b1a163684199408385ba014c25d84970532270c007808313b616640f3870d11f60c644a7891903ce0a644d988b5130a003c5648e3904ca21b43dc8353034a0fec282845f06110cce1c88b0086330bc406b42dd85320bdc1828e6b1269041614c81e7139a11740078559193e26cc45a8985173a23ec06b82f1129e246417f8ac91c720994430886d10ce09ac3d08a530f721cbc3f786db06a631ec29d83fb0e461d84406883f05ba04bc1488c21014a041471a851312090b7622e82d905ba) (ReplayFast.packedGroup 6 0x9b47124017802e11fc1f741859bea2752022c0450e7901ae035873082d717dc57d410587ee0412087c45f08f904160028c84813b1af435f89df139a23ec0828922812f1bec6ad406796ae01466a58750808f17dc08740439b42342c033877280130bdc007800900861a9c023895105f60bf417c893713c6003c23a80f50582025c52780c7001e02744f08051139e117448d862f0d9621843fb83bb16ea27746e1899c813b2e941838705133a277435a8b930bb20272082c6ff0a961bd40b58659004204120b5c4490a4a05aa0bcc179058105ae37a85910cba06e209ec1b90a4a2842082c54b0d4a2bc470f404780861a9c17b8105059200244a782fd05f61af435f8475068a03d41dd833b05820b0c0f680c7028205ac0d283ab03ca08246ef8aa503d62bdc09e8207040a08cc17a86b901ce001426e8063075a111c1e98065008e10440af819115ba14245308cd90eae04445b080ab08421cc209ec00f030a274c45889af035e142409e86cc83cb0eac0f6847513b6137c4e689d50a121b344308207040a2a8450589ed1335069635382c3067603d407481a50cd607941048233906620140d7826d0c5e38ea0f5c0a1195637d43ab8b6083cb0d1438889d51b2e18520d2ce6b1bbe001a0b5c2f7020a010c35382c1001e05ac1dd8d0f02f31bec10386b482e3347c735416b8d4e0eec0b58ddf0df62dd468f89d913961ad44cc85d90fa905ae2ac86a705820cec16486bd0d7e248c4ef8e25089239ac4e6845d173a23ec29281b9040e080c2c886eb081d04f6430886d0f721cbc1ac8111021a01ac05280ab0e4e27c438c821b051e07aa082c009129e0be449a82f9020a24bc28486cd10da1ee411f8ddf1266380c47f410585f21bec6ef86b5126617dc52c892481b30eec4ec40698dfe1bcc378854f1cad010e00482f7129e0bec17e82f9008601a204ec7d5139d01a600789370526278c160847501ea01a404bc9d7035e14243668a6110ce21ac3f788170ada10b404b89cf08ba11ec1c083bb040e08141d586b907a6137204bc9d70a1226dc45c8345092e2eec4ce8cd30e4620342a3838719ed01a600789e300a2273c48d89370526278c16081ed07762dd44ee899d0c6a2b12028c00f172636b438289e1001e207a025cddf1265010e004894f05f20bf417d82f700860144021804b00d201b65278293077601b404e80e70d5e169c1fa86131ce501b614982c9190901a6149842880a30bdc17c804b0c0a24bc0d7850914c21b34296886d0de61ee437c8a1b06b1012e21d86fb0de614b4025829316de1ad2025c6fb125a377c35a8d5b126617dc498875f124a21843fb87508087253c00788b5136624d402188fb034202a4517851710da219c435876b0fde205c0a7814917e204b402589d50a7615b42a3806910b1012e02589cc808724d41a280f5008627540d7850914c21b34296886110ce1bcc37b87f70fde1c4434286830cb2013e4ed829308ea39ac16189cd09be0eac063845d093e11ec1ce8381079e266a021c9350526003c23a80f51232012c4e6804f0c5e09b4365886110d21fdc3f382c3018e2c6429686f70c7a010a027c559116e38944ef86f30de2255432e86570a9e06e4491806308921494023859509c2013659281a4809724642ac84970c9a168c31e862f04da1b2c43487e7008719e414983bb0bb6276a017c6cb10ce1fbc436878703560fec11a8019843e086c6d083d480130bdc00489b30032269c1f083df07b60144027804d110a06bc6418811142a14245cc4019801e26dc3608421083e10ec37d89a3003223b405485171a99006614a82f10031005e28983ae8013003c00b891b05ee00240d08017001e06bc2de8295122638b400cc6c10de20964171401780120d2c0d781ab0332068416982f7001e0d1407a802f002e03643178043092e1174036831d003211fc30f8ca90096239c490864705e2347436a404b848a0934389871d0fbe202411a85430f021e0c3fb8843093219f433c83b3009501b60178295002a22041788d1d1909010e17b80d90c5e0b4c182831d0d9600661228018802f00241a582f70602005c021862f0d96034424b8301035e06ac0cc800f10c21fdc60b8e9b17b61d041b988090a860f741f1806c80870bdc004834b0602003c0d0802f052a0bfc17182130c6a010a036c0d108ba125c1808349035e06ac430886d10ce1e3c3fb872f0fde305c74d870d120a0fec28280ab1b42342c033884e8087003c0c281ab03321e1423f861f0da2144c5398cb50b5a32da00bc00f034200bc0d78305002e0fea017c6c1131623f200bc3190c5e0a5408284f305c6084c00b40198c5e1e1200bc78508fe187c3c686d080130a5416982f7001e03d40048019059608fc02180a90a2e025c6fa853b0eae20440bc856d0586031c085801700da0c741268245005e26141048988805f145c0548df5102215b43ab810b00da1fe429d813d08ba2fc42978cb30fea03ac3b58bdb0e6a053c1da803f005d04f6054800f027a18e4313817108fe05aa0c2c9890b1a26020b8c86d10ce1dac3f788971752318463e86730ece03aa09ec51701521b44659886710d20dd434d845f0fde1dbc2a383fd07c9025e07a800f05ee002400c82cb047e010c28b80a9068e0b4c04b86c10d861b1423b8a2f1172375c317886d07f21dac0a4814f02e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c004800f192e246a06bc00f002e278c0078017179a08cc4eb4069870e178467b85a90d361d7c5868d4880a70cd4735404f97ce1ec200bc0f5002e082403440458eae27ec00cc0a90d0d005e022801901ae2754285810300a60a4c4d988b5034200241a28711030a14ec33587b10ff2204429683550ada10b4039804f129e0cd460a83bb0d06005a027c0a9145e2e74430886d0d3e1e843b582d5029e339c11d822f13e1005e4ea81a10a76142c4c289b3116a003c07a804f1cd61fbc4e688670a6e005c19940d780320114029800f0ab2035c7124103847e014a022c069047e0a4c45b801901520684004847501ea01144ea850b020607f41dd879b0dc62f940b889df194a0d543a987b1133627ec01a85ef090601f41c0883107b203a426f41718cb217a4592807d0d2d04f62288b20820701a400c8103003201a402289d50a1603d40d080a9030a20442b6842d00121ec41aa82630a7614b44ed83450286076411f8293067622dc007813d0d32187465986d108ba21b44e6876b180e053c01d8bb9010904f607a85f513362abc31a83328207277c06bc1a10012003c07a8d290665011603480d7047e0a4c00c89df136622dc45a80a90342002428b8103066a2f944a78065145e2a24694886d0f721dac1aa814f19ce09a4202804482070cec1618615018e14b42a589cd1bd22fc206bc069047e0a4c45b80d70cb20eec2f48c0e81af276c0348985136622dc45a823f003202a40d080090a2e035c30e8103066a2f944a780650d9e2e7c430886d10ce1a7c22f84610f421dac3f782d5029e339c11084828207040c22e8b9e820705c44e640d7803201a428b88b7047e02a406b833d17ca2c9442d85d90bea266c2cc8c4a81af0a4c160820305260cec45b89550582072432b89230892081c34c406f903a32c2034c01900a7068400485b6805f112432c85e9081e1bd43478aad046d006607a8019041201a400c823f0012003c23a834501ea23ec45a88b71366035c14982f1129e0ccc017871113aa19ac0d7850914c21b34296886d10ce21ac3dc87ef102e0d54610856d04d60994216813d014220c40b989cd0c6a359c22e8537070e2dca017c0f5003208fc47d80d705e2253c0078333130a26cc45a80690012156471281a51a5218bc0cc81030d9621b43c3806f133600bc2a584bb00a501be36588670fde01bc11a85131ae108d63658867151a1fbc4c289b3116a1d6a034c01901ea08240348019047e0024007847501ea23ec45a88b71366275406b8293035e1424178894f0666298469486cd0a5a277c436886710d61ee43f7881706aa30842b6826304d60994216813d014220c431a8d67070e05cc1c0899b09be17d45fb83ab079d05ce19d8c0700ae11c40748d9d013e13940a88153009904f636688610f4201bc600869f05ae05cc4fc4069803203d41048019047e0024007847501ea23ec45a89b3130a035c14982f10676253c199806913be34a4317826d0332040c365886d0f0e04f4017c9cd08ba00bc10b8234827b22dc0dc854b180e04f431e8e870dde1af449185250896164209ec6cb10d21f9c43387ef1a0e19f421685910b2613f425d8483076e266a034c8fb116e0a4c19d81b9027a0954292851d02b6248c034865708a60a0412d89f4827b22dc2a5813d180d095645b82550a92153c0318b2508a6217c270825f0bea013432b885b0836248a17fc5070b110bee6ef88f8853317946a242458dfe302a034c8b712462f9435e8068814b09c419f409d805a00ac0414097930e0f02023c3350581006600c809d1bbe23e40048c9711bd006604e80090032287c6ef8047014a244a023c0470012377c37d86b709a61bec35a85d9012e091464b89150faa2422122c9990faa2762023c009143e011c4898ddf014b325c4e940479a3e14fc4e58b7514b2264a00cc09d001209146ef829905e2253c50f82fb0df6002450f845d001e1ad402385d903d224844448927009623fc492862f0dba029400c41e988ba125c0688289056a33cc3bb87910f2e10841bb87a313f61fa416a82d71d3607a214cc2990466260a14cc6fb1ab61ad42fb897f101620e459b896c848b0274004829905e2253c50f8ddf05f609144968911168e272a17dc91313a62d1c4974299999a00241228a1f1305091668f809d83d6091404e425b841e0212122c00911f60bc44a78a1f13aa246445a898513660a4c19d824508ba20c4043863500330024365886110da219c3d087b90fde0d4c1a88c7b035609941fd876100320b5416c869d025e1414184424591f622dc4e6854b180e04f464b89de827b1bfc09e41e5943a1b2a04ec009001e26cc4c288b511f624d4178894f12320a2450f809d08ba33cc5c387910f4627ec16a82d7043e086c277817305310276004894f143e27540078935168e38944ef828911f622dc1a289cd0a96027412286a50d7e1af4491852503ca28ac0dc899b04b617444ed83a9163612c43c889fc848b152c45b8244813b002450f89d5001e389404e854485930a4c5e242a784ba0b020f5c0d711f504f645b81b9142204f428e89230d7a07aa0f4c4ef02e6181c0f482998a86201c6d08c8084bf17d44fa4255992213842c74245854e195c12f833f0372061c0f2892308de33ea11bc4170b2108ce0048a1e83d71bbc32b810503cb149464941a59232) (ReplayFast.packedGroup 6 0x57c01788cb11aa22fc5a088d882bf255c4b289030c5e1d7c2f08cdc82830a4c0af814105860b145e28be50406081404241799bbe138a0b8c4230642193a06cc303194102be180826506a1025e2f681fd07761aac2e9406b896e34bc5828e7119fd014e14d8c0c809f0e240158096805f014c017804f00d605e40c28db910ba1bec6208293034a02bc0b886fb04da03641ac89c7132a27443d78635073a282c1f881931985069637c822511f2245c4ec80a51331061642e8db9075212dc2348d231cb21b841498e8d111d05e6027805300d600bc0e48c410d6a36e4503885d034a0614057817902e305c4489417981b20a4c19d826d1b72072450389c7132a274431a839d06b2064c3d78a4f0c2a1fdc0bc40af815e23d20c2c5d9005e014c027885d001206144da88f9122e18d42888d98834b014c53d806b80a6013c3698009121e23c40d2806a82f3031c29684a080d70024017805300d6013c47881a1121e03d431a82930d6a1adc2fb84dd032605e2035c04f001223c448780530da601ac0d2c6f9150a270406cc51101b101ae0048053121e0024035823c80a7014c0278009138600bc1a280f5116e01d417a833115da19b442a8c130456186472d417383fa39a2029c04f005e00244e1834500ea014c17a406b801205ac4c88b9302e626f2025c2b107e100be027802f009601ac057851101b200244878db902e32424081c6291a71036631787371c0502be00488f111be380c3da87e71b72241c475406b801202bc004806b121e072448940af91e2072447a404b805e012c6ef8916809700bc06c810302e2012c28881af0da600246ef8635138222c44c089af0da22184436886b14ce1ee4397881704d6099435c8d310e461cf425b84cd107e30e46d189cb133210bc2978d41014a02bc05380a30ca2166c6dd41718be617dc2f68999014a26d2081c04f05f5036600482250d6a17cc0c240d7937a12dc4e3402f809e246447d802f00d706842fe402f923218d402788fb126a277c01785110da221b443587b9102e362c17b82f9129e1b0403589db0cb21bdc036c52d1b4501ae49a804f123200bc47d86350a221b4443687b91b160be44a781a114ce099413588b5136634c439687df05ee21ac40b8867151a1cbc13180090b66166403680a501ae03446a08111014e01aa06bc2950d82277c4e68db70d5e035c06c86f70cae169a06cc52d0dca15a421684410d260fe4306863a81af277c37986f10a5a154432b856906ae248a052c63500ef1444526406d8bb216aa017c9df11f624d400489c3116e1b4c1a280f513aa389406b806d13b619644fa802f00ee0e9c22684c71626075403181b30d7a09c203bc65905ce2f1c2ea8af50d463484052402f8cb222dc2a58e87198a00bc491406d91f6035c3698e2513aa277c00489c3068a03d42d9806d133611342638077075619d454a851b04162eaa03bc54b048a33140d9406d8b3216cc00489d50c6a0eb42ee83a9002601dc06c82f91b1e01b206cc39d01b1035e00489d501ae277c0d285e90bea253c4ed899b075201dc2ec839d0d821664009806d0c6a03661d8881b1b6901de4e189cd1b6e12cc2ae406d8012275406b86d31c4a06844c289b3116a0bdc18083030b460e743ca82ad03e201b401681110eaa1fdc69d8e75094101b6393871908ca23ba027c07700da377c48b862900da00240278077121e072448981af1bbe245c15282930d9621b43dc8e0506a60bdc16e406d8c6a01dc02781711b72377c03686a703b206bc08189990d9621b443387b9151a0d4c6da82f701b107666ef81c90012061413686cb10da219c3dc8a8d06a20bdc65884e682e7380c695890680db01dc027817102e606bc0e48db90592030c609888f096e01b40c9c2f703c905ce027807702e2377c0048185039222ac6dc80c31826223c64b84b705ee01b20b8c0771bbe013c03b8009068a27045358171167626f20b8c9c10526325c17b817880ef24640278009138622dc03a82930186304c418863502e21a8c35f86bd1246149c03b859913b60eec0fe86ed1282077a0b8c1330012270c357859700ee13f429185270a3e055436789d5000a2a3c43681af0c2603a43dc83530aa6399203bcad10925013e0b88077009e23fc025862f020709b459d404f80ee05c40d78009020605cc6ef8353009e245a0b9c009020606bc0b9410385f2040c4a7407782e2246449a8009138606bc2ac80f500ee253c17c81739c6e0d4a03bc0c302860d1436082f1052a20c40c98137151e0bdc03b863506a613f439b417182e600240b8894f03b224ac0e4892e83b307644898ddf168e274a0ecc00903b2072448741d980121bec5038b47030905ce49a89d5123205cc4a7828905f2002406b82b50f221e3c3d18a150f5e288a0b9c00913aa270c291817303220bc41a641a585120be42ec85e913b6166431a82b513e61e420b9c171129e05cc369894f0012377c0c281a5039224bc5a3891283931bec5bf41a580120d14542892b137a29ac5c98ba71375061611289c116fe274a0b9c009138624d44ea82f90512148c1a987af0f1e030c5c389cd1b6e12cc24741718012040e178829512fe2de441a40d79386031c06889cd1b6e12cc54e4017880e150a004c017001e00244f180f505be08544ce8a5913c101a631480688013005c00780d713c2)) (q (ReplayFast.packedGroup 6 0xe54405897f00be01640eb837313b50ebe09482d6872b0d1c4df836906ea276c28b834506e637cc37e89d113ba245403889c91b62265c1c4c5e11c2d0dd647b824f92fe202a115c24f04550b7e1b7836906522a9a11bc9c913a231540d1850b0fde08da062c9db05be0dd44df80c512c600241bbc34d11ad03161ba89bf018a1bf44ee837306ee2742062c37505260b7c15186b5069a0e240a180c5012a2f721c4c2df052635421bbc29305be0a8c66a82df069a050c1a28df306ea26fc14982df0546235c062809505860b1417b82070d7224546728a5f132e13044e4437585be0d1e51c880a85bf0b7c4e88347137e1dc40e48374868f0b7c4e8837316a21adc46b8347001223dc179896286e71bec384870513ba258c64f89d8868f0b7c4e884d7097a235c4e48009015211744b189150a2e0ddc5cf862f13b10b7e2ac82df137e0dcc17988f7122a142c5c789d90632219c3f783470712265c67288d7098a27241c6c45d12190d1e35c8d2f0bb20d1a1c4c4d90982315446b43779c8e17642f883479c2e265a16fc37711ee36e44cb838d11ae040c4ec8b8f05be0d1c4b14377809a0bcc1bac9dd001e258a1b9c963001e277400488d706af14245b38ddf132e27641a9c3870bc218a4300434d9532202a1a5c2d714661b2a1a4c6fd0de50d1e007802f13b90cfe46b833d841200ba19dc6290bc216a2199c5e1066300cc4b343218bd2399c1dd431d88e2037c25643198a2208ba184c36f06ce0734191427184e21b7c34d8c32860f0b5c16a812902561d12182c5f115a50b9e1a282ad09a237444d88a131be61c1c6fb8c3f05ce379458284691b6239c452e84a901c63432173c34509a237447068aef10f21fa417d82e713310bee2688d2e85cf14d41d6839d0932116c16ec0c1111d0ab65c789c0850b27b45068db484e331bc36f426989a22cca12fc0bb111d096e08a80951a2109561fb800506f20df424642478c6e08e420285b0848b002401789c5139e29ec4f140338066281c4b2423d8a6e04a42508a3d0e7d08de4098a4682f303443fb83b11a7639dc2504045808a05e2021c5090a6a11741ff80d10ff6305c18b8315035a20043fc873d0f3227ec5d480ab008500ce11b8033123d08ee17888e4806700cc4818dfd187e2f44564886b102e0a9400688c503ba14440d1895d148e01ac4af409d83ba1f0a019c939120608dc61f8dfd001a231411d895f123e0c3c1448965112225644a982df00d636c44ae89570a121b3443088670f1e1e8452980330f96388c16a815f0db21b6c04e85b50b72087c61883c28477247c07d8ce0846f25944818dfd187e08ec4ae8dcd12ae18d45648867151a36d44b185e5160a08dc4af423b92ca240c37c8c3f1bee142411a895f177606cc4ab42378a6a0a4c4308a5315de0bdc75983bb12c508d661f80711bf9065669986ce801b08d44ae800d046e06544b24237846a257426880c1112618a453185d91362258c2cc8cbe801b08d44ae800d1126304c11a895d14261b4c6fe86290d96219c5468a630bb213440608491070238c211acb6712ae08d45a88a591bed08d64ab838712c200343698509046a258c6c084c512be117423d87ef10ce1b2c314829912c908d611a895f098a1adc4d48dfc846b1424119c45d155508be31786ce8443188c36441dd8a2e2ec405485170906336461b801912ce257c0d18811144e14b428b856d0eae02a40ee80c702160ee476841dd92be116c25584c1070e255a0eccccb11e107562288696837311a46de41b58a6a12820d9c6351919069631f859e832706a41ac418585822f5c5f24179815235020afc31105aa091c36c415b87d605561fa863a82a7036c05a811c82a32acc5ab40d5893a126406a8c2c8283282c5298c1b16f630bc63281ed07360bdc296876882431344697888e81e72b24481407f81e6048203cc055050a36a2026c0c3052601345e280791826124a03cc0c305260a8c178804d028236e4061829305462f140268dff02a20e541bc833b00fe304c099848f1c92018c25a84cf079a131c1e4807903fa080c0c2808502a62a3c0d282bd000a398c0c94079858a0844336807882a3030c14982a305e201340a0cc77072e0fac205807f02810136149804d178a304a026c1b302aa149c28f85231bfe0a4c061815f0266001454786bd02a203a435781850c261bdc0268489072e34bc0ad415f8526057c35e86af05262f141bf415f89fa397c60f892312e61b344348ddf1b721f9c003890712d9056e061849103660554293851f0a4637fc149888f178a057c1bc8005151e0cec35e80e900c61abc1d5818513721c4430986ee809b0cf414980c3000611b45f28493092201340ad80e9151e055457b415b81862bdc293851f000a11b414986bd0d5e184c291833d0aa61bbc061815105ee37fc3698155151e0374271817902b6345c6fe415b841200bc45f8c9711b10136061846d0926149c28f800505261af435786130a4612440018dff00fe12d426685530dde1c4422881b302b601320d9c0c315ed057e02d813306f1054635e8d7680ff030c6ff829315ee0cec164815102ae06d40dc8c13091e124c41d8381151e04cc0af80e903ba138c03f807b07960e5410882bd03fa06140c981a51cc600120d2c6bf09f5064e3888614830b154c27b83f50cd1057e2668ddf0412) (ReplayFast.packedGroup 6 0xb24098805d00b6015444a889d002a18bc1e0896d086e20ac2ef85c708de206455e8a571086212c1fb8b05062e0c542988a15102e17ec5488ca919d229ca1e0c003116e01e45728395172e0d8c0e488330592017402d8055112a227400a8215078236e440c8043152111be00181c910660ed428e8643004a008421b882b0bbe206452b846f174101e61b180788a3b0d8c45b805d004a008c1fe843507ba184c333839500f1144e45b8025004212dc52e45079032131443144f785da253a129c5b304a513ce2d98dd4818b25dc06244ef964e0312190c3210189025e04b80c482e705cc062429985320312273cb2d018913964b780c489c71c3c06244e18b663142260c79b01890eee1dd80c48963360406244af8e4a0312246ce7d0189077e0ef80c4891326c4062447f9646031223ecafd018911de2e480c488c3158c06244479286031221fc85d018910ee63480c486c30d8406244359b0a0312214cd5b0189109e59580c484c3098406241fb83f60312205c5cd01890e961d280c4880f196c06244058cc60312201c65f018907f60fe80c487ff17a406243fd8bda03121f7c5ef01890fb62f580c487cf179c06242018b6608021f2c5b30cc90f8e2d98bd887c3175c06243df8baa03121eec5d301890f6e2e780c487ab196406243cd8b9603121e5c5a501890eae2d983aa879316cc2fc43a98b660ea21dcc9ef018905e62f080f5116e000c415839d172e082437e8178876b0d8c4594131916e000c1b188b3039220cc098882d06ae21fc03c85ed0bee031444d8373135220d21b9c8b700b6015400f802109a22b5c75d407980ba01e21abc003001e2e5c45b82c9054a18140174131800607244198363116e0b2402a8025003e225444e801506ae229c1b9889b0bee2aa426684d9106a04c410a8395008622ea1caccdf116d0dce0e48357114e22dc001883306c622cc1f6837302620e5437e8209077203141ce85e102f30ee406282c902f2206c67c4395916622dc02e8025004622ec333882b07690dce1b188b307da0fac45b805d004a008c1ca866706e60ed66c288ae872b0e541abc8b703920d8c1ab86fd07720f041da889a878322dc02a8025003e17dc2608aa88773356c45b43b5800622dc1ab86fd06c603144598a7b106a07244d4883286af22dc00181c906c622cc1f683eb00ba016c0128023004222ec333855510c6361469184c1018a20d444d8643000607244198363116610dc31489ac839322dc0e483571176003c5ca8892839322dc00188a7076a0ee4416800f03922e5a1dcc771116d0ed645b8003106a0ed426984d70262002444987090592226c45b8d5b07710ed60018835116e0b2400f8021076a224c55d8c7f1bf604c444d85ed07732cdc06243b5800620d445b800f00122e5c6a3887e8767373c45b4395916e008400f8abb114e000c4198dd1106a0d8c459837788ba322a1bac3250d821bc21b9c8bb116e016c012801f0042000c55d88330aaa20ac25788a686c70dcc45d800f06c6224a1b9cddf116d0d8e45b85f30046007c5434357916e00940108bc0869b141408743478c6a221a1a1c62f10090cfe38086f285930b2444542fb90421d7a11bc03701ca08dc5588e88850712242458124822f3a2408b8ab0846f130c5f141d786d20dbc1418322834f11a425c848e82d7134435d40c5915e276c0b580c509a2030417d8426818b03144b1800f13ba0cfc4ed416b937e276c0628963001e277400488d71a8e0d5c4e84151852e2a6a0a2c5010d9103160b580c513ba05146a389da828b03144ee816b02a2245417988f713a214440a289db19be13646e885d9132e385c4df4145818a27746e789da818b051411b89d902a2245417988f705da252c0628931061e069c4e88a3b0631069e0b589db0e122d420b5c15111ae05ac4ee80c512620bb44a5830f028a0bcc47b81a713a2144429a81a314f9069e0a882f311ee245411b89d90c5e051446b8d5f137e1dc44ed416b82a208dc4ec89150c5e05144ed82f311ee05ac4e8870316fe357c4df416b828a054448a823713b218bc17988f71a72265c6af89bf13b613346e74145846e27640a882f311ee27240a289dd13b61bf467881d714f605ac46b83b3137d05164e48151122a08dc4ec82ed12960314498828905e623dc4be88ad061e0d0c18c88610f42294c66082d502be0b5c36d86d9043e04b4296843513b6276418c886b102e219c3f78511135622b41a389bf1b62265c2b681a7028a19fa1a3cb051ce2348a1a1c9ab12fa22b4187862f05121b2c5a2834b10c221b4094812b025a1e8452987870a82079c0af8809101a1c843a0803f04ef09bc11c424f8a2e385a0ebcb53139105461bb89db122a09dc0eb89d119e208dc4ec8b7f0d6e26fc2698997049e23dc054815117bd08de5c789da83af09dc48a89db06ee075c17b89ab12fa22b411b89dd19be26d43af8867151a0d1c2fb89bf00d2265a11bc237140e276213bc91513b60ddc0eb82f7068a37cc37e870913ba274411bc37514be040c1b989c8833f067c0a741d7868e26fc1ca88af069a235c0eb836304fe2a9c13b89d9037e23dc4e889db0686277411b816b076733944cb41d7869a235c1a389bf072a22bc1b381d706be289447b891513b627441a28df30dfa18ac4ee82371a720dce6d8899683af0d9c1a68347137e))) (q (q (ReplayFast.packedGroup 6 0x1136226800a8ad715cc00545698ae2002a2a6c54d0015159e2bd800a8a9f153c00545498a92002a2a5c54b00151126224800a8a4314840054445888a002a2b1c6ff0015148e291800a838b0714005455d8ade002a2a8c70b0015151e2bf800a8a8b1c1400544cb8996002a26bc4d700151506384800a8a771c0c00544bd897a002a264c4c90015072e0e5800a8a0f1bec00544c7898e002a211c5070016108421187c70f96294c40986d70a76320a269c4d3001514fe29f8527133d14fe1fe8421083e390458289a30a7a128406380d1124e07f416286ab07b914f6283800b0fee28f44078875190631cc29dc1af136e1bf44ac45278a0e002c004850912b2314c37e880f136e294c63945258842107c20e84d1098a135c4cf89a30016142422e8c268a3f1bf4569451d8846107c20e85d90be626bc289c6290b32209a283c9b30df61c24281c9b7001e256225ac7f71416126434d841f084616ea257c56d0ace01cc61244ad885e14342b6448d8dfa0cac1b643b9888e10d2177c2ef077112062cc85df034a0fc42dd87d704963122237c38709021a6c19d445981ba2bb221cc29b1ca1109e1da848e8017002c4ea441185121d8a184c2ed06110fde25c8b32857f0a4c558893b06fe05e415f811c87e70a4c2604225882210341ec40d787aa1bc2034ca990182134415186ad06861242005c00b11aa01a406b84ef132a122452c89bc81af3814034c069140e274a034cc3f044a109a005c00b137a00244b0890111ea035c2148c3f00d218a421d8d5f138d01a64de800912c226545c7806913a50c4628b80a90905002e00580d787e625845c78e0513a5002e2588475096e133406b8995074e31641fe842907e60c444b08c3f06ba0bb42f083bb0016244c49783c501a2165c1fb4427801e275a1fbc92f07ba07b421483f31c5230fc3af8b2915150fce07a800f067a275a1f4c3a506390f061ea86ee86430ffc1ef4311947220ca183c1e7060d0736356837f039a0c9c56c42ef864200c40bc427182f20db2034c8a9134e25e417d806882d311a425b825f000d023e1ce8bdb15722daa025c475018e023c0b484d1099a13244e588d913320e9c4e980cf01a2012c49985d907fa37fc47c827119362782138c59915b625341ce83c104e2282c2df81ed169509c61ce831103461f1c407813505de1924635827086230c44325827085df0bbc2b2842f196a118c5e9812d0eda1fe2177c5030a1e32d209ac02d1769012e06381691396034449983450d6a37f46ff89d3018e05a44e588f9009610fa047c9c1018e05a425889cb068a1ae46dc86b70bb226646fe8c3f073a14d402588f9011e0bbc5af813482d312dc5828e7114b9012e6dc804a826b23640688932809714d40638999073a04d45058a530db60bdc527804b126504d64078da3144e23640c884d10182047a047c861101e26641ce8dfd187e14d44b2816912b61d440da8bd30d3e1b34365850d018e27040a182ef11b20344047813485df13446ed417592fe001a0b4cdfd187e08d40ba89c0811f23e41ce8535135e260406380d112660bbc43d88770f4e1f7404782f706220b1c0b481ed0c9217fc2e142ef8a6a386436b864902d105d64b28175147a21d42008dff126505d64b2894d05de24a209ac933026a25320b4c981135e1eec4e081690ad610e465a80cf02ea0b7a0b4c0c7135e22c40c881690e7a06b446c84d11bb10f0629685351a46272a173ca39000d0b7e4ef82e711b1000e00182de846f000c11b41178006045a0ebc00303ad06e600181b8830b000c0c2430980060c221dac00318250ece0018eac872b000c257437f80063a221bec0031d010de6001848c86ef000c5534375800621321b9c0031b790d8e00187ac86bf000c1af43578006109a1a3c00316490d0e00183788647000c1bf431580062ada164c00307e509ee001837c8393000c1f4417980062fa2098c0030fa503e6001827a81db000c598407980060c8a031c00300c5017631489c080b714e463a856680ab12d4254402581ea20c40078b970412003c0178b96804717d422880f8804303b4256401f8d3e2e7a00ac5090bc20e1c3148b831915000e00188b7003e2b941ab882d002a008c6e78b96802b22dc001801f039220cc1da80150bee25b421b851d05920a9402e805b00aa009401086d30c8620ac40c8deb15220d0c4d64021802a22dc001801f15ca0d5c41681c9106617dc4b683b50a3a008428981791031008600183b50686000c5cb8021116e00542fb81c900aa017402d8a91106625b41da8437135a1472010c003116e00542fb896d00aa017402d8a91070e072400f84dd04121ac45728357105a20cc1da84370a3a16642ec82c9026218f4743837507ee253c35e82890de20bdc1a38b6b189a206c2dc8d24803f000c0e48833076a22dc00a85f712da017402d8055003e1314268881906ee2a4200fc8b7000600542fb896d0a3a0ed40e4883300ba016c02a801f0042048c0c88023172e0ecc1b98da51521008e00188b7002a17dc4b6851d076a0724419805b004a0084369882b10c6206200ac51d076a000c0e48833116e016c012802100f20e545cb8015004625b441585068047005409881c900aa0d8c22c88b7004a007c26c83d6802b000c57280790046007c45b8211100a072441983b5072a2e5c28e864304c6) (ReplayFast.packedGroup 6 0xeec0e08b4906560b24191866703bd0d5e14983568a3f073c0de8062889f073c227800a888709ac13284b4884f131c226857e87d70fac2248585031e155a20dc4d517f9034e23280d309390e5e2f6895c84770e5c176823a872f342449c43738e52291a1acc037099e0492188c89f11c10afe1f6851e818b1c1c0624133810a1a6420d804880ef0a5c73040218d5a0a5c010404581760dcc24984c7072d00be01782bf11ba011400489c50f160d145cb82a1123611b431a89e31b72267412f84b7074e01dc2f186cb10ce2a346da8133012e10a40fe8d83086901de02289e3005e0afc46e8009138a2e5c2368db904be13244ce891b0c6a23f403b843e808b25a46e588fd12d20afc46e804513c638a42ac86b50622175c4e78b8d1abd09c62a88270815f1a6434a83ff0c7a0e746b28db4808b02bc022891a815f27844f18c5b140d011615f88dd063218bc4338d390fde26744f182bf11ba36e46d889c50032273a017c2bf11ba01144e28443005e25a46e588fd1236278c7148c5b1b7218bc69c899c805f0afc46e823f084e110c02289c5126e262445c89e300d6273c06885b912a2178c47e891b0b7a02bc06c835904c600bc13589e10a4e14742f985450a22158443388130da2279407545618eb21e4c0868111014e009c68585608b7b0afc46e8937008a271403589cf01a236e421387b10f6628543ac810d01420ed444784c90a222e622dcc2f905122822213c045138a0afc46e85b911fa030c6e58969035e148c4f184c9084d16e622182bf11ba06840d185ef12d106e625981b88887278c02289c5126e0afc46e8989117229ec21486b70886281c35a89cf099227842ec839d01a20c444b48d530f2a1cec0f881f30b6e212c483891a8623372c47e82bf11ba16f448d404586220e1c02289e30887395435a4045926e0c441c3899d13c60afc46e800912d2372c71482151b6223f402289ce86230c443f78867088623f42dc85f113c60afc46e800912d22e3c35a89e1002a39522f8c2bf11ba00244b489e318b60c6448d45b9857e237400489690b7217be2a089e28b7316e43fc82bf11ba24dc4f185e50ab210a44ce8de3139d0c4615f831111b916e615f88dd13f60c46221831111f9110e15f88dd0012372c4b443a18bea11341ec438983f62b521bcc29303fa1b8c1bc42bf857e278a1b0c3ff03fa0d820bbc1770496110a15fc3a1057e2d9c4ce89c5123616e44b482f3171e23f44f08517071116e648d82bf16ce26744e285b90d6e281c26b8a9713c10afe06083b50242278a0e0c0b501ba0afa059c0dd0166070409980628bdb0bb44a240e78652039c16343c18a920f022f5c1bf0a9a002a2f4c293159d020e03280828bcf160c206800a8baf270c2eb8b8f12ba003c6ef89c48bcb17dc26986ba8baf27044e1822b9c0a10a2030c29506ce0da41bb806102fa1b0c11582e08bab0ddc1b645d3852633e41dd45d1825604b42d845cf86ce0da40df83768b9b06fc0e980628b9711341eb457188a6002a138c4530ae209c211ec5f50479172634c86e70d25170e1a386968aab13e42aa45bf8256028c0a445bd8b7a2e3c4f045bd8b7a26742668e550d6516f63178d390b1516e64ce85b9068a1b1c4ce89e109ae296459989c48b73151431a86cb10ce16e44e285f314c516e631a83870a12359a0d3c2f312fd0156234805480ff069c518807e805f003c136802f123516de1ce84370f9e1fa46b9849f094200ac23285370b6b1c6425a448189ae1ada1e1c3c309010c1e1e1830680870f0c02145b38786313a075c3c301d516c61e189f688870f0c22140838786020a2d6c3c31a910fee1e183fa8b4f0f0c51645a587862dda1d1c3c30745168e1e1874c861b0f0c186459f878629ca2cac3c31091164e1e18c568b1b0f0c38e453f87861eea29ec3c30fb5149e1e187228a4b0f0c3a0451d87861cf2281c3c30e5912d61e1872684af0f0c12b442387861cc2210ca0307870f0c4d940e3897600dc0e8812306da038c1bb436386c605e40fc8d18883f113c0e9800a883b11341e743c38a3a1ad41e1899f0a4e233429286b8878716344c689b30b2a167c35a83c3119a26cc2ee853e8787108420f85030b1a26342c989a313661654466859f0d6a14f42508423083a0f0c07e8c830a7e12d4407459f8a3a26ca2cac5030b1a26342c989a31366108420f841d09a2030453185d90b2a116c5e18dc1184d165606084d1111d164e4d984b70a3a1ae22c8c4b70961163e1f686b88b1b36e44d945038b1a26cc2a085070a0516364d9858b89921ada02ac3a500a902062c180810b01156625e86b6896b108420f84b4847b113434c40ff89aa07442bf404381fe010a0cbc1970479147628e83fc81b30b2c06c433d81ea0cf21f4c4c307d10c16383830489b7156426d44df8ab2137a0edc55903b514a62ac852889bb156426e45878ab21c4222ac55908a915562ac85548aa715642a9400b8b26002a2c2c5910015160e2c7800a8b03162c005457f8b2a002a0e7c1cf0015074e0e9800a837b06f400541bf837e002a2bec5850015146e28d800a8af7160400541d183a2002a2bbc577001512ce259800a897f12fc00544bb8976002a26ac4d5001515d62ba800a8af3160c00545738afa002a2b8c5870015112e225800a88a7114c005456f8af2002a227c44f0015)) (q (ReplayFast.packedGroup 6 0x1f6044891880a3246406280510be6381448b4051923201f40628117120602bc48d8051121e05ac2688b051c821c1c48880e1122e14d401b86290c86176c52b842d07ad0146057891b0a12046c48b83050e0e24247458e831222117429a805108f5046e2848e06815f1bf40574117923201f4007891b015e1be45318917121e00545b3890881cf209c31f8c2481c31c1c37e8e9f1235031648c80c509de2422062c9190912243c1fe807d002a245c14c891b001e0314481407d9232135c35d85070a8201f2057caeb1212284c4878ddf0d6e245c00a84d681232464007833d1235022637c870700fb246c007890280f70244068846680a700fc01e8289060d013617b830f09ee0d92023c04705ae13ac2788194808f1e943d0877510c213a4367400380f6011c026807d03f2014c2e68205040e02bc702836d0006277c0bc82f308a604ca043c5dd049d014e04489e300fa013403d802300a6273429a88db139a0eac0f68205040e246431a82851336021c6ff8b8911f5021e26f8aa080a702244f180e1129e0a4c026836300ca01ec03e81ed116a26144188919010e014c56485990c6a0bdc430886714a6308c5468c5f0db61b642d785310c96192425a859f071e1c62070c04d063e39aa044c04d065639ac04481170a5a015c02682931932031c023807d03f20cac070807b03da27342a980e713be1c040ad8d3f027a266a044c04d00fa07e40444117809a01ec195804700fa07e40708293193207b401188db00ae045c60e87011c360cfc1af86a50d7e23ec48c89230a2218d436788611416046c4e68c431abe27b44e1899b10a604f208dc04d065639aa08bc9df01cf381403d40e18a7617341b640dd9ade1d2a057c55101b901f6026804700f60a4c4188919128216644e680e113861ffc31a8e0513be02bc3678867151a36d42d5899b0bb201f416040af9bfe23ec23684fd0a22123c2498551008a131c13884131336177405740e1809a20c44a089cd1232008c46d81a71a7a23ea06ece0513bd013601188db12ce00244e18075001e278c026807b106211b417a8aed1cb6026427988548113296c4184047808e0ddc10180e71061011e1018967001e278c01188db0526011c004811b138501ee011807b11b6259c00489c300ea003c4f1829303fa011c02682f480f7021403d899a810b07f41f78d1900fb0ca40bc837717a901ee0fe8d1900f6178448c862b03fa0bdc19589e31062250436583c510c2165c5298beb03bd01ee4ef81fd052613044188095128201ec4b3800f13c605cc0c283a680f727340fe83ff05261b8c1a383bb05ee0de448c836102f20cac03d807d005e2bdc1ae869914be18ec20b83ea8047045c4ef802303fa0ffc0ac4023822e277c042899b0bea05640fc80e10112125c1d5804912ce003c4f185e9052605341a380631062114401180dd073217241614085822e02140708089092e0eb40a689c309b638420a6c04912ce003c4f1811b809a0bd403a408593be022424b83ab0092259c00789e31c4a03944cd811b1a2639e4162828108a6031c04284cb029a270a0acc04912ce003c4f18a211a2639e2072c5f501c9046e0f680890092259c00789e313da20a440e82931cf20a04229808509962b1c4e1411781c20a4c0248967129e003c4f180891cf200c441880dd08720b0c0fe82f701ba088c47d843903da021c48c826d116a261431585db1d2604740c881cf06aa1ebc3d887b71416308c3c1881d102e29a411c824713ca18fc01f85b081c301244b3800f13c611644184085839e00c4042812501c205642bf411583ea1dec29e40e5806e13542e540ad8e3202b421040b3825a04a42cf4089822a039408b84c301120ea41f94089822a022408d829b128207e405a80b28237045408b84c51061045e08a811716d20c7413d4117822a061c08b8d7502363ad41bd4187948a045208bc089022a03940918037006229145a481f903fa018c0c783a917fd02260448114816735d425f80e508e202cc04f8d6b030e13e42aa8aed027d045608b811508720d0a08ac207022a2d944e641198bb6166431482fb0b51045e08b82070231045e08b8115822a264c4e682b714c626ec00a84d70a0e1aea08bc11703fa046621c8818822f0eac5d689cc822b01244af800f139d038620c857e8093038408a8049038225b208ac2ef006e08dc2fb8db909b20eac55040e1838220c205ec37f0239012602480e515620b1c1bf8123023a13147494049841a0374418820d01c2012408b8119022a0bbc1bb848d09ae134406380bd0ac205361ce8eae822b0ddc38383b3057a0db205ec14d0419012610680e1075a0bbc05e804903a207341bf811503f216f41d986b7111e1bf40e489bb002a272a0e4ce110ac102f610680dd041e1ae44184049841a03841bb8125009205e41508364809316e42f18125017a0834070837701ba0eb40e4845500922f822f1cdc50b7b3a5410645b9841a037441885458a821ada106cab106fe0b1c0918ab106fe0b1c08e8e93058e134410684d6858f08140188179058d0836558837f023a2e3c558837f041a2d2c0f685448ac33ac44e2420d8dfa123410686b48a8b00bc17783ad0142151441582ce8a8b070440c439595061fcc4cd42cf93320b3c4e04357806e135409140b7816e270a177c39505de07f41ab80590526) (ReplayFast.packedGroup 6 0xcec364838103df13f42888495017f02fc02141d58a46010a0e5c1cb0087010c47d41178bea075203cc55100f2045a0f1c52f09fd010e02188e5001e23f419e88bd0c06010c47281e3001e23f419e88bd11e207bc5b388ea83df05d400a88f883c7010c472800f11fa0cf445e806f8a0e1202021c0430a8210a4021805100de15042f288eb02ea23e431585410b1623c45b5881b14162df42ac88f280df05d411b88f880870d140ba88f903c6010c475801511e208ec13940438bee01bc21f811b11c223c46d88cdf16ce23f402188bc80df05d447c86290bee0eb47678cdf11fa190c681806f10e5075e6128d7f093a334461641b583de1d1a0d3c0cb014604320cbc12f0ec21472075c52701d505de1c386350949021e0438428807300e4108407980f2074c0eb404391e62204473804282eb377c335802f001e2e3c0194169919600244c840e187c60842046c08d0e91024e2458d8c8113247c49580091181019e0028025804a2b92030c39d08ba0e1c2cc847b0fd61fdc50582870ec62f6c4f682af1181013e004803312be255c416862916c625fc41188e50e560062025c2ed0612069c030401d89960e0a003c9df0096259415e833d11b22d9c00382691381001e02582bd12ca0cf446c8b671332013c2838007096213144e5845d070e142467a400780960af44b2833d11b22d9c00e8d59000d007602582bd009e141c4e5898113320e7422e8509070e177400e404f8096259415e833d11b226042148aeb16a61ad435b89991396176426b845d073a0e1c284801d88f61fac3f887ef0fee282c3e688670ea22c5c1108c630039012e02788d916ce019c049804b02ea23e404489988127012c02788d9068a12c426282351395022628b85dd1c2e245a033c04b009e05d447c851711b210a45758b53133208cc4e5404f809603d40ba88f9062e10a405484751162166428b804f0ab217944e5899908ba2fc41678067073a0e1c2ee87eb0fe22ebc3fb8a0b0f9a18cc24f85bb162e05dc1df404f809603d40ba88f9062e10a402780e11331013e02580f502ea23e418b8d6080970ab4025894f05da0b9a025c2ad009e24cc025817511f1012e02488d902d2272c6dc89990096050c21f839d0112316c2a08511036a068c1b9408982d2272c6dc8999028610fc1ce804b0d6a162c0448a3d10ea081c64e8d1917222782044c4a1036a14b4044404f855a05a44e5804b068a2604458828902ea23e416f8dfd13c2162c6dc86b5142610a410489990bb223641ce879503461cec0f981f1009e065c38c812b01461194049880113d5065e186819709690b7e0ba88f9055a05a44e5830f05be357418fc5410b1505a66d88168863b160c206845682eb0bcc0ba431793be236400489650a820c5c3f7886715c50c5e46c80a9001225942a08019139636c45ae8998811302244f0430587d200dc1f78314812b048c04a812485f7149c3f242ef801e2312163c6a10931090634082410ced09ee226827a82f7294c29c831719a22c7c63a817a846303446d08230858b253c11d8e2085870c3c36f42bd93c2003c01940ff889a03fa15bc00506f50a9e469800913750a7e2848990820718a4081429985322e3c46c429980e2234c6d8801511950a1600688c484f7147c00542718a1a329a126c289061e0b52125c5090d9109265c28d90848f0e743e781350f2a03440f881f30b6d08e61ce81a5077a309410642238c5224f2107c5110352299a0f1c8e711f618a410785410bca156421488eb11e616642ed839d0b1623c4562838716d6117440d8c4d011e24343b18a0b0862141415781e30785083e47d820f04e632b4111823791fa1bf411542238ebe21845298a0b04460bdc18788e105260312111c0dd15de0ff458288f2841f18a44788509002a1b244758ecf10c2219c43585f716ce1fdc3f7881719be22f467188fc841b0e744ad84a108c6033c2cf4203896628da0fac5310dad05c61268248803b166400e83f10b76092c55a864f02e220dc299853e83bf0b5c0f385d0839b09bc58e40738c860e7c3e281cd15fe19e40398527062e30ba0e6c6210c62190436b41c9800624d20e0c2971059069e13e8078832b07ec5e741898ab619da066c19b062e03320c3c4b9111d06162888abe82f30bb4030417389f206242a9416b898e10720acc4690966123a06acc2501a903360668b1f0a7205ea0a6c0c106b104f63bc84b48267031c49d41178aa20da41b381bf01f1035e2a8823c818b0eec27a82c0815f12cc6be40918d82158c06b407d876a223a028c91900a2024403e86fd015d01f6048807d018a1b1c08b813300a203140d185111232024403e891b122e21ac40b8b71148e24246d8891082670314288809100fa364c48b411b899a163a048c091122e281c48c41038cde0a7a048c091121224642fb86b51231024604889030cd603140288919075a18a400a890f14f610a474f891b19fa014406280911206040c656409181220142070c8a30fe227fc56340c5923203142a086b7123212f448884c9121e134c48480e1018a15040288629023623fc068808f0851046e48c84bd1222132448784d3121203142a080510852346c05080a9195a2bda08bccad19dd038648b89190be6246406285410d69031602880af8122240a044c32b06921bd435386bd054e0f92028c051117d)))) (q (q (q (ReplayFast.packedGroup 6 0x1e840e080cb019e03dc152882b12a622440f1859f0a7a00b40d687670efe1eac1a0812f063614b40ee893905b20b5c147874b044d078e3e48a1504e1077617d8335005d03f61ce85df086e16643148c4d104e0e1431f80fd16aa1f2207ec39d0bbe10dc09a8d73184a03f413a820c8383003418f84b712be13344ab839d0066177c26484370c8a144a0a2c00d063e12dc4af84cd12ae0e7401985df099210dc0a2819b8c8a34ec4208bb7048105be0cd853704910516006831f099213444628033099a255c2ef84b712be0e7439d843712a6224407987cf0fd2268425081451052282c50a884104e23094314863f0ced0516006831f096e257c2668957073a00cc2ef84c912a622440d28385184903ce448800d063e132425b895f006613344ab839d0bbe1344462895301e503de006831f099212dc4af8033099a255c1ce85df09a223144a98891123e03ec0688795048e1cec0f980f3905e21ac4258823034a177c2cc862904460cec0a28385047230942cf87f70336203c6c840b982ea0a4c0fe83b9045d02ae29683ae813b0f2c1be83af07c20b6c1d3404f88ba30b424f400d813a10a4142803312a6224407988670fde2a340068387067605bc34d85ac801b013c05c805101e621ac40b8033050a027411d8957038233a428483ed10ce1fbc436878710c21fdc315800d02ea254c44884b10876257c22e8bb308f602ac1c580f7123e0a4c1f981fd045e031c22383df07360f1c24d82110a5e098c2c940f788ba0ab42ce82308173027405c895701ee070626984b0817300cc28b8352809f0704142809d096202e407b84d3097a013a07bc1dd0509027614283c3013a0efc6d8895f08ba0a141e1805100662244317850904960774430886710d221ac11d87f70fde205c5d48c2108f602ac1e2825703c614bc07b8b18878b257c22e862f0496219c3f785091795095e2ca8257043e18fc3b740b9817220b206ec30f01b90f0e1df84d31a5d07060e082a2878338a42ac43bf92ae0144019862b121505b61a3816c877b0dcc1cc42f5889a109c2fa858103060c241a38bbd0e2d050e0a182f483b7050c0ed415d828614a209fc143027d04ee0a1813a80870574021416382c6010a0b0c161008506de0db804282af055c02141c7838e010a0e1c1c300850bce1798042817302e40214137826e010a1ddc6d30d8d0ece3698556805f1bdc01743af8dde00ba1cfc6f3005d0e66378802e872f1bd4017438f8a9e00ba1c4c53b005d0e0e283802e86fb100c017437b8cc200ba19bc337005d0ce619c802e865f0cbc017432d865a00ba1bcc405005d0c96192802e86570cac01743738cba00ba1b8c657005d0d961ea802e86c71b9c0174335866a00ba1b0c701005d0d7e37e802e86bb1afc01743498d7a00ba17dc6c1005d0836750820c83bb00240ee42b38a160bea14ec2890565088e2f0822284f7135413d404588da011212fc46d04bd0916007824485031b1414e41178502045a06bc27f01ad0cfe26a844e85cf0ffc1c4406f82ea246200dc06f00350afe173839684870afc00d41e18486078219ec293077503ee11f80fa8653374400d431f85ce257207dc0fb12cd05de0ba899b073a05dc0284317933605d44cc42fd85fa0eba189c8b502ea22c2184c549005d0c1e46d817511b10c164c2817513010946224825082d716646da85ab0b5e266c2ec838102d5077e144830f10ce1e9402882f317320934021851903bd03fe11980fe85f702a40d1814e85670be415942f185e2010a173c00f005e01444e181751382175c28382e716822642173c9c3001e00bc19e8b6711a10b7e2b1802e85b7152c01742cf84fe154410342bd8d4e0b020cbc15f032e0b5a0cfc28900a6067c18342af939a2a0c1824291896a167c38c821f05220b6a011c94f09b22a4c22e82ad004624d2156c2890ee90a1e17d844084e71894189425b86860ed4248407985da01e212ac581088a09544234237925624b400c88c0846b0bb41b4409182ea0714017896705ee0be4048894e846705d43358551038a38920f7c9cd13360e740f7422f83fa29ba110c21b043e16c20acc17f04b6056407842098a3e12fc1be420783a20dba0fac59b0c4a16aa059c2d505ae085c05941df843e077a0f7c5990bba0e1c62641c5801e259a061c0c3008506ce3178b450a6a0c7a075c7a510ce0b5416b86cf042e04b409480ea8313006c26c8dce82e30f0401740738a1206ca00dc175000e006c039802e828307140214073801e03d4142807309ae1512039cb6700a218ac12588690fce21840388015072a1ae42ec83fd132622645298a0b0b3205045bd8c2f02e201cc492409b806202546fc405d90e20ba4170818b0135006e017800f02ea006c26c84d1098a135c4c889c112ba3a9421b853500ba367c288804305e6299200dc02f001e003400d85411426175a081c175000d006e0ba801b0bae05d436381030312253c1768a64831300bc0078103185605d4363805114ca012425882f31256190c0218cbd0a222b7c117410382ea006e01780070912190c31485990bb6006c2d4881b151a294c43388450dae0624364401b840e176c2cc86290c860e041b881ef0d922c54430886910d6006c5058a530fce205c081805b0b761b5c61781f50cee10cc1cf855f0f821952103c5990c52171c421881d142a) (ReplayFast.packedGroup 6 0x4660048003060e17940b48429070e0462083c56b066e0dec1cb40e5889a03941d581bd020e05b20fdc08f05562b12033c35d0692019a0fcc4c7012e019c38b8521092907ce1c18e24800b148400241bd80be06f204ec3490139078e19c806283271ecc43381931b1609ac2d141dd85f60cdc1de41c38a821792077c32b071201240df85cd03f22ac416082bd0536057c16d80ee838300042c041bd871e09ea0d6c3890b15066e13f80b4832b0d8417981c306d20dbc19780f88217009c085417783a6353a0b1c493008a04dc20a816282df0d94017407b86ca048c08a807a820310bc080402581ea0a5c01240bb800e17844cd408386ca0e6203dc36506c20e62037c32b07120db202ec19506fd00ce16d83ae80630b6c10140018062105c0ba866b130a22d411980bb00de248c2fd860f0c161834308816f0106259c03d8295006624d40bb899b075e14b42b5855d05b6273402e81d50d5e116c0c78b330bba166418381a1002603443ca85c5187a07c40f9864f0146000202ec175138614ac0c682f102ce017408f417782ea08cc20b80bb1246182c0b7807b089a066c0bb839683370ce40b64177871e05b203dc94f02ee113430e84fd02ea02ec04189670d9e21b43dc88610f1e05bc20b89230c16183c11988b5006219ac00185f5031e05b449a86970b32017c1c7828905f20a74131841104f6011c15a81f3069e0c1c0c6807b0b4d05de30e84fd02ea02ec3678867151a05bc20b89230c16183c119899b1b6a063a041c15502de05d405d806f0466105c13f8079016a253c295808300ea0d6c0bb416f82ea07140aa80c881770fd40d6408382ea02ec4cd89850aa200c430e84fd0cd616642ee86cf0006218413f816f126a1e3c1b6830705120bdc0918013010505de2a8856b03361732064c0c902df105c0ad8176819302ec2a88031082e187427e81750cd605bc2eb851b116a0c1c4cd8923000601bc03a85990bba17ec49a82ed0d9e253c4308867061e0a243c787a1151a0ad40f380470b5203242d2416f817605d475e861d09fa05d46d5899a82ab05bc0a240bb8176154420b827f016a055429540bb8aa205bc0de80bb07fe09fc0a2807d0ae61a5a0dec2c90359001628d84cb0182001412d418d82ea19ac183800912cd05be30581ac8063105c018860b0c7500c601881ac8127146c491403182de105c0ba83f50c1e183401880df0aa209fc05a852b0126121466d82c8816b072c179836e812705bc049825f059100c620b816f01260fd401881410af602d2018c41707ea05bc04980310d1205dc3078175031a15740e283ae831b2ccc2958167084905de16782f301b6132c2954123865e0cb4031403182de024c1fa84170062154413f82cf0d2e15cc06dc2f3016b2ccc2954031846605bc049803102ea02d421685690ae60b2412f8bf5063e05dc4e640b5816a0fd420b81750d2e0d1c06d855d0996071429583970316082c0b3811c81b7002c0c6820b0245024e0ba85f5028a037c06d8092828b17d422685511501024e26a80370836024c1d040df81f6236a05ac1bd0169036e0de857d016b15e42e1403182de0ffc0d680db0aa20b7c2a3857d01f60bbc01880370836024c0a2403181f60bbc05a82c90062025206dc1ad0c1e0fd41ff816f082e063c0e0868b0af2114c2b9844d016a0dbc16482f304be14aa05ac0fb05de0b2405a811f01b6037c03183a703f60f7a0e0c3ff02ea1a5c13f81c4831f0ffc1d783990ad2063c2e141ad882e18ea0d2c115075d066e1b9839682df05d4001415f86560e7a0a2c44d07ce0f6209ac9cd1abe0c1a08ac6a306ba0d2415b83da820f101c2058bd700c5040631b850f00820e1420440fd861e1e84529815f049a079c65e821f0e2a333a07bc3ff0fb10036006896681e70d9419040cf88d212cc16d84aa8197130c1d540bf899602fc0ea848e812f146c5514033866a0e62006c00d09623814019400d801a0c7c26684b709a213241d3895f118a032c06780d1012e247a067c0cb0066003418f84c9099a255c21b84d1118a12dc1d380cf0c520ff404b891f01f601443a5886110d221ac3c787e7102e19dc0c2863d01860f7c16281ed1451039e06182c4819f003418f84cd0666255a04bc175085207f404b83bb06c610d2065c033001a0c7c26484cd12ae10dc25b895f0bbe0e74065819b019d032e07e8033001a0c7c26484cd12ae10dc26888c5096e257c08080cb1ae5033e0838033001a0c7c26484cd12ae12dc4af84d1118a0e7406780f7054a20ac2ef843712a6039c3e387cb0f421fdc5058d791026127c2508bd3034a18f40c2869f08ca14b42c681dd0eca1ea449c812f06360b5a073c1070066003418f84c9099a255c25b895f09a223141ce85df086e254c448813501e61fa42db84a10b4218a407340cf819e05ba083c107001a0c7c26481e30065041e07e800d063e12dc4af84cd12ae0e7401985df099210dc26888c5026a35cc08380f3102e12b207ec00d063e12dc4af84cd12ae00cc26484d1118a254c4488145038203f2065c1c1001a0c7c25b895f01ee0a942668957073a00cc2ef84c9086e254c3e387cb0fee282c4228bd3034a032c31e85bb0cee17042d0862d0229032e019800d063e13242668957086e134446287cb102606142ef84b712be0e743e38a0b034a1fdc5e987c9142a)) (q (ReplayFast.packedGroup 6 0x27341798017129e00144e184cb018205342f38583012e036a002c45d0a2e1b3c43084110b3200b41cf835d1246179c26a8005119d00c60e8836d04fe2cd425f85eb01c60c72015c00100de006c0e488b5130a0e2417b8325065e048c4a7837700ca074c14480610056273406880b500a218d469e89c300620aec0f6806709fa148407586cf01262a3443085fb0f4202cc04384c7083d021e4cd809d0b3217746bd40678b0a112c022883080670b5416b821703c204a409e40318f221e4c3d180eb05aa1464019402b81ea01944a7801b0006072445a89850712019c0288081138612cc018841f075200aa040c635051202a428b80eb0d9e1fbc43087a105aa087c2c480b280c3000409181d300de006c001838911b60cfc4cd8061139a026c26589c308ba0e1c60c80bf0001019e1c480b480c30004037801b02460e2419f899b065a12fc10481c1010202840038e3309fa1b3c43387ef151a11bc05b401b871205d400d832b01de057c214839706da0d24129401b868a0f040818629038606b40ba8389010e0e5c1cf83490852006c12985db07ca0db402f81cb00c2019c6af85d680cf26ec4c985171b55018603388d11196145c0304087868a0f041c4832f02460ddc0bb808701160144055809081170d141e0808b0386040c31481ad0712234c46888cb118207ec214408b83a6135c04d408787120d141e081c3035a022c05f8051011e26ec0438992817f0e2419783770169022e1c4832f06ee070c0d68103016a175c028801b0852145c46585db1c2d01be000838f06ee022c077806e8117000404580bf019e0b6c1c7805101a627340728d3d13860c24169813f01ea03c405840e580020e3c1bb838903960bcc1b540d3871205e44a740cf871e0e242ea85770d6d02fe04580f5071e0b6c078800106ee0c241c48325024601440bb8091015602d409f8d3d138602c60a8883081570e240d685d71a7a0bca048c389139a040c0d681c3085202d42eb89930bb6093a047c325129e0bdc1c481ad0bae34f40f4831081170e3c0008389011617540e885770d6e236a045c00105b60e3c045812300a20ddc1c4808f11b60c1c0d681c311a2232c2f0824f0169023e0e9863506ee081c101809b0996135c4e189cd133611741c388cf0a2e0bca045c389065603bc2ea406791a607442ea40478a420952019c21f016500b61a4837d073100ae25980270a42146c491834906fa00ca013c2db019e05642c14017864a08d2002c387133500060478001017e0722000c051000a023c00682a5017e236c06f86350002125c1228e25168e09b44a780e50342299c27e81b880030a94002808f001a014405f80df11b6041c0f9800d011e014400280bf11b60a9406f89cd020e001c0158017098e17d4226802d0756009c1e782f9129e0004347823d06e20d1c0fc8717071e121c245813910ad00062638000805b1134111802d04c6390c4a74027889a17d426388db03422734068863507560f5c0138047104a05aa000c00105e9011e22685f50f721cbc1a7810904c6028411e86970c1607e2016c2fb089a0d9411181dd031e0ebc0768426802f02fc4e68635054a037c45a898511b6266c1d3801701160bec033894f07f21124721828904c609941358b8704461e442cc839d0bba1e8c023874300260bf41484017834203440488301060616641ce85dd0f2a004c0f8801710021cbc0d381110e2a00b428e4017893e12842768465002d022e0d080d10c6a022c5c382b90d3a1a7c145828d03da03cc1ce85dd0762127c00987550f5e21843fe8a3d0e3204341a786cf0fba110c0a385bb0e7e18f4055408b804a1e443cb878f103a28545a687e90f5e04341a780a104c6022c2cc839d0bba127c2d4845b07022c1c367408b82e20d941ff84e7081e0412015c00d011e014400280bf11b60a9406f8107000e18d445a898508ea075406180e5129e0a2417c8b870f221e5c3d18a15169a1fa416a8af90d9e084c10b821b09d600ac4cd84c703f21254247837105ea186a015c0d1005606641fd81ab0a4e1d84406812f0a86034a015c10d0222022c01580b0820f18d45a3826d129e03940d08b3881cb0bc40ea80c310620ed40b140bf8706162a002c08f0996006c0608a43076a123c24880bf03fe001414181430a3e15f4083409f8d521aac04f8322811f003418f805101ca002431a88db060e0e0c2148d6104da1adc0b484bd16d60a9c4128119158a023c3dc88c105620aac1a840e5863e014407284bf05b62fd400d883081cb039400d800281cb073c003810303e624d40a0851702c2039418b4161841627320a0c9cd08ba18d40a081670836266c1d3820502c2082c27e8585085a11240f7836507fe0692105c38708ba082a0b0c52d071e15d42ae834702c2253c14482230b320e74163422386ca0ffc34b420b99ae2e62102c125023e031c0478365040a0c820e7c00d0c6a09b400d89cd126a11740e7851717320e34430886d10ce266c3fb87b9151a00dc10582230322147c5878355129e0bdc17d82270bb22c440174227973221a43f38d050c7a00ba111c01b041b3a4c20d420b806e1354296838f040606442b78a6706aa0aa4251839b07ae0f442ec87ed07dd080e01b84d516b60d5a0e7c01b0282059c20d8a59133505861788161026e20c20e0c1cf0ae106f622681c10479) (ReplayFast.packedGroup 6 0x14028800103520024005862b04da005c011801b0a22083c43688690f721f9c1aa890705ee232c11f8dc90679008e0118269063d008e136862b0352142c01184b109c601841ca89250036083c0b2886110da21ac21e87f70f72205c1aa802705520c0402740238c56377400d40178cd602ec4cd84371b8d002e0d4800702060c5c0e480030c6a006c436886710d61ee4546881700160c1c06f8a351b4600e417b852d129e0bec6da816e801718d400d8867151a0c5c00b831f00560ed40a182fb052a002c0b285ab076e16ba00bc6350036219c28883871acd002600280010352014401180170c5609b4004831f1b72072446d82cb041d002600488db042a38ea00bc3ad0352001c081830506260c1c0c681c90006009407d8635003614441078039032621b4434886b04ca09ac4a78a8d0f721dac40b82fb146a036417b84b50a3a00ec1b2801680771ef42cc803b0296053c09380a701460bac6858719042607c43a3403b807e01041c985ae804700140288001004618ac01d831f018200ac1da81431a6a0bec14a8381001611e400d403b80a2008c13680010c5619ac00281a90a162d9c0e4858700362c3c436886b129e1ee440b82fb06aa0bdc1cf852d14a9008e01b80050002001c08185f50006008c18f8a93018200ac0a6807f0dd2050c0ed8225068e0bec5eb89b902ba00ec18a83cd0501008e0008051020618d4002801b10d6205c43387ef10da1dac3dc88610fee1e8428881c9000e0c4c18283ad03523a4c033894f05f6008c0218365055e117452a8165004e1454296802f05ee0d5459e8265050d010e00385f5006e00ec1a3868d0dd2010c541838116d900ee14a81030006001c2fa80370422038401888310402016402f82eb03b6026408e402380a2001400081a9060a0c4c08181c90a2218d400d88610f4221b43b58067129e00dc003803b0046290a01dc2fb06ca020c173811703c5008e0288005000206a41828313020607242888635003621843d0886d0ed6019c4a7829505f600dc0038e93000600ec13c83470046011c374820109860bac4388375023900ee0818003000e17d401b80310075019e587828905f20b5457c82fd04ca09ac10d812b015a110a030c5e11875011e0c581810239010e1ec80cb07a500ee28585f5006e000c07082a11062016402f837303b605b41cb8095023a10b42968a83018e366c2b2403196060382011c0370bea08441a3883102a6060c0c0839e800b0144000800d000a001c08181c9000618d4011818d060e037c18f8025035e00e44a782f110620ed4018403985f20792018c2fb026e1abc17282e9066e2862011c00100a200140b3802300560ed4018814d099e055c247403180a2003408181c900560bc44a782f9051218d4365886110ce2a343c7834b024e059c00383171b6a0ffc1b283f7074e03cc1ed81ed013e031c15d4023801a040c18283130392059c18f850917322184433886b0f1e1e843f7881700620bc44a782f905120b5410b821f00e60c5c01b8023161e20c401c89cd072a3a1201ccb6d071612ba011c94f05120be40c881b1033a049408e84b5072a008c06387790b32078415d40318206290a002c00d00a2000400281c9006200e46dc826d0c561b2c43688690f721f9c48388cb124a06bc1aa82f71c0a0cf201cc26d0c560c7c044824b002a21b443381690f722a3410a835105ee174a018c005039200045b38031063e00544928e0509c50016006805104da18ac00082a5000a00e401d88db01be2cea01dc0c31b7200ec178894f054a18ac3658b4710d208fc3f38907119500ee1668025054500e600280c300a218ac006800100560bc44a782f900621b2c4348d290fce06444838359133500c606183b5024100ae0348a42800b0034028826d0c56000418f80090056236c125801510da05a43dc8787042a0d445a182f7129e3044002402b863e0034028826d0c5600040b3802b05e2253c17c8289006222d43658509002a21844338b0f13361e3c3d081910362067401b82d5024a047410b821b072a031c25a802305761de42cc81f680632d9c14482f904da18ac54b829f113225ac1258b0f10c221ac70281b10f421fdc40b84b105aa0e5410b821f179211741c581d6805701440068167063e09b431580011c42253c17c82890a120d2c5878ac1024e064401d8042804f334429b8b1880371444368401780da00ba005c5970d5d001617d829505e20b8a000c001071201bc00d802b072e00140188061004e273402882ed0c6a34f44e18039098e005c003800b037e17341bd8067008e248a033c35d0a3611ac04b8473027613ea005c389072e18f41b685e70b06002c13184fd0a3610b4367892310d200b43f385db0cf500e6000838900a218d40e489cd01a203d41cb8067037e17340e9813106f209741b983c90071019e1c4836d04fe09f400380670a4216146df839f0d4a1ffc249406793360e5c31e84570b0a13f428d86cf124621846bc802c804f00c400280f500560004037801b00060e241cf86a506ba0d2449180510c6a009c4e1851700ca1b3c4cd886709762a342548017074a32c400340278966148401340658152145c1c38cea80c30da41b381bf026100c601580010712072c1798368802f09fc0de400580560004037801b03920e2446d81d106d2175402886350062))) (q (q (ReplayFast.packedGroup 6 0x292412c82e08047003c00682ed05ee173c02681910b9a159c0a482290952049c3528d42803f1b6c36c852d0c7a139200ec0a90a2e0004002875f10da1dac43087a110ce0c3c0cf808100a60e44014871e8027074410640119c0a0012004c9c300020014005875f10d6205c43387ef10da1cbc3158071000e0fbc00482af11b5002e000800f001a00440e1800a80230014000800f001a002c00882f301862bdc162811b01ba0c42008c00b000a0004007800d0c560bcc0c48db1042a232400880850622004c4dd8ce1003707641624013801e1424125886110da219c43587f70fde205c74d8c2119d2338c0098a530f4203345a2830f0512005e298819680272b0c1624011800a0004321801113763024681401197f20012005c001001e00c4006400790ce2a3467c8005800e002c002801702ea00744e180110aa205d4000827f07fe1ffc03e8013019215cc07b401382ea1ffc1da849304a201141a140118036002c18b859900221774009800102ea00744e18313060a005c31a8005039201d403c894f1c96077a00ec00b062e004431a80650035002e00b8175003a002c4e1401d800a113400b8551002203d40ba80010c6a006c28b81350d9e12ec2f5886101f2294c0e481bd028a14b403c863d0586253a00dc005002e15440cd4011802e05d446d800503a205d4008801d13850046002801b062e0b3c179817503a218d41c38517003e00444e6401f9d2612fc76a811e803703fc0aa80d6802f00040ba81c480231174467400b800a1544000844d028a035c0aa84c702b6182c21385810e2e06fc05783b2800b001c000800b159221b43b5886114a61e8400283071aba14440d1817506260c1400783310392006c4e1807505da253c18785bf0022014c0f3814f014e005c38d8599011a104200dc00100162b24435881710ce1fbc436876b10c2294c4348511000a0c1c0d1863506260c140548cb300ca0acc53a8ced1842016c00f82ff0d3600fc01e84410b661f843ef87190a0608740da401786260c144a7828901f9002e000800f06620bcc0ba81ea800b001c0ba81c9000a000428886cd10c2294c0ba800f0662002c7498017138601d401283b5111e0bb40c38ea50802253a00bc1750002003c19880050a221b344308a53001601c41578073062d002e000863502ea002c4e1807505da253c53f8a77139a14b425c8ed6801700040ba8071155e27341ca899b006e20c47498e84800b05d4000800f00460cc2000c05100160014000802b000e18ac00d8017005a0d7c4c288b50392236c2888319034634e4430886d10ce21ac4cd878f0f421cbc3f78a8d102e0fbc00489c300ea10ac2b68da305da14b44a78055139a03444f2853700320c2c4bd859b04e619c42d5402d8c5610a44c288b50392236c2888319034634e4430886d10ce21ac4cd878f0f421cbc3f7881707de00244e18075085615b46d182ed0a5a253c02a89cd01a2279429b801905ee0c2c1cb897b0c7a166c1394019851200cc15d40099a72266c0d18511015232cc53c80191bde120c22d842d139a14b41c083a508fa00241e940178002002c0158007003618ac002834501ea00b4168879f006a0d7c45a81c90a220c64017886913861f9c06083b5004a0b744cd80bb002e12e421b81cd04ce367c4e685370a4900d607a8005068a0004005802b000e00b4168879f10061e7400d862b0852012c45a81c9129e0c64017828910c221a44e187a10fce0304012899b0176005c21b81cd1a02099c1868bf30ca500b600d802b000e18ac002800b000200b41af8985116a0724288831910ce21a454687e7005e270c06083b5004a0b744cd80bb002e12e421b8101039a099c4e68d9f03ea3092017c0010632219c3f780050092002c00a80351336253c157803705f60c94176829505ca125c22e887102e62ea401780a106f202f2016c01b0056001c315800500160004214804b116a07244a7831910c221a43c787a10fce00d44e180c1004a266c05d8017086e34040e682630c7a00e4016836d045a09841bf403985120bdc091803302660ae201ac001063221ac40b88670fde21843fb87a10512144445a8985001600544cd82af08ba10ac28a885101aa0c2c059401b800a006c1af803185e607aa015c005001600040ba836106ca0ffc13f8691081e056c08a863b00f60ebc1e580570aa601dc4184027809224aa012c03707de2a4c1ac86e906ee0172005c00b0049006e179801b04fa0ddc09181b706d1002e00283610016253c1928178801705d400080050b32002c335830703920d8413f801b0062270c28886350d9e21ac40b8867151a009c000800506c209fc00d81a302ea000c2fa802b06e6038401a812300c60db40bf817d016100c628881a30c6a1b3c436876b0b7e21ac40b88670fde21843358313060a02a4032834d1c3a0acc17f8ce7062e0e4401e802b0442020431e86090616167a015c27f06c217d408b8697024610b45ac8396804f36d44cd401b85e60d9c1b781c70245002e00080050016006c012ce05000d006e3358195014a0c5a005c00b000e18ac000800500362e0418c400b8002001401b804904fe0d842fa800b006203840dd83730d22103c1cb84e102b618ec2a9834900ee0b2200dc01b00470bcc521401b86be2baa005c27f06c217d4018836c8013031c0854005801a) (ReplayFast.packedGroup 4 0x129c074847707b9002e002862b0002092c435881710ce1fbc4308a53000625ac44c8009001e003400384b100b6002c4658ce9184200444a782ed1c4202846b38ba905fe043c1c88d571402004c34d86088027086410e85b4802300143158001049621ac40b8ce910c2294c3d08b45051200741878016801701c41ca4009800a00040048003133619ac05d88b5001e003431581c900ea00c417686cb129e2184433830f05121e845298a8d0696079c657812b025a16947184009800a000c4cd8a591385000e00180090022046a004c0010006003c00681c300060004007800d0022090c002800b0ebe21ac40b88670fde21b43b5872f10c20eb43158511010a36c410a823702f600244688d5d137500263fb8ea30a2210ac529829919663a6c0d180a905661a6c22f89e7022600fc6ab8a0108460864304400380060004002800b0ebe21b43c3886114a61e843c788b5130a003c006862b03920024263801107de01d400982ed11b6253c1878053003e27340688277003100260e48003000200143af800f001a18ac003807505da253c5a28a7f0a5a01544e640038016270c28b8001000a1d7c436876b10c2294c45a8985001e00340e48003001200441f7801311b602a469e89cd09760e94010801d129e0bb400f82f700460ddc2a6847f09ca)) (q (ReplayFast.packedGroup 3 0xe9c00585e1086e171c33b83fd0c7a31741ed400b801e003419488cb132606cc6ae80e6800f0024000800f001a000c002800b0bc210dc00a80071256009c00884b107e61374074883480230014000862b0c863402003c005001600544508971086e1784000800f0c56001c00888d107461444280850d00362d145c58d010a7209bc6ab40118012000400384b1000a002c00a8a65098a3a9453f82be800f001400580150002003c00380dd0632006a005c00500020024007800d000618ac4c8829f04962184433886b0fee282c52987ef102e002c49280490526232c0628ce305ee0c9c4c98c2f09620ff41f981fd08c2) (q (ReplayFast.packedGroup 2 0x3c0068005000615041154003800a0004004800f001a000c315800706521d2c430886910d6282c52987e7102e002c00884370b8e10a425883fd096e390405c88c1030a0c42008c001124a0a4c06282f715de30bc2c88992801700140008009001e0034003874b10d21f9c4338a8d0652000c31582a500d6) (ReplayFast.packedGroup 0 0x2880090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2226918 : (runProg 6 (evenMask 217) (s2226918,get4 s2226918 0) p2226918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h30 h44 h50 h58 h59 h60 h61 h62 h64 h82 h84 h90 h92 h122 h123
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u84 (R u82 Z892 82) 84) 90)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2226918 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3724,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z969 u81 81),(R u37 Z1909 37),(R u37 Z2710 37)⟩,⟨⟨(R u71 Z369 71),Z3897,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1227 84),(R Z2142 u58 58),(R Z2885 u64 64)⟩,⟨⟨Z554,(R Z4001 u86 86),Z554,Z554⟩,Z1558,(R u62 Z2332 62),Z3299⟩,⟨⟨(R u71 Z739 71),Z4095,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1712,Z2474,Z3527⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3780,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1034,(R u37 (R u7 Z1973 7) 37),Z2757⟩,⟨⟨Z440,Z3921,Z440,Z440⟩,(R u90 (R u82 Z1331 82) 90),(R (R Z2195 u44 44) u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z596 u92 92),Z4036,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1581,Z2366,Z3327⟩,⟨⟨Z770,Z4115,Z770,Z770⟩,Z1788,(R u57 Z2503 57),Z3589⟩⟩,⟨⟨⟨Z267,Z3826,Z267,Z267⟩,(R u7 Z1139 7),Z2034,Z2808⟩,⟨⟨(R u90 Z482 90),Z3943,(R u90 Z482 90),(R u90 Z482 90)⟩,(R (R Z1389 u92 92) u123 123),Z2257,(R u121 Z3144 121)⟩,⟨⟨(R Z651 u69 69),Z4054,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1603,Z2404,Z3386⟩,⟨⟨Z795,Z4136,Z795,Z795⟩,(R Z1842 u44 44),(R Z2619 u59 59),Z3645⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3873,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1177,(R u57 Z2074 57),Z2847⟩,⟨⟨Z525,Z3963,Z525,Z525⟩,Z1494,Z2273,Z3240⟩,⟨⟨Z701,Z4072,Z701,Z701⟩,Z1648,Z2450,Z3443⟩,⟨⟨(R u1 Z823 1),Z4164,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u37 Z1880 37),(R u50 Z2659 50),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3754,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u84 Z1003 84),Z1931,(R Z2722 u61 61)⟩,⟨⟨(R u1 Z389 1),Z3905,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1248 57),Z2154,Z2896⟩,⟨⟨Z567,(R Z4005 u86 86),Z567,Z567⟩,Z1563,(R u62 Z2341 62),Z3309⟩,⟨⟨(R u71 Z746 71),Z4101,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u50 Z1728 50),Z2481,Z3545⟩⟩,⟨⟨⟨Z152,Z3786,Z152,Z152⟩,Z1064,(R u101 (R u71 Z1999 71) 101),(R u62 (R u50 Z2764 50) 62)⟩,⟨⟨Z453,Z3925,Z453,Z453⟩,Z1347,(R Z2217 u123 123),(R u121 Z2942 121)⟩,⟨⟨Z602,Z4040,Z602,Z602⟩,Z1585,(R Z2379 u126 126),Z3333⟩,⟨⟨Z774,Z4119,Z774,Z774⟩,Z1814,(R (R u50 Z2562 50) u58 58),Z3610⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z3830,(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,(R u7 Z1146 7),Z2051,Z2817⟩,⟨⟨Z496,Z3947,Z496,Z496⟩,(R Z1393 u123 123),Z2261,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R Z675 u30 30),Z4058,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1612,Z2411,Z3410⟩,⟨⟨Z799,Z4142,Z799,Z799⟩,Z1855,Z2632,Z3653⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3877,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1191,(R u121 Z2093 121),Z2858⟩,⟨⟨Z535,Z3967,Z535,Z535⟩,Z1498,(R u37 Z2281 37),Z3247⟩,⟨⟨(R u7 Z710 7),Z4078,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1655 u92 92),(R Z2459 u64 64),Z3455⟩,⟨(R u1 Z830 1),(R u101 Z1890 101),(R u84 Z2680 84),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3759,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1936 101),(R u101 Z2736 101)⟩,⟨⟨(R u1 Z402 1),Z3909,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u57 Z1254 57),(R Z2167 u122 122),Z2907⟩,⟨⟨(R Z571 u44 44),(R Z4009 u86 86),(R Z571 u44 44),(R Z571 u44 44)⟩,Z1568,(R u62 Z2345 62),(R Z3316 u126 126)⟩,⟨⟨Z758,Z4105,Z758,Z758⟩,(R u50 Z1732 50),Z2485,Z3574⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3795,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1080,Z2023,Z2769⟩,⟨⟨(R Z465 u26 26),Z3931,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1358,(R Z2222 u123 123),Z3095⟩,⟨⟨(R Z625 u5 5),Z4045,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1590,Z2385,Z3351⟩,⟨⟨Z778,Z4125,Z778,Z778⟩,Z1822,(R (R u50 (R Z2567 u18 18) 50) u58 58),Z3615⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3835,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1163 71),Z2056,Z2831⟩,⟨⟨Z503,Z3951,Z503,Z503⟩,(R (R (R Z1420 u20 20) u26 26) u60 60),Z2265,(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z681,Z4064,Z681,Z681⟩,(R (R Z1628 u30 30) u64 64),Z2420,Z3425⟩,⟨⟨Z803,Z4148,Z803,Z803⟩,Z1866,(R Z2642 u123 123),Z3660⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3881,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1202,(R u121 Z2106 121),Z2865⟩,⟨⟨Z544,Z3971,Z544,Z544⟩,(R u90 Z1532 90),(R u37 Z2294 37),(R Z3259 u123 123)⟩,⟨⟨(R u7 Z719 7),Z4085,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u37 (R u1 Z1666 1) 37),Z2463,Z3469⟩,⟨Z932,(R u101 Z1898 101),Z2690,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3763,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1027,(R u101 Z1940 101),(R u101 Z2745 101)⟩,⟨⟨(R u65 Z424 65),Z3915,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1274 121),(R (R Z2191 u44 44) u59 59),Z2911⟩,⟨⟨Z581,(R (R Z4014 u60 60) u86 86),Z581,Z581⟩,Z1577,(R u62 Z2349 62),Z3322⟩,⟨⟨Z764,Z4110,Z764,Z764⟩,(R (R Z1763 u66 66) u114 114),(R u57 (R u50 Z2490 50) 57),Z3579⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3822,(R Z189 u66 66),(R Z189 u66 66)⟩,(R (R Z1102 u18 18) u30 30),Z2029,(R u62 Z2773 62)⟩,⟨⟨(R u90 Z472 90),Z3937,(R u90 Z472 90),(R u90 Z472 90)⟩,(R Z1366 u59 59),Z2253,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z641,Z4050,Z641,Z641⟩,Z1595,Z2392,Z3373⟩,⟨⟨Z788,Z4131,Z788,Z788⟩,Z1831,Z2613,Z3619⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3854,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1171 71),Z2061,Z2837⟩,⟨⟨Z519,Z3956,Z519,Z519⟩,(R (R Z1471 u30 30) u61 61),Z2269,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z696,Z4068,Z696,Z696⟩,(R (R Z1632 u30 30) u64 64),Z2435,Z3434⟩,⟨⟨Z807,Z4158,Z807,Z807⟩,Z1870,Z2647,Z3666⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3885,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u84 Z1215 84),Z2126,(R Z2881 u64 64)⟩,⟨⟨Z548,Z3976,Z548,Z548⟩,Z1554,(R u101 Z2317 101),Z3295⟩,⟨⟨(R u7 Z725 7),Z4089,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u101 (R u65 Z1692 65) 101),Z2470,Z3501⟩,⟨(R u84 Z948 84),Z1905,(R Z2694 u114 114),Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 (R u82 Z997 82) 84),(R u37 Z1910 37),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z370 71),Z3898,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1228,(R (R Z2143 u44 44) u58 58),Z2890⟩,⟨⟨Z558,(R Z4002 u86 86),Z558,Z558⟩,Z1559,Z2333,Z3300⟩,⟨⟨(R u71 Z740 71),Z4096,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1723,Z2476,Z3528⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3782,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1038,(R u37 (R u7 Z1974 7) 37),(R u62 (R u50 Z2758 50) 62)⟩,⟨⟨Z441,Z3922,Z441,Z441⟩,(R (R (R u90 Z1337 90) u92 92) u122 122),(R Z2196 u59 59),(R u121 Z2939 121)⟩,⟨⟨(R Z597 u92 92),Z4037,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1582,Z2368,Z3328⟩,⟨⟨Z771,Z4116,Z771,Z771⟩,Z1791,(R u57 Z2506 57),Z3591⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3827,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1141 7),Z2035,Z2811⟩,⟨⟨(R u90 Z485 90),Z3944,(R u90 Z485 90),(R u90 Z485 90)⟩,(R (R Z1390 u92 92) u123 123),Z2258,(R u121 Z3149 121)⟩,⟨⟨Z652,Z4055,Z652,Z652⟩,Z1605,Z2406,Z3388⟩,⟨⟨Z796,(R Z4137 u60 60),Z796,Z796⟩,(R Z1843 u44 44),(R Z2620 u59 59),Z3647⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3874,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1182,(R u57 Z2076 57),Z2850⟩,⟨⟨Z526,Z3964,Z526,Z526⟩,Z1495,Z2274,Z3241⟩,⟨⟨Z703,Z4074,Z703,Z703⟩,Z1652,(R (R Z2456 u44 44) u64 64),Z3445⟩,⟨⟨(R u1 Z825 1),(R Z4166 u60 60),(R u1 Z825 1),(R u1 Z825 1)⟩,(R u37 Z1885 37),(R (R Z2672 u20 20) u60 60),Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 (R u82 Z1008 82) 84),(R u101 Z1932 101),(R u101 Z2729 101)⟩,⟨⟨(R u1 Z392 1),Z3906,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1250 57),Z2161,Z2901⟩,⟨⟨(R Z568 u44 44),(R Z4006 u86 86),(R Z568 u44 44),(R Z568 u44 44)⟩,Z1564,Z2342,Z3310⟩,⟨⟨(R u71 Z748 71),Z4102,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u50 Z1729 50),Z2482,Z3548⟩⟩,⟨⟨⟨Z156,Z3787,Z156,Z156⟩,(R (R (R Z1072 u69 69) u81 81) u86 86),(R u101 (R u71 Z2000 71) 101),(R u50 Z2766 50)⟩,⟨⟨Z455,Z3926,Z455,Z455⟩,Z1349,(R Z2219 u123 123),(R u121 Z2943 121)⟩,⟨⟨Z605,Z4041,Z605,Z605⟩,Z1586,(R Z2380 u126 126),Z3337⟩,⟨⟨Z775,Z4122,Z775,Z775⟩,Z1817,(R (R u50 (R Z2563 u18 18) 50) u58 58),Z3612⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3831,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1148 7),Z2052,Z2824⟩,⟨⟨Z497,Z3948,Z497,Z497⟩,Z1400,Z2262,(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R Z676 u30 30),Z4060,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1614,Z2414,Z3413⟩,⟨⟨Z800,Z4143,Z800,Z800⟩,Z1858,Z2636,Z3654⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3878,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1196,(R u121 Z2096 121),Z2859⟩,⟨⟨Z538,Z3968,Z538,Z538⟩,Z1499,(R u37 Z2285 37),Z3251⟩,⟨⟨(R u7 Z713 7),Z4079,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1656,(R (R Z2460 u44 44) u64 64),Z3458⟩,⟨(R Z833 u18 18),(R u101 Z1891 101),Z2681,Z3707⟩⟩⟩,⟨⟨⟨⟨(R Z61 u18 18),Z3760,(R Z61 u18 18),(R Z61 u18 18)⟩,Z1023,(R u101 Z1937 101),(R u101 Z2738 101)⟩,⟨⟨Z410,Z3910,Z410,Z410⟩,(R u121 (R u90 Z1265 90) 121),(R Z2168 u122 122),Z2908⟩,⟨⟨(R Z572 u44 44),(R Z4010 u86 86),(R Z572 u44 44),(R Z572 u44 44)⟩,Z1569,(R u62 Z2346 62),Z3318⟩,⟨⟨Z759,Z4106,Z759,Z759⟩,Z1734,Z2486,Z3575⟩⟩,⟨⟨⟨Z185,Z3801,Z185,Z185⟩,Z1092,Z2025,(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨Z467,Z3932,Z467,Z467⟩,(R Z1363 u59 59),Z2250,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z626,Z4046,Z626,Z626⟩,Z1591,Z2386,Z3353⟩,⟨⟨Z780,(R Z4126 u60 60),Z780,Z780⟩,Z1824,Z2594,Z3616⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3837,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1165 71),Z2057,Z2832⟩,⟨⟨Z509,Z3952,Z509,Z509⟩,Z1447,Z2266,Z3211⟩,⟨⟨Z686,Z4065,Z686,Z686⟩,(R (R Z1629 u30 30) u64 64),Z2430,Z3427⟩,⟨⟨Z804,Z4149,Z804,Z804⟩,Z1867,(R Z2644 u123 123),Z3661⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3882,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1205 u20 20),(R u121 Z2109 121),Z2869⟩,⟨⟨Z545,Z3972,Z545,Z545⟩,(R u90 Z1538 90),(R Z2299 u61 61),(R Z3260 u123 123)⟩,⟨⟨(R u7 Z720 7),Z4086,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u37 (R u1 Z1672 1) 37),Z2465,Z3477⟩,⟨Z935,(R u101 Z1899 101),(R u84 Z2691 84),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3775,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1028,(R u101 Z1941 101),Z2748⟩,⟨⟨(R u65 Z427 65),Z3916,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 Z1277 121),(R Z2192 u44 44),(R u57 Z2926 57)⟩,⟨⟨Z583,(R Z4016 u86 86),Z583,Z583⟩,Z1578,Z2356,Z3323⟩,⟨⟨Z765,(R Z4111 u60 60),Z765,Z765⟩,Z1765,(R u57 (R u50 Z2493 50) 57),Z3582⟩⟩,⟨⟨⟨Z247,Z3823,Z247,Z247⟩,(R u7 Z1132 7),Z2030,(R (R (R Z2804 u86 86) u114 114) u126 126)⟩,⟨⟨(R u90 Z476 90),Z3938,(R u90 Z476 90),(R u90 Z476 90)⟩,(R Z1367 u59 59),Z2254,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R Z646 u69 69),Z4051,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1597,Z2394,Z3382⟩,⟨⟨Z790,Z4132,Z790,Z790⟩,Z1834,(R Z2615 u59 59),Z3620⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3861,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1172 71),Z2064,Z2839⟩,⟨⟨Z520,(R Z3957 u60 60),Z520,Z520⟩,(R (R Z1472 u30 30) u61 61),Z2270,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z698,Z4069,Z698,Z698⟩,Z1635,Z2437,Z3436⟩,⟨⟨Z808,(R Z4159 u60 60),Z808,Z808⟩,(R u37 Z1873 37),(R u50 Z2648 50),Z3670⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3886,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1217,(R (R Z2138 u44 44) u58 58),Z2882⟩,⟨⟨Z549,(R Z3977 u60 60),Z549,Z549⟩,Z1555,Z2325,Z3296⟩,⟨⟨Z728,Z4090,Z728,Z728⟩,(R u101 (R u65 Z1698 65) 101),Z2471,Z3506⟩,⟨(R u84 Z950 84),(R u37 Z1906 37),Z2700,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3739,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 (R u82 Z999 82) 84),(R u37 Z1912 37),(R u37 Z2716 37)⟩,⟨⟨Z386,(R Z3901 u86 86),Z386,Z386⟩,(R Z1232 u86 86),Z2144,Z2893⟩,⟨⟨Z560,(R Z4003 u86 86),Z560,Z560⟩,Z1560,(R u62 Z2335 62),Z3307⟩,⟨⟨(R u71 Z742 71),(R Z4097 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u50 Z1724 50),Z2477,Z3531⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3783,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1041,(R u101 (R u71 Z1988 71) 101),(R u50 Z2760 50)⟩,⟨⟨Z444,Z3923,Z444,Z444⟩,Z1341,Z2203,(R u121 Z2940 121)⟩,⟨⟨(R Z598 u92 92),Z4038,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1583,Z2370,Z3331⟩,⟨⟨Z772,Z4117,Z772,Z772⟩,Z1799,(R u121 Z2525 121),Z3593⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3828,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1143 7),Z2048,Z2813⟩,⟨⟨(R Z488 u66 66),Z3945,(R Z488 u66 66),(R Z488 u66 66)⟩,(R (R Z1391 u92 92) u123 123),Z2259,(R u121 Z3150 121)⟩,⟨⟨Z653,Z4056,Z653,Z653⟩,Z1606,Z2407,Z3390⟩,⟨⟨Z797,Z4139,Z797,Z797⟩,(R Z1844 u44 44),Z2627,Z3651⟩⟩,⟨⟨⟨Z334,Z3875,Z334,Z334⟩,Z1184,(R u57 Z2080 57),Z2855⟩,⟨⟨Z529,Z3965,Z529,Z529⟩,Z1496,Z2275,Z3245⟩,⟨⟨Z705,Z4075,Z705,Z705⟩,(R Z1653 u92 92),(R Z2457 u44 44),Z3446⟩,⟨(R u1 Z827 1),(R u37 (R Z1888 u5 5) 37),Z2678,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3757,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u84 (R u82 Z1009 82) 84),(R u101 Z1933 101),(R u101 Z2732 101)⟩,⟨⟨(R u1 Z396 1),Z3907,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u57 Z1251 57),(R Z2164 u122 122),Z2905⟩,⟨⟨(R Z569 u44 44),(R Z4007 u86 86),(R Z569 u44 44),(R Z569 u44 44)⟩,Z1565,(R u62 Z2343 62),(R Z3313 u126 126)⟩,⟨⟨(R u71 Z749 71),Z4103,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1730,Z2483,Z3550⟩⟩,⟨⟨⟨Z159,Z3789,Z159,Z159⟩,(R (R (R Z1074 u69 69) u81 81) u86 86),Z2011,(R u62 Z2767 62)⟩,⟨⟨Z458,Z3929,Z458,Z458⟩,Z1352,(R Z2220 u123 123),(R u121 Z2944 121)⟩,⟨⟨Z609,Z4042,Z609,Z609⟩,Z1588,Z2382,Z3338⟩,⟨⟨Z776,Z4123,Z776,Z776⟩,Z1818,(R (R u50 (R Z2565 u18 18) 50) u58 58),Z3613⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3832,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1149 7),Z2054,Z2829⟩,⟨⟨Z499,Z3949,Z499,Z499⟩,(R (R (R Z1416 u20 20) u26 26) u60 60),Z2263,(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R Z677 u30 30),Z4061,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1623,Z2415,Z3415⟩,⟨⟨Z801,(R Z4144 u60 60),Z801,Z801⟩,Z1859,Z2639,Z3656⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3879,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1197,(R u121 Z2100 121),Z2862⟩,⟨⟨Z540,Z3969,Z540,Z540⟩,(R u90 Z1527 90),(R u37 Z2287 37),Z3252⟩,⟨⟨(R u7 Z714 7),Z4080,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1657 u92 92),(R (R Z2461 u44 44) u64 64),Z3463⟩,⟨Z917,(R u101 Z1892 101),(R u84 Z2682 84),Z3708⟩⟩⟩,⟨⟨⟨⟨Z88,Z3761,Z88,Z88⟩,Z1024,(R u101 Z1938 101),(R u101 Z2740 101)⟩,⟨⟨(R u65 Z415 65),Z3913,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 (R u90 Z1268 90) 121),(R Z2169 u122 122),Z2909⟩,⟨⟨Z573,(R Z4012 u86 86),Z573,Z573⟩,Z1571,Z2347,Z3319⟩,⟨⟨Z761,Z4107,Z761,Z761⟩,Z1749,Z2487,Z3577⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3806,(R u84 Z186 84),(R u84 Z186 84)⟩,(R (R Z1098 u18 18) u30 30),Z2026,(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨(R u90 Z469 90),(R Z3933 u60 60),(R u90 Z469 90),(R u90 Z469 90)⟩,(R Z1364 u59 59),Z2251,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z628,(R Z4047 u60 60),Z628,Z628⟩,Z1592,Z2388,Z3359⟩,⟨⟨Z785,(R Z4127 u60 60),Z785,Z785⟩,Z1825,Z2601,Z3617⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3840,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1167 71),Z2058,Z2833⟩,⟨⟨Z512,Z3953,Z512,Z512⟩,(R (R Z1469 u30 30) u61 61),Z2267,Z3231⟩,⟨⟨Z688,Z4066,Z688,Z688⟩,(R (R Z1630 u30 30) u64 64),Z2432,Z3432⟩,⟨⟨Z805,(R Z4150 u60 60),Z805,Z805⟩,Z1868,(R Z2645 u123 123),Z3663⟩⟩,⟨⟨⟨(R u71 Z361 71),Z3883,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1207 u20 20),Z2117,Z2875⟩,⟨⟨Z546,Z3973,Z546,Z546⟩,(R (R Z1550 u86 86) u126 126),(R u101 Z2304 101),(R Z3262 u123 123)⟩,⟨⟨(R u7 Z722 7),Z4087,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u37 (R u1 Z1677 1) 37),Z2466,Z3479⟩,⟨(R Z938 u20 20),(R u101 Z1901 101),(R u84 Z2692 84),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3776,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1030,(R u37 (R u7 Z1962 7) 37),Z2753⟩,⟨⟨(R u65 Z428 65),Z3919,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u121 Z1280 121),(R (R Z2193 u44 44) u59 59),(R u57 Z2927 57)⟩,⟨⟨(R Z593 u92 92),Z4034,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1579,Z2359,Z3324⟩,⟨⟨Z768,Z4113,Z768,Z768⟩,Z1773,(R u57 (R u50 Z2497 50) 57),Z3583⟩⟩,⟨⟨⟨Z261,Z3824,Z261,Z261⟩,(R u7 Z1135 7),Z2031,Z2806⟩,⟨⟨(R u90 Z478 90),Z3939,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1384,Z2255,(R u121 Z3142 121)⟩,⟨⟨(R Z647 u69 69),Z4052,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1598,Z2395,Z3384⟩,⟨⟨Z791,Z4133,Z791,Z791⟩,Z1837,(R Z2616 u59 59),Z3635⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3866,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1174 71),(R u57 Z2067 57),Z2841⟩,⟨⟨Z522,Z3959,Z522,Z522⟩,(R Z1473 u61 61),Z2271,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z699,Z4070,Z699,Z699⟩,Z1636,Z2439,Z3437⟩,⟨⟨Z809,Z4161,Z809,Z809⟩,(R u37 Z1875 37),(R u50 Z2650 50),Z3675⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3895,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u84 Z1225 84),(R (R Z2140 u44 44) u58 58),(R Z2883 u64 64)⟩,⟨⟨Z551,Z3979,Z551,Z551⟩,Z1556,Z2329,Z3297⟩,⟨⟨(R u71 Z733 71),Z4093,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u101 (R u65 Z1703 65) 101),Z2472,Z3521⟩,⟨(R u84 Z952 84),(R u37 Z1907 37),(R u37 Z2703 37),Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3752,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,(R u84 (R u82 Z1000 82) 84),(R u37 Z1913 37),(R u37 Z2719 37)⟩,⟨⟨Z387,(R Z3902 u86 86),Z387,Z387⟩,Z1235,Z2152,Z2894⟩,⟨⟨Z563,(R Z4004 u86 86),Z563,Z563⟩,Z1562,Z2340,Z3308⟩,⟨⟨(R u71 Z745 71),(R Z4098 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u50 Z1726 50),Z2479,Z3534⟩⟩,⟨⟨⟨Z141,Z3784,Z141,Z141⟩,(R Z1046 u5 5),(R u101 (R u71 Z1997 71) 101),(R u62 Z2762 62)⟩,⟨⟨Z451,Z3924,Z451,Z451⟩,Z1346,Z2205,(R u121 Z2941 121)⟩,⟨⟨Z599,Z4039,Z599,Z599⟩,Z1584,Z2373,Z3332⟩,⟨⟨Z773,Z4118,Z773,Z773⟩,Z1813,(R (R Z2537 u81 81) u114 114),Z3596⟩⟩,⟨⟨⟨Z288,Z3829,Z288,Z288⟩,(R u7 Z1145 7),Z2050,Z2815⟩,⟨⟨Z493,Z3946,Z493,Z493⟩,(R (R Z1392 u92 92) u123 123),Z2260,(R Z3155 u126 126)⟩,⟨⟨Z659,Z4057,Z659,Z659⟩,Z1611,Z2408,Z3401⟩,⟨⟨Z798,Z4140,Z798,Z798⟩,Z1853,Z2630,Z3652⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3876,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1186,Z2086,Z2856⟩,⟨⟨Z531,Z3966,Z531,Z531⟩,Z1497,(R u37 Z2278 37),Z3246⟩,⟨⟨(R u7 Z707 7),(R Z4076 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1654 u92 92),(R (R Z2458 u44 44) u64 64),Z3449⟩,⟨(R u1 Z828 1),(R u101 Z1889 101),Z2679,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3758,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 (R u82 Z1012 82) 84),(R u101 Z1934 101),(R u101 Z2734 101)⟩,⟨⟨(R u1 Z398 1),Z3908,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1253 57),(R Z2166 u122 122),Z2906⟩,⟨⟨(R Z570 u44 44),(R Z4008 u86 86),(R Z570 u44 44),(R Z570 u44 44)⟩,Z1566,Z2344,(R Z3314 u126 126)⟩,⟨⟨(R u71 Z751 71),Z4104,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u50 Z1731 50),Z2484,Z3572⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3791,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1079,Z2022,(R u62 Z2768 62)⟩,⟨⟨(R Z461 u26 26),Z3930,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1355,(R Z2221 u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z621 u5 5),Z4043,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1589,Z2383,Z3339⟩,⟨⟨Z777,Z4124,Z777,Z777⟩,Z1819,(R (R u50 (R Z2566 u18 18) 50) u58 58),Z3614⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3833,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1158 71),Z2055,Z2830⟩,⟨⟨Z500,Z3950,Z500,Z500⟩,(R (R (R Z1418 u20 20) u26 26) u60 60),Z2264,(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62)⟩,⟨⟨(R Z678 u30 30),(R Z4062 u60 60),(R Z678 u30 30),(R Z678 u30 30)⟩,(R Z1627 u30 30),Z2418,Z3417⟩,⟨⟨Z802,Z4146,Z802,Z802⟩,Z1865,(R Z2641 u123 123),Z3658⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3880,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1198,(R u121 Z2102 121),Z2863⟩,⟨⟨Z541,Z3970,Z541,Z541⟩,Z1529,(R u37 Z2291 37),(R Z3258 u123 123)⟩,⟨⟨(R u7 Z716 7),Z4084,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1658 u92 92),Z2462,Z3467⟩,⟨Z928,(R u101 Z1896 101),(R u84 Z2683 84),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3762,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1025,(R u101 Z1939 101),(R u101 Z2742 101)⟩,⟨⟨(R u65 Z418 65),Z3914,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 (R u90 Z1271 90) 121),Z2170,Z2910⟩,⟨⟨Z579,(R Z4013 u86 86),Z579,Z579⟩,Z1572,(R u62 Z2348 62),Z3321⟩,⟨⟨Z762,Z4109,Z762,Z762⟩,(R (R Z1761 u66 66) u114 114),Z2488,Z3578⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3820,(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R Z1101 u18 18) u30 30),Z2028,(R u50 Z2772 50)⟩,⟨⟨Z470,(R Z3934 u60 60),Z470,Z470⟩,(R Z1365 u59 59),Z2252,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z631,Z4049,Z631,Z631⟩,Z1594,Z2389,Z3372⟩,⟨⟨Z787,Z4130,Z787,Z787⟩,Z1830,Z2607,Z3618⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3841,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1169 71),Z2060,Z2834⟩,⟨⟨Z515,Z3955,Z515,Z515⟩,(R (R Z1470 u30 30) u61 61),Z2268,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z694,Z4067,Z694,Z694⟩,(R Z1631 u64 64),Z2434,Z3433⟩,⟨⟨Z806,Z4152,Z806,Z806⟩,Z1869,(R Z2646 u123 123),Z3665⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3884,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u84 Z1213 84),Z2124,(R Z2880 u64 64)⟩,⟨⟨Z547,Z3975,Z547,Z547⟩,Z1553,(R u101 Z2316 101),(R Z3263 u123 123)⟩,⟨⟨(R u7 Z723 7),Z4088,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u37 (R u1 Z1678 1) 37),Z2468,Z3483⟩,⟨(R Z940 u20 20),(R u101 (R Z1904 u69 69) 101),(R u84 Z2693 84),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3778,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1032,(R u37 (R u7 Z1971 7) 37),(R u62 Z2755 62)⟩,⟨⟨Z436,Z3920,Z436,Z436⟩,(R u90 (R u82 Z1319 82) 90),(R (R Z2194 u44 44) u59 59),(R u57 Z2928 57)⟩,⟨⟨(R Z595 u92 92),Z4035,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1580,Z2362,Z3325⟩,⟨⟨Z769,Z4114,Z769,Z769⟩,Z1787,(R u57 Z2499 57),Z3585⟩⟩,⟨⟨⟨Z264,Z3825,Z264,Z264⟩,(R u7 Z1137 7),Z2033,Z2807⟩,⟨⟨Z479,(R Z3941 u86 86),Z479,Z479⟩,(R Z1388 u92 92),Z2256,(R u121 Z3143 121)⟩,⟨⟨(R Z649 u69 69),Z4053,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1600,Z2401,Z3385⟩,⟨⟨Z794,Z4135,Z794,Z794⟩,(R Z1839 u44 44),(R Z2618 u59 59),Z3644⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3868,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1175 71),(R u57 Z2070 57),Z2843⟩,⟨⟨Z523,(R Z3961 u86 86),Z523,Z523⟩,Z1477,Z2272,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z700,Z4071,Z700,Z700⟩,Z1642,Z2444,Z3439⟩,⟨⟨Z810,(R Z4162 u60 60),Z810,Z810⟩,(R u37 Z1879 37),Z2653,Z3689⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3896,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u84 Z1226 84),(R (R Z2141 u44 44) u58 58),(R Z2884 u64 64)⟩,⟨⟨Z552,(R Z4000 u86 86),Z552,Z552⟩,Z1557,Z2330,Z3298⟩,⟨⟨(R u71 Z736 71),Z4094,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u101 (R u65 Z1704 65) 101),Z2473,Z3525⟩,⟨Z961,(R u37 Z1908 37),(R u37 Z2706 37),Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2226918 ok2226918)
