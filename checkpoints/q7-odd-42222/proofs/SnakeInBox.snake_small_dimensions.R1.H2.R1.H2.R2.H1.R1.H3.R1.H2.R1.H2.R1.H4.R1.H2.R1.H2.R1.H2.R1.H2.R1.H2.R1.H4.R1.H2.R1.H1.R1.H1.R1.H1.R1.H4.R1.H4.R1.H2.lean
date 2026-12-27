import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15301640199) (lf 155653) (lf 155653)) (lf 468400752277372964) (lf 1679555) (lf 130307497500845)) (node (node (lf 5435957261) (lf 13087637548) (lf 5435957261) (lf 5435957261)) (lf 62126769446953) (lf 1761367) (lf 8523833451)) (node (node (lf 119307280507029) (lf 15301640259) (lf 119307280507029) (lf 119307280507029)) (lf 4501284809600976371738) (lf 1826911) (lf 3293443)) (node (lf 87046201075363972919820304) (lf 12953575609) (lf 130857387475110) (lf 3244363))) (node (node (node (lf 73735) (lf 10201096216) (lf 73735) (lf 73735)) (lf 10994736881380318609451) (lf 15906480269) (lf 140203907735787)) (node (node (lf 1812127763) (lf 109963242962996) (lf 1812127763) (lf 1812127763)) (lf 106114751733905) (lf 123709622509781) (lf 8389615725)) (node (node (lf 119857371906203) (lf 131954818023496) (lf 119857371906203) (lf 119857371906203)) (lf 8389091357) (lf 9371954918371161129118) (lf 3277077)) (node (lf 8265006124671490523280) (lf 55531042054213) (lf 62129454227497) (lf 3211615))) (node (node (node (lf 79790579942186610048679940) (lf 10469531676) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1062946280693907596) (lf 62128917192721) (lf 508967238012370992)) (node (node (lf 46732801122309) (lf 13893058618) (lf 46732801122309) (lf 46732801122309)) (lf 3557187621) (lf 136904298930329) (lf 17114833121)) (node (node (lf 4228128799) (lf 136353669906516) (lf 4228128799) (lf 4228128799)) (lf 11658900736126092673052) (lf 106993846205060452603936802) (lf 3309861)) (node (lf 24741763391493) (lf 98530627489893313900199942) (lf 7181459499) (lf 3309935))) (node (node (node (lf 139271) (lf 11274838056) (lf 139271) (lf 139271)) (lf 16040583343) (lf 14430150867) (lf 2056371)) (node (node (lf 5838659603) (lf 125357211287616) (lf 5838659603) (lf 5838659603)) (lf 34088216215574) (lf 8389402715) (lf 16711950529)) (node (node (lf 53328528793629) (lf 138553766936676) (lf 53328528793629) (lf 53328528793629)) (lf 8523341855) (lf 15839568068) (lf 3309885)) (node (lf 3154452519) (lf 468414498119122952) (lf 68726792429613) (lf 12080701492)))) (node (node (node (node (lf 548899) (lf 16107044871) (lf 548899) (lf 548899)) (lf 828759099802173576) (lf 1925339) (lf 1957999)) (node (node (lf 3288604689) (lf 117659287601196) (lf 3288604689) (lf 3288604689)) (lf 91882494582086001678942224) (lf 51682885648454) (lf 8255135803)) (node (node (lf 119309428072601) (lf 16107044931) (lf 119309428072601) (lf 119309428072601)) (lf 1126004372998078618) (lf 53332690001951) (lf 3211529)) (node (lf 88521223381137) (lf 869299194036617376) (lf 62129454243941) (lf 3178833))) (node (node (node (lf 1122439) (lf 116558433779736) (lf 1122439) (lf 1122439)) (lf 128654538801323) (lf 909391) (lf 9372026984762365821102)) (node (node (lf 15944596496403) (lf 123157382692916) (lf 15944596496403) (lf 15944596496403)) (lf 434227) (lf 123709622509769) (lf 2089087)) (node (node (lf 237589) (lf 14228774996) (lf 237589) (lf 237589)) (lf 4362444829) (lf 6510338081) (lf 3326231)) (node (lf 6644080675) (lf 55531042021381) (lf 66528037642313) (lf 3342687))) (node (node (node (lf 110512261177481) (lf 116558702215196) (lf 110512261177481) (lf 110512261177481)) (lf 3288719399) (lf 132506252353681) (lf 1085498367919390896)) (node (node (lf 117110136316053) (lf 125356808634426) (lf 117110136316053) (lf 117110136316053)) (lf 101167217918100) (lf 9150562459341049888920) (lf 17114800321)) (node (node (lf 4228112407) (lf 126458199326806) (lf 4228112407) (lf 4228112407)) (lf 35738356244511) (lf 59930162520101) (lf 3326247)) (node (lf 55528088969221) (lf 7896134315035445444742) (lf 16040943787) (lf 3219847))) (node (node (node (lf 647199) (lf 116559507521576) (lf 647199) (lf 647199)) (lf 35737416622125) (lf 5704933445) (lf 16712130791)) (node (node (lf 86871620378758) (lf 138551351017536) (lf 86871620378758) (lf 86871620378758)) (lf 101716973658265) (lf 6510256205) (lf 1144052860462039232)) (node (node (lf 18143888220177) (lf 138553901154406) (lf 18143888220177) (lf 18143888220177)) (lf 140200686117051) (lf 61029942616103) (lf 3350935)) (node (lf 6912532515) (lf 114912455614601) (lf 139104396091627) (lf 1597447)))) (node (node (node (node (lf 1409359877) (lf 16912539772) (lf 1409359877) (lf 1409359877)) (lf 828759099802173576) (lf 7315529805) (lf 69826572574823)) (node (node (lf 11879456905) (lf 131952938975276) (lf 11879456905) (lf 11879456905)) (lf 132503030849709) (lf 135804653084887) (lf 16980599003)) (node (node (lf 7969822186296669536392) (lf 16912449603) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4362559533) (lf 69825364418591) (lf 3162383)) (node (lf 123705863938193) (lf 680003) (lf 66528037642343) (lf 3227987))) (node (node (node (lf 1122313) (lf 131951596797976) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 1958095) (lf 62129856946225)) (node (node (lf 46732801122323) (lf 136351522422836) (lf 46732801122323) (lf 46732801122323)) (lf 483379) (lf 136903762043033) (lf 69827176546398)) (node (node (lf 86322065875085) (lf 16107044943) (lf 86322065875085) (lf 86322065875085)) (lf 8389042221) (lf 15101321425) (lf 3178785)) (node (lf 3615787041520735256611) (lf 117111747322053) (lf 108807456308923179341512744) (lf 3342691))) (node (node (node (lf 1155085) (lf 126454307012636) (lf 1155085) (lf 1155085)) (lf 4228243495) (lf 8855446076609906966672) (lf 811091)) (node (node (lf 116560313417877) (lf 139650460008506) (lf 116560313417877) (lf 116560313417877)) (lf 4228276263) (lf 778331) (lf 16980582641)) (node (node (lf 10671579287) (lf 125359358771296) (lf 10671579287) (lf 10671579287)) (lf 8523358271) (lf 486445941139456036) (lf 3309867)) (node (lf 55528894275589) (lf 44535120453701) (lf 68727060930667) (lf 10201653272))) (node (node (node (lf 1433745) (lf 126455112319016) (lf 1433745) (lf 1433745)) (lf 62126769446959) (lf 46734747664404) (lf 16577781975)) (node (node (lf 13745439023113) (lf 1597519) (lf 13745439023113) (lf 13745439023113)) (lf 136902151184553) (lf 6510190621) (lf 3162371)) (node (node (lf 53328528777233) (lf 139654889193596) (lf 53328528777233) (lf 53328528777233)) (lf 140200551866527) (lf 56631493189671) (lf 3260741)) (node (lf 95668787273862) (lf 972891882211819656) (lf 139104127639725) (lf 1105999)))) (node (node (node (node (lf 4630683653) (lf 94568200896536) (lf 4630683653) (lf 4630683653)) (lf 58827831877675) (lf 15906513101) (lf 69826438324271)) (node (node (lf 7674638256168252833928) (lf 102266661453876) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833321) (lf 9076798002144061571222) (lf 17114816699)) (node (node (lf 10404368998033204142098) (lf 116561655005256) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3959857181) (lf 140202833862871) (lf 3293455)) (node (lf 8264866511433774596240) (lf 1728707) (lf 66527500754985) (lf 3195229))) (node (node (node (lf 22541666230281) (lf 94568469331996) (lf 22541666230281) (lf 22541666230281)) (lf 130303739125901) (lf 53331750395921) (lf 62129722499121)) (node (node (lf 29138736029701) (lf 12482797626) (lf 29138736029701) (lf 29138736029701)) (lf 3959840787) (lf 136903762026697) (lf 17114718431)) (node (node (lf 87971467526284) (lf 123159530176596) (lf 87971467526284) (lf 87971467526284)) (lf 11658900736126495391788) (lf 6778806307) (lf 3326241)) (node (lf 29140078338083) (lf 1026932878649893058) (lf 8255283307) (lf 3309933))) (node (node (node (lf 95118293082253) (lf 94569274638376) (lf 95118293082253) (lf 95118293082253)) (lf 12819226795) (lf 5704933395) (lf 2056439)) (node (node (lf 47830433718291) (lf 12885549120) (lf 47830433718291) (lf 47830433718291)) (lf 4161159206) (lf 6376087579) (lf 16980517057)) (node (node (lf 14966579351) (lf 139653010145376) (lf 14966579351) (lf 14966579351)) (lf 8523341883) (lf 15839568068) (lf 3178813)) (node (lf 1368103) (lf 44535120437257) (lf 68727060930661) (lf 11275395112))) (node (node (node (lf 927837191354318982) (lf 98967589650476) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416605713) (lf 118761551708308) (lf 2056315)) (node (node (lf 13745371906056) (lf 14362001475) (lf 13745371906056) (lf 13745371906056)) (lf 1116998273120764056) (lf 8389304349) (lf 3227907)) (node (lf 53330676293657) (lf 4362592305) (lf 468430992672604198) (lf 3260743)) (node (lf 22542605918217) (lf 876623) (lf 139104396091565) (lf 14362001415))))) (node (node (node (node (node (lf 286725) (lf 15301927012) (lf 286725) (lf 286725)) (lf 468396903785332744) (lf 1794253) (lf 139104127393965)) (node (node (lf 2214731785) (lf 109962706092076) (lf 2214731785) (lf 2214731785)) (lf 62125695639569) (lf 52232641470535) (lf 8523833435)) (node (node (lf 119309428007063) (lf 15302418532) (lf 119309428007063) (lf 119309428007063)) (lf 105015911211163) (lf 53332690034775) (lf 3326211)) (node (lf 106113677910173) (lf 12953575585) (lf 135255433986214) (lf 3260747))) (node (node (node (lf 188423) (lf 13087473688) (lf 188423) (lf 188423)) (lf 10994736881380318601250) (lf 663631) (lf 140203907735783)) (node (node (lf 5570224147) (lf 12080242740) (lf 5570224147) (lf 5570224147)) (lf 132504104607913) (lf 119311441764553) (lf 1024123)) (node (node (lf 119859250970779) (lf 136352864600136) (lf 119859250970779) (lf 119859250970779)) (lf 4362510381) (lf 9371950412022486253726) (lf 3211543)) (node (lf 2617548835) (lf 46734143692805) (lf 66527500738633) (lf 3244383))) (node (node (node (lf 79791760533807327459983364) (lf 13087506460) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129753983303820) (lf 101553310987325458780586000) (lf 508966138500743216)) (node (node (lf 83418980840616371454885892) (lf 116560715481146) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3557072917) (lf 136903761928345) (lf 17114833089)) (node (node (lf 6375612447) (lf 138552693194836) (lf 6375612447) (lf 6375612447)) (lf 1564735) (lf 1876069) (lf 3211559)) (node (lf 55528357437477) (lf 98531217785703672605851654) (lf 4501501009324950700074) (lf 3342703))) (node (node (node (lf 253969) (lf 13087604776) (lf 253969) (lf 253969)) (lf 8781505959783715651750) (lf 14698586323) (lf 1728691)) (node (node (lf 5838725143) (lf 126456722931776) (lf 5838725143) (lf 5838725143)) (lf 106115288703145) (lf 6510305309) (lf 16175079617)) (node (node (lf 35736342749209) (lf 139653278580836) (lf 35736342749209) (lf 35736342749209)) (lf 96114251527134608856825886) (lf 15839568068) (lf 3326269)) (node (lf 56628003282983) (lf 468418346611163144) (lf 110016824881924623630630988) (lf 12482723847)))) (node (node (node (node (lf 9518817198302440767492) (lf 16107233392) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101166882300070) (lf 1053962173398220994) (lf 62129856929895)) (node (node (lf 5436088337) (lf 123156845821996) (lf 5436088337) (lf 5436088337)) (lf 91882494649641645491191824) (lf 51682885648406) (lf 114248139091603012690067514)) (node (node (lf 6789122479188201341064) (lf 16107724912) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1126004372998013082) (lf 69825498701855) (lf 3227913)) (node (lf 106113677893785) (lf 1597507) (lf 66527500755045) (lf 3211601))) (node (node (node (lf 1237127) (lf 117657945423896) (lf 1237127) (lf 1237127)) (lf 128655344124075) (lf 1712335) (lf 1974385)) (node (node (lf 29138736029715) (lf 125356405981236) (lf 29138736029715) (lf 29138736029715)) (lf 3959857203) (lf 123709622509721) (lf 69827243663455)) (node (node (lf 237581) (lf 15033172047) (lf 237581) (lf 237581)) (lf 8389140525) (lf 53332689952801) (lf 3195163)) (node (lf 2886000675) (lf 97926090784102505085681668) (lf 66528037642281) (lf 3195235))) (node (node (node (lf 110512261243017) (lf 117658213859356) (lf 110512261243017) (lf 110512261243017)) (lf 4228259887) (lf 8855446076609906966728) (lf 1007715)) (node (node (lf 117110136348821) (lf 126456320278586) (lf 117110136348821) (lf 117110136348821)) (lf 101167217918100) (lf 9150593986187843141784) (lf 17114734817)) (node (node (lf 6375596055) (lf 131955757547606) (lf 6375596055) (lf 6375596055)) (lf 69823350956091) (lf 55531981545509) (lf 3162411)) (node (lf 29140078338053) (lf 8486430125394151096454) (lf 1126030764565946538) (lf 3244411))) (node (node (node (lf 9961593105864873607174) (lf 117659019165736) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62125695688749) (lf 5704933397) (lf 16712130775)) (node (node (lf 117658348609670) (lf 139650862661696) (lf 117658348609670) (lf 117658348609670)) (lf 136901614280873) (lf 8389402709) (lf 1144052859925168320)) (node (node (lf 35736342732825) (lf 138554572243056) (lf 35736342732825) (lf 35736342732825)) (lf 140200686117039) (lf 57731273252903) (lf 3178821)) (node (lf 6912598055) (lf 972891882211819716) (lf 132507057873069) (lf 1105987)))) (node (node (node (node (lf 2483101701) (lf 17046757502) (lf 2483101701) (lf 2483101701)) (lf 101166882300040) (lf 630853) (lf 62129856897071)) (node (node (lf 14026940553) (lf 136350985551916) (lf 14026940553) (lf 14026940553)) (lf 106114751783081) (lf 122609976631495) (lf 16980598971)) (node (node (lf 7969822190145161576584) (lf 16913031292) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4362559517) (lf 105784551419033653416149022) (lf 3211535)) (node (lf 123708011454621) (lf 811075) (lf 62129454243913) (lf 3277139))) (node (node (node (lf 22541666164741) (lf 136349643374616) (lf 22541666164741) (lf 22541666164741)) (lf 7315234853) (lf 1712209) (lf 62129856913489)) (node (node (lf 15944596496389) (lf 138550545711156) (lf 15944596496389) (lf 15944596496389)) (lf 417827) (lf 123709622493385) (lf 69827176546366)) (node (node (lf 87971467575444) (lf 16912449615) (lf 87971467575444) (lf 87971467575444)) (lf 8389042205) (lf 1013431976446263456) (lf 3211553)) (node (lf 24741763391523) (lf 125908377215173) (lf 1925227) (lf 3228009))) (node (node (node (lf 24740152582149) (lf 131951865233436) (lf 24740152582149) (lf 24740152582149)) (lf 7449468967) (lf 1728595) (lf 811059)) (node (node (lf 1237015) (lf 12885450816) (lf 1237015) (lf 1237015)) (lf 4228276247) (lf 745555) (lf 16980582625)) (node (node (lf 12819095707) (lf 126458870415456) (lf 12819095707) (lf 12819095707)) (lf 69823350956079) (lf 468429893160960036) (lf 3178801)) (node (lf 88253503491431971867082756) (lf 57729259987013) (lf 62129722712109) (lf 10469212167))) (node (node (node (lf 1302663) (lf 131952670539816) (lf 1302663) (lf 1302663)) (lf 35737416605737) (lf 117112149942421) (lf 2039929)) (node (node (lf 18143619768329) (lf 1695939) (lf 18143619768329) (lf 18143619768329)) (lf 136901614182553) (lf 8389402653) (lf 3187075)) (node (lf 53330676293661) (lf 1144019871287591070) (lf 61029808136231) (lf 3293509)) (node (lf 126455515504774) (lf 972891882211803272) (lf 139104396091621) (lf 1695879)))) (node (node (node (node (lf 4630814725) (lf 98966247473176) (lf 4630814725) (lf 4630814725)) (lf 58827831861283) (lf 14027432077) (lf 69826438291503)) (node (node (lf 1543675923) (lf 105565196386356) (lf 1543675923) (lf 1543675923)) (lf 106114751766673) (lf 9076770979996205891734) (lf 16846250171)) (node (node (lf 10404369013426501156891) (lf 123158724870216) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8389091381) (lf 123710025162911) (lf 3326223)) (node (lf 8265006124671624773784) (lf 1613893) (lf 57731273269289) (lf 3277149))) (node (node (node (lf 40133852274697) (lf 98966515908636) (lf 40133852274697) (lf 40133852274697)) (lf 96768634470540) (lf 62128917192777) (lf 508967238281003088)) (node (node (lf 46730922074117) (lf 13087752250) (lf 46730922074117) (lf 46730922074117)) (lf 12550840499) (lf 119311307448473) (lf 9408965512754617893054)) (node (node (lf 1302559) (lf 125358553464916) (lf 1302559) (lf 1302559)) (lf 11658900736126495391772) (lf 7181492323) (lf 3178789)) (node (lf 55528357404707) (lf 1026937276964839618) (lf 7449960547) (lf 3211631))) (node (node (node (lf 112711552966797) (lf 98967321215016) (lf 112711552966797) (lf 112711552966797)) (lf 16040452267) (lf 6107619411) (lf 2023635)) (node (node (lf 2080579607) (lf 116561118134336) (lf 2080579607) (lf 2080579607)) (lf 4161159190) (lf 14967070875) (lf 16980385985)) (node (node (lf 1318945) (lf 126459138850916) (lf 1318945) (lf 1318945)) (lf 69823216705583) (lf 1933541) (lf 3195197)) (node (lf 25841275035683) (lf 57729796874249) (lf 62129722662989) (lf 11543085063))) (node (node (node (lf 1187857) (lf 102266124582956) (lf 1187857) (lf 1187857)) (lf 62126769446957) (lf 972894631594852500) (lf 8523849851)) (node (node (lf 17593863946248) (lf 14362894422) (lf 17593863946248) (lf 17593863946248)) (lf 1116994424494424216) (lf 12839366270349736509468) (lf 3252619)) (node (lf 53330676293649) (lf 4362592289) (lf 495453140528185382) (lf 3342663)) (node (lf 26940786663433) (lf 876611) (lf 132507057627309) (lf 14362402902))))) (node (node (node (node (node (lf 286727) (lf 15435874311) (lf 286727) (lf 286727)) (lf 468400752277372936) (lf 1794243) (lf 9298240007368016167116)) (node (node (lf 3288473609) (lf 11543371820) (lf 3288473609) (lf 3288473609)) (lf 62126769446929) (lf 47834326425623) (lf 8523833403)) (node (node (lf 101715094446217) (lf 15435874371) (lf 101715094446217) (lf 101715094446217)) (lf 855786745484361882) (lf 69825498701915) (lf 3350935)) (node (lf 123705863954589) (lf 12953526449) (lf 1108016365720617126) (lf 3293515))) (node (node (node (lf 319495) (lf 109961363914776) (lf 319495) (lf 319495)) (lf 102816082665643) (lf 647239) (lf 140203773485287)) (node (node (lf 3025491222364862709779) (lf 116560312827956) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 132504104607889) (lf 136903762043093) (lf 1024109)) (node (node (lf 1286173) (lf 138551887888456) (lf 1286173) (lf 1286173)) (lf 4362510365) (lf 1843297) (lf 3227927)) (node (lf 2885984291) (lf 55530236715013) (lf 66527500738601) (lf 3277151))) (node (node (node (lf 79791760605864921497911300) (lf 109961632350236) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129754184654988) (lf 101553901283135817486237712) (lf 16175194349)) (node (node (lf 99516339658901) (lf 117660227125306) (lf 99516339658901) (lf 99516339658901)) (lf 29140413874196) (lf 9150593986187843240136) (lf 17114800369)) (node (node (lf 2080595991) (lf 123159664394326) (lf 2080595991) (lf 2080595991)) (lf 4362592315) (lf 57731139264549) (lf 3227943)) (node (lf 29139809902597) (lf 98531217821735768159698950) (lf 16040960235) (lf 3252619))) (node (node (node (lf 385041) (lf 109962437656616) (lf 385041) (lf 385041)) (lf 1450033) (lf 14698602707) (lf 137455463973042)) (node (node (lf 84023517438318590189256710) (lf 131954281152576) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106115288703129) (lf 8389353557) (lf 1144052860462170336)) (node (node (lf 53328528793625) (lf 131956831289446) (lf 53328528793625) (lf 53328528793625)) (lf 106115691405487) (lf 1892455) (lf 3244351)) (node (lf 6912548903) (lf 468418346611146760) (lf 110016824881924623630434348) (lf 12483354682)))) (node (node (node (node (lf 1589382) (lf 16644104312) (lf 1589382) (lf 1589382)) (lf 96768366002312) (lf 5436448837) (lf 69826572574827)) (node (node (lf 5436219409) (lf 125355869110316) (lf 5436219409) (lf 5436219409)) (lf 91882494649641645491159056) (lf 47834259308566) (lf 17114833147)) (node (node (lf 7969714099905612644488) (lf 16643981379) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1126002723126591642) (lf 69825364451415) (lf 3326217)) (node (lf 123705863938201) (lf 565315) (lf 57731273498697) (lf 3244369))) (node (node (node (lf 1368199) (lf 125354526933016) (lf 1368199) (lf 1368199)) (lf 1417261) (lf 1695943) (lf 62129856946281)) (node (node (lf 46730922074131) (lf 126455917625396) (lf 46730922074131) (lf 46730922074131)) (lf 3557187619) (lf 136903762043081) (lf 69827243663423)) (node (node (lf 88521223397525) (lf 15301640271) (lf 88521223397525) (lf 88521223397525)) (lf 8389140509) (lf 6510223393) (lf 3244315)) (node (lf 6644097059) (lf 97926681079912863791333380) (lf 62129453998121) (lf 3228003))) (node (node (node (lf 756688309946753158) (lf 123155772080156) (lf 756688309946753158) (lf 756688309946753158)) (lf 7449485359) (lf 8265082710607389065360) (lf 1007699)) (node (node (lf 116558702772373) (lf 131953878499386) (lf 116558702772373) (lf 116558702772373)) (lf 12148162708) (lf 9150593986187708924056) (lf 17114734785)) (node (node (lf 6375858207) (lf 136353804124246) (lf 6375858207) (lf 6375858207)) (lf 4362592303) (lf 59930162274341) (lf 3195179)) (node (lf 55528894341157) (lf 8486466157489704943750) (lf 1941613) (lf 3277179))) (node (node (node (lf 1187975) (lf 123156577386536) (lf 1187975) (lf 1187975)) (lf 35737416622121) (lf 46734814781461) (lf 17114783975)) (node (node (lf 1253401) (lf 13422362691) (lf 1253401) (lf 1253401)) (lf 136901614280857) (lf 6510256157) (lf 1144050660901912768)) (node (node (lf 53328528777241) (lf 139654083887216) (lf 53328528777241) (lf 53328528777241)) (lf 140200686117023) (lf 61029808365639) (lf 3195205)) (node (lf 88859811084653856798556166) (lf 936859236700815496) (lf 139104127639781) (lf 1597575)))) (node (node (node (node (lf 4630585349) (lf 85772107743256) (lf 4630585349) (lf 4630585349)) (lf 1400875) (lf 893005) (lf 69826572574767)) (node (node (lf 14027071633) (lf 138550008840236) (lf 14027071633) (lf 14027071633)) (lf 132504104607919) (lf 9076798002144061571270) (lf 17114816747)) (node (node (lf 7969822190145161560200) (lf 17047249022) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8389140539) (lf 105785658228184424664121374) (lf 3244303)) (node (lf 106113677861009) (lf 1614019) (lf 62129454243881) (lf 3342675))) (node (node (node (lf 40133852209157) (lf 138548666662936) (lf 40133852209157) (lf 40133852209157)) (lf 3984712917445207425036) (lf 53331750395977) (lf 62129856913457)) (node (node (lf 29139004497941) (lf 139650057355316) (lf 29139004497941) (lf 29139004497941)) (lf 417811) (lf 136904298930389) (lf 69827176415294)) (node (node (lf 87971467575436) (lf 17046683727) (lf 87971467575436) (lf 87971467575436)) (lf 8388976669) (lf 6913040483) (lf 3244321)) (node (lf 29139809902627) (lf 125908377247941) (lf 7449976939) (lf 3178861))) (node (node (node (lf 24740957888517) (lf 136349911810076) (lf 24740957888517) (lf 24740957888517)) (lf 7449600047) (lf 5839167571) (lf 679987)) (node (node (lf 17044108140563) (lf 13087801408) (lf 17044108140563) (lf 17044108140563)) (lf 3422871575) (lf 745499) (lf 16980582593)) (node (node (lf 14966579355) (lf 131956428636256) (lf 14966579355) (lf 14966579355)) (lf 4228341807) (lf 486444291670442020) (lf 3309873)) (node (lf 88255274378863047984037892) (lf 40136939708425) (lf 68726792478821) (lf 10470088732))) (node (node (node (lf 1433735) (lf 138549740404776) (lf 1433735) (lf 1433735)) (lf 26941055115281) (lf 119311307415701) (lf 16711884985)) (node (node (lf 18143619751945) (lf 14227767363) (lf 18143619751945) (lf 18143619751945)) (lf 864792845361676440) (lf 8389304397) (lf 3195139)) (node (lf 35736342700049) (lf 1144019321196232862) (lf 495453140528414790) (lf 3211591)) (node (lf 1384489) (lf 630851) (lf 132507057823917) (lf 14227767303)))) (node (node (node (node (lf 2508919334607006007301) (lf 102264782405656) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 10994520702001000833058) (lf 15906480325) (lf 110620845065368920025317422)) (node (node (lf 3422724115) (lf 12080144436) (lf 3422724115) (lf 3422724115)) (lf 132504104607917) (lf 9076798002144061472918) (lf 16846119099)) (node (node (lf 102815008792731) (lf 125357748158536) (lf 102815008792731) (lf 102815008792731)) (lf 3959791645) (lf 140202699612375) (lf 3178773)) (node (lf 8265006124671624773776) (lf 46734412161093) (lf 66528037642341) (lf 3342685))) (node (node (node (lf 40134926016521) (lf 102265050841116) (lf 40134926016521) (lf 40134926016521)) (lf 129754184655018) (lf 53331750363153) (lf 508967238281003056)) (node (node (lf 46732801155093) (lf 109963645616186) (lf 46732801155093) (lf 46732801155093)) (lf 12483723443) (lf 136903762026649) (lf 17114833145)) (node (node (lf 2214846491) (lf 126458065109076) (lf 2214846491) (lf 2214846491)) (lf 11658900736126495326236) (lf 6913024035) (lf 3227941)) (node (lf 55528894275619) (lf 1630279) (lf 8255299691) (lf 3244399))) (node (node (node (lf 112160656195725) (lf 102265856147496) (lf 112160656195725) (lf 112160656195725)) (lf 12819226791) (lf 5839151123) (lf 2023603)) (node (node (lf 5838675991) (lf 117660629778496) (lf 5838675991) (lf 5838675991)) (lf 3355754518) (lf 1126021967331868826) (lf 16712081633)) (node (node (lf 18144022470681) (lf 131956697071716) (lf 18144022470681) (lf 18144022470681)) (lf 69823216705567) (lf 15839568068) (lf 3244349)) (node (lf 2751782947) (lf 468418346611163204) (lf 62129722662957) (lf 11543830572))) (node (node (node (lf 1140957193) (lf 105564659515436) (lf 1140957193) (lf 1140957193)) (lf 62125695672337) (lf 117112082825364) (lf 8389615707)) (node (node (lf 17593863929864) (lf 15033172035) (lf 17593863929864) (lf 17593863929864)) (lf 1116998273120665752) (lf 12839492374438240419868) (lf 3260675)) (node (lf 87045020344130017658339344) (lf 4362477601) (lf 135255904018630) (lf 3162443)) (node (lf 26940786647049) (lf 876635) (lf 139104127590605) (lf 15033171975))))) (node (node (node (node (node (lf 286739) (lf 15436144742) (lf 286739) (lf 286739)) (lf 468400752277356552) (lf 1925315) (lf 8855504637150434525356)) (node (node (lf 5435957257) (lf 116559775957036) (lf 5435957257) (lf 5435957257)) (lf 91880723694654925561987088) (lf 52232641372183) (lf 8255266875)) (node (node (lf 119309428007061) (lf 15436636262) (lf 119309428007061) (lf 119309428007061)) (lf 1126004372998078634) (lf 69825498701911) (lf 3178761)) (node (lf 106113677910169) (lf 12953526433) (lf 1108016365720617126) (lf 3342667))) (node (node (node (lf 581639) (lf 10201194520) (lf 581639) (lf 581639)) (lf 129205167038635) (lf 778319) (lf 8855513644349823500462)) (node (node (lf 1220629) (lf 117659824472116) (lf 1220629) (lf 1220629)) (lf 1466419) (lf 119311441764505) (lf 16980590828)) (node (node (lf 270365) (lf 14227767375) (lf 270365) (lf 270365)) (lf 8389140533) (lf 6510338129) (lf 3277079)) (node (lf 3422855203) (lf 55531042086981) (lf 57731139051561) (lf 3318163))) (node (node (node (lf 92919001391241) (lf 10469629980) (lf 92919001391241) (lf 92919001391241)) (lf 1433647) (lf 132506252353737) (lf 16175194321)) (node (node (lf 117108525703317) (lf 123157785346106) (lf 117108525703317) (lf 117108525703317)) (lf 12349513906) (lf 9150593986187843240088) (lf 17114800353)) (node (node (lf 6375596059) (lf 125358687682646) (lf 6375596059) (lf 6375596059)) (lf 35738356244527) (lf 59930162520133) (lf 3309863)) (node (lf 55528894308389) (lf 127008023060679) (lf 15906726059) (lf 3187075))) (node (node (node (lf 385055) (lf 11274936360) (lf 385055) (lf 385055)) (lf 26941189365801) (lf 1744981) (lf 17114800375)) (node (node (lf 118208171548823) (lf 136352327729216) (lf 118208171548823) (lf 118208171548823)) (lf 136902151184565) (lf 6107602973) (lf 1144052860462170304)) (node (node (lf 53330676293663) (lf 136354877866086) (lf 53330676293663) (lf 53330676293663)) (lf 106115691405471) (lf 61029942616135) (lf 3277119)) (node (lf 3154436131) (lf 119310502125765) (lf 110016824868412175078228012) (lf 12886007872)))) (node (node (node (node (lf 872488965) (lf 16912449543) (lf 872488965) (lf 872488965)) (lf 101166412513416) (lf 663629) (lf 62129856929839)) (node (node (lf 2951695242168969035784) (lf 126455380754476) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 106114751783085) (lf 51682885550102) (lf 16980599019)) (node (node (lf 7969822190145161576596) (lf 16644595832) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4362559541) (lf 69825364451359) (lf 3178765)) (node (lf 106113677893777) (lf 581699) (lf 57731273498665) (lf 3342673))) (node (node (node (lf 1630343) (lf 126454038577176) (lf 1630343) (lf 1630343)) (lf 3288703013) (lf 1827023) (lf 62129856946257)) (node (node (lf 46731190509587) (lf 131953475846196) (lf 46731190509587) (lf 46731190509587)) (lf 3557187603) (lf 119311441666201) (lf 69826438225983)) (node (node (lf 88521223397517) (lf 15435874383) (lf 88521223397517) (lf 88521223397517)) (lf 3557138461) (lf 53332622835744) (lf 3277083)) (node (lf 6644129827) (lf 97926681115943859833552900) (lf 66527500509225) (lf 3309923))) (node (node (node (lf 900803498022609030) (lf 125354795368476) (lf 900803498022609030) (lf 900803498022609030)) (lf 7449468971) (lf 8855378520966094717072) (lf 1007667)) (node (node (lf 116560313385109) (lf 138550948364346) (lf 116560313385109) (lf 116560313385109)) (lf 12349513876) (lf 1794139) (lf 17114603713)) (node (node (lf 3468267126628559306774) (lf 138552827412566) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 4362592287) (lf 486445941139456068) (lf 3260715)) (node (lf 55528357404677) (lf 1646665) (lf 62129722712165) (lf 10200743943))) (node (node (node (lf 1302673) (lf 125355600674856) (lf 1302673) (lf 1302673)) (lf 62125695688745) (lf 5704818709) (lf 17114783959)) (node (node (lf 18143619768341) (lf 13423370312) (lf 18143619768341) (lf 18143619768341)) (lf 106115288604825) (lf 8389402701) (lf 1135043461647171776)) (node (node (lf 35736342732817) (lf 138555109113976) (lf 35736342732817) (lf 35736342732817)) (lf 140200551866543) (lf 61029808365607) (lf 3227973)) (node (lf 127005338443943) (lf 972888033719779464) (lf 130307900350637) (lf 13422878792)))) (node (node (node (node (lf 2483200005) (lf 92369177608216) (lf 2483200005) (lf 2483200005)) (lf 32438613270563) (lf 14027432133) (lf 69826438324327)) (node (node (lf 14027202705) (lf 139649520484396) (lf 14027202705) (lf 14027202705)) (lf 106114751766697) (lf 8191327264458147414166) (lf 17114816731)) (node (node (lf 1269787) (lf 13422420040) (lf 1269787) (lf 1269787)) (lf 3959857197) (lf 105785658223678075989245982) (lf 3260687)) (node (lf 123708011454617) (lf 1630403) (lf 66527500755017) (lf 3178845))) (node (node (node (lf 40134925950981) (lf 92369446043676) (lf 40134925950981) (lf 40134925950981)) (lf 97318390292621) (lf 62128917192781) (lf 62129856716849)) (node (node (lf 46731190542357) (lf 105565599039546) (lf 46731190542357) (lf 46731190542357)) (lf 3959840803) (lf 123709622493337) (lf 69826371108926)) (node (node (lf 86321998758028) (lf 117661971955796) (lf 86321998758028) (lf 86321998758028)) (lf 11658630516849915559964) (lf 7181475939) (lf 3277089)) (node (lf 55528088969251) (lf 954875284611965122) (lf 7315742819) (lf 3195245))) (node (node (node (lf 9887797112474236461060) (lf 138548935098396) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11745452199) (lf 6107603027) (lf 67076786634802)) (node (node (lf 1677910035) (lf 109964048269376) (lf 1677910035) (lf 1677910035)) (lf 4228177943) (lf 8255168603) (lf 16980517089)) (node (node (lf 12819095703) (lf 138553498501216) (lf 12819095703) (lf 12819095703)) (lf 4228341791) (lf 486445941139210276) (lf 3326257)) (node (lf 88255274414894044026257412) (lf 44535120453641) (lf 59930565189677) (lf 11274616839))) (node (node (node (lf 1433759) (lf 139649252048936) (lf 1433759) (lf 1433759)) (lf 62125695672361) (lf 118761551708356) (lf 136905708208312)) (node (node (lf 17593863946260) (lf 14228676692) (lf 17593863946260) (lf 17593863946260)) (lf 1116998273120764072) (lf 5704884253) (lf 3219847)) (node (lf 53328528744465) (lf 1581121) (lf 495453140528414758) (lf 3227975)) (node (lf 26940786663461) (lf 876621) (lf 139104396091597) (lf 14228185172)))) (node (node (node (node (lf 1105927) (lf 105563317338136) (lf 1105927) (lf 1105927)) (lf 10994736874783114616866) (lf 13758931085) (lf 110621361574202983892762670)) (node (node (lf 5570207763) (lf 13087703092) (lf 5570207763) (lf 5570207763)) (lf 132503030833297) (lf 9076798001593970114710) (lf 2072701)) (node (node (lf 120409073885339) (lf 126457259802696) (lf 120409073885339) (lf 120409073885339)) (lf 8389091373) (lf 8265145767599913156766) (lf 3227925)) (node (lf 8265006124671624741008) (lf 55530505183301) (lf 62129454227529) (lf 3162463))) (node (node (node (lf 40134926082057) (lf 105563585773596) (lf 40134926082057) (lf 40134926082057)) (lf 1062946280693907596) (lf 62127843385361) (lf 508967238280806448)) (node (node (lf 46732801187861) (lf 12482895930) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 123709622395033) (lf 17114833137)) (node (node (lf 2214846487) (lf 131955623329876) (lf 2214846487) (lf 2214846487)) (lf 11658900732827557789724) (lf 7181459491) (lf 3260709)) (node (lf 29140078370853) (lf 56630687899719) (lf 7449960491) (lf 3285391))) (node (node (node (lf 112161729937549) (lf 105564391079976) (lf 112161729937549) (lf 112161729937549)) (lf 16040452263) (lf 102157552558725185994768402) (lf 2056403)) (node (node (lf 2080563219) (lf 123158187999296) (lf 2080563219) (lf 2080563219)) (lf 4161060886) (lf 6510305365) (lf 16712081601)) (node (node (lf 35736342749213) (lf 136354743648356) (lf 35736342749213) (lf 35736342749213)) (lf 8523341871) (lf 1876164) (lf 3277117)) (node (lf 56627600613411) (lf 360328107062231048) (lf 62129722466349) (lf 12080021511))) (node (node (node (lf 2214731789) (lf 11543273516) (lf 2214731789) (lf 2214731789)) (lf 35737416572945) (lf 118761551593620) (lf 8389615675)) (node (node (lf 101715094462613) (lf 15033983072) (lf 101715094462613) (lf 101715094462613)) (lf 1531963) (lf 12839492371139302883356) (lf 3285391)) (node (lf 87046200935750735069642768) (lf 35738289045536) (lf 135255904018598) (lf 3195211)) (node (lf 216195324652584968) (lf 12175328519692063703106) (lf 139104127590573) (lf 15033491552))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25924b9c65d058d 0x25724bac59d0b16 0x25d64ba895b0b22 0xb6a4bbc3b308ed) (w 0xd3c4bcc48b0caa 0x15da4bdc0e30a12 0x12324bec1eb0c26 0x194c16c497f81ba)) (q (w 0x260e0f285771303 0x1bdc37a81dd0015 0x19da4c3c713130b 0x61403c498985d6) (w 0x1f1c3a941858322 0x1ac14481918e22 0x2c38287029317 0x263e2e6855a931b))) (q (q (w 0xffc37c87c50f01 0x264e1d389918016 0x156a4cac0a70599 0x1bec37c49978be6) (w 0x1f2438946fb8016 0x2666005806b0dea 0x266e3f788ef0019 0xb2a4cec0c90595)) (q (w 0x115432b499f818a 0x268e2fa855a9343 0xb644d2c1d90415 0x1ac382871a934f) (w 0xb3a4d4c77b0e0b 0x26b606489ab85d2 0xb724d7c0590489 0xb324d8c5770ca6)))) (q (q (q (w 0x1f1c38349b38196 0x26d603580450e22 0x3a24dbc4610929 0x1a4c33249b982a2) (w 0x26f625e86769377 0xb2a4dfc66b0ced 0x17142be49c18cc6 0x2716230849a9387)) (q (w 0xffc38987c90efd 0x184c30589c780d6 0x272e1ac86b49393 0x83a4e6c1550241) (w 0x12bc4a649cf85c6 0xba442f49d18986 0x65c08949d385ca 0x32423f49d5897e))) (q (q (w 0x1d3e3df874e93af 0x324ecc6c111bd 0x1e24edc8bb0fca 0xfc2494c7f71252) (w 0xaec16349dd888e 0x277a4f0c2e513bf 0x279640e89e385c6 0x279e43187d90019)) (q (w 0x156a4f4c2e913bd 0x198435349eb8bfe 0x27be14b820893db 0x27ba4f8c3b30abd) (w 0x1f243a649ef85de 0x27ce14b820c8e9b 0x27d643e82a31121 0x27d414b829911c9))))) (q (q (q (q (w 0xa5c171820893eb 0x2034487800c93ef 0x202c485800c921f 0x1cae3e4872a93f3) (w 0xf1c2c149fb8e46 0x1f9c46a800c93fb 0x27fe337849891ab 0xfc41f7841708a1)) (q (w 0x280e22a84709403 0xeea502c1970219 0xeee1f883ef082e 0x157a503c46308f1) (w 0xc744674a09872a 0x22040064a0b866a 0xa4c03c48818fba 0x10ac21683f0941b))) (q (q (w 0x2846334857e941f 0xfba509c36700f1 0x3450ac395072e 0x14d42c58552942f) (w 0x286e15482c49433 0x3250ec6930611 0xc22411c7d11046 0x19ac1e64a1f8cb2)) (q (w 0x32510c6770cd2 0x227c0064a099412 0xf1c338849a913f 0x2896174899c9447) (w 0x84a3bcc7bf0ef1 0x17cc2b14a278532 0x28ae2ff85589453 0x25ba510c02f1441)))) (q (q (q (w 0xc9c44a4a2d864e 0x1fdc0064a2f8646 0x28c619388348fef 0x28ce1b5836d00f1) (w 0x28d6191830f10f5 0x227a51bc7d50019 0x210c51b489f8fc2 0x1fde47b87f69087)) (q (w 0x23de3ff88ff0019 0xbac1634a37831a 0x28ee1d9847e9473 0x28f64218325113d) (w 0x284a51fc5070d69 0x22ec0064a1386ca 0x1a4c34c89709483 0x290e0c6810c92e3))) (q (q (w 0x31c522c46108f1 0xd444b88308948f 0x27ac45549718686 0x292e08e80789493) (w 0x293647085f311c9 0x1e2479c8f30019 0xc02527c36f06e2 0xc444674a518b82)) (q (w 0x29563bf83fe94a7 0x127a52bc0cd0599 0x184431d4a59878e 0x292e1128a4a94b7) (w 0xb6a52ec4bf1485 0x193c35a4a5f86b2 0xf8404383dc94c3 0x299622a848a94c7)))))) (q (q (q (q (q (w 0x299e0aa84db0a41 0x29a62da85bb0a9d 0x29ae042808306fd 0x682536c3950ac1) (w 0xc1a0cdc19b00de 0x1714314826104b6 0x98622086428343 0x7a44cc4a6f850a)) (q (w 0xb6c16c80e103d6 0x29ce29a855094e3 0x29d630885070d6d 0x1bce379877d07fd) (w 0xa56152829500f1 0xa96177804b0425 0xf1c2be4a778546 0x29ee2f6855a94f3))) (q (q (w 0x1d9a53ec46308f9 0x1c3a3b3c7170f7e 0xffc02b877d0f8e 0x80a3bec4370882) (w 0x80253fc1e50b36 0xb72540c58f03ca 0xb62541c023004a 0x19a44fe4a8583ca)) (q (w 0x27f633889fc950f 0x2a262d6843b07c5 0x2a2e30483bd0b0d 0x1572546c64b0aa1) (w 0xfc07c455d8bea 0x2454409800c951f 0x7841aa82d89523 0x1bdc389806b1527)))) (q (q (q (w 0x35c06d800b0dea 0x16c12246f78562 0xffc37f8782952b 0x81a3c1c79b0dff) (w 0x9941c44a978382 0x2a6e3468a909533 0x4e254ec0bd08e1 0x29c09c4a9f80b6)) (q (w 0x2a8e12f86289543 0x3f2552c1230265 0x2aa60b68aa7807e 0x154c555c65108e1) (w 0x2abe0bc80f6955b 0x2ac61d0859f0aad 0x2a8a559c52901ed 0x19642be85830da2))) (q (q (w 0x153a551c68f0d1a 0x1e041ff4ab58a6a 0x2ae606282cc956f 0x1c4255dc2e3058d) (w 0x2af603587890f8e 0x48a121c05b0485 0x41c23e415582aa 0xb2255fc65f08ee)) (q (w 0x14d42ba4ac18196 0x2b16389806a9587 0x646143819100d5 0x2b1e14d828f00f1) (w 0xb6a564c3bf0af1 0x10ec1f24acb81ba 0x2ad61d08ab4959b 0x2662567c1c71435))))) (q (q (q (q (w 0x2642568c0db01ae 0xfba569c53b0a7a 0x2b5e2618ad58096 0x11ea56cc0bd01f9) (w 0xb32165c2cb0cc6 0x10f41f14adb8cc6 0x2b7e15482dc95bb 0x81a570c5cd0d4d)) (q (w 0xb32571c1c70b42 0x1e1c1ff4ae58576 0x2ba617182ce95cf 0x11f423f84610995) (w 0x2bb6334867695d7 0x1482577c2eb059d 0x2bc624d849d08ca 0x842385c7c50e15))) (q (q (w 0x2fc0be4af38096 0x1f143b74af5817a 0x1f1c378800a8edf 0x1640c481388de3) (w 0x2be633d86b495ef 0x140e22d85030911 0x126257dc5c90451 0x1e257ec0d30a02)) (q (w 0x34c24c47e58fca 0x2c0621d864295ff 0x1232581c8fb0019 0x2c1e1de8b0588aa) (w 0x262584c04b041d 0xa845064b0b808e 0x1f642d787ee941b 0x21942cc891e961b)))) (q (q (q (w 0x16bc2cb8870961f 0x6fc4374b0f961e 0x19c453c486f839a 0x2c46331849894f3) (w 0x32589c6090af9 0xe6c2af4b15920e 0x19442368552962f 0x1f5452e87d088db)) (q (w 0x323eac02b0052 0x284c4684b19880a 0x2c6e1a18af91026 0x231c46885071189) (w 0x2c7e1548a84963b 0x832590c1c71119 0x2c9616c8b2383b2 0x764593c6090b09))) (q (q (w 0xc2c33083049653 0xc2e17d8388860b 0x1c5a595c4870af1 0x1d9c03547178f7e) (w 0x27f4447476786c6 0x432596c1d903ca 0x1602597c0d30062 0xf1c24e43e987d2)) (q (w 0x196c24e4b318ce2 0x18242c04497892e 0x29b4481449d83b2 0xc0e181823a94db) (w 0x2cce38887c70e61 0x158a0bec06b02fa 0x197424f4b35876e 0x2ce63388586966f))))))) (q (q (q (q (q (q (w 0x842599cb3300d5 0x261c0354b3b83b2 0x144428689c6930f 0x2cfe1b48a90967b) (w 0x20725a0c6230b09 0xc6c4634b438636 0x2d1e2238648968b 0x1f92536c1c714d9)) (q (w 0xc0c09a47e59182 0x111c299430380b2 0x1f243dd48c1897e 0x2d261ff861d0efe) (w 0x8ea5a5c69b060d 0x1e2525c1351496 0xb12148c29f0522 0x12c46b429f8ca6))) (q (q (w 0xc0e1818a12969b 0x16409a8b190245 0xdd25a7c30300de 0x4d4120815304b2) (w 0xd0c15489a68483 0x96411d49a785de 0x54e09a815306ea 0x17642ce846f0aad)) (q (w 0x2d1212cc8cd1192 0xdd646a830309d6 0x725a2c3a10aad 0x150406083a9038a) (w 0x190c32b800b010e 0x144c141845501c2 0x1eb438987a100d6 0x1dfc3e287c90df2)))) (q (q (q (w 0x52c30683ff0f02 0x2c6c35981e103ba 0x13d416c82db150a 0x233402885ab09ca) (w 0xaa433d86e302a6 0x22e43f188bf10ba 0xd0c2e6831b11a2 0x269c5a78a330606)) (q (w 0xfa429941538a4a 0xe0459a84bf13aa 0xe0645d81c71192 0x1c8c2a089a101c9) (w 0x1bd43b487c90f62 0x96400585430e06 0xe0450d80c10162 0x14040a586090c1a))) (q (q (w 0x7640ee80d31196 0xb6c5428b1b0d66 0x2334154867b05b2 0x234445c87e310ba) (w 0x16c1a180ed08ce 0x269c0a986e30482 0xc6c1818b4f1466 0x98a0a9c8d506ea)) (q (w 0xb6435981d90c12 0x1e4112823c8483 0x9660538133023a 0xc0e00684eb11fd) (w 0x2621bac5010d75 0x41602c8af7020a 0x1eb21c0c31b1481 0xffc2a087810f8a))))) (q (q (q (q (w 0x184430686570e07 0x16ac47d863b08aa 0x6d40e386a3092e 0x23c4485891510c6) (w 0x3450d838b072e 0x14c427a84e50552 0x29c08380ff0866 0x3fe2e68af7020a)) (q (w 0x1bea082c0a71435 0x1ac246871501c2 0x271a298c43f07a2 0x18ec321860d0506) (w 0x11542988a028e27 0x12fc25588ef11f6 0x126a298c8f10716 0x76433882dd01a6))) (q (q (w 0x18243088263120e 0x14cc28085230d62 0xd8438984330a62 0x47403c82470482) (w 0x6d45258239060a 0x2a0c2e68a1b038a 0xe5c1c583990552 0x3448a88f1080a)) (q (w 0x14fc00542638b56 0x1f143c386f907fe 0x101638d87150ed2 0x1ac1418087040d) (w 0x9041b08713080a 0x8e408e8079048e 0x11ac09c81330cae 0x29c06080b10586)))) (q (q (q (w 0x218c33d85ab04c6 0xe2c478890b122a 0x17341548a83001a 0x3fe07f84f509ca) (w 0x9062d285ab12b9 0x26bc53682591435 0xe0407f800d10c6 0xbbc18186cf0dc6)) (q (w 0x23cc46a81530712 0x8f42af860481ff 0x16408e8079044a 0x101c06781390266) (w 0x1a7c00683950802 0x1b8c15f846701fe 0x2a07fc30311aa 0x3fc1c041538dea))) (q (q (w 0x91e06e82dc81ff 0x195a07fc8f301fd 0x1c5c035425988b2 0xc0e2da86b084c7) (w 0x122a1c0c3c715a9 0x14c622a840581ba 0x3fe19980ff1085 0x15da302c9030019)) (q (w 0x1be630886f58a6a 0x299a38bc02b1371 0x96c57d471b885e 0xf2e1cb83ca8eff) (w 0xf321e4c3970791 0x10bc28f43cd872e 0x148e21785228a3f 0xee2314c4310c51)))))) (q (q (q (q (q (w 0x10bc29043b9872a 0x7ce01681f2885f 0x189a0f8c02d03e1 0xac07445218862) (w 0x3ae01580ea81d3 0x1142225c42b0895 0x10ac22644518856 0x10ae215844e889b)) (q (w 0x132027c029009d 0xe541db404d8052 0x39601180e4876f 0xf02221c4230885) (w 0x9c1e143c1804e 0xf1601383c48787 0x10a020c0210081 0x8402240438042))) (q (q (w 0xeae1c683aa808b 0x14521d7c38d075d 0x109c289444f884e 0x145621385168a27) (w 0x187228bc4290c3d 0xe341d6461d8852 0x11162118444875b 0x117a2a0c3930a81)) (q (w 0x940f6445f8722 0x187e1588a5e83db 0x2882313c58b14e5 0x844da4781872e) (w 0xeee50a83ba8f0f 0x2b4a0d0c4310341 0x10a45a444318726 0x1df6211877c8f63)))) (q (q (q (w 0x2a431c02315a1 0x1c0400546fd8dfa 0x1c0638a806a8017 0x1aa388c71100d5) (w 0x1e141ff406b8e32 0x1c563c9845e87ff 0x117a38cc79508bd 0x1eac2a0445f8f22)) (q (w 0x1e463d685408f0b 0x1a2a2a0c7af0a81 0x1f3434547938f96 0x1e563e3879e8d17) (w 0x1c423a5c7c70e95 0x1f243ad47118f8e 0x1db63e4876c8eb7 0x1eda3ccc7c90f31))) (q (q (w 0x1f240a9479f8f92 0x1eae3e48a5482a7 0x1dda3c2c7c90f09 0x1f1438f47778f8a) (w 0x1c963e287248e3f 0x1d1239ec7c50e79 0x1f143d947458f8a 0x117e3e2845e8f5b)) (q (w 0x1cfa3c8c7c50f21 0x1efc3b8473f8f7e 0x1bf63df86fc8ee3 0x2a3b9c7a70ee5) (w 0x1e9c035400b8f4e 0xffe3d383fe80d7 0x1ca2386c7690e19 0x1da439c47298ed2))))) (q (q (q (q (w 0x1d263b487488e73 0x1d8a3abc7690ead 0xe5400647638ed2 0x1006200800c872b) (w 0x321ccc3990019 0xe2c0064407880e 0xe5e1cb800c8717 0x323b4c7e90019)) (q (w 0x244c00647a791e2 0x102e3f6840a801b 0xf0a1e0c38f0781 0xe3c1e243c3871e) (w 0xf0621283c0878b 0xf121e1c4250785 0x1fcc47943c5884a 0xf2e21683ca8f5f))) (q (q (w 0xf321e4c42d0791 0x1fac1c543cd885a 0xe5e01783968717 0x1e9a3b4c01f0ed1) (w 0x1fcc20547a78fe2 0x181640186048817 0x2c0a3d9c8071629 0x204400647b78ff6)) (q (w 0x10b62168780801b 0x1e237bc0230ded 0x1efe11287818f5e 0xb623e2c39508f9) (w 0xaa416d47c78552 0x1f2e331847c8f93 0x45408584a701d5 0x1e408e83048f9b)))) (q (q (q (w 0x14e432b47e99426 0x1bfc38a898d0fdb 0x1fce282850715ce 0x1fa245dc65d143d) (w 0x1bea147c28f0536 0x1372468c2ad055e 0xbbc1c448ef8d3a 0x1e9c4cc48f1852e)) (q (w 0x1c143d448f38716 0x23fe32f847891f7 0x21b20a8c15101d5 0x21ea481c9510b4a) (w 0xeda483c3130652 0x242e2af855b083a 0x244e334866b1291 0x241c41c83111079))) (q (q (w 0x245613d8642920f 0x268621289a90789 0x269e0ee81b30405 0x218c0f082670409) (w 0x26d613b8642935f 0x4624dcc1dd10c5 0x7844dc472d8e5a 0x275659386b29373)) (q (w 0xb6250ac03f1511 0x23f44958a1f9372 0x3dc019803909da 0x210a510c0b701fa) (w 0x29064ed8a338626 0x292e42b8313119d 0xd641588a1f0c3d 0x21e4188889894ab)))))))) (q (q (q (q (q (q (q (w 0x4644fd80e494bf 0x160c40340a18142 0x299e304857e93f7 0xa041bf4a6d8d66) (w 0x24fc568c1791513 0xbc1cc4ad39272 0x271a56ac4970932 0xe8c1f04afb886e)) (q (w 0x16b40ba8a551342 0xa0448d837f007e 0x25144a98955150e 0x2a1456588fd1256) (w 0x76430f80db1506 0xac41a282d903c2 0x26e405d80fc8747 0xa040fd89311212))) (q (q (w 0xe8c0bc837f04fe 0x1b4c30f82d915a6 0xe8e1a282b10da2 0xe8c4ac8ad112d9) (w 0x1b4435e86d3068a 0x2a1e069861e8747 0x23dc0bc8a8913f1 0x276c1d188229607)) (q (w 0x1ac3e0861c8747 0xc0412785bf162b 0x2ac259ac6850d66 0xe8c0064b498bba) (w 0x2d3e18789da8747 0xb3a1d1c3a3121d 0x136408c4b51814e 0x198416644d98d6a)))) (q (q (q (w 0x2d5636a88d496a7 0x2886292816d1441 0x2925abc6590afd 0x80a5acc45901ae) (w 0xe8c5aa4b5b8066 0x3dc01c88628747 0xf1c2c34b5d81fa 0x16b41034b5f8ce2)) (q (w 0x5dc07e4b61807e 0x142c4e34b638072 0x4641804b658a0a 0x1d44397821f16cf) (w 0x243a5b4c06b04c6 0x71452a43a38746 0xac45b182c516d7 0x169c1d08aac96db))) (q (q (w 0x2dc605e82c496df 0x163c5b9c5350af1 0x1ddc1e14b7583ca 0x325bcc70116ef) (w 0x184435943a38746 0x2df6256867696f7 0x1eaa5bfc3990cc9 0x13a45734b818c1a)) (q (w 0x155a5c2c4df1707 0x3044c84b878bba 0x97c0f84b898162 0xf1c4fe81f18afa) (w 0x160c12f86289717 0x5e447b425f8afa 0x1a141a586b2971b 0x1a145bd4b8f8c22))))) (q (q (q (q (w 0x2e4e3428a3e9723 0x21325cac17906fd 0x15425cbc17902d6 0x21e42e68b998386) (w 0x1a141a58a3e9737 0x11143798788973b 0x14d42c78550973f 0x2c4e1de8b129743)) (q (w 0x2e8e011802101f1 0x2c825d2c9eb1101 0x17e44fc4b21837e 0xd761ae86b4974f) (w 0x2ea630685cf0c79 0x2eae2e785370aa1 0x2eb629786370d6d 0xe225d7c6110d61))) (q (q (w 0x2c5c2384bb18686 0x2ece0fb8552962f 0x1325dac5db156d 0x1361f783eb0126) (w 0x1eaa1d1c3a313cd 0x2eac2ab83eb874e 0x195c2a5847087df 0x6dc0e4815308b2)) (q (w 0x2eac1f58aac976f 0xea40a943eb976e 0x195415b82b908e2 0x185435943eb87d6) (w 0x2eee342835b1773 0x190c31e84371701 0x174c2ef87aa9703 0x195a5dec2771702)))) (q (q (q (w 0x2efe0db853908da 0x2f06342850b06b9 0x23a5dfc2b7177d 0x23e01c82830882) (w 0x2f0e1c883930cad 0x2f1621484270d61 0x6025e3c53b0f55 0x50c35a4bc99666)) (q (w 0x104c1d64bcb8282 0x1dac0a9845908e2 0xd725e6c711158a 0xd021aec6850296) (w 0x137c1f54bcf8366 0x144c2098a0287d7 0x3da5e8c7ab0f4a 0xdfa5e9c1630296))) (q (q (w 0x227a5eac27f02ea 0x2f0c5b54bd7861e 0x1a145e282ab058a 0x2da45de8ac496d7) (w 0x18340f08a210b56 0xc45488af09a2 0x1ad435982d901ae 0x187c52a86db0db2)) (q (w 0x227444d82b106b2 0x2e8c3428bc516d6 0x2f2c1ae80f69443 0x46459a4b6b8d0a) (w 0x2b14306872b17b3 0x35c0f081dd16d2 0x187c54282d909a2 0xc4435a86b30562)))))) (q (q (q (q (q (w 0x2f14510834b0626 0x28865b58ba30d0a 0x54c5b4c7a10a25 0x2f0c0da81c51596) (w 0x22a25edc2ab058a 0x13445ed889b0db6 0x5d41ac80d70d6a 0xe45b180f901fa)) (q (w 0x1a145d18b6b1442 0x4e4028808e9443 0x1b6c36c88a9115e 0x29545ea80ef1136) (w 0x227441d83590c3e 0x29c05e80b70176 0xe8c3428bc51442 0xf145e38656811f))) (q (q (w 0xf8c22c80d9073a 0xfc547843b07ca 0x1c045e681530eee 0x137c5e18ba3158a) (w 0x17fc3534a218b56 0x2f6e44b8963178f 0x1b0c43e8bc711c1 0xc5c16281c717b6)) (q (w 0x1b0c44d4bdb8556 0x1b644b648b5916a 0x1afc4724bdd8d86 0x22d25eecbdd11d6) (w 0x22d654d8bd717b6 0x22d45ebc0bd113d 0xc0c3d5408f811e 0x14b4294838d0e26)))) (q (q (q (w 0x137c5e2847109d2 0x22d63388b8a8607 0xc0c1c88bbd0681 0x1d642d582bf02da) (w 0x2f145dd8ac50e22 0x137c5d18b6b0d0a 0x3f40198a548607 0xe441c684709717)) (q (w 0x2f141818b8a977b 0x144a181cbbd0d0a 0x2b2c35a8bdb89a2 0xac45efc68506b2) (w 0xac45b58bde97c3 0x2eec13187a517c7 0x2dac3428bc51746 0x16ec35843038606))) (q (q (w 0x195c27485290f56 0x2f9626f8bbd178a 0x2f141ac8a851669 0x116408c8be78d0a) (w 0x1cac0b684df17ca 0x1a145e28ba3158a 0x1ad25f2c2b116d6 0x1a145f2835b0a52)) (q (w 0x2e0e4c68b8286b7 0x1a145e2835b1715 0x1b644aa435b977a 0x1b5c4724be58db6) (w 0xd6c5f4cbe511be 0x1e845ef43038606 0x70420a85e686b7 0xd6c3cf8bb702a6))))) (q (q (q (q (w 0x68c5de868501ae 0x2ede0a987428bcf 0x81c2da82b10bcd 0x16ac32182050c82) (w 0x3e45b18b6b1746 0xe407e808b0112 0xc0e1818b6317d2 0x2b14131852517a1)) (q (w 0x18ac5dd860d0dda 0x1a145e286a90ce6 0x2f140bc8b8a8bcf 0xd2c5ea8bbd0d0a) (w 0x280c20984fc9717 0x98c3cb87a50a26 0x13f25e8c4d10e22 0x104c5f4c6ff0f36))) (q (q (w 0x11c25f5cbbd1406 0x11645ec4bed8826 0x1cac3d58bed0caa 0x18645f585130f42) (w 0x179c5c58bd10c36 0x1acc5ea831309a2 0xc0c1bb834b0d6a 0x2f145d18b6b177a)) (q (w 0xae451043038d0a 0xd022f3c0070002 0x16dc31e8a2184ee 0x195c5f687ab0b76) (w 0x2e2e26f8bbd09da 0x13b45e781dd0361 0x2e8c5de81530436 0xb5c13b820497b3)))) (q (q (q (w 0xd025f5c3010682 0x5b408c8beb0432 0x2f6401980f901fa 0x2e2c32884e90f56) (w 0x2ef42d5872b09be 0xcc51082069717 0x11c427681530036 0x179c5c58655056e)) (q (w 0x1d642d58bbd07d6 0xfae5d18ac50e22 0x1a1c2f3cbed0f55 0x2ef456283eb0c9a) (w 0x23621f5cba309be 0x80246cc9350d86 0x184c12987910a96 0x151c1d6479184de))) (q (q (w 0x1e44320863d0876 0x9bc3798ab70ed6 0x16ec2db863c8a8f 0xae432b85478a8e) (w 0x613780070002 0x16de0ed81a90401 0x1e46019801b040d 0x151e13785b70a8d)) (q (w 0x18f421d85cf0759 0x2adc3b5860f0c82 0x195c15b86fb0de2 0x2fb400087910a8e) (w 0x2e8c26f8bbd08e2 0x13b45e7400184de 0x2ef44c681db0402 0x78410245478ec6))))))) (q (q (q (q (q (q (w 0x2ef42a38ae68b6f 0x2b8431e454789be 0x151a5c5c60f1443 0x11642db84e90066) (w 0x9bc2d58ba30002 0x151e0e183408003 0x1d8c27682530402 0x9bc3c883ad15ce)) (q (w 0x1bcc3b584710b56 0x16de26f8bbd17da 0x18f45e7c5dd0681 0x1e4427683ad0b6e) (w 0x1d8c2d5826f08e2 0x2fb4379876b15ce 0x19022dbc4df177a 0xfc21d820504a6))) (q (q (w 0x19342db4bd984de 0x62d58bd90002 0x22dbc4e90f55 0x16ac1f5826f1716) (w 0x2a6c15f88d917ba 0xa041a2837e8003 0xadc37d43eb82f2 0x14dc28a865701b2)) (q (w 0x1eac22283ad0a5e 0x137c5de847117da 0x19541a28a1e81b3 0x36434387aa91b3) (w 0x1e243d288d917da 0x2b1413187010ed6 0x5e426f8bbd0e22 0x108c213852e81b3)))) (q (q (q (w 0x2e8c1f580d891b3 0x3f40198aa7155e 0xdfa06cc17911b2 0x5e406c826d068e) (w 0x1fb41d640018002 0x1bcc4c6876b056e 0x294432b40d995ce 0xeb42a38baa87d7)) (q (w 0x1bec378875d0ed6 0x11c406c83eb056e 0x85c1a04547977a 0x1d8210bc763131a) (w 0x86c1a087618016 0xc0410b8ae70432 0x85e5de85470caa 0xeb40db8bcf0aa1))) (q (q (w 0x1bcc3b1898d0ed6 0x1934343847115ce 0x2f742d582170c96 0x86c1804217977a) (w 0x1bec3d582b70d0e 0xa04222878d0f16 0x13b4274821706fe 0x3540a280330a5e)) (q (w 0x3dc07e81490296 0x40348165154e 0x137c5de82bf1746 0x1a601980fc8003) (w 0x257210bc17911b1 0x110c32142198bfe 0x151e35387890b9a 0x2a9c54483470e22))))) (q (q (q (q (w 0xd1e2d58ba30502 0x1e6c131860f0dfd 0x1f0428b4a1f89fa 0xa0450f8a2094a3) (w 0x8140ef81d6943f 0xfc1d08b610a2e 0x1ac39d85470f82 0x1e4454d82bf0e22)) (q (w 0xfc378854683af 0xc0410282b70572 0x18f40eb824f04a6 0xdec18886a70b9a) (w 0x287c1fe868909aa 0x2ef454d84710f22 0x287a0ebc16b0502 0xd1c0b581d708ae))) (q (q (w 0x16ac5d18bbd1536 0x1734207864283af 0xa0454d81d70d4e 0x58c54441d78b56) (w 0x10a432041df8692 0x77c0eb824f8846 0x25520ebc5ab0502 0x25620efc6c10d7e)) (q (w 0x77e0ef896d0dae 0x25621a3c9d911d5 0xd1a1a4c6c30db6 0x40ef834903ae) (w 0xd1c0ba80fc8003 0x401c8b630692 0x604783a30606 0x2a420ebc2fd059d)))) (q (q (q (w 0x19cc0eb81df8d86 0x8407d4303814e 0x14f42bc43478046 0x151e1588b3489ab) (w 0x29523c8c2b11785 0x23ae3428791178a 0x68c282860d1705 0x81c102852f0c82)) (q (w 0xe40bb82830882 0x16ac3c888eb00c2 0x2952475c685178a 0x80a4ecc6d91212) (w 0x9343594a1f807e 0x19cc4ec81d69443 0x1a145e280bb014e 0x2cd62df830093b3))) (q (q (w 0x1eec35981170c3a 0x54c1ac81e50266 0xa9c36c8bc310a6 0x8140d182cd03ae) (w 0x1ec25b0c685040e 0x2a1408b86b307d6 0x242409982b106b2 0x13a40eb86d910a6)) (q (w 0x234297850508d6 0x2e0e0328685014e 0x3740ec89fd1295 0x2594158835905b2) (w 0x16640eb86d91242 0x3ec5c18b610b5e 0x184032803902ee 0x19cc18188eb13b2)))))) (q (q (q (q (q (w 0x2ec05680b7014e 0x19cc1a481d680c3 0x1b6c47e8a548607 0x2f14053867303ae) (w 0x299c4a943498d0a 0x17341ac8a850c7a 0x197433086db0d4e 0x76416681d7054e)) (q (w 0xd2401c8283040a 0xd2605386730b56 0xc0c1a48be503ad 0x405380bb00c2) (w 0x61d18673011e 0x1bec562860f156d 0x4c102406182a6 0x2fb45f4408f8402))) (q (q (w 0x2b121a4c4d10607 0xe8e3218b810882 0x3da000c0011045 0x23f60b288eb8292) (w 0x8124ecc1b70aa1 0x77415982dd01e2 0xd841af8ac494ab 0x600089da96c3)) (q (w 0x2e0644885f31119 0x22aa10cc5f90431 0x27e25c1c8af0be6 0x5a407e4b8b8be6) (w 0x9d410341698072 0x2e2e5c58604979f 0x1fda5ecc5010d69 0x2af422140018002)))) (q (q (q (w 0x18f43218253157b 0x6000800c97cb 0x263422c80ad08e1 0x176c2e7854d15ce) (w 0x2b406a80f697d3 0x2fbe2ed87aa97d7 0xb6a1f7cbab07de 0x183c31e4bf186ae)) (q (w 0x81c0d1820497e7 0xb644dc82da97eb 0x6cc0ee820097ef 0x2a5e0198a968367) (w 0x2f7a5fcc1b30df6 0x1e9407e811902da 0x2b1413180330e56 0x187c06b8be710c6))) (q (q (w 0x77434286b509a2 0xac41ac82d903c2 0x29663388a5897bf 0x271a5f3c00113cd) (w 0x1c425fdcba3177a 0x1bec3d580d50c1e 0x110c3c6878b0f12 0x36206ac6430c7a)) (q (w 0x155c32889c717d6 0x9bc0fe85511756 0x3f4019803901aa 0x1eaa5fecaa701ee) (w 0x6045e487330c1e 0xae422c80a497ff 0x110c019878d0df6 0x4fc09e8a8f01f2))))) (q (q (q (q (w 0x190c31e808b17fe 0x276629c89d89803 0x27641a38bbd17f9 0xe4c29b899097fb) (w 0x2b405d846f0a9e 0x2ff64ec834717fa 0x300e21184290c75 0x13ac27284f517fa)) (q (w 0x1c4a5fec67f0bb2 0x3f45b58039157a 0x2af65dd8347154e 0x195c54281dd0e05) (w 0xac41ac82d907d6 0x29c2358133022e 0x25443678963157a 0x19fc27584e509ea))) (q (q (w 0x1c0e5fe8901125a 0x774602c35905b1 0x1c0a603c98d056e 0xc845fe884f0d4a) (w 0x194405280d88e07 0x15445d585570ca6 0x2a3c07c803303fa 0xa0c5e4813f027a)) (q (w 0x2e8c5de8c0104de 0x2a0c4c64bfd93b2 0x194c1c9853715ce 0x2b405d846f0a9e) (w 0x13d460189d917fa 0x19fc2ec84eb09ca 0x22c3894bfd8642 0x258c5dd8bcb1792)))) (q (q (q (w 0x139427a89510d9e 0x2404496867f09d6 0x1c0c5fe86a51002 0x195459a47038642) (w 0xeb422184710c76 0x514378876b0f12 0x9bc5e68beb0292 0x3dc553834701aa)) (q (w 0x35607e80390066 0x1c4e0a481450601 0x190c0fe81fb0361 0x1c4c38887890886) (w 0x14fc10d85c30c1e 0x2a9c1a380d5056e 0x35607e803901ee 0x19441e085790a2d))) (q (q (w 0x11c4501826f03f6 0x110c1d6863b0c86 0x1f043ba878b0ed6 0x3541ff87ab0de6) (w 0xe40198aa7157a 0x1bdc07d40d581fa 0xb32307c443007e 0xa0c22146f7854e)) (q (w 0x263431e863b0f1e 0x1c4e32b853f0b76 0xd1c4c6878f0c1d 0x14fc32b460f9806) (w 0xf9421f860f1003 0x1bdc1a38713007e 0x80c07882dc8c1f 0x263432b81ad0352))))))))) (q (q (q (q (q (q (q (q (w 0x11ac37b860f15ce 0x29c05680bb08de 0x300c1a3854301aa 0x13ac27284f50f22) (w 0x1b3c49a40d58cfe 0x271a307c92b178a 0xb7413782830292 0x26340ee8a5505b2)) (q (w 0x263c06a471395ce 0x3e40fd82de81ab 0x9bc5e48141027e 0x4f418049359746) (w 0x16fc15b813d8282 0x2e8c31e8c0117fe 0x258e60189351806 0x263e141808b0c85))) (q (q (w 0x2fd43c5803f0885 0x258c3218c010f56 0x300c272898f126a 0x1a945de8ba30cfe) (w 0x1cc40c049358642 0x14fc2e086f1027a 0x139423586570e26 0x1e4419084f5131e)) (q (w 0x2a0c05d80ad0cfe 0x24d435280a70dee 0x1c0c06a84eb0c1e 0x35633f84f511aa) (w 0x1aca09ec78309f5 0x36c07d44fb8c1a 0x3543fb453f82ca 0x2f7a06acbe7062a)))) (q (q (q (w 0xac432b45c196d6 0x183e29b854f08d2 0x462381c31511a9 0x35c180835b0e56) (w 0x8f410a82b106b2 0x3e430789510bea 0x25645b585c10072 0x255444586cd053a)) (q (w 0x183e5d183fb07f2 0xd6c2df872b16cd 0xac41ac80d70d66 0x2dac2e0803901f2) (w 0x183c37186cf12da 0xd6e1fd83f91746 0xfae158835907d5 0x4cc366811712b2))) (q (q (w 0xfaa1fcc84d12aa 0x214c4b68133022e 0x11ac1fc86e30d9e 0x25621adc35b014e) (w 0x1eac36687a117c6 0xfae5de892b12aa 0x1eac5b587a117c1 0x1b8c367893112da)) (q (w 0x2b9a1f5cbbd07d6 0x2424498896d180e 0x23dc37186cf1012 0xd6c1f580ad0176) (w 0xc8427584e509ea 0x1aca1adc67f063e 0x1b8c47b43eb86b2 0x17061ff87b887f3))))) (q (q (q (q (w 0xc02307c7550515 0x1a941ad471386b2 0xac4542435b8e06 0x3541ad87f68e07) (w 0xc6c44d40d597ce 0xc6c44f435b862a 0x1c4a06acbe701aa 0x72455647318562)) (q (w 0x35441147838752 0x36c07b40d593b6 0x271a498cbcb1013 0x24d63d58b611772) (w 0x3fa4acc2d70409 0xef424f4963853a 0x263e3d38bfa92db 0x29563e98841138d))) (q (q (w 0x2af655b85390df5 0x2fca59ac0bb0df5 0x19442bc4b6784de 0xac406d8bf096d7) (w 0x2a4e1588a9297bf 0x1ec25f0c5370a9d 0x9341004be3849a 0xae412c4bf184a6)) (q (w 0xade15b87ec8573 0x4e23f6c31b1149 0x14dc5cc4bf380b2 0x2ff622c847097f7) (w 0x238447289a310f9 0x23da472c315063e 0x23945f34bff8d96 0x239606a85ab0b4a)))) (q (q (q (w 0x1b8c27589a31205 0xb6459688889207 0x225c15883591596 0x1b34481831f1106) (w 0x225e2d785ab13f2 0x2062481c50115f1 0x20b441889a3063e 0x16ac2d288e5112e)) (q (w 0x3563fb8be701aa 0x276a44bc31b1155 0xd5438040d581aa 0xd64542435586ae) (w 0xd645c948e58562 0x110421b89c8965b 0x195a4e4c6430c7a 0x19ac5be4b938b76))) (q (q (w 0x19a40f8858296fb 0x30062f08b9883e3 0x1252601c5070d61 0x14644db4c078cbe) (w 0x30260648ae4936f 0x2a12605c1e50af1 0x302e2cd8c0b0ca6 0x30361d5876d0e11)) (q (w 0x303e15982b502a5 0x30460e182771501 0x304e22d845d1321 0x1aca5fdc5d717f5) (w 0x2cc07e4c158c9e 0x26a41e04c178066 0x26a62bb857503c6 0x2ada60cc1c70aa5)))))) (q (q (q (q (q (w 0x306260dc3c10eee 0xf7214fc1c7053e 0xd4416d4c198c5e 0x1a144674c1d8552) (w 0x308600982c4983f 0x8a2611c1d10589 0x1dd41e0425784ae 0x309e17589de984b)) (q (w 0x276a614c55f12b9 0xc5444c4c2b862a 0x270c2ad4c2d864e 0x302e1df8c0a9387) (w 0x1992617c16d01ed 0x25f44314c3188c2 0x30d60bc8aa69867 0x91a14fc0bd053d))) (q (q (w 0x1934601424783ca 0x30e62ee863c986f 0x30ee21d85ad0c81 0x2e2626f84e91711) (w 0x2e8261ec3bd091d 0x19542454ba1838e 0x2bea61fc0dd1596 0x1a0c3584afb8882)) (q (w 0x310e32885749883 0x125a622c2650411 0xe7c1ee4c4781a6 0x312e34189c69893) (w 0x2dec35b868116c9 0x118423b4c4d8c22 0x2ed62e78bb4989f 0x31461a9827106fd)))) (q (q (q (w 0x1222629c55b1191 0x71c4644c5588aa 0x1a046254c579132 0x3ae07581129897) (w 0x15e388870f00ad 0xe8a387ca7b04bd 0x183434189c7082a 0x28fc0b3817b0c2a)) (q (w 0x15d262cc37f0d6e 0x3a262dcb7b0c96 0x14ac3204c5d82b2 0x126c62e849498bf) (w 0x318621d852e98bb 0x218a165c0c90595 0x29fc16e81c5036a 0x318e01f82a903ca))) (q (q (w 0x1be2632c3c30a05 0x184456146f98b12 0x129433b4ac38b12 0x10ec2c98a5a98cf) (w 0x185430689c698d3 0x31b61cd847c98d7 0x31be2d081c70401 0x22f214fc3a1053d)) (q (w 0x71c5394c718742 0x56c1c44a738bb2 0x31c23f4c738686 0x31de60782dc98eb) (w 0x32c63ccadb08f1 0x25664ac80fa98f7 0x54a63ec0ad01f1 0x3e463fc0ad0176))))) (q (q (q (q (w 0x320e33485829903 0x11e2642c0a70ded 0xefc5824c878196 0x19ac62e4c8981ba) (w 0x32362308c8b894a 0x2b12647c6550919 0x195416e4c91981e 0x324e06e83bf091a)) (q (w 0x126a64ac2e7058d 0xb742bc80d3077a 0x32660fc80f8992f 0x3ea4c3c1e1130d) (w 0x19ac6334c9b82ee 0x3276306863e98cf 0x14ba64fcb6b0911 0x190a650c0870106))) (q (q (w 0x1e2651c085010e 0xa6454a40798306 0xa8c171820a994b 0x32a63388582994f) (w 0x155a03cc18f00f1 0x6f437d4cab838e 0x1bc43b583aa995b 0x2af629b8abc8ed7)) (q (w 0x2adc38a86810cad 0x32c63298550995f 0x15345f4845708e1 0x11c4328854e9967) (w 0x32de05582c4996b 0xb7265cc1c7055e 0xaf45bf4c999932 0x1a4c00642bd8816)))) (q (q (q (w 0x32f61a886b49977 0x141c2ba864b0d61 0x270c12f4cbf877e 0x2a8c35349c38cd2) (w 0x330615d83089547 0x330e199832511d1 0x2461058091041d 0x170a14fc5a7053d)) (q (w 0xb82662cafb0c6e 0x27e2663c2b106b2 0x1b7c4fc4cc98da2 0x16242a84ccb91aa) (w 0x142c35a45898a6a 0x11da666cb61158a 0x1b4449f4ccf872a 0x29342ad4cd19286))) (q (q (w 0x1a4c6604cd391c2 0x335636388f69983 0x3266bc9df1855 0x19ec5bd4cd98d7a) (w 0xd4c30d86b299b7 0x33762ad88aa86a7 0x20fa5b5cb6b0919 0x19ec3584cdf8642)) (q (w 0x13e027820e99c3 0x141c51f864d0911 0xe7c1d2899099c7 0x339e21e83e499cb) (w 0x2b22674c0cb15dd 0x14ba564c58d0a6a 0x2440274ceb887a 0x2462c68b72809f))))))) (q (q (q (q (q (q (w 0xb1c5b9c2bb13b5 0x164c3088cbe99db 0x7342ee85888b27 0x32fe34289da8b13) (w 0x32ca1e4c02f0791 0x194458b4cb3837a 0x33be2e6863a962f 0x9ae2ee826b0c79)) (q (w 0x306a678c6790d4d 0x123260dc5070a0a 0x22431f4c439886 0x18e4662463f8116) (w 0x22842c988a68c73 0x199e3338a90998b 0x3ae037804701d5 0x3da649c1e51925))) (q (q (w 0x3746174cf3932a 0x33d61d9847a985f 0x324601c80331921 0xf321e5c02f0795) (w 0x8645c043cd805e 0x2e0606288228433 0x220267bc0cb0fed 0x9c4d04cf9974e)) (q (w 0x161633485849343 0x2d622c6c58d1569 0x17ec6524ab5856a 0x60fa800096b3) (w 0x304a52ac84714a9 0xe343b54c138722 0x29ce2ca8a728ed7 0x280260dc4271835)))) (q (q (q (w 0x109c5b24a01941e 0x23ce3b488f2941f 0x308259ec4271679 0x944c34b658182) (w 0x2bee2118afa930f 0x3392610c42918d5 0x846484c6b871a 0x2e1e2d68b869923)) (q (w 0x182652c2a916e1 0x109c1a440618852 0x272612789c88693 0x2f925e8c42717a1) (w 0x108c31c424f849e 0x24d65e289348c73 0x3625e6cbbd1799 0x141c62c40d9871a))) (q (q (w 0x1fce21387f297cb 0x3166016802f0b01 0x2ad2672c69913b5 0xe3c60d4ab5815a) (w 0x2e1e0e18b869837 0x326a1a4cbbd0691 0x941274cfb8072 0x1fce5e187f2849f)) (q (w 0x2a12477c11f11dd 0x29c5724cfd94c2 0x2cce599817e99ff 0x34060e281b50df5) (w 0x26ca681c03f01f5 0x171c5a54d058576 0x1a7408f83089697 0x34265b982cc9a0f))))) (q (q (q (q (w 0x342e35a82550d61 0x32d2686c7cb0599 0x34462d18d0f8742 0x2e1a689cc1b0ae9) (w 0x1df411a4b878742 0xd961b283048efb 0x3456141826f141d 0xb1268bc0bb0f05)) (q (w 0x32ce05e8c231966 0x1a9a68cccb10589 0xb2268dc5ff0d22 0x164c43b4d1d8576) (w 0xf456e487390e6 0x27b64f682cc90ef 0x347e25884c30791 0x2482690c5d90aad))) (q (q (w 0x2472691c95d0b4e 0x348e69185a10b5a 0x34964578b7b1159 0x2194435887310e1) (w 0x141c57c487390da 0x21b443588751a4f 0x5e4518881a9a53 0x34b61548aca9a57)) (q (w 0x2552695cd2b06fd 0x216a697c86d0502 0x1ad2698c8af0502 0xfc1024afd95fa) (w 0x34d606282ce9a67 0x34de49d80bd1059 0x22ac42d85a51161 0x34ee1a88d2c9a73)))) (q (q (q (w 0x15f2602c2b11809 0x35c16e4d3d8cd2 0x4e44214d3f856a 0xaa41a882d89a83) (w 0x35160648ae89a87 0x15e26a3c1c70405 0x79416f4d49890a 0x35360bd87049a97)) (q (w 0x353e021870b0e01 0x210a55cc2bb1571 0x14e40d84d51818e 0x355669a88429aa7) (w 0x31826abc2bb1581 0x1a4c3534d5982f2 0x35763268bae9ab7 0x34626afc107058d))) (q (q (w 0x62c1c44d61838e 0x32de65b86fa9ac7 0xb726b2c2e51339 0xefc2444d67930e) (w 0x35ae14b80fe9ad3 0x1dea6b6c18b11e1 0x1d8c19e4d6f931a 0x35ce00a87869ae3)) (q (w 0x26f633482f31379 0x35d634982190d4d 0x24ea6bbc40f0a5d 0x22026bcc887178e) (w 0xa7c49f4d7b8bfe 0x35f6192884a853f 0x2f1a6bfc32510a9 0xbd45764d818d26)))))) (q (q (q (q (q (w 0x36161ca8c4e9b07 0x24826c3c5a10aa1 0x23ba14fc95d053e 0xc6c4ed4d8988ca) (w 0x36362f7823c9b17 0x25da322c6450ab5 0x25c10849778946 0x2f455740938126)) (q (w 0x84635e8a90812f 0x20fc6c7c31913b5 0x364e2058b7e9b23 0x36563d9839703e1) (w 0x330c42b8327107d 0x3666193800c9b2f 0x2a426cdc1f10f65 0xc9c46a4d9d8d32))) (q (q (w 0x25a419388e29b3f 0x368e19188809b43 0x1ebc0c24da591aa 0x284e3d78a12830b) (w 0x2bc214ac7af0529 0x1ebc1484af18f5e 0x2c6e3d78b1a8523 0x1fa2527c7af149d)) (q (w 0x1ebc14747e98f5e 0x2b1e3d78ac6851f 0x2a8a03cc7af00f1 0x1ebc5064aa38f5e) (w 0x25de23089768f5f 0x2162506c4d10a29 0x156242cc86f1642 0xe6c23f486f9716)))) (q (q (q (w 0x52407d4b21814e 0xac017849a9b4f 0x36ae187885c9b53 0x36b636086cb12d5) (w 0xed61da840b0729 0x169448e4daf8abe 0x2e9c3534db18b5e 0x236c18788c29b67)) (q (w 0x36de19389429b6b 0x20f26dcc6030451 0x36466c88325061e 0x207a312c6250b0d) (w 0xd2c4ed4a319462 0x36ee17986768697 0x61e0ca81870f01 0x36f624f8691085d))) (q (q (w 0xf8a1dbca9f076d 0xc944214dbf9342 0x370e0658a449b83 0x2dfa477c46311dd) (w 0xc9c43a4dc58d26 0x2a8c2f8825e9b8f 0x270c4558b8710f2 0x216c45986d1115e)) (q (w 0x1ac2551c8a51142 0x21126e4cd0b0f62 0x2d3c44f4dcb89da 0x36ae6d5885a9b9b) (w 0x227a378c6f10e39 0xedc515471d9b32 0x14dc29c8b88876f 0x71c1d0855316de))))) (q (q (q (q (w 0x28d651a8a5e9457 0x21e252fcdc710b5 0x28be51788b30656 0x22fc45e8a2b1191) (w 0xc3c6d888b90fc6 0x31c3fb4b6f9b56 0x1a9c2fc86ec9713 0x371e20f83b89b57)) (q (w 0x1a3c3488abf076a 0x229a347c0c70272 0x2e7443d4abf973a 0xc4c41b4dcf9112) (w 0x9c58287f89ba3 0x338c47c47f98046 0x10945bc4b05871e 0x374e2838c5496f3))) (q (q (w 0x375629b85b50aa1 0x375e6bb84df0f55 0x1ad413686811629 0x37661bf8a890d6e) (w 0x1f0c27f83fd0c39 0x5c467543fd8f3a 0x19ec283894e8f3b 0x276a675c6b30d6e)) (q (w 0xcb40064ddb8626 0xc4c6c888989bbb 0x37866d1889e9bbf 0x378e14085ab17c9) (w 0x35dc297827f173d 0x19646d54b9f86fe 0x9b41df87b09bcb 0x10941bf8d77173e)))) (q (q (q (w 0x37a6191889e9bcf 0x123a6becd7d114d 0x2cca6f5c023004e 0x17cc3764ded8106) (w 0x141c2444def8d4e 0x23e61c7839111f2 0x1eda6f8cca1040d 0x12f44244df38a0e)) (q (w 0xc9c4a7485590aa 0x37de19389249beb 0x35a26fcc4bd0fed 0x283a6fdc50708aa) (w 0xd4e35983530c2e 0x2cea6fec4ed1085 0x37d44534b3b84ca 0x1f161cc87c49beb))) (q (q (w 0x22ba55fcabf1131 0x12c43db4cc5998a 0x13b42c988529bff 0x2342974dcb9b96) (w 0x380e47f8daa9c03 0x30026e7ca471b9e 0x22b2600c5350b1e 0xc3c4654da19b42)) (q (w 0x377e0928dde9c0b 0x381e4568323111d 0x2522702ce051159 0x32841024e098a0e) (w 0x38360a4848a9c17 0x2242701c0c71c05 0x383e44488830b26 0x2112708c68517b1)))))))) (q (q (q (q (q (q (q (w 0x384e42888530b26 0x22b2707ce0f111d 0x12c50b4cc5998a 0x38560638478942f) (w 0x122a70bc0290221 0x192c5d74d5d9aba 0x1c240214e198aee 0x38761538a849c37)) (q (w 0xaec24f8e1110b9 0xb32708c2cd0cc6 0x38461a88e111c3a 0x3876131827f011d) (w 0x3943918727181e 0x10a430d838f0a16 0x15e415a8a610046 0x2a146a589831302))) (q (q (w 0xf2c7084e1f83ca 0x19741664e11879e 0x2b9445b4e119c22 0x388642f81e5180a) (w 0x41c1e784c51c22 0x387a708c2f70206 0x21944918351161e 0x16641a88e1e9c47)) (q (w 0x12bc4e8886b1c4b 0x23724e8c0ed1c46 0x38444e888d7095e 0x14043428cbc9c23) (w 0x198c15d849f1196 0x12bc1e582cd0cba 0x41c70888e31292 0x33f2708c2f70206)))) (q (q (q (w 0x15cc35b4e238a0e 0x193c16c8dd31c4f 0x141c4348351197a 0xbdc08382cc9c53) (w 0x38a41a88e229c57 0x1ab42bb4e2d9c22 0x38b47104e2f8cae 0x1ec2710c2f7020e)) (q (w 0x1adc16c8e2d83c2 0x193c340868309d2 0xd4465e8e319bc6 0x24bc43888e3127a) (w 0x38844b38805120a 0x2b12708ce110a0e 0x1eac1bf8bf104fe 0x14dc27485290d66))) (q (q (w 0x14141d085530c96 0xe844414e218a16 0x192c65e4e33911a 0x38cc7108e358aa6) (w 0x1f6c442887f1106 0x3122710cdb1111a 0x149c1ee4c499342 0x443c14e338742)) (q (w 0x784380870b0086 0x804103816702f6 0x154a71bc5a506fe 0x10a458a4e398752) (w 0x298435b86811506 0x303c16c4b15997a 0x38f618889da9c77 0x38fe45e83111105))))) (q (q (q (q (w 0x127c720c5011979 0x19745b983970d0a 0x40e0818e438cc6 0xb6434281d914d9) (w 0x19741538103118a 0x384417b8e2b0576 0x16dc3ba410386a2 0x10941e186810d06)) (q (w 0x12045828dd3147e 0xf3c2b287f7084b 0xb6c07089868b6f 0x16dc7084a6d85b2) (w 0xd440818481098a 0x260471686b28207 0x154c27484df0c96 0xe840e18b8717f6))) (q (q (w 0x2e1e0448e008b6f 0x247a081c10311a9 0x169c5154e01963e 0x37ec0f888e29c23) (w 0x238e46d88dd11ae 0x54a081c6750205 0x39439187271c3a 0xacc15a814b0c36)) (q (w 0x2a1467e8d4b1306 0x26ea4c1c35103ca 0x19845e349bb8576 0x1bdc16c4dfb859a) (w 0x352c4c08b2a8def 0x2cae0f2859919fa 0x4ca599c08b1665 0x10542ab4e1d823e)))) (q (q (q (w 0x1bda716c3a71c57 0x40c47b4e4586a2 0x391e0f889528207 0x387c7028d811c0d) (w 0x28ac4ad4e0581da 0x241449788ad123e 0x3682515ce1f100a 0x3b45158e051c3e)) (q (w 0x248a6d0c4c50902 0x2c3e58789670b36 0x387c49e4da19b42 0x13142408b0f1b42) (w 0x27444a44b0f81da 0x3686711842493a3 0x27446d08e231279 0x274658783cf095e))) (q (q (w 0x2f1c587c69313b5 0x227c6f0c30f1bc2 0x36ac42c8e209c0b 0x381e1918b6f0d26) (w 0x32f43598b131c65 0x16dc43c8dab0cf2 0x3814703889d1156 0x274426286710aca)) (q (w 0x387e3498daa9627 0xc8c6f08b6f1106 0x3082441cb131142 0x220c38e4b1389ea) (w 0xe4c5e28abc9107 0x30427484df0c96 0xe8456785530162 0x25b47194b6f838e)))))) (q (q (q (q (q (w 0xb7c53080d30a02 0x37846fb4e2185b2 0x220c6d885af1142 0x7ec296837e9107) (w 0x243a6fbc3e107ba 0x1eda441c7f71106 0x38ce1e78565084a 0x38ca6b7cd6f0785)) (q (w 0x5ec58a4e49895e 0x25ec5cf81e11c97 0x378c34086830f8e 0x24dc4a08507197a) (w 0x22943fa88f5124e 0x220c1e784af1c92 0x220e46a89d10aca 0x220a4e8c67b1979))) (q (q (w 0x23541a881031a6a 0x1b444e1488393ce 0x39361408be49c93 0x24bc36889650b5a) (w 0xd446058805120a 0x20161a88e491c02 0xf72497ce110c09 0xe3c1c689090876)) (q (w 0x392621486b69c03 0x348c7248e01125d 0xaa454185070da2 0x348c726492f86a2) (w 0x245c36889211a47 0x2014541892f11da 0x2a8a402c3510552 0x228460588ad0cd2)))) (q (q (q (w 0x2a8e3498b4e925f 0xd443db8805125d 0x348c49f48058d3e 0x302c49e86d11386) (w 0x23d449389371232 0x34d41a888050fea 0x201668f84c30962 0xc9c58f81f112d1)) (q (w 0x349c459492f86a2 0x24be6fa8351125e 0x24ba49ecd1d1855 0x347c25888051a6a) (w 0x130c258810311c6 0x23dc4f388831a3e 0x11f420583988207 0x1bb42f483b914fa))) (q (q (w 0x1a9c09c8def0842 0x12ec25e81090d1e 0x387c44444b1818e 0xc3c191868f918a) (w 0xed423e4805914e 0x37bc53d865f0d22 0x32f46d88a8c9107 0x2164449888d0b9a)) (q (w 0x2a8c1918dab0d4e 0x2e6c35348e38a0e 0x32f433c864b1b56 0x220c4718d391156) (w 0x12ec06388050a0e 0x279c08184bd094e 0x40c06384b1059e 0x2c540bd8de6900b))))) (q (q (q (q (w 0xc5446248e383c2 0x270e28389d0925f 0x1ba24e8c86b10ea 0x235408184bd100a) (w 0x156420b844c900b 0x222c70f88c6889b 0x22a42acc323061e 0x12f406384b1059e)) (q (w 0x12c640288df0206 0x22a46048315118d 0x237c2588957064e 0xb7a081c103100a) (w 0x1fda258c023004a 0x40c421880589da 0x1a043418b9e9547 0x2e6e1a88a89197a))) (q (q (w 0x2e7e15d8d5f15c9 0x3472691c1671a99 0xbb468e4d27814e 0x387c18988c69a73) (w 0x353646f83291116 0x5be13f816f06fd 0x21341968d4d12ad 0x353655188df0206)) (q (w 0x23964728b9f118d 0x391a6afc2bb1b89 0xc94454886d11ca 0x237c4268d4d1a3e) (w 0xb6246fc1031546 0x1adc340868311c6 0x25ec6718a3f14c2 0x141c60588e59bc6)))) (q (q (q (w 0x2104425884506a2 0x215441b87d3108e 0x12246f386b68fa7 0x19343408683160a) (w 0x141c1a88a89197a 0x1f4c0b987b7108f 0x129c25d810308ce 0x924625485591be)) (q (w 0x25ec1bf879d1aee 0x5cc65e864f05b2 0x21ac432850706a2 0x215443388610fae) (w 0x129c23381030fa6 0x23dc46a88df0976 0xe9c2e085e48207 0x2a222e0c6271432))) (q (q (w 0x21e23e9c7b11a46 0x227445585b71b56 0x21566d883511c0e 0xdf44c3850b1735) (w 0x38dc05880c104fe 0x24743e381c7159e 0x12c447689171142 0x76454548df86a2)) (q (w 0xe8471086b31bee 0x2154455865f0cf2 0x28ac33888df1c0e 0xd4407684811c4a) (w 0x21563fb8e051b62 0xb6c0ec864f13a9 0xb6248bc67105be 0x140453086b71652))))))) (q (q (q (q (q (q (w 0xf1c48b80d31662 0x389442a87b30ce2 0x12041a8810301da 0x215638e89e7121e) (w 0x378455f86931bdd 0x3684712894893ab 0xd4407683cf1c66 0x378c72588469293)) (q (w 0x251c496850712f6 0x2c7c3e38b6f03c2 0x211e1a884b1160a 0x38c2496c25305b1) (w 0x228c2838a3f1c46 0x36c446f8847114e 0x2c14076894913aa 0x211e1a888550962))) (q (q (w 0x1adc340868311c5 0x28fc7118de30f8e 0x2294283897b19c6 0x12c45828927126e) (w 0x211c38e48df86a2 0xdfa423c85511be 0x243a46fc15b04fe 0x348c6304847908e)) (q (w 0x94c2748b850f62 0x1a0434187c70d6e 0x141c7148425197a 0x1f5c434886b10b6) (w 0x2154423886710c2 0x19e46f7484786a2 0x7ec6df4855997a 0x14a4293837f04fe)))) (q (q (q (w 0x142c722886783c2 0x38941a885af10aa 0x3b46fd8ab91c7e 0xb3242ac481018a) (w 0x232c30f80d31c86 0x31442a88b51572 0x215607684811c4a 0x197c33c8e410929)) (q (w 0x16dc4478dab1bca 0x24144ad83cb123e 0x36c41a884811c4a 0x223e65f8cbc8b6f) (w 0x142c1a888670ded 0x38940628ab9111e 0x1bde6d880ed0902 0x187c28080d315a9))) (q (q (w 0x1bdc55c88bd111e 0x16de07685b70ce2 0x2d7a37bc0d3122d 0xb6430488cb03b2) (w 0x32f453086b70d0a 0x1974588486786a2 0x232c30f80d3059a 0x2cc2447c4811c4a)) (q (w 0x223c37bc3c70dee 0x16dc55c88670a02 0x3141a8810310aa 0x3b42408e25108e) (w 0x2be460f8cbc8b6f 0xc54465485586a2 0x23c021486792d2 0x2bfc16d488f840a))))) (q (q (q (q (w 0x19c416682a70cc6 0x2ae442a88670a02 0x40c0768e250b6e 0x120442380c506a2) (w 0x154c2da8c6a8b6f 0xacc15a8cb10d66 0x1fda42ac64f0ca6 0x72471c45b78b6e)) (q (w 0x16de2db890e90cf 0x344a45acae10c4d 0xdfa355c6810d56 0x1704482c17b04f2) (w 0x1acc5bd83530c2e 0x28641d083a70d56 0x170629a858b0a0a 0x1f4a2dbc5b713cd))) (q (q (w 0x10a40f08b8509d2 0x1adc340868305b2 0x2c1435a8cfd14c2 0x16dc6f983510962) (w 0x2e7457288c28d57 0x211c06286ab126e 0xf2424e46ab8b6e 0x193c1e786b705b2)) (q (w 0x38a465e8871084a 0x1aac434886b0a0e 0x13b442183510b6e 0x305416c449d8fee) (w 0x1aae124824d0b6f 0x154a24ec49d11a9 0x2c4060846f157a 0x1bd23e9c1c7159e)))) (q (q (q (w 0xef462346f583ca 0x245e17682ce908f 0xbb433b491f818a 0xd4458f8d948cef) (w 0x184435b4927893a 0xb224eac3511293 0x227a515c0c505da 0x1274493891f923e)) (q (w 0x2a2e1cb857c924f 0x19a4551c6771165 0x19ac5514ad592d2 0x2dec3278a849547) (w 0x249e493884295ff 0x27e2588cd5f1bb5 0x5cc54449d593aa 0xbb45764b6f86a2))) (q (q (w 0x27545b788af12ca 0x2c424eac3250da2 0x2c425b7c66b0056 0x19ac5b78497005e) (w 0xd4457f88af1296 0xdfa588c5070a02 0x244c33b83511a62 0x5cc19286d11622)) (q (w 0x33f233bc9d50a0e 0x2a8c4a7491386a2 0xcb456a89130a0e 0x40c4938677064a) (w 0x1164072449d893a 0x312c32b467788aa 0x127624e89e69227 0x312a493cbad06fd)))))) (q (q (q (q (q (w 0x1adc35a861509d2 0x1ad43418c2093ab 0x312c3594aa38d6e 0x127446a4ad59842) (w 0x2c463088e18893b 0x3702387c6690e1d 0x2dbe081849d148e 0x2e6e1a88b2b1c49)) (q (w 0xc9442180c71105 0x16942838e349107 0xe6c446888910b2 0xc8c4418c751c06) (w 0x3704081849d16de 0x224c7018d7e90b3 0x40c24e832310b2 0x18242c0887090b3))) (q (q (w 0x1adc0ec83bd0ae6 0x32f43268d430912 0x216443583510a0e 0x238c675485996de) (w 0x38c6f18d430912 0x1f2432686810d06 0x24cc4a78507197a 0x2e6c1938911101e)) (q (w 0x27440768a2d06a2 0x11e242ccb6f10b2 0x40c230889f0192 0x21ea438c49d10b2) (w 0x2152441c895062a 0x141c472485583ee 0x1f7c44e88a3114e 0x25ec6ec488986a2)))) (q (q (q (w 0x5bc46288bf163a 0x5ce42181730626 0x5cc0648e3d1b9d 0x2e6c44484b11812) (w 0x216424e810301da 0x1c120b9c35110e2 0x18743d887c30872 0x5cc487443995f6)) (q (w 0x94c2b9843882e7 0x25ec24486b70a5e 0x1934340868305b2 0x141c1a88cbd0c9e) (w 0x5ce0b989e69113 0x22cc471c9c3114d 0x253c682892e91cb 0x22246f18e4a925f))) (q (q (w 0x2a0c499897b03c2 0x193c33d8b0505b2 0x270e1a88507197a 0x24bc516c32d1085) (w 0x3b45cd89c3129e 0x302461548e591ca 0x23944b788b1125f 0x2164438817313a2)) (q (w 0x32448b4173893a 0x21c61cc8e1490b3 0x118c43885f10815 0x1a4c353841d1c2a) (w 0x21c66d1846398ea 0x3702458cbc70c09 0x12740818b4f10e2 0x227c0648d3890e3))))) (q (q (q (q (w 0x198c515889e91cb 0x216441d49c39c2a 0x23944ed89c30626 0x5cc24e810310e2) (w 0x21c640883988207 0x2396488867b1785 0x247c4e1c1031b31 0x34744ed491f82e6)) (q (w 0xc4c06482ed13a3 0x24f258ec8b310ae 0xcb441d80c905da 0x12744e1891f163a) (w 0x40e46a810302e6 0x327a0b9cafd0f91 0x23da24ec59b077e 0x2cac4c141038206))) (q (q (w 0x2bfa41dc3510b32 0x624075491f86a2 0x62619188d481d7 0xf143808a6b15b9) (w 0x54c3bc81e703d2 0x39439187270e4a 0xa243ab8b8483cf 0x32f4630837f0d02)) (q (w 0x19c031850b02ce 0x18e1a884b103ce 0xe341c985531201 0x168c30241e780c6) (w 0x8b40fa80ed03ce 0x10a421386b683cf 0x2c40f3899a8513 0x120415482c50182)))) (q (q (q (w 0xa246a18c1d095e 0x1d040ea41e786a2 0x12c4031800b0b46 0x18e0d183510512) (w 0x2ef20eac1d10c09 0xe8430244278586 0x18c058845908e2 0x8b40fa80ed084e)) (q (w 0x7544cd8d43183a 0x369408189eb03ce 0x18e48784af0902 0x10944bd817b14e1) (w 0x3040f3c7b71112 0x2c141e782a91506 0x79a3a0c3510512 0x27ac3a08a1b03aa))) (q (q (w 0x2a0c6d28b050512 0x13141e783510552 0x2c45fe406380c6 0x1fdc03188d483ab) (w 0x79e174899e80c7 0xb1a3a0c0c51355 0x15cc16c47799c86 0x10946e986b714c2)) (q (w 0x227a212c3510a0e 0x4043bc493d80c6 0x40c49e82e9059e 0x277c3a08a408203) (w 0xf3c21288a705d2 0x18c0818101098a 0x308a031c7f711aa 0x19e40b941018182)))))))))) (q (q (q (q (w 0x368c6f28dab0cbe 0x249a031c35100c6 0xa245c287b11a46 0x2c520b9c4e90d6e) (w 0x5ec1df825313aa 0x10944bd8dd30d6e 0xa2425885071112 0x18c58287b706a2)) (q (w 0x276a031c3511a86 0x18c44f44259c3e 0x1de63a0884280c7 0x18e031810309da) (w 0x2352493c1a303d9 0x1eca031c7f700c6 0x18242b985858b0a 0x350c6e986b703b2))) (q (q (w 0x37fc1a885071a3e 0x19ac6dd493d913e 0x267e03181031307 0x1adc1df86090b09) (w 0x1edc4cd85071ba6 0xf241a88d4303b2 0x105c07584508b0b 0x16140258ad707e2)) (q (w 0xbcc3688aed079a 0x1142075c10300c6 0x44c1f88095082e 0x372c069804b15ae) (w 0xbcc42588510f92 0x267c07583cd06a2 0x18c17986d115da 0x29d445340eb8206)))) (q (q (q (w 0x3ac45688af1306 0xbcc49e86d115da 0x13b41a8810300c6 0x37f40628aee81d7) (w 0x2354031810301d6 0x1c40f9809280c7 0x18c3fb407188a2 0x24e174889e80c7)) (q (w 0x227a075c0c51085 0x23546cc80931aaa 0x18e031810309da 0x1fda049cc27113d) (w 0x16a45f2406380c6 0x15cc1298b1516f2 0x338c35b817b06fa 0x350c144888912f6))) (q (q (w 0xd441548a83160a 0x109444941f38a0e 0xc8c187868f03e6 0xdf603184a703e7) (w 0x105e41c8e1f1b21 0xc8c20b8a4703e5 0x7ce1be8063064a 0x2b5c1f883b100e1)) (q (w 0x1c617984bd0096 0x276c2318e131af9 0xc94191830f1c1e 0x26fc03884bd057e) (w 0xbcc4de86d1085a 0x18c08181f3097a 0xe3 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,7822257244754672582697),(5,14942159955973048942596),(6,2064508),(32,9740061028098951421956),(33,9740205143287027277828),(34,9740205152083120300036),(38,7969898772232433631384),(39,900821091886612632),(43,1582216129874555527191914881269764),(48,153826074712310752356334116195437035700228),(49,76775054641742658860474465),(52,184665178586120197),(53,14942214005766452543494),(56,5152358504694332827365807521013813),(60,869290396399935622),(71,468400752277372933),(72,463926291855884326),(73,136901748400180),(75,3579051192005664382998),(80,27204003916433218269806615),(106,64079931385063474742632489),(108,1360489751789420792851608668341622488193613828),(114,10256777031044749778962),(116,10604445847),(117,99516071190556),(127,3570132465858263811203232050970677),(128,454910295165779973),(129,9371954901325375021183),(130,9999654948),(158,262472305868963647901279993884),(168,14362566807),(169,14499438098204019703812),(170,122610177753243),(180,184663529318678545),(183,292768063391244305),(185,1416241616779893620145189525537971609086050310),(190,1582186419313723367543556622385158),(194,1013405584475791494),(195,869290396399902854),(196,12885336109),(200,1582186420220897410657437207363590),(205,1008911880453062808),(208,76776013998561125484421298),(217,468400752545832995),(234,46733808017427),(235,9150449851205470584980),(239,16980123774),(243,815249400431616153),(246,10847144907794660253730),(248,136904701427880),(264,16980582526),(267,53331616079897),(268,1139541005369638956),(288,1080989263015518249),(289,1062962223612510365),(291,463918593730748441),(295,18777536198219676280431294076728623120),(299,128654404575399),(300,549493036313624595),(303,9372054006909886062790),(304,4169450606599229276177),(305,14794640053176776130566),(309,4169459613798752444461),(324,8523472958),(327,58337570675921678262050950),(328,1085464828586475654),(330,1085473624947933318),(335,594280135451020834569070125081),(338,905329639786094745),(347,549494685379813411),(348,549493036313698323),(350,75566940577960761782386868),(357,7969952814327645249689),(385,20605184107795874617124120365495451668),(386,104466155389082),(389,614076597166918514918500335768),(419,2147688455),(420,307041169819196846699693965332),(421,102263104741439),(425,172883715212100837664991919292865285586950),(426,14610172621787475607558),(429,105565196886075),(430,69822948040727),(434,869297544165146778),(442,9408965512754617630815),(448,69823436044569111323549849),(453,67),(458,1613958),(459,199),(460,1728646),(465,1416251145683230387555718943855657895103545350),(469,11953868503918762827780),(470,11953940561512800755716),(471,11953940565911115702276),(474,1053968221517553861),(475,626466878703895658916027277460),(476,125358017413317),(477,8412688191692790612104),(480,179226167279687),(481,179227241021511),(482,179227241136199),(484,14362935495),(485,15436677319),(486,15436792007),(500,8781690625512124498057),(501,69827176546363),(503,7971266780119782930207345771823140),(508,16174817376),(510,8275530161273642893085980500541468),(511,14942340130748496445506),(512,1679494),(514,51682885648409),(515,1925254),(517,128657491853447),(531,46733740908581),(533,1080978823225868432),(535,1144037465621479582),(536,255045572327589054522597621764),(540,151102985252886795056965713345359145844742),(545,12396644407632368042000),(546,12396716465226405969936),(549,1080987069898653896),(550,8707894650264905908368),(551,12913288357932669026334),(559,14647120165776485146642),(566,3837377677628765667349),(587,999917878962077846),(590,3800452665382795550758),(600,507911),(618,468430990793293859),(620,698236570053012033175984234514),(637,572024230469525566),(641,53332421566534),(649,12913153249393756520478),(650,12913288357382577635358),(651,13503584176538450182190),(655,1008928926708973726),(656,1080995317913796782),(657,1144036915530088606),(664,51682885672985),(671,53328394526728),(672,14905446649199623692322),(675,21103766315524492824797474534841253894),(684,628950013665657777380083114037),(686,132506520682669),(708,508963389520125997),(710,486445391383535689),(713,4685981958111478079561),(731,69826370846758),(736,95044010452829243480637683580272127417096383362269190),(755,973052910733325468065098907668),(770,1867876),(775,122105640140007374858846224),(782,13503521126143666995246),(783,8523309078),(786,9408947492308324499622),(787,544994935452770340),(788,1144046262788374702),(796,1360499281025226840769628169463433708523732998),(799,508967238280421393),(802,16175194341),(819,16712130686),(827,10256772556582583205911),(837,120897231099483473150951482),(853,69823149514799),(888,10219793473103403728900),(889,14352044320389790793794),(890,495453140528439337),(891,69823657410009292382134334),(892,572019281996062758),(893,14647012050793696116740),(894,14794586003383372529668),(895,14794766178158820032578),(896,14610172612439680614406),(897,56629010063401),(898,15089787958356128956422),(901,3252489),(902,3350793),(903,76776124719558513741570246),(904,14351918195407746891782),(905,4686022466315714117658),(906,14757800630218742456338),(907,10403119255),(908,15052948535398095282194),(909,139653010940059),(910,16912908353),(911,3252501),(914,3252503),(916,3350807),(917,3219739),(918,14610226646838981910546),(920,572024226845114394),(924,3350817),(926,3252517),(927,3285285),(928,99517144998041),(930,3252519),(932,3350823),(933,3186987),(934,3219755),(935,3285291),(939,3350833),(941,3219773),(944,11695532999000167858180),(945,3350845),(947,2555776748051376657561661292544006),(948,7),(949,207996898847158477818741964804),(950,3219781),(951,3252549),(952,3285317),(953,3318085),(955,3252551),(956,99517144965148),(958,10323059698186064803007398237336947566836132839428),(959,16040427691),(960,95668115996806),(961,3837377677625946963973),(962,14499618279578013556770),(963,193140408490553001469529890820),(968,8187830331),(969,119688305279868843976245306),(970,3187039),(972,3219805),(974,436900845800628241),(975,3219821),(979,79),(981,14499618272979467206722),(982,3252585),(983,869292046204256390),(984,277332120402588647808542720046),(985,1884262),(987,1753174),(991,6899861500321755955334),(994,14295400582),(995,4161183782),(996,4161183766),(997,117111143162004),(998,64382089016960940734840968),(1001,17282012691428774789531956165640265734),(1002,8301940138067320078360),(1010,837765198806908986),(1012,58337570662409229239976070),(1014,954862085438341179),(1017,1416263395516071695166875080784786096824303620),(1019,1736788),(1020,14361993223),(1024,549497983914623011),(1026,14227873821),(1028,17594266624020),(1041,1245208),(1053,2576165632285987050293338726137862),(1057,1277980),(1059,999917878961037335),(1066,1416238894354662736677921732251847488329539590),(1068,136903493329049),(1073,193138595101796555179694358532),(1075,3837377684775725506565),(1079,1139536612960370788),(1080,16913162364),(1081,628946083992661255283329531944),(1083,3837359656632314044433),(1088,1409068),(1089,1135009372222005292),(1095,653663775470538107444107870224),(1099,1026919679476400187),(1103,1474612),(1112,139104999546980),(1114,9335178467731242262564),(1117,135802438246554),(1120,8892344075503443116185),(1128,14647012061241271173124),(1130,1572928),(1132,6510207008),(1135,725115278295638033),(1137,64684172749275074948243508),(1138,138546988474418),(1141,283744370790965268),(1143,999919528095211677),(1144,7121298991500185829529),(1145,1697253593662491852804),(1147,1835104),(1148,117656267792451),(1149,12949965645805820968966),(1150,436883800551792660),(1151,138003206545556),(1153,122604070346814),(1154,436884902143959057),(1155,102266125385793),(1157,15369666760),(1159,2031736),(1161,172879727102135833776428634399341684064262),(1162,4169450606598088564781),(1163,136901345616020),(1167,572019281995767849),(1171,10847144907794660253733),(1172,954858789118541908),(1174,61027056500783),(1175,959366236700909633),(1176,572024224965926932),(1178,21103969166863673719611631572235714566),(1188,572019281996005438),(1196,31434395815928970195705864),(1201,40046908306449711013435598026268213301),(1206,9076798001593969721415),(1208,6899884008971761623103),(1209,16577396917),(1210,1080990369707925609),(1211,125908511531209),(1212,51682885484566),(1213,53332152950815),(1214,508963939410526255),(1215,47834259308569),(1216,6644285478),(1218,118779396932024072482635780),(1219,193138594917351635189179219972),(1220,1121531561642467497),(1221,2271823009066154195719340926566406),(1222,15089733908562725355524),(1223,2150158272886626212480041504374800),(1224,2150158270771006118228631549427716),(1225,144296506903552030783294527340900364894212),(1226,12148162581),(1227,16980517093),(1228,1582191371073917402547305542893572),(1229,1638472),(1230,959367887847833753),(1232,3763523139640452431888),(1233,16175112365),(1234,101166882299943),(1235,468399103009906696),(1236,149741523498488979248837703033949887004678),(1237,99517144965268),(1238,117110136447129),(1239,141570425950819764567814723265310247419908),(1240,495453140527923222),(1241,117110136520861),(1242,4169450606598088400937),(1243,77078097811945552831226054),(1244,193138594917351632440735694852),(1245,1139545959749345461),(1248,116010826244244),(1250,9076770979996407218326),(1251,2150158270771006118235229424582662),(1252,18777536198221792675459945463086825478),(1253,69827176415291),(1254,122610177507483),(1255,869294245227577480),(1256,101167217672250),(1257,833265447134036008),(1259,972894630655205529),(1260,486445941138989091),(1261,1523770),(1262,8892344072204908544136),(1263,12550865077),(1264,106115422920857),(1265,106115422920873),(1266,7121258456903374553112),(1267,1376296),(1268,102816485286041),(1269,16980418733),(1270,139104060088468),(1271,7121222428107295891592),(1272,15369674953),(1273,869289847181066376),(1274,797230050293841964),(1275,7121258459103539544200),(1276,1966192),(1277,1107994371125469286),(1278,127008023060646),(1279,9408839395470833500310),(1280,72543814291110806080848008),(1281,47834460618772),(1282,68010047216041584393093256),(1283,120411020501140),(1284,1876102),(1285,138550947717149),(1286,1576329145188270110),(1287,2576128492272046993798200480104454),(1288,136905171460262),(1289,869299743993495686),(1290,4169401049959085973529),(1291,972888031773270150),(1292,544992186539212836),(1293,3557064724),(1294,1139515171880190106),(1295,3837251552646923583513),(1296,572024227046498351),(1297,8523368657784919367830),(1298,959366238378991769),(1299,1085468676877262984),(1300,139104396026052),(1301,1121495824964231321),(1302,10470006849),(1303,138550546104385),(1304,1135012669414613016),(1305,10469515323),(1306,102266662387777),(1307,88521223381088),(1308,136901345820841),(1309,1031443076219478164),(1310,12080873537),(1311,572024229395619902),(1312,12483526721),(1313,68010047053911997807755400),(1314,118761685950612),(1316,1139509673381888052),(1317,1135009371148746817),(1318,9335119959969353203776),(1319,1148522920890466438),(1320,14905536726140376105006),(1321,1135009369000779821),(1322,386269332112014665571836854288),(1323,954862638751514776),(1324,8523395679382683590806),(1325,4685981960860727042128),(1326,68009493651589786521206920),(1327,1135006073418686504),(1328,69825297104947),(1329,468414498119122961),(1330,51682885672982),(1331,135255433724015),(1332,499958389490360388),(1333,35738288791561),(1334,1764762774113387491315339862605828),(1335,4169450606599229415441),(1337,4612194981816908029993),(1339,1085478024068276377),(1340,130857387614409),(1341,16980467941),(1342,120410819035284),(1343,463910896545333256),(1344,463926290177925156),(1345,409607),(1346,56629009989673),(1347,10134478907),(1348,508942496181854240),(1349,16510730471),(1350,554002134774620196),(1351,328785314464317460),(1352,2080894),(1353,3959808041),(1354,1062962223813861533),(1355,3837138964855463813125),(1356,869299194036486193),(1357,16980598910),(1358,382851052867067929),(1359,923333042105458836),(1360,87971467460629),(1361,2576145822525201603098079853150214),(1362,8043618173639590125716),(1363,328785314934104084),(1364,3578997135614385790996),(1365,54431530385428),(1366,3837377677627759034388),(1367,436884899660742676),(1368,4169450604949156732964),(1369,436901392335159316),(1370,46730989215763),(1371,14610298737421724516418),(1372,102816485187737),(1373,106115020243113),(1374,2048768509300306193827614299308036),(1375,64684394348895839225126964),(1376,959367887847833757),(1377,572019281996062790),(1378,14462598659850004201478),(1379,869292046472691846),(1380,463926292795432998),(1381,47832916967449),(1382,4169432588350818648072),(1383,55528894308372),(1384,4169401045560502591513),(1385,594278926524678776545201168409),(1386,172882219566887207322903746472353248444422),(1388,382835107532316680),(1389,14161453204),(1390,3837359656632313847816),(1391,3557081110),(1392,16980590701),(1393,4169419053361002782728),(1394,12550840468),(1395,15053020595190753755202),(1396,106115020169364),(1397,74961665916828715658182804),(1398,136904701575352),(1399,136901345747092),(1400,628947897159993720095179522198),(1401,7416419876731041923225),(1402,713079154663467799570886598672),(1403,779209057466744977),(1404,69827377741886),(1405,2292174757820739162940200003551238),(1408,4169450606599229481008),(1409,8855445997435404754969),(1411,109407246131222),(1412,905324691513983129),(1413,62870636635070971071570060),(1414,900812293511520361),(1415,16980598842),(1416,4685981958661636603942),(1417,21104030014093995831937954097104289798),(1419,125900725854228),(1420,1794182),(1421,76773910849008106535108666),(1423,56629010014249),(1424,118761550553109),(1425,96768365756455),(1426,792726452277067826),(1427,1108012515215065199),(1428,1108012515214614567),(1430,69825498636347),(1431,7969714099905477402633),(1432,8523395679932774949014),(1433,1947311891812675323878802223988742),(1434,982950083301382103002163331078),(1435,8191322758108935512214),(1436,1071983719337214118),(1437,828755249295925287),(1438,2576128491667288936085706539925510),(1439,106115691405438),(1440,9408947495606859382950),(1441,837753101963665432),(1442,3984965149813551734820),(1443,8892402629996791275696),(1444,4169419070954866581540),(1445,1067482317055287474),(1446,7084310916763327463488),(1447,12482781237),(1448,12349513749),(1449,16845807764),(1450,16980582464),(1451,138004683088038),(1452,1085480221749354653),(1453,3837107435809445978117),(1454,1582191371074175674986433171587076),(1455,1071983719337238694),(1456,14462819353826145992710),(1457,436871705521192977),(1458,382835108740145157),(1459,4169450608248966471721),(1460,14462679751585358856222),(1461,3837386685926659637270),(1462,2576106203607872226059147735670804),(1464,382835108740366361),(1465,12148170810),(1466,56631627399209),(1467,218259903807559),(1468,30830265051100522454581254),(1469,572024230469492798),(1470,136903627710648),(1471,137455463710854),(1472,99516339626008),(1473,9335119953372283437108),(1474,15053020599039514230850),(1475,53332622581777),(1476,86321931657300),(1477,139104126632036),(1478,123149664657433),(1479,572019281995767867),(1480,572019281995743291),(1481,549500184615862322),(1482,436884902143983641),(1483,1008892082800304153),(1484,3984965149814423920681),(1487,119309562454169),(1488,486445391383273513),(1489,1677885447),(1490,16980418604),(1491,139104127131760),(1492,4685981960310971211824),(1493,508965588745101348),(1494,38387564173825979718180896),(1495,572024230469492830),(1496,869295894964731967),(1497,31435797993673398038110247),(1498,119687825596956837415600194),(1499,10883876259756947587076),(1500,572024230469156911),(1501,69826572148783),(1502,5704802324),(1503,302088805383567908729929359381),(1504,69825498406943),(1506,8523825231),(1507,139105000005805),(1508,1947304459941199242945950717706246),(1509,69827175915551),(1510,136127071398036826470888273034426607255556),(1511,3837125451857222836232),(1512,20604981281222445425494349635869868038),(1513,427877700808679444),(1514,292768063391211537),(1515,98961750958101),(1516,122604070322238),(1517,1576312652513853470),(1518,139096677548096),(1519,3959676953),(1520,486447590608248900),(1521,277332120402588647808542720049),(1523,7822257249153256194172),(1524,1260140483612286810789112826616193675690033156),(1525,382823562593116179),(1526,46734747738132),(1527,973055027054580654505458253890),(1528,499956736397221924),(1529,779210707002622097),(1530,468400752277348360),(1531,193138595692164431928665178116),(1532,8052374124126931631161220175904774),(1533,481942341511651369),(1535,17114734688),(1536,563006585048506409),(1537,572024230268117079),(1538,8523309094),(1539,9261373532570816012486),(1540,117110539198617),(1542,9777152703221035737092),(1543,1769950940862922756),(1544,508963389520060457),(1545,262469585527588075253608267780),(1546,69826370846771),(1547,184665178854596613),(1548,34156250072247176593457220),(1549,38387305919409498479984711),(1550,69823350874134),(1552,2576145827663652890332513010057222),(1553,454892702778163205),(1554,215510050996295),(1555,136901748498601),(1556,131954549588068),(1557,12483272769),(1558,102266662002753),(1559,436896994557108244),(1560,1126035161202991282),(1561,153824911901540238392103666090521324027908),(1562,3578997148809330630676),(1563,572017632325853267),(1564,4169459613798752452653),(1565,4169459609948582707241),(1566,109407715909654),(1567,51682885484569),(1568,69826371108955),(1569,4058752127208035762198),(1570,828755251309903921),(1572,17282033001073361610727133560252383248),(1573,2576170576490284032236265043787782),(1574,172882219830605574496700169146098136514566),(1575,118761685950660),(1576,572019279445483552),(1577,129754855145530),(1578,51682885673030),(1579,8412553066102185599013),(1580,15973802119),(1581,38387564232378275183771710),(1582,9076770979996205891736),(1583,34156213156237184223019041),(1584,508960090515644448),(1585,2089281329887581989890235014782992),(1586,12027736556553041010760),(1587,136903627808952),(1588,4685981960860659884105),(1589,2150185509078721673959301611405318),(1590,117112082432069),(1591,4169419053361002782758),(1592,7379535354545553580090),(1593,869295894963937313),(1595,14499438100403311394820),(1596,118761551470740),(1597,118761551470749),(1598,382819713698390024),(1599,118780098020886115820675078),(1600,973046562987099060803037364230),(1601,136904701427878),(1602,12147122197),(1603,972894631594729629),(1604,463918596079820825),(1605,9187446939739324203160),(1606,1121514519011049624),(1607,47833453846550),(1608,193138595286318047908881178633),(1609,463918595274252313),(1610,136902151151794),(1611,4990007617582793113798049062600742),(1612,1844859075298320367636),(1613,436862909226819592),(1614,4685981960860928180272),(1616,53332622319625),(1617,508966138500227081),(1618,46732801245209),(1619,1085473625216458918),(1620,127008023036070),(1621,3984965149812410720297),(1622,982954919004746136508650536964),(1623,4460688068078809726915169061851819083729092626),(1624,486445941139071012),(1625,18777556473198315224145453590945931270),(1626,3984965149813551693844),(1627,8052280036755010774952832925745156),(1628,454892702174224403),(1629,16845856892),(1630,69827176415297),(1632,1139515171880214682),(1633,138551350435869),(1634,594280739987717655566857543732),(1635,69822948098070),(1636,16980582512),(1637,16711024704),(1638,970583378695953346030236467206),(1639,118761551708294),(1640,1121512863770214484),(1641,1139516266358014016),(1642,17114800224),(1643,101167217483841),(1644,17114800252),(1645,572025879736934462),(1646,129754452492340),(1647,864776898751234107),(1648,69827377872990),(1650,17114816570),(1651,3837359656632179630088),(1652,1121513417351700637),(1654,12349513786),(1655,1067415241476603984),(1656,16980476027),(1657,815249391236620310),(1658,8449581680390569533588),(1659,99516339626068),(1660,139104126631980),(1661,436871705521209361),(1663,12550840341),(1664,119988322805682997972582406),(1665,328785314934104086),(1666,117110539198621),(1667,986392784549593245),(1668,12147916858),(1669,69827176415279),(1670,117111143178388),(1671,3984965149813551734804),(1672,4464598510128509558804),(1674,21103786607843360405955800021114101766),(1675,3837377677625947004933),(1676,3984965149811403948052),(1677,139103590637741),(1678,102816686710932),(1680,4612194982366663966756),(1682,72544035489869416978956340),(1683,102816686710805),(1684,76170591740929347642966056),(1685,76168968148188647481917488),(1686,47832916992025),(1687,8855446054062535483441),(1688,8855247895676850700337),(1689,3837251556495415623705),(1690,101167217746073),(1691,8412670144302153113621),(1693,572004985794371609),(1694,136905171460294),(1695,2550341651),(1696,87970863480860),(1697,69823350874150),(1698,959372835650085017),(1699,3837377660033761067016),(1700,31435871780660140518457367),(1701,56629009915926),(1703,1582206226354241226135316910358532),(1704,117108257234972),(1705,3726467505962992566307),(1707,959369537316626589),(1708,4169401061504159588377),(1709,16980476091),(1710,4685981958111276752918),(1711,1139545958205792390),(1712,3984965149811403989012),(1713,7121298997547969519769),(1714,959372835650158745),(1715,1582191372283101476581165808877572),(1716,463922444504809545),(1717,32071134673644622428321234520367431733),(1718,7121298991500185804953),(1719,252561531298705554139634515972),(1720,15089995133836471926812),(1721,193140409339130255956431208457),(1722,1139513517578944556),(1723,53332622811168),(1724,9335178517758819860524),(1725,139104127590444),(1728,139103590375597),(1729,75264155639655804647571608),(1730,118761685950598),(1731,4169450604950028886052),(1732,999919528229429405),(1733,12483272757),(1734,1058471818326024362),(1735,12482682909),(1737,9224480051020600803506),(1739,138551351279669),(1740,16911966261),(1741,136902486589542),(1742,16845856894),(1743,12885925941),(1747,283744370790965256),(1748,1108004270019068039),(1749,76776124724066510945386669),(1750,140202833051760),(1751,128658230165717),(1752,1026930674324283433),(1753,139104999546992),(1754,954868686601748533),(1755,1135023659967586357),(1756,9335119983065339117739),(1758,42208120937321059761590064915854639254),(1760,10469515317),(1761,972895731307683997),(1763,125357748953229),(1764,2576168110887181895000464695066690),(1766,12483723329),(1768,756690503667769384),(1770,499958389490360356),(1771,973052910991620419142946406432),(1773,12482781213),(1774,16911966237),(1775,864793395116646429),(1780,12080128045),(1781,6308945927),(1782,1947304454500553425822304320954374),(1783,76776124724066511281193152),(1784,31435650401695414199025681),(1785,117656267792479),(1788,136903761535060),(1790,10469777493),(1796,8486466114052485292127),(1797,31435650401695414199042065),(1798,423386199232077855),(1800,2048763556028991764277431701413894),(1802,972894631594533017),(1803,7969822186296669536391),(1805,14462571626156672491524),(1806,986391133470040212),(1807,76776124715046115403587757),(1811,4685936917165657014311),(1813,468429891751673892),(1814,468429892288618532),(1815,314468205850267247214774861862),(1821,14499438113598524669956),(1822,12482781229),(1826,815232904937873446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40c03889ad113d 0x26b444f8d9900c6 0x18e46a80630206 0x312a038c98d0e31) (w 0x18c47b410384a6 0x7ce622837e80c7 0x2a42179c61118b5 0xf44c3406380c6)) (q (w 0x1fd404b87ce86fb 0x104c71540978046 0x23d454e882087e3 0x1ad21c8c391071a) (w 0x2d7220bc6830a0a 0x34dc0bc8ad90066 0x16943e94425905a 0x25c27484df084a))) (q (q (w 0x2e44dc40978722 0x35e45ca8acf04fe 0xe446f780971052 0x2c3c0ee81e10646) (w 0xd446a18c1d0512 0x208a04bc30f00c6 0x36ac40c442580c6 0x218a216c0630d26)) (q (w 0x286c12480130346 0x2b6405e837f14d6 0x3074144842d02f2 0x10b619183511a86) (w 0x350c17c8b3b06fd 0x5e456c803106a2 0x18c216881d10ba 0x221a17cc30f057e)))) (q (q (q (w 0xe4417c8db51c3e 0x25e04b832300c6 0xbe60d1824910c5 0xd22216c98d0f51) (w 0x15621a4c64d0d02 0x11204bc90f012e 0x2f32228c1530e12 0x71c01c803f036a)) (q (w 0xbe2231c013017a 0xd4416c8d2b14d6 0x3f465282c10026 0x24444998179155e) (w 0x28c419380bd12ae 0x1fdc04b82bf00c6 0xb062748ad4812f 0x308217cc6030d4d))) (q (q (w 0x142c5d644bd8a16 0x1566628837f15aa 0x5e42c2c28506fd 0x5e462882c08d1f) (w 0x1f2406d84df0512 0x1f4e05e8bbc8583 0xb02428c0230f91 0x5e42c288510fa6)) (q (w 0x2e9c6ad42c1884a 0x25c1608cc88fa7 0x2e2c353409786a2 0x1fdc04b88f68583) (w 0x117c32b40979b32 0x328407d485191a2 0x222621b8060910f 0x1ad204bc09711a9))))) (q (q (q (q (w 0x234225ec6b3097a 0x1c343c748938752 0x17f62fe86a68f1f 0x15da324c6090c91) (w 0x308431d48d184a2 0x24f65c08aee91eb 0x17042e68cf10d69 0x1aca2e0c69f0c4e)) (q (w 0x25c44f46498c92 0xdfc14285589307 0x9942f986488ab3 0x189a324c17906fe) (w 0x267e480861d0bca 0x192400080950899 0x17cc6f786790d26 0x603183cf0d3e))) (q (q (w 0x1a046d5887f1709 0x1d8c35a80958cf2 0x1ad4342833e889b 0xf92226c69f089a) (w 0xfc2d78c3508de 0x169c1d08a688c93 0x1924486895f141e 0x149c38280950d66)) (q (w 0x494000844d0a16 0x9b413988d9068e 0x13a40bc837f04fe 0xcfa000c097084a) (w 0x1e243ad87111782 0x1a7c29784450f16 0x2202226c8d90c56 0x375450746499346)))) (q (q (q (w 0x248c4768db1123a 0xae408c854691db 0x137c50783530b76 0x236428582630e5e) (w 0x267a2a3c6b302f2 0x1c443da854707f6 0x2364285806b0f82 0x259a1fdc6b302f2)) (q (w 0x24344a6835314f2 0x1acc30488ed07f6 0x5e41a3862b0d3e 0x25419f86490a0e) (w 0x142c13187050ebe 0x9fc2748001089a 0x25c1bf827304da 0x23641a381250d3e))) (q (q (w 0x1e2a000c42502f2 0x1ad422286811bae 0x2b9a04ac8d90a5e 0x1a04341833f0ec6) (w 0x44f3427f8d0a 0x9fc510898a8003 0x9fc6d5887e86a7 0x251a1fdc69f0cf2)) (q (w 0xf7c2d183bd092e 0x3ec23780d307ca 0x9344c58a6b01fa 0x1acc280850b0a4e) (w 0xd1c1fd86b5147e 0x5e41bf828909d2 0x1ec445a8604889b 0x19e435b84df09d2)))))) (q (q (q (q (q (w 0x24022a3c6b50d02 0x151c324c38d0aaa 0x265c31586b50c96 0x192c3248c4a8a8f) (w 0xe842d1854e8f17 0xa244e385bb0c0a 0x19223dac6b30a16 0x1e2c3da88b58726)) (q (w 0x8c413485470a16 0xf3c266844d120a 0x18ac092809700c6 0x137c274834703ea) (w 0xdfc1448001132e 0x2002226c42502f2 0x1d7c37d86ff0566 0x2af42aa45478eba))) (q (q (w 0x36ac353888d0b9a 0x11bc5a98dab10fe 0x3f405380bb015a 0x142c126898b14d6) (w 0x18ac1fd86b50d66 0x137c274834703ea 0x5e41bf8289132e 0x25432586488f6b)) (q (w 0x1e1c07e40958d6a 0x19262aa846f0752 0x283a400c5bb0c0a 0x1e2c3598801116a) (w 0x8c413480950a16 0xdfc22687b5120a 0x18ac09280970512 0x10940bc834703ea)))) (q (q (q (w 0x260c000899709d2 0x2f9a000c6ed121e 0x20e46d586930f6a 0x260c34f809709da) (w 0x109403180010336 0x13a45078172812b 0x142c2d1864882e7 0x1a0429b86b50aa2)) (q (w 0x265c42785c102e6 0x9a413c82731082 0x404a83290462 0x137c1bf8289068e) (w 0x214a04ac42502f2 0x13b427488410ab2 0xd1c04a84df0512 0x243c000842502f2))) (q (q (w 0x165c1e2400186a2 0x15a04ac3df07ca 0x265407e400f801e 0x5ce51c89e680af) (w 0xdfc4ed82bb0502 0x66e36889f902f2 0x5e41a3838b0979 0xa241a942798d0a)) (q (w 0x1136124898a86a7 0x13a40cd82791991 0x10944c1800109be 0x66c3478cc88337) (w 0x2b92000c001084a 0xd44000419b819a 0x40c35b400191ee 0x19341a482d917da))))) (q (q (q (q (w 0x78464841038c9e 0xfc2d7820684f3 0x12f6195800c8693 0x14c2034c0bb00d1) (w 0x13ac00645c18a0e 0xddc23380010c93 0x7f45ca40018d52 0x1aa4212468f81fa)) (q (w 0x2b44664442586ee 0x10941a884eb001a 0x24f418988148f17 0x2f6424f47b5902e) (w 0x187c06983970f6e 0xb1c32e86630b82 0x276c342878b0f6a 0xddc354806313be))) (q (q (w 0x5e434745c186a2 0x415d82cd014e 0x3012347c42506a2 0x276c0008b9503ee) (w 0x1a3e21283510d1e 0x17062e082eb13ce 0x156435a850b06a5 0x29ac27684e904fe)) (q (w 0x5e426f837f01fa 0x1e2e2dd87b086a7 0xac460286570ade 0x1acc1268547067e) (w 0x13a4235855904fe 0xd4c05b80ad0176 0x24cc1bf84df045e 0x9fe0bc83471222)))) (q (q (q (w 0x151e0bc822f06fd 0xa242a38bbd06a5 0x5e41a380a706a7 0x13ac1a884250d1e) (w 0xddc23380970002 0x2af444645598d52 0xfec6f7865710fe 0x137c274846b1b56)) (q (w 0x2b405d82890a8e 0xa9c3308353016e 0x9fc0bc8347059a 0xd442e084250d1e) (w 0x119c04b800109d6 0x62ac86a906ee 0x1aa41bb84671305 0x8e418240018002))) (q (q (w 0x600088f684ff 0x2e621a9c1751589 0x21121fdc5350b1e 0x1940bf44259a6a) (w 0x156613d8c388a8f 0x17060c680c50229 0x1a3e23380ed0199 0x25a23dac327113d)) (q (w 0x200643a896b123e 0x279c4fc891f0f65 0x23b66cc88b29083 0x241611281850269) (w 0x24361c683930a9d 0x19ec35986091515 0x3442083510cd2 0x210436e80009083))))))) (q (q (q (q (q (q (w 0x22bc48f88ac9083 0x10c3c784429247 0x210436980008f1f 0x24f6615800c9083) (w 0xd4a420c841184e 0x1d0c0f6435382c6 0x2f8429c89810f56 0x211c16d49478a9e)) (q (w 0x210438e484785e6 0x3da420c0010da6 0x335a4a6c16b016e 0x314087495f85d6) (w 0x25a6420890e92cf 0x1b9a4c1c0211bd9 0x1b9e354884106ee 0x1cd2181c64d0605))) (q (q (w 0x260c0bf81db0df6 0x1ad430a8bd083b7 0x1a0c181499f8d66 0x12c2e043038d02) (w 0x26f618a881c8b83 0x16124dfc9e9113d 0x121c289458582ea 0xbcc327868305b6)) (q (w 0x12fc2e049c38d6e 0x40e081899e8b83 0x40e08181631011 0x1e945ed84f71545) (w 0x314406e80db04c6 0x4292816b129a 0x303c16d41638b0a 0x2f41bd80f69013)))) (q (q (q (w 0x27562d58204933f 0x213e4278bc71071 0x76a458c8b11101 0x194c1578bcb10ce) (w 0xe8470d4a218c9e 0x192c341855307de 0x40405881db1796 0x2b8c5358a21058a)) (q (w 0x429281c718de 0x76e140837f0512 0x76c1c683930aa5 0xb9469a41db838e) (w 0x189633686249443 0x2de2518c0c5113d 0x12bc1c04a47804e 0x163e2c786f48703))) (q (q (w 0x2af206ac1f501a9 0x1f400746f58726 0x1f62118b32801f 0x375a211c4bb142d) (w 0x10a421c4a7191b2 0xc0e33d83028853 0x377a21cc02108c5 0x84007446386ee)) (q (w 0x152415c8152801f 0x167452442b98392 0x18444e18b7a9493 0x292652488789387) (w 0xdfa53ac2fd13bd 0x2a761a88a8b824e 0x2af64568b5f1141 0x2a7414089bf13cd))))) (q (q (q (q (w 0xb6a4dfc3251046 0x51e0a3814514c2 0x16de30a81e10b6d 0x2a761a882811515) (w 0x207442e82e919d9 0x26fc54e831308c6 0x2f2c32782da88c7 0x17346ad49bf827e)) (q (w 0x26fc03e8643153b 0x16dc258837f15ab 0x1b9c420890f0b56 0x4292862b06a2) (w 0x27b256bc28108c6 0x19da4f6c843018a 0x152415c86570e46 0xac4342861f19ba))) (q (q (w 0xae62e68899113a 0xae418781db18a5 0x2fd42e680d513da 0x1f44c18643040e) (w 0xa241bf815b137e 0x25a42d585b70962 0x1b9c233828115ae 0x4292862b06a2)) (q (w 0x1f432141db88c6 0x299c32042b9937e 0x2fba03ec7cf00fa 0x38b448947238d06) (w 0x19dc0f681a3035a 0x1d1c3d487271386 0x244e035870504c6 0x167441088270f9e)))) (q (q (q (w 0x270e2318842904f 0x18f24f6cab910b5 0xdfc57082b90c2a 0x1eca533c4b104f6) (w 0x2b8415c4ab98b0e 0x1b9c2588ad495af 0xd44000852508c6 0x1e6427e4ad58c56)) (q (w 0x190439986830822 0x18540bf86b30c7a 0xdfc4df8ad500ca 0x429284630d3e) (w 0x13f631586e706a2 0x227c4f682bb03cd 0xe845af899a83cf 0x1844318854f0f66))) (q (q (w 0x1adc3db864b0c12 0x244c0a580e30d6a 0x22045e3838b0c0a 0xaa43e48d4303b2) (w 0x13f4142827103ce 0x1494258828914ce 0xd4423181db0d26 0x1b9c4e180011046)) (q (w 0xc8c0f344fd8c56 0x270c27e859d1162 0x1b9c0ed890f0d26 0x79e41188410c56) (w 0x28d440e874110b9 0x1f227ec22d0622 0xae42e686a70cb2 0x20b4413828506fe)))))) (q (q (q (q (q (w 0x7641ae882f13d6 0x301430f8bbb171e 0x210c27e88190f9e 0x76c000852508c6) (w 0x20cc31586e706a2 0x79c40e82b11082 0x16744f5882c80fb 0x13f4419881900fa)) (q (w 0x79c42084631086 0x1f631586e703b6 0x1a9a413c1db13cd 0xdfc15c85cd16ae) (w 0x27ac4558913050a 0x34940ec835d0c12 0x301430f8bbb0d66 0x226444e82b10d0a))) (q (q (w 0x1d0451a82890962 0x118c421807d104e 0x1b9c0ed80010a4a 0xae6315835103ce) (w 0x18241878b571195 0x76433c8b7b0d66 0x12ac423482f9a86 0x1adc2438501118a)) (q (w 0xbce3088b9105e6 0x20bc2588ad706fd 0x1b9c29284630572 0x4315835103ce) (w 0x2d7c638854e908f 0x231432586090c62 0x52c07186b50d6e 0x232442382851226)))) (q (q (q (w 0x12c418788b91196 0x2f1c6a181d90512 0x209c3a08a35105e 0xaa43e482f31086) (w 0x149423181db0572 0xd440f3807d0dce 0x1c8a179c0010c56 0x1acc31e87331752)) (q (w 0x18540bf88b91192 0x19c1388bbb18a2 0x20bc5e382f300ca 0x1d041448a350572) (w 0x79c421807d104e 0xd44000852508c6 0x29220bfc62b0dce 0x209c3a0817f169e))) (q (q (w 0x210c27e807d121e 0x118c31586e71082 0x1b9a03ec1e703b6 0x6145f9417f8c56) (w 0x79e25483ca83b7 0x58a15ccc151595 0xd1c5de83510512 0xbce03e816b016e)) (q (w 0x295a231c4a91661 0x3b427ec467024a 0x35ca391c2bb00fa 0x1a7c081417582ea) (w 0xa24000852502fe 0x2e8c5de807d0b0a 0x2ee41a9410380fa 0x1cce16d8c0f0c9e))))) (q (q (q (q (w 0xe4c480859d0aa5 0x26540814741871a 0x1c8e15d872306a2 0x2ef445f835102c5) (w 0x5ac05b8313068e 0x1cca0b1c72300fa 0x3bc30f82891172 0xc02399c34b06fe)) (q (w 0x1d6c19f868509b2 0x36c0d58ac50e56 0xa9c16c82db10c6 0x29c14482bf059a) (w 0x1e4226cc0bb015a 0x1362413c8b90d0a 0x1a7c399827104f6 0x40c41380bb0b0a))) (q (q (w 0x1c8c0bf81630696 0x1c8c1a584b100fa 0xd445eb810282c7 0x40e0b182f300fa) (w 0x58e01380250af1 0x11e20bfc9690fed 0x21640bf42f38cc6 0x18a1a5c90f1046)) (q (w 0xd2c3da44c18982 0x31c438847889b3 0x130419286d310ae 0x227c1bb86a900c6) (w 0x13641a5882302fe 0xd2e01b837c82ff 0x1a6c34e83b508ed 0x5fc487437d8cbe)))) (q (q (q (w 0x11de0dc899082ff 0x371c1dc841d047d 0x212467b8ae4847f 0x130618a832d1186) (w 0xb3a26cc351147d 0x21043fb472399ee 0x20be06588428e67 0x214a423cdc70271)) (q (w 0x333a438c8af190e 0x26cc42548bf8732 0x26cc42248cb8576 0x2ca410248458576) (w 0x214c14089138d66 0x1b7463d83510cf6 0x169c64987b30cd2 0x12d44658845007e))) (q (q (w 0x21324b4c3c9065a 0x21364658d0509b2 0x25a6196867b12d2 0x19a436e8d311225) (w 0x324c26c88ad1152 0x229c01f85a706a2 0x19ec1e489691142 0x321c42145a783ea)) (q (w 0xf2c6c18461094a 0x7d42d384a5191a 0x1ccc0bf80ed06ee 0x169e18a89db065a) (w 0x22fa0b9c2bb02e5 0x227a456c7e1096a 0xc544ed85a702e6 0x169e6478aca82e7)))))))) (q (q (q (q (q (q (q (w 0x11fa0b9c1730c09 0x5cc00649139b8e 0x9c01083e282e7 0x341938172804f) (w 0x1992485c90b02e7 0x2b942af847306fa 0x1b74438437d8576 0x247c64988cb08c2)) (q (w 0x19a41be4473896a 0x11cc4f3437d896a 0xdf6422837d0f66 0xbd436e8aed1245) (w 0xddc196837d14be 0x12d40b9817f01da 0x169a1becc2b1216 0x257c44f447381ba))) (q (q (w 0x211633589c48b4f 0xdf619385a706f9 0x254a2d3c53b0ae9 0x21c648d89451926) (w 0x248e453832d1195 0x19ec4388a3f094a 0xd446948351094a 0xc9c25283c903e2)) (q (w 0xdf4485817f1856 0x257e193885a83e3 0x199434d869d1b5d 0x19ec51f89228ccb) (w 0xc9c1a88d2910e2 0x15f432286ea9247 0xddc1e489230cd2 0xaec33246458d52)))) (q (q (q (w 0x32341e58aed05ea 0xddc32284610cd6 0x5fc0f88c2b01da 0x5ce1be890b02e6) (w 0x7c61938c271151 0x7c41938c2711c5 0x19161cb8c8c83e3 0x5cc61580ed03e2)) (q (w 0x340bf890b06fa 0x32c1674173921e 0xdf62508c8683e3 0x137624f871709b9) (w 0x19962308da9199d 0xbd457683cb1919 0x141c630893e8dd7 0x1b4c49c86d102f2))) (q (q (w 0x242e42089371232 0x247c0bc8e0918c1 0x21c6354887310e2 0x30fa439ccff1869) (w 0x21cc43589238a0e 0x4e433a891290e7 0x56c5cb80cb1582 0x251401f80dd01f6)) (q (w 0x1b4c15d887310da 0x2b4448d48739216 0x246e432890b9242 0x21ce36886d310e6) (w 0x25161408b9706fd 0x22a44b4c5071ab1 0x2b8c4a849c3914e 0xfc4e18a8902f2))))) (q (q (q (q (w 0x25a443649c38502 0x22424b4c9c310d6 0x25a445783231b66 0x21cc369891b0d26) (w 0xc4c42948738da2 0x25a606e861e9237 0xb34331867508f1 0x19d606584670e46)) (q (w 0x1a1447b84d90f6d 0x25c45249c38da6 0xc3c45049ed8d52 0x21cc4e189da9493) (w 0x21ce1a8817302fe 0x21c44a58c9312c9 0x1b4c1e486a90e1e 0x1b44369890b0da2))) (q (q (w 0x5cc0bf887313ce 0x40c490470f86a2 0xa7c45748719232 0x21ce3698172853f) (w 0x40c1408b951271 0x242c420893e9217 0x11846d48d5e927f 0x26ea4e1c4a50cd6)) (q (w 0x297e335893f08c2 0x199214fc90b053d 0x19ac52f829f094a 0x12946e189449217) (w 0x24fc2528dc31236 0x24fe18788a89237 0x129452280a7186a 0x276c48d829f1492)))) (q (q (q (w 0xd440b988731216 0x5cc368817f0e1e 0x242e4208868853f 0x276c2528dc31ba1) (w 0x246e42088691386 0x251614f81730e1e 0x1996252866b0cc9 0xddc4a2885b012e)) (q (w 0x5cc14f86d30d52 0x40c4fc40978e1e 0x1b4c1a88ad3053f 0x5cc4cb817f02e6) (w 0x27ac4834945812e 0x25142528dc31386 0x25e387809702e6 0x25c375c4a50dd5))) (q (q (w 0x5fc0768377128a 0x5cc48d80978e1e 0x210443486eb0e1e 0x3b41bb870f012e) (w 0x171c186409782fe 0x1bae67b8aee8b8f 0x276c42083131092 0x27b2387c097184e)) (q (w 0x1c3c483c8410da6 0x212a387c17306ee 0x23dc1898b2d19d2 0x1c3c61389db0da6) (w 0xbac6338173012e 0x22a204bc70f012e 0x34b4662484b8f92 0x212e3db80dd1096)))))) (q (q (q (q (q (w 0x1a9c69e85c504bd 0x212c35486690d26 0x22a22e2c6d10792 0x17144ed830f157e) (w 0xd440b9817f10e6 0x3b43878645012e 0x229204bc90f02fe 0x21044a141739082)) (q (w 0x130642084c08b8b 0x2dec4fc45c58b8a 0x200433d87b306a2 0x1361d9804c8cd3) (w 0xb7a334c6dd0cd1 0x1acc3048a1103b2 0x276c465835101ba 0x5fc33d8315065a))) (q (q (w 0x5ac63d88568e1f 0x25ac140835106fe 0x1b742e284b90e1e 0x279c04b866902fe) (w 0xcb442689da8cd3 0x136236ec67b062a 0xd4426cc2db0c9e 0x255c4a7870f81ba)) (q (w 0x5fc2e286690dba 0x13022e2c00d0f6a 0x17140bf80ed0c8a 0x171417a8b7c8983) (w 0x5fc07684c1012e 0x1b4c260c00d06ee 0x33441a88ad08b8b 0x242c34f88411272)))) (q (q (q (w 0x19a62e284c102fe 0x13236ec91f12a5 0x1c3c435404d8972 0x19d45cb470f90da) (w 0x13043688d2f06fe 0x5fc33485c506a2 0x136606e84d88ceb 0x19d426c8ad11295)) (q (w 0x5fc38786d106a2 0x276a26cc5c50982 0x2e842e6830f1ab6 0x19d64a988a912a2) (w 0x19d44fc8ad102fd 0x1c3c1e6804d06a2 0x3b426c86d10b8a 0x25c260866902fe))) (q (q (w 0xddc26c82f515da 0x19a425c817f01da 0x1b744aa404d812e 0x25745ba8964879b) (w 0xf341de835115a2 0x1b440768c8d078e 0x13043348097009a 0x19a44bb817f0b8a)) (q (w 0x276a1e6c097009a 0x370c41b83131376 0xf345be82f508c2 0x19a425c804d0cd6) (w 0x5fc07683770982 0x25cc4c4404d812e 0x25c25c804d05d6 0x3419388ac85d7))))) (q (q (q (q (w 0x22a217ac73305d6 0x238a1e6c957064e 0x34b445944c1864e 0xf341a884c1129e) (w 0x1ccc0bf82f505d6 0x23dc49187b685d7 0xbac369817f06a2 0x5cc4208db685d7)) (q (w 0x19ac04b84ad1312 0xddc483804d05d6 0x19ac04b84ad1312 0x1912026c04d05d6) (w 0xbac026817f01da 0x15cc16f404d921e 0x7ac0f48862812f 0x37220b9c2d905b6))) (q (q (w 0x5fe5e287ab16d2 0x20a2175c5a513cd 0x1aa41bb80630002 0xf3636b89f885eb) (w 0x1ec2256c2c31969 0xb7a0bfc17f00ce 0x52c28782db10aa 0x29a430e87c30e0a)) (q (w 0x169414486b30d6a 0x192c5d982d88983 0x2a2c13684c10c9e 0x16940b781030742) (w 0xe3c5ba44c1809a 0xdfa26cc04d1076 0x2f8c3d887370a8e 0x40c28685110dfe)))) (q (q (q (w 0x40c0bf850f8512 0x1a94486417f8d66 0x29a4272817f0a8f 0x1acc27a8af90742) (w 0x237c562417f8cf6 0x219c32b8c0f1182 0x144428785370c32 0x19ec35984f508aa)) (q (w 0x5fc4cd8af90a02 0x169414484b109b2 0x1bdc3db8525009a 0x12fc57c85010f66) (w 0x12c426c817f1336 0x149402685a50512 0x151e02685a50a8e 0x153c1f281f91301))) (q (q (w 0x143c7168415081e 0x1ad414484b109b2 0x16941d086b314d2 0x151c006440f809a) (w 0x195a287c6e71bba 0x187429b8867181e 0x9b40358ac50f82 0x1154288812706fe)) (q (w 0x12c40b782890206 0x144602685a50d6a 0x21c44a584bf0ded 0x2424288854792ca) (w 0x40c35a85010dae 0x154a260c4b10982 0xdfc00581f7071a 0x1f04382815f01be))))))) (q (q (q (q (q (q (w 0x7840ee861d0f86 0x1a0416d82d910ce 0xa24081864f0c96 0x1342d284b102de) (w 0x1794486415f8982 0x1ee42898a6d07ea 0x784131806b0f4a 0xb6c16c88670296)) (q (w 0x193c32586810d06 0x13640af86b30d6e 0x1494194816f0962 0x1342d282890206) (w 0xbd4411850f0d3e 0x7844df898282bf 0x9cc100837f040e 0x13414485a50386))) (q (q (w 0x187c1ae870482df 0x1d6c1e2833f14c6 0x1ef43dd87c30eee 0xad43b0435d8c3a) (w 0xb64047833f036e 0x784549826d17e2 0x29a41ae426d8962 0x136408183a1081e)) (q (w 0x5bc13682890962 0x2972136c04d0b4a 0x4cc0ec815107d2 0x12040c685331c8a) (w 0x151c42984bf018a 0x1b5c4b28871115e 0x136434f810304da 0x208c28782890962)))) (q (q (q (w 0x182417a852502be 0x18720a8c6b50a02 0x2c32b87c10a6e 0x2fc40ee80b108da) (w 0x71c6a18acf0202 0x136408181510552 0x1342d282890962 0x9b636b890882a3)) (q (w 0x154c3ad81c7067d 0x1ec430e83a70f76 0x1a0c34282d903c2 0x544327864b0d02) (w 0xa2425884d90d3e 0x57c292816f04da 0x40c2d288230a1e 0x144a0a8c04d05ea))) (q (q (w 0x1d6437d879501c2 0x264a1aec14b0eba 0x71c56785530162 0x219c0ee835d067e) (w 0x1a0c34282db05b2 0x1adc327864b0d02 0x5bc13681510d66 0x143c34f815f0962)) (q (w 0xbd429285a50512 0x546411804d0206 0x233c4f483251165 0xcb443a815f8626) (w 0x9b6352858c82df 0xa2645082e90849 0x834174829910f1 0xef42bc81d9041e))))) (q (q (q (q (w 0xa2425f804b13ba 0xcac29a826d13ce 0x289c41c426d864e 0x227c02582e90b82) (w 0x5fc4cd89e70513 0xcac373852504da 0xcac144417f864e 0x168c4cd89e7064e)) (q (w 0x3402686e702fe 0x54441182f502de 0x277c41e415186a2 0x5420b7c2e91a6a) (w 0x181408182f5079a 0x268c37341518fee 0x9b636b829e82ff 0x5fe0bf82898002))) (q (q (w 0xa7e441832b14a5 0xa2425e817f1101 0xbd6195888082ff 0x408183cd0e39) (w 0x8940ed87be86bb 0x3b40fa8a7483b7 0xd74026867306ee 0x168c3528d0e879b)) (q (w 0x181414c8b471336 0x1acc304899513ce 0xaec026800106a2 0x5fc00683cd0cf6) (w 0x241214cc6e706ba 0x341c182840b0472 0xddc0768a7487d3 0x4c457243f58ce6)))) (q (q (q (w 0x11cc06e8096881f 0x127c2c387b70f66 0x3b43c080e904ba 0x102c3048343072e) (w 0xb7c1298352812f 0x3741d48c0f01ee 0x127c3db8a031596 0xb34053809702ae)) (q (w 0xc3432f86590d3a 0x1da45e2823900b2 0xe2c0bf8605072e 0x2be4280867b0d66) (w 0xd7415d83e90686 0x2144c540978002 0xdfc07e8bd3049a 0x4d409b815b014e))) (q (q (w 0xd0c57c86b3012e 0x408183e90ed2 0x2f14116835d0576 0x34444cd40978cf6) (w 0x29c22480990092 0x8940ed87bf030a 0x279c148840f0476 0x47c08e86050816)) (q (w 0x17ec00683cd012e 0x414c85cd0bd6 0x134373835d02fe 0x12619588811086) (w 0x3204bc69b0b8d 0x3461582890092 0x1a3a000c00104da 0xaec1668001024a)))))) (q (q (q (q (q (w 0x60008ddb06ba 0x354a024c6f50aa5 0x6b416e40998442 0x1b1c3ff8b7e81d3) (w 0x243c3db82bb0cde 0x1a9431e41579522 0x125c254899b0b52 0x1b2c1cb89f90c12)) (q (w 0x1edc33785190d76 0x1c5c000815711ee 0x55e15d830901da 0x113c074867d0cad) (w 0x2b143d286fb181e 0x102a074c2630e02 0x3a403d8781153e 0x3dc1c780a70176))) (q (q (w 0x299455a87f9091a 0x47468381170002 0x37422a84810612 0x55c17a8225044e) (w 0xdec1a6834f06f2 0x3a615d8343060e 0xc24074812d0599 0xcb442182bb0686)) (q (w 0x46ce80011522 0x136c4e640e989d6 0x3a63d380e8825b 0x30aa0abc2bb16fd) (w 0x454840e981d2 0x6161a289da82ff 0x2992074c0e9113d 0x23aa0edc149029a)))) (q (q (q (w 0xc9c07442218282 0xd1a12ec00d01d3 0x24aa136c7fd02f2 0x194431c4217842e) (w 0x1e1c00a84710c9a 0x2ef428a852f18c2 0x98c3d284df01fa 0xa463ff81568513)) (q (w 0x87463080030089 0x3f426f82890a2a 0x98c3d287010e16 0x80214cc06b0ea2) (w 0x23da186c5a10386 0x96c290435d8d82 0xbe46c943cd8b92 0x103e47d851487d3))) (q (q (w 0x3c43181cf0469 0x256a007c0fd01ee 0x1096480895d1392 0x154423781bb001d) (w 0x2434538853717c2 0x124c2c38975084a 0x140426f8d771376 0x1d6419f400f958a)) (q (w 0x3f2007c711001e 0x1ec650819f1542 0xbe42108257001e 0x17345a58d930bfa) (w 0x3b435d85010d4e 0x330408e8d07024a 0xaec35f8307042a 0x364c17c877e801f))))) (q (q (q (q (w 0x341c00782578b92 0x147c14882bb060e 0x9b410b82570d76 0x3a41bb834d069e) (w 0x341c183837b06f2 0x2a6c15d8cc1023a 0x243c12e83430002 0x3e12e86c10d7a)) (q (w 0x276a12bcae114dd 0x19bc3db400f801e 0x295a007c345001e 0x3e007846701da) (w 0x3c0c2c2bb0309 0x18241ba400f913e 0x33ca148c6410a5e 0x614007837b01ba))) (q (q (w 0xec207400f913e 0xd7412e418598c2 0x2f1c401878086eb 0x167435d888104b6) (w 0x110465082910a02 0x27e40c2878700f6 0x213a12dc307023a 0x1e1c22082910b3a)) (q (w 0x25c2207c853030a 0xd3c1a6834304b6 0x10963e9889084b7 0x2f1c26683c712e9) (w 0x140424c849f1102 0x6143c38ca104ae 0x276c12d8663084a 0x10e400986bf081e)))) (q (q (q (w 0x34c50d8ad909be 0xd3c10b890f133e 0x3a423380ed069a 0x2a6c360866f017a) (w 0xde41a1800104ba 0xd1c1878323064a 0xdec3db8375001e 0x61606e80f681d3)) (q (w 0x3e00780bd01d2 0x3a074c5910aed 0x1af412e400f86f6 0x5ca007c17f001e) (w 0x137212bc03b006a 0x253212dc4650a3a 0x976229849f01a6 0x126212bc25701f9))) (q (q (w 0x79e229825d03ce 0x2ada12ec0dd0f6d 0x2c5c2bc437596ee 0x103e362890e86f7) (w 0x2c0a212c6c7121d 0xaec51c89e7001e 0x103c18a89db121e 0x1ed4207c00d084a)) (q (w 0x243a207c40f11da 0x103e20784258d7a 0x113a17ac2f51021 0xad41598015085a) (w 0x55e17a8156885b 0x158430085ef0815 0x1fbc1cd83a10c0a 0x125c22984a908e2))))))))) (q (q (q (q (q (q (q (q (w 0xe5c28c8d89093e 0xbd60158ae5014e 0x139407c8bd30859 0x3742988acb1406) (w 0x2dfc05382f50f6e 0x2b943b4838b001a 0x149415d800f0002 0x7ac0ba415782ae)) (q (w 0x3dc07c8bd31406 0x37429882df1912 0x1edc3d987a7014e 0x19b40fa800f15ca) (w 0x103a0abc1570cde 0x23da0abc15707ea 0x366444f81570c92 0x3c5ea8bf682af))) (q (q (w 0x5d40e28a1a82eb 0x15d20bac2a9017a 0x164400a83c11556 0x1bec0f680fd04ae) (w 0x35c16c8acb18fe 0x24f217ac77705b6 0x1a1c180415782ae 0x1cac3d581ab0232)) (q (w 0x2ec3d187a10df6 0x13a426f80fd0a2a 0xdfc0008a6b170e 0xbd21fac179001e) (w 0xa244e3821b0b7e 0x1c045628acb09be 0x9245ef806b0e8e 0x86e27482b105b2)))) (q (q (q (w 0x13a426f846f0091 0xa266078b248093 0xbd60ab8a2d1b59 0xa2640789110511) (w 0x2494238846303cd 0xa2405b8035002a 0x2b144a7866f0a32 0x34c06d80dd0062)) (q (w 0x253407e826504e2 0x3c17a858506fe 0x2dc0b5880f1266 0x79e0ab8a2d10ae) (w 0x215c0f384ed12ad 0x3b453a8157145a 0x28b4459840f0ce6 0x79e0ab83771b2e))) (q (q (w 0x292c19683151079 0xc54672815703ce 0x343c5c54157801a 0x35dc2228d5b07b6) (w 0x1e943c485150a5e 0x9a426f82630e22 0x1afc44889550462 0x3dc53580db01ba)) (q (w 0x3c136821701fa 0x265400081570d82 0x79e007837f0576 0xad4134c2b31669) (w 0x98c06d82db155e 0x221419f875d0ebe 0xa1444587db10fe 0xdfc007827b04e2))))) (q (q (q (q (w 0x49417f869f001e 0x79c0ab86c1057e 0x9c406d826283cf 0x1da42c2837f155e) (w 0x29c3d388f713f2 0x1afc19f875f15ca 0x1a7c00781e7045a 0x1b0415f812505fe)) (q (w 0xc8c44841e782ae 0x79c0ab86bf115e 0x36c535844c8513 0x1f2456c87c702ea) (w 0x1afc10b88af1212 0x3c1bf81570d82 0x79c144822d068e 0xb6c1348aae82eb))) (q (q (w 0x1d7c13180db17d6 0x2274454833f0eba 0x85c00783470d3e 0x68c009899884d3) (w 0x286c1c880db01ae 0x2f43e48ad90f8e 0x119c076821704d2 0x1b04134c347001e)) (q (w 0xa2609282ff02ae 0xa2217ac0130089 0x5d42c2827b04e2 0x5d60f3800f06fe) (w 0x79e47b86c102ad 0x66a0bac17502f2 0x66e0ba846701da 0x3dc06d80dd0531)))) (q (q (q (w 0x2a24000826d042e 0x9b61428271001e 0x5d60cd81751479 0xfd44c580691371) (w 0xb6c16c80d70492 0xc441588bdf1596 0xdfc35f88cd1212 0x3c47b8347042e)) (q (w 0x55c360812502ea 0x11b434482b68337 0x9b210bc59d07de 0x29c5de821b1c7a) (w 0x16140008a89059a 0x2364007837f068e 0x45de821a84db 0xdfc1a385851512))) (q (q (w 0x2ae213dc8d9001e 0xe2c24f81730d72 0xb6c06987b7072e 0x2ec56582d903b2) (w 0x23642c289db04f6 0x9b432e8663054e 0x66c0ab86c103ce 0x2e34007840f02ea)) (q (w 0x231a0f3c1570d82 0x8b4134426d927e 0xdfc1388585146a 0x85c4554269801e) (w 0x2b1443181a313d6 0x2f7c16d82d90176 0x2274454821b0562 0x1b04134830f1146)))))) (q (q (q (q (q (w 0xdfc2c2834704e2 0x103c007819b1512 0x28d4092800102ae 0x9b2000c17503ce) (w 0x79c00081790d82 0x5d4520817502ae 0x744656400182fe 0x55e00087f6801f)) (q (w 0x11f20bac4a1136d 0x24c487417f8cb6 0x66e1cb8c5c8127 0x292a049c0931855) (w 0x44598c270dd6 0x24e6cc890f0126 0x279a0f3c4b511ed 0x243c35e80938126))) (q (q (w 0xac41a28aca842f 0xaec4d988388437 0x55c14f832b065a 0x34144674269945e) (w 0xca4682885684db 0x9a444a8157053e 0x11841be4157945e 0x9ee0a08da684d3)) (q (w 0xa261df85970af1 0x4520a5c14b0f91 0x1eca14cc0c9096e 0x22da19fc6050b16) (w 0xa7c474887d063e 0xdf61a28702853f 0x238443e81c310bd 0xfd60158e1687b7)))) (q (q (q (w 0x122207c66d0b05 0x168c55680b10182 0x1a44091442d8742 0x283463044498d26) (w 0x27c04e8656889b 0x3dc07d80110186 0x1adc1258c4a813b 0x9dc186444f8d62)) (q (w 0x12240718a46861b 0x3846b744638916 0x119622a8a650912 0x1ddc07083c30919) (w 0x11942868ab71322 0x1284627447388aa 0x126612887668927 0x12d62598193108d))) (q (q (w 0xd9225ec59d1a41 0x169a03cc079044a 0x341440a43658c16 0x1366283848e8983) (w 0x271a26ec76f0f19 0x3242287c28304de 0x352c2c782dd04aa 0x20c5e4451183ca)) (q (w 0x151e2cd8d328a43 0x84e0e689f50425 0x326a2cdc0b5185d 0x1a141f545a78076) (w 0x1706141820487d7 0x78c2bd403d807a 0x7e449345c58c26 0x171e20588be83f3))))) (q (q (q (q (w 0x1f9c3f083271021 0xb640a480e48bcb 0xdc1f1461385ba 0x271c562843502a6) (w 0x2b3c4f3443590ee 0x136c0aa4639814e 0x1184250847882ab 0x95407084348c8b)) (q (w 0x14f429d898105ba 0x140c2bd85090ca6 0x7941df849d0512 0x31b42ab42898b5e) (w 0x17642cf854e877f 0x1276523848e886b 0x4e22bdc9a7135d 0x1e409a4669818e))) (q (q (w 0x19ae610826a80f3 0x3da33ac2491341 0x31da0aec0db02ba 0xf0c523877503c2) (w 0x195422e8d668cfb 0x3e4019867d091a 0x3740b4815d151e 0x8840a1897882bb)) (q (w 0x1ec20a1c0db01ee 0x272a33ec50509de 0xd7c2db46878d0a 0x1a3e38687c28b6f) (w 0xb7405c80ab130d 0x14fc1548cfb01f2 0x118425384788d3b 0x17d414e82448d73)))) (q (q (q (w 0x1b2e08e8a1c8beb 0x18a368ca130f02 0xe8a36ec6d50d7a 0x2d9423b46e784fa) (w 0x1ad45308681058a 0x23f427480fd17d6 0x11de26f81650a16 0x1bae610844f0c79)) (q (w 0x1baa032c0650dcd 0x149c31d46e789d2 0x1bac2748c208dd7 0x137c23b80650dce) (w 0x11de0f687c680cb 0x1d7237bc00f156d 0x3c5d54703801e 0x308422786408e1b))) (q (q (w 0x13c4297879d02c2 0x58621d84e30a0e 0x1c36380870d138d 0xfa4387c5f10d4d) (w 0x1104141864287d3 0x152c23486568e2f 0x125c48188128e67 0x2b2c3fd84a10d9e)) (q (w 0x204a3bfc02f0056 0x19c433787b31292 0x1ec619187dc8f2b 0x341c5a58db90815) (w 0x1ee603a86a7060e 0x40c3dfc6d71015 0x62c42147d38fee 0x1fe62c388068fb7))))))) (q (q (q (q (q (q (w 0x201a3fec30f11a9 0x8343ec47ff98b2 0x1ecc2c8880a9003 0xd0c3ca880a9073) (w 0x20443f283090db2 0x210c3f083330632 0x1c6c35c8b890192 0x1964337850100c6)) (q (w 0xac4e284970cba 0x1d4039806d005e 0x1b0c408483b88ce 0xccc423c7e71083) (w 0x196c1f4484b864a 0x281c34688810cc6 0x23542f283231c2a 0xac063810d0316))) (q (q (w 0x210a1f4c7e10052 0xfa63f083e91096 0x200c56789ef0fb1 0xa419788811b02) (w 0xe1c086484b805a 0x204442580a707ea 0x1f94014802b0666 0x1cc03680750d0e)) (q (w 0x31c0c5810c870f 0x18c28383871086 0xac3f083e91026 0x20ec3fd88f70052) (w 0x11e433189b2870f 0xfd408682e5033a 0xa401583870192 0x202a1c3c07300da)))) (q (q (q (w 0x20441f4ca890d7e 0xb345b98315068a 0xfd417487d911aa 0x56c0ce82bf1462) (w 0x676031807300da 0x6740868a311bf9 0x1fdc47b80290056 0x37f20cec2bf070e)) (q (w 0x67417281130316 0x1fdc47b80290056 0x3c5da419d870e 0x7c1d08d1103aa) (w 0x1fba1fac7eb0fe2 0x202c1fa883b8776 0x22046c086bf1006 0xa450d8dcd0646))) (q (q (w 0x1fdc0ce87e1005e 0x10b441d484d870e 0x1fc400f88030586 0x20ee3fb802f0052) (w 0x213441d8bc70f61 0x62c46a80630d1a 0x13ac26f88431022 0xe1c3fb88f709da)) (q (w 0x102a41dc19d0fc2 0x346c2ff822b0486 0x200c4408a7b1b02 0x1d43ec8639037e) (w 0x235442680628457 0x13ac408822b05de 0x29c0688a1b09be 0x1f8441d810d0226))))) (q (q (q (q (w 0xac1c387f7033a 0x202a068c8f70052 0x90e2d5819d8db2 0xe1e06d816501ed) (w 0x17fe29880dd1565 0xac32d86c315e1 0x23ca31cc073005e 0x1f8450d80130346)) (q (w 0xb74128847919ee 0x25e4229865508ba 0x24a404185290916 0x17fc07c80f71086) (w 0x1b406e8c2f0286 0x22ea2ffc07500e6 0x153c401483b8686 0x356c2b485cd0be6))) (q (q (w 0x204440582d90c96 0x1e5453086b50d6e 0x1a1c3f2883b15f2 0xe6c3d988130e36) (w 0x271462786710cde 0x140403a807300da 0x15a6017802b092e 0x202c3f2883b0f29)) (q (w 0x204c38d86d90d0e 0x204431c8da90cde 0x1fdc00084eb0fce 0x1d4039806d0ad2) (w 0xac24b850111ee 0x160c1e64569805e 0x141c54886cd0d76 0x198c22983070916)))) (q (q (q (w 0xb4275892908f2 0x1d4039806d005e 0x35746308a46879b 0xd841af880b1942) (w 0x204c36c850709b2 0x23dc1e688110d86 0x1cc28f83430ff6 0x6b405589908c73)) (q (w 0xaf432b87e10b66 0x107c33184531366 0x19fc494847f08f2 0x4dc27584ef09c2) (w 0xb7454886c31022 0x276c09182b10c3e 0x66407d80110c72 0x1fc400f815b033e))) (q (q (w 0x37403a806d0fd6 0x23dc3fd85ff014e 0x344411856900e6 0x18e60998842857b) (w 0x2a4436188110642 0x48c1a2861f0fce 0x102a33fc07313b6 0x1bbc3108139083e)) (q (w 0x11fc1a88a910d76 0xf34421892911aa 0x1b440884f309d6 0x19fc1a1867300ea) (w 0x29c039851f057a 0x15a43fd80dd0bfe 0xf3647b80d11046 0x48405a8cc10fc1)))))) (q (q (q (q (q (w 0x17a090c0731086 0x107e210840b0be2 0xf3409081390d4e 0x37403682bd0cfe) (w 0x15a43fd85ff014e 0xd0c47b80d11046 0x204428381de8243 0x427585310fce)) (q (w 0x48450382bd8fee 0x15a43fd85ff014e 0x48647b80d11046 0x14c440885071535) (w 0xf3647f87f709d6 0x23dc00084eb108d 0x108409480c28843 0x3ec00886fd0e42))) (q (q (w 0xacc15a85291522 0x2b2c61f89231a5a 0x1fec06e87eb003e 0x11e415e442191ee) (w 0xf3421081210cb6 0x15a43fd85ff014e 0x346068882311ee 0x300c30485730ffd)) (q (w 0xaf605c8c228243 0x3dc07d80110df5 0x1d9c1b181770eca 0xd8e3f587f1003e) (w 0x210a1e6c71b0265 0x2cb44ed442199ee 0x1a5434d88130a3f 0x102c1d8847c8ad3)))) (q (q (q (w 0xb721d8c65f0d2e 0x15fc32a87b30ae6 0x141c26c86090916 0x15a41d888131806) (w 0x37401686590cf2 0x193409082dc8763 0x141c26c848b0caa 0x103c403412181ba)) (q (w 0x17fe017802d0ad3 0x1886313801b0a9d 0x114233fc177110d 0x7c110827b0022) (w 0x2ba43f342218fd6 0x286c34ac1790fc2 0x1a5e008801301ee 0x3e407d80b90d29))) (q (q (w 0x19fc11088f30d2e 0x17fc0f281e90fb2 0x23dc0908a91079e 0x37416e825108ba) (w 0x112110c6551596 0x3dc07d8011130e 0x7c38887070a52 0x1a5612887eb0fe2)) (q (w 0x103a377c59d0c81 0x304a3b2c02f005a 0x200c534854f082a 0x310c23e839b0766) (w 0x194422987f1003e 0xcfc1d9847c8f2b 0x1d943d981e90f2a 0x5dc07b80fb0022))))) (q (q (q (q (w 0x88428484830d2a 0x195422e8acb05ba 0x2a441e780dd08a6 0x2352110c8f70242) (w 0x1f846538a2902ae 0xecc16e855d0552 0xcfc2b587d91016 0x159401685990b22)) (q (w 0x132c4f884c682af 0xcfe33980d10902 0xfb40bf86470d75 0x20421d9c02f0052) (w 0xe6c2a786a10d7e 0x21c320880b0766 0x15cc3c38657010a 0xf3c3f8825105a2))) (q (q (w 0x272043c5350686 0xd4c39080f70252 0x303c12a86fd06c6 0xaa415982b50562) (w 0x21c16e89b10c9e 0x144429a87d90d2e 0x7c0ab833f1006 0x2a4423387eb0fe2)) (q (w 0x14044bf83b10242 0x131c110848b0a12 0x19cc06884810996 0x17fc47b882301ba) (w 0x23dc41181211522 0x1fac3f88278810f 0x9e60f585fe82af 0x2743f384f31081)))) (q (q (q (w 0x1bf40bb8a6b0e42 0x1f6413c869711e6 0x194c15982b502ae 0x2b2c69682df0c9e) (w 0x119c3f5801f010e 0x122c28481211522 0x120426584c70442 0x208c06e867301a2)) (q (w 0x794523408791ee 0x37456582dd04a2 0x21c29480fa813b 0x131c06e82210916) (w 0x19cc06884810996 0x1262043c8f71046 0x34b440882dd0636 0x1f9c3f086c30552))) (q (q (w 0x210c0bb817919ee 0x29c617814301ee 0x119c0908a91010e 0x7c24080dd098e) (w 0x34447b86730fe2 0x187c0ef40879046 0x286c21c82f48243 0x98c39b8af501f2)) (q (w 0x1fc400f87110e0e 0x13ac40881210676 0x3441e784a30fee 0x5e43f380870ff6) (w 0x944131875f02da 0x208c0bb801f02ca 0x2cda090c7f111ee 0x4cc6ab82c902aa)))))))) (q (q (q (q (q (q (w 0x1184017802b05c6 0xf320abc46719ee 0x201c338849f081e 0x33dc0ab87d903ca) (w 0x56c017802d0056 0x5b442181790fce 0x1fec230846711ee 0x1fc401f869c82af)) (q (w 0x32a440342218fd6 0x2e405588f303d2 0x5dc017802d01f2 0x55c3f087fb02ca) (w 0x21c12880d1099a 0xb6c16e81210ce6 0x20420f4c8f71046 0x1aa436187670636))) (q (q (w 0x9e63f387f1003e 0x89c2058b590dc9 0x341c40883311102 0x197432c87b9060e) (w 0x185c27789c685bf 0x8a4116833d19c2 0x10bc1828409099e 0xb7c24f85010e36)) (q (w 0x9e4409861f0fca 0x7a407a8a1b03f2 0x55c3f082210fb2 0x4843f784cd08c2) (w 0x98c035875f0e8e 0xb6c16e834304a2 0x1fac3f8801f0056 0x1d4039806d005e)))) (q (q (q (w 0x21c3fd80d10ce6 0x210c0bc816502ee 0x48647b882302da 0xc1402f82390ac1) (w 0x11d420187e5026a 0x1c6c217880306b2 0x9e40078813079a 0x1fac3f8801f0e02)) (q (w 0xd0c03a807300da 0x55e4f987d880bf 0x7a6016802913e5 0x7a43ec8b0d0409) (w 0x1b0c40883311102 0x17c125835f1522 0x286c06b87e705ae 0x21c3fd84a31046))) (q (q (w 0x7144dc405f81a2 0x190a0f4c7eb0fe2 0x1f7421d85a90466 0x99415182971016) (w 0x1f1c0f487d9041a 0x56c016802900be 0x5e43f3816502ee 0x3cc47b816d1086)) (q (w 0x208c09080ef1436 0x1fec06884a30fde 0x14ac713405f810e 0x5cc00d83e507c2) (w 0x5dc3f587f10f8e 0x1f9416f87d883f3 0xd0c1af835918c6 0x1ecc409859703f2))))) (q (q (q (q (w 0x17c24f86710cde 0xac23084a30fde 0x1b401787eb0fe2 0x344339807500e6) (w 0x210c0bb80870ff6 0x286c07988f702da 0x17e411812101de 0x3c1e0837b1005)) (q (w 0xd7c38287010ef6 0x1fac3f8801f1026 0x27cc44041f9879e 0xa436188110662) (w 0x2a641024221805a 0x201a11cc7d905f6 0x8840fc825193fa 0x1fec339802d0472))) (q (q (w 0xd0c50d82bf010e 0x27f4151883883f3 0x34043ec8279841a 0xb401487eb003e) (w 0xb42c8825085bf 0xcee366880a85eb 0x1c041af8a9105ea 0x7c16b81f905be)) (q (w 0x35c04387fb0fe2 0x9e20fcc8231436 0x83213cc02d0052 0xb7e01680290546) (w 0x1f74409823300c9 0x202c10682970442 0x7a43ec827905be 0x1fdc26681f90f8e)))) (q (q (q (w 0x1fc400f8a1b00be 0x19cc01680290fd6 0x56c04387fb01a2 0x5e43f3816502ee) (w 0x48407980ef11ee 0xb44e7405f9046 0x166412840658052 0x14ec2f341e9805a)) (q (w 0x1dec1e085790ca2 0x8141258705158a 0x1fc400f8a8503ca 0x1f640f482510fd6) (w 0x128c3fb84df00ca 0x1fec068802d079e 0x1f9c0b28177010e 0x3cc07788f702f2))) (q (q (w 0x17c3f088230242 0x4cc57281228243 0x34426680cb00e6 0x208c47b816d1086) (w 0xb32091c67302b6 0x7a609984db166e 0x133423080cb0246 0x210c02f87e10242)) (q (w 0xbc015815b02da 0x208c06888f70ce6 0x7a202fc0870ff6 0x1184017802b0196) (w 0x202c2fa88808243 0xf9421e843b0af6 0x2c3401f8c1701f6 0xe6c1dc8ae90fb2)))))) (q (q (q (w 0x19cc3f587f115d6 0x210c3f7882311ee 0x13a02ec06d00ba 0x1f6417184a3005a) (w 0x48402e80a7154e 0x34425187ef00be 0x208c20180870ff6 0x29fc33a8202809f)) (q (w 0xd5202ec03f0692 0x30c5fb8b730e3e 0x10f402e80171366 0x14fc1f283e101ae) (w 0x2c3401f8aa701f6 0x2bac1cd8ae90fb2 0x13c0cc81250196 0x1b43f587f1003e))) (w 0x208c47b867300e6 0x128c3f7846700be 0xafc04387fb01a2 0x9f)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(5,14942159955973048942596),(6,2064508),(7,119989614136321549866778630),(19,57179973951495),(30,4169432575154531385361),(32,9740061028098951421956),(33,9740205143287027277828),(34,9740205152083120300036),(36,17282012708759935339347111287772463108),(38,8523808833),(39,4543802033337602324451150042964018),(43,815249391236620296),(47,8264825966390394896417),(48,153826074712310752356334116195437035700228),(49,139653010686105),(50,106115020169351),(52,382828510462550021),(53,14942214005766452543494),(56,1825629815405912092242252031639556),(60,58337570657898482585665670),(62,572019280787808280),(67,1008889888475390039),(71,468400752277372933),(72,463926291855884326),(73,1134973081157435417),(74,98531918798011668768522248),(75,1067482316853887130),(76,49515893028487522547644576202355933219),(78,215423330120072092147719020560),(80,27204003916433218269806615),(104,123159798931577),(106,7822257244754672558121),(108,1360489751789420792851608668341622488193613828),(114,10256777031044749778962),(116,4464621033075656900646),(117,99516071190556),(127,3570132465858263811203232050970677),(128,454910295165779973),(129,69826572361793),(130,9999654948),(150,14966554779),(158,262472305868963647901279993884),(161,47830836387860),(163,69823149367323),(165,52230963503135),(168,1026937271796375576),(169,14499438098204019703812),(170,14966800539),(171,7121222426456015036456),(174,2069021204715794676776979965050886),(175,9297920205607601184797),(176,21103786602891599953675384790850969606),(177,57181517660167),(180,184663529318678545),(183,815244451554738204),(185,255039224581520290294152691716),(186,9408947486809692741830),(190,1582186419313723367543556622385158),(191,135803981824148),(194,47830903496724),(195,869290396399902854),(196,12885336109),(200,1582186420220897410657437207363590),(205,1108004270019068056),(206,139101174030448),(208,76776013998561125484421298),(217,468400752545832995),(234,46733808017427),(235,9150449851205470584980),(237,47834460577823),(239,16980123774),(243,136903762026592),(246,10847144907794660253730),(248,117110337872029),(249,55616823449442165161705504),(264,16980582526),(265,455613016590917505982405189669),(267,1148483880039546905),(268,1139541005369638956),(269,47833118367769),(277,76470756903781125883076645),(284,337592179465072800739849598905964527140872),(287,8412616125850737549482),(288,1080989263015518249),(289,9334921770250271531049),(291,463918593730748441),(295,18777536198219676280431294076728623120),(299,2089281329887582030424830080393236),(300,549493036313624595),(301,77078245480475383949738136),(302,14361501719),(303,9372054006909886062790),(304,4169450606599229276177),(305,14794640053176776130566),(308,1013428127954018461),(309,4169459613798752444461),(310,9298118379386583351354),(316,64987179264691595255947369),(317,34636696854536),(319,8744612477683476152461),(324,2454426607009606120078737112637446),(327,58337570675921678262050950),(328,42374213577169033840686215346713395232),(330,1085473624947933318),(332,68009936495060139323367560),(335,138551351525548),(338,905329639786094745),(347,549494685379813411),(348,572017631654559769),(350,454892702778204165),(352,139104999047268),(357,7969952814327645249689),(367,132504104542343),(373,92367097765989),(377,118761551454356),(378,7933005249445364637801),(380,139104999809197),(385,314473947989597450677443067924),(386,104466155389082),(389,614076597166918514918500335768),(390,508962286250303526),(413,140200685658224),(419,2147688455),(420,4464440855001540362265),(421,193140711459882176623574925321),(426,14610172621787475607558),(429,105565196886075),(430,17114832992),(434,508965588745117766),(442,262474119257666047147497807938),(446,56629211389993),(448,8523364146487770816665),(451,53328394526740),(453,67),(456,116558433640501),(458,1613958),(459,199),(460,1728646),(465,1416251145683230387555718943855657895103545350),(469,11953868503918762827780),(470,11953940561512800755716),(471,11953940565911115702276),(474,1053968221517553861),(475,626466878703895658916027277460),(476,125358017413317),(477,8412688191692790612104),(479,64383048193582087023665188),(480,179226167279687),(481,179227241021511),(482,179227241136199),(484,14362935495),(485,15436677319),(493,8412580083309285474341),(500,77078355660955594904641568),(501,8523726907),(503,7971266780119782930207345771823140),(504,57181383270436),(506,22433176880237474783611032645277098004),(508,16174817376),(509,486445391383207977),(510,8275530161273642893085980500541468),(511,14942340130748496445506),(512,1679494),(514,51682885648409),(515,1925254),(517,128657491853447),(523,69825498669118),(527,9335119974265152184455),(528,99515802222620),(529,959377232891158662),(530,17114833016),(531,46733740908581),(532,18445188629502782599727253331441336326),(533,1080978823225868432),(534,2454421655249375191581341805477894),(535,1144037465621479582),(536,255045572327589054522597621764),(538,4612194980717195239492),(545,12396644407632368042000),(546,12396716465226405969936),(548,139105066533019),(549,1080987069898653896),(550,866596112832485110354503008286),(551,21103725730898245409430911948840632326),(552,1460496911638618596537382763282436),(559,14647120165776485146642),(561,30831076779917153740898320),(562,2069038538597128882140475176304644),(566,3837377677628765667349),(569,1416241616779690773762605192223672119733567492),(571,88859811156718598131875874),(585,123709488275652),(587,999917878962077846),(590,252568180981036273154440478736),(598,32644834507272615476240421),(600,507911),(602,564568667998333031270501818516),(606,4612231016111485255716),(608,7859155248046590361624),(618,468430990793293859),(620,572010484829044758),(622,2761029),(637,572024230469525566),(638,815249399290175517),(641,53332421566534),(647,18777495598732707710884511605890203654),(649,12913153249393756520478),(650,12913288357382577635358),(651,13503584176538450182190),(655,102263105003607),(656,1947304459941199242945950717648902),(657,1144036915530088606),(664,51682885672985),(671,53328394526728),(672,14905446649199623692322),(675,3800358068347996520473),(684,4169459613798752591917),(692,1148526767771803750),(706,508942496181723153),(708,508963389520125997),(710,486445391383535689),(711,60480052568105),(713,4685981958111478079561),(717,436896996167753753),(723,436889297707253777),(731,69826572050473),(736,4169432557562143842312),(738,4169432591649152032809),(739,1053962174069383372),(754,138551351476359),(766,139105000005837),(770,1867876),(775,122105640140007374858846224),(777,10256777042040805589010),(782,13503521126143666995246),(783,8523309078),(784,36573991008493446672171013),(786,1148547113099509926),(787,544994935452770340),(788,1144046262788374702),(796,87971266199580),(799,508967238280421393),(802,123709488275604),(804,16912228437),(818,16711868629),(819,16712130686),(820,959354692097482892),(821,1416251145018555525099057819221079660219727878),(827,10256772556582583205911),(830,21104030011618116343739582146469707822),(831,436900842579345425),(835,8523595835),(837,120897231099483473150951482),(839,3006729),(853,69823149514799),(860,118211795427476),(869,9334908288042517389469),(872,626455997449082844925729570950),(878,139104932855961),(883,11601929385437023334866356735858402756559861055494),(885,4169459615997977436255),(887,4464621033075522535472),(888,10219793473103403728900),(889,14352044320389790793794),(890,250093812170447533423001124868),(891,17614319690372888063741562890643193862),(892,572019281996062758),(893,14647012050793696116740),(894,14794586003383372529668),(895,14794766178158820032578),(896,14610172612439680614406),(897,95811097744028966372655110),(898,15089787958356128956422),(901,3252489),(902,10323015089888857085444739451215692337922449735686),(903,139105000054957),(904,14351918195407746891782),(905,4686022466315714117658),(906,14757800630218742456338),(907,4169450606599229218833),(908,15052948535398095282194),(910,16912908353),(913,101167217746004),(914,3252503),(916,3350807),(917,3219739),(918,14610226646838981910546),(920,572024226845114394),(921,4501460464281370116133),(924,3350817),(926,3252517),(927,3285285),(928,1026887243077804068),(930,3252519),(932,3350823),(933,3186987),(934,3219755),(935,3285291),(939,3350833),(941,3219773),(944,11695532999000167858180),(945,3350845),(947,2555776748051376657561661292544006),(948,7),(949,207996898847158477818741964804),(950,3219781),(951,3252549),(952,3285317),(953,3318085),(955,3252551),(956,99517144965148),(958,10323059698186064803007398237336947566836132839428),(959,557137400099366869833378840601),(960,95668115996806),(961,3837377677625946963973),(962,14499618279578013556770),(963,193140408490553001469529890820),(965,277332120255001184419984195630),(967,237708971094869580593655521284),(968,8187830331),(969,119688305279868843976245306),(972,3219805),(974,436900845800628241),(975,3219821),(979,79),(981,14499618272979467206722),(982,3252585),(983,869292046204256390),(984,94567060217909),(985,1884262),(986,12080619585),(987,1753174),(988,76473782318448895560228999),(991,139103321514096),(994,14295400582),(995,4161183782),(996,4161183766),(997,117111143162004),(998,64382089016960940734840968),(1001,9335065927770484760641),(1002,8301940138067320078360),(1005,106113677860892),(1010,837765198806908986),(1012,58337570662409229239976070),(1014,954862085438341179),(1017,1416263395516071695166875080784786096824303620),(1019,1736788),(1020,9076870049839205900390),(1022,12885385269),(1023,15973015654),(1024,792724803010224168),(1026,14227873821),(1028,14499438113597450928132),(1041,1245208),(1043,12483289155),(1047,117110136283164),(1057,1277980),(1058,9187451444438664528022),(1061,626455997448970233487588302868),(1063,9335178486972493955100),(1064,540388671385284996306840201641253796888580),(1068,136903493329049),(1073,193138595101796555179694358532),(1079,1139536612960370788),(1083,3837359656632314044433),(1088,1409068),(1092,1260143205206608170497214324796108801478541316),(1095,653663775470538107444107870224),(1097,982954919705794484848919207942),(1099,1026919679476400187),(1103,1474612),(1112,139104998948908),(1114,125351573872676),(1117,135802438246554),(1128,4058752127208773902383),(1130,1572928),(1138,138546988474418),(1142,138550545711169),(1143,999919528095211677),(1144,7121298991500185829529),(1145,1697253593662491852804),(1146,172882219932034957302433594424354404433926),(1147,1835104),(1148,117656267792451),(1151,138003206545556),(1158,59380608049219),(1159,2031736),(1161,8412688192242478907533),(1162,4169450606598088564781),(1163,136901345616020),(1169,572010484828979225),(1172,954858789118541908),(1174,61027056500783),(1175,959366236700909633),(1176,572024224965926932),(1178,21103969166863673719611631572235714566),(1187,1204381815134998452524159677858376845160202280),(1196,31434395815928970195705864),(1199,810740300292562984),(1201,40046908306449711013435598026268213301),(1203,65288783476248604570755222),(1204,69824827318297),(1206,9076798001593969721415),(1213,53332152950815),(1214,508963939410526255),(1218,118779396932024072482635780),(1219,193138594917351635189179219972),(1222,15089733908562725355524),(1223,2150158272886626212480041504374800),(1224,2150158270771006118228631549427716),(1226,12148162581),(1229,1638472),(1230,959367887847833753),(1232,3763523139640452431888),(1234,101166882299943),(1235,468399103009906696),(1236,149741523498488979248837703033949887004678),(1237,99517144965268),(1238,117110136447129),(1240,495453140527923222),(1241,117110136520861),(1242,4169450606598088400937),(1245,1139545959749345461),(1246,837753101963763736),(1247,69823149383711),(1248,116010826244244),(1250,9076770979996407218326),(1251,2150158270771006118235229424582662),(1252,18777536198221792675459945463086825478),(1256,101167217672250),(1257,833265447134036008),(1258,4464620998986635198472),(1259,972894630655205529),(1260,486445941138989091),(1261,1523770),(1263,12550865077),(1264,106115422920857),(1265,106115422920873),(1266,7121258456903374553112),(1267,1376296),(1269,16980418733),(1271,7121222428107295891592),(1272,15369674953),(1275,7121258459103539544200),(1276,1966192),(1277,1107994371125469286),(1279,9408839395470833500310),(1280,72543814291110806080848008),(1282,68010047216041584393093256),(1284,1876102),(1285,138550947717149),(1286,1576329145188270110),(1287,2576128492272046993798200480104454),(1289,869299743993495686),(1290,4169401049959085973529),(1291,972888031773270150),(1292,544992186539212836),(1293,3557064724),(1295,3837251552646923583513),(1296,106115020071065),(1297,8523368657784919367830),(1298,959366238378991769),(1301,1121495824964231321),(1302,10470006849),(1304,86321931657268),(1305,10469515323),(1307,88521223381088),(1309,1031443076219478164),(1311,572024229395619902),(1313,68010047053911997807755400),(1315,3763460089245669244944),(1318,9335119959969353203776),(1319,1148522920890466438),(1320,14905536726140376105006),(1322,386269332112014665571836854288),(1324,8523395679382683590806),(1325,4685981960860727042128),(1328,69825297104947),(1329,468414498119122961),(1330,51682885672982),(1335,4169450606599229415441),(1337,4612194981816908029993),(1339,1085478024068276377),(1340,130857387614409),(1341,16980467941),(1342,120410819035284),(1343,463910896545333256),(1344,463926290177925156),(1345,409607),(1346,56629009989673),(1347,10134478907),(1348,508942496181854240),(1350,554002134774620196),(1351,328785314464317460),(1352,2080894),(1353,3959808041),(1354,1062962223813861533),(1355,3837138964855463813125),(1357,16980598910),(1358,16980074605),(1360,87971467460629),(1361,2576145822525201603098079853150214),(1362,8043618173639590125716),(1363,328785314934104084),(1364,3578997135614385790996),(1366,3837377677627759034388),(1368,4169450604949156732964),(1369,436901392335159316),(1370,46730989215763),(1371,14610298737421724516418),(1372,1108016363505762406),(1373,106115020243113),(1374,71939019177761330239701044),(1376,959367887847833757),(1377,572019281996062790),(1378,14462598659850004201478),(1379,869292046472691846),(1380,463926292795432998),(1381,47832916967449),(1382,4169432588350818648072),(1383,55528894308372),(1388,382835107532316680),(1389,14161453204),(1390,3837359656632313847816),(1391,3557081110),(1392,16980590701),(1393,4169419053361002782728),(1394,12550840468),(1395,15053020595190753755202),(1396,106115020169364),(1397,74961665916828715658182804),(1401,7416419876731041923225),(1403,779209057466744977),(1404,69827377741886),(1405,2292174757820739162940200003551238),(1408,4169450606599229481008),(1411,109407246131222),(1412,905324691513983129),(1413,62870636635070971071570060),(1414,900812293511520361),(1416,4685981958661636603942),(1417,21104030014093995831937954097104289798),(1420,1794182),(1421,76773910849008106535108666),(1423,56629010014249),(1424,118761550553109),(1425,96768365756455),(1427,1108012515215065199),(1430,69825498636347),(1431,7969714099905477402633),(1436,1071983719337214118),(1438,2576128491667288936085706539925510),(1439,106115691405438),(1440,9408947495606859382950),(1441,837753101963665432),(1442,3984965149813551734820),(1444,4169419070954866581540),(1446,7084310916763327463488),(1448,12349513749),(1450,16980582464),(1453,3837107435809445978117),(1454,1582191371074175674986433171587076),(1455,1071983719337238694),(1456,14462819353826145992710),(1457,436871705521192977),(1459,4169450608248966471721),(1461,3837386685926659637270),(1462,2576106203607872226059147735670804),(1464,382835108740366361),(1465,12148170810),(1466,56631627399209),(1469,572024230469492798),(1471,137455463710854),(1472,99516339626008),(1473,9335119953372283437108),(1474,15053020599039514230850),(1475,53332622581777),(1476,86321931657300),(1480,572019281995743291),(1481,549500184615862322),(1484,3984965149814423920681),(1487,119309562454169),(1489,1677885447),(1490,16980418604),(1492,4685981960310971211824),(1493,508965588745101348),(1495,572024230469492830),(1496,869295894964731967),(1498,119687825596956837415600194),(1499,10883876259756947587076),(1501,69826572148783),(1502,5704802324),(1503,302088805383567908729929359381),(1504,69825498406943),(1507,139105000005805),(1508,1947304459941199242945950717706246),(1509,69827175915551),(1511,3837125451857222836232),(1517,1576312652513853470),(1518,139096677548096),(1519,3959676953),(1520,486447590608248900),(1524,1260140483612286810789112826616193675690033156),(1525,382823562593116179),(1526,46734747738132),(1528,499956736397221924),(1532,8052374124126931631161220175904774),(1533,481942341511651369),(1535,17114734688),(1536,563006585048506409),(1537,572024230268117079),(1538,8523309094),(1539,9261373532570816012486),(1540,117110539198617),(1542,9777152703221035737092),(1543,1769950940862922756),(1544,508963389520060457),(1547,184665178854596613),(1548,34156250072247176593457220),(1549,38387305919409498479984711),(1552,2576145827663652890332513010057222),(1554,215510050996295),(1556,131954549588068),(1558,102266662002753),(1559,436896994557108244),(1560,1126035161202991282),(1561,153824911901540238392103666090521324027908),(1563,572017632325853267),(1565,4169459609948582707241),(1566,109407715909654),(1568,69826371108955),(1572,17282033001073361610727133560252383248),(1573,2576170576490284032236265043787782),(1574,172882219830605574496700169146098136514566),(1578,51682885673030),(1579,8412553066102185599013),(1582,9076770979996205891736),(1583,34156213156237184223019041),(1584,508960090515644448),(1586,12027736556553041010760),(1588,4685981960860659884105),(1589,2150185509078721673959301611405318),(1591,4169419053361002782758),(1593,869295894963937313),(1596,118761551470740),(1598,382819713698390024),(1599,118780098020886115820675078),(1600,973046562987099060803037364230),(1601,136904701427878),(1602,12147122197),(1605,9187446939739324203160),(1606,1121514519011049624),(1608,193138595286318047908881178633),(1609,463918595274252313),(1610,136902151151794),(1611,4990007617582793113798049062600742),(1612,1844859075298320367636),(1614,4685981960860928180272),(1616,53332622319625),(1617,508966138500227081),(1621,3984965149812410720297),(1623,4460688068078809726915169061851819083729092626),(1624,486445941139071012),(1625,18777556473198315224145453590945931270),(1626,3984965149813551693844),(1627,8052280036755010774952832925745156),(1628,454892702174224403),(1629,16845856892),(1630,69827176415297),(1632,1139515171880214682),(1633,138551350435869),(1635,69822948098070),(1637,16711024704),(1638,970583378695953346030236467206),(1639,118761551708294),(1641,1139516266358014016),(1642,17114800224),(1644,17114800252),(1645,572025879736934462),(1647,864776898751234107),(1648,69827377872990),(1650,17114816570),(1651,3837359656632179630088),(1654,12349513786),(1655,1067415241476603984),(1657,815249391236620310),(1658,8449581680390569533588),(1659,99516339626068),(1660,139104126631980),(1661,436871705521209361),(1663,12550840341),(1664,119988322805682997972582406),(1665,328785314934104086),(1666,117110539198621),(1667,986392784549593245),(1668,12147916858),(1669,69827176415279),(1670,117111143178388),(1671,3984965149813551734804),(1672,4464598510128509558804),(1674,21103786607843360405955800021114101766),(1675,3837377677625947004933),(1676,3984965149811403948052),(1677,139103590637741),(1678,102816686710932),(1680,4612194982366663966756),(1683,102816686710805),(1690,101167217746073),(1693,572004985794371609),(1695,2550341651),(1696,87970863480860),(1698,959372835650085017),(1699,3837377660033761067016),(1700,31435871780660140518457367),(1701,56629009915926),(1703,1582206226354241226135316910358532),(1704,117108257234972),(1707,959369537316626589),(1709,16980476091),(1710,4685981958111276752918),(1712,3984965149811403989012),(1713,7121298997547969519769),(1714,959372835650158745),(1716,463922444504809545),(1717,32071134673644622428321234520367431733),(1718,7121298991500185804953),(1720,15089995133836471926812),(1722,1139513517578944556),(1723,53332622811168),(1725,139104127590444),(1728,139103590375597),(1730,118761685950598),(1731,4169450604950028886052),(1733,12483272757),(1734,1058471818326024362),(1735,12482682909),(1737,9224480051020600803506),(1740,16911966261),(1741,136902486589542),(1742,16845856894),(1743,12885925941),(1748,1108004270019068039),(1755,1135023659967586357),(1758,42208120937321059761590064915854639254),(1760,10469515317),(1763,125357748953229),(1764,2576168110887181895000464695066690),(1766,12483723329),(1773,12482781213),(1774,16911966237),(1780,12080128045),(1781,6308945927),(1784,31435650401695414199025681),(1785,117656267792479),(1788,136903761535060),(1790,10469777493),(1797,31435650401695414199042065),(1798,423386199232077855),(1800,2048763556028991764277431701413894),(1806,986391133470040212),(1807,76776124715046115403587757),(1814,468429892288618532),(1815,314468205850267247214774861862),(1821,14499438113598524669956)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1761bf83451a11 0x2a44672866f04b5 0x4860178351068a 0x174132820d03ad) (w 0xb401480fd014e 0x17646a88230ce6 0xb4014803f1001 0x34425187ef00ba)) (q (w 0xdfc13280870ff6 0x48446a882300be 0x21c3fd804f11aa 0x31845a0880a809f) (w 0x19c424f8501085e 0x1cc017802d0056 0xcea02ec46111ee 0x127c280842f18c2))) (q (q (w 0x23dc039802f0056 0x2a9c3ec412188c2 0xb3416380a705c6 0x17c41181210cba) (w 0x1fec06884a30fde 0x95a090c04f010e 0xb3440980a706a2 0x1fac3f8865d0cde)) (q (w 0x32c6828aa48247 0x1afc40884f31086 0x14042178c611016 0x1743d98123093e) (w 0x23dc039802f0056 0x1fbc02f882308c2 0x21c3fd80d10946 0x4840cf88d5009e)))) (q (q (q (w 0x102a027c07300da 0x17654a823d044e 0x271c2c386170f65 0x338468583610c12) (w 0x14bc409843d15f2 0x23bc28084910a3a 0xb43f587f1003e 0x1f9425187ef005e)) (q (w 0x486039806d00ea 0xa745868b011015 0x48e3f78265052e 0x1a8c352812100ba) (w 0x1d43f284ef09c2 0x344251807300da 0x17647b80870ff6 0x2bac32e8131012d))) (q (q (w 0x8fc6308501093e 0x89c2f7880b0476 0x23dc017802b0bd6 0x25e3f787fb08c2) (w 0x19bc3d98c691025 0x3184280849f0ce2 0x4820ccc02f0056 0x23bc2808d770d46)) (q (w 0x66440585fb0816 0x17342708123012e 0xcc43f2888100ba 0x1cc03685e50636) (w 0x1fbc230867300ea 0x21c3fd80d10946 0x1f8440883331086 0x17602f804f11ee))))) (q (q (q (q (w 0x14043538659093d 0x25e017802b18c2 0x1afc35386591b79 0x202c039802f0056) (w 0x1fbc23088f7012e 0x21c3fd80d10946 0x7340828a7c812f 0x1f7420588030772)) (q (w 0x17e42f485f70be6 0x25c2e681991016 0x118402f88f700ba 0x1fec06884a30fde) (w 0x13e02787e1010e 0x149c52d8b5f100d 0xd8416d405d805a 0x14bc22086e701b6))) (q (q (w 0x202c0d082f500ba 0x356c36188130db2 0xaec3498a9d09be 0x1fec3f587f1003e) (w 0x344266805f010e 0x1fdc00087e70ce6 0x25e47b8823009e 0x29643d986110339)) (q (w 0x15bc3d941058056 0x114c32d857f0cae 0x1a1c3048501020a 0x77c602868507d6) (w 0x1fec016809713b6 0x19cc06884cd010e 0x13c3fb80010fce 0x13ac40840979046)))) (q (q (q (w 0x13c3fb8097020b 0x77c082409791ee 0x200a090c0010fce 0x8b45e3833d0e06) (w 0x1f9434987eb003e 0x2044039806d00ea 0x6fc0dc84508247 0x328427681230fba)) (q (w 0x1fac00f84eb0d0e 0x1720ccc0130002 0x9e42d9880b0c52 0x6e43ec899105be) (w 0x1fc400f8233037e 0x17635480750fd6 0x22040918b6d02ad 0x1fc427484ed00ba))) (q (q (w 0x1f9c01680290fd6 0x66400984df0002 0x2f450d80f701ae 0x48427583cf15b2) (w 0x1fdc26680970fc2 0x23dc339805f009e 0x21c3fd882301a2 0x1b642db880a809f)) (q (w 0x14a4408806916ba 0x1fc403284eb0fb2 0x265400087e70fd6 0x1f8415982a71046) (w 0x17647b804f0552 0x1f8202fcd051085 0x19602782a9190a 0xec359861b11e5)))))) (q (q (q (q (q (w 0x3dc07e82d3006a 0x1a615a82b30c9e 0x194034816d00bd 0x127c3f786710f66) (w 0x17449484610946 0xbc01585010a16 0x1fec41180d111ee 0x1f9415487e1010e)) (q (w 0x1b403a804f0562 0x128c494405d80e6 0xd400a87ef08e2 0x1d4039806d01f2) (w 0x2cc02f892880cb 0x19fc47980650176 0x342c35a836105a6 0x208c06888f700ba))) (q (q (w 0x195432780870ff6 0xaa43f082b50566 0x1d402782b10fca 0x24a202ec07300da) (w 0x19bc34c81211862 0xac43f2805d1522 0x21c3fd804f054e 0x1d4039806d1046)) (q (w 0xb94167404f91ee 0x17e02780c900bb 0x173421d82810c85 0x1a3435f86a71016) (w 0x342446a83151022 0x12ec3f787d9161a 0x13c03180c901a2 0x3244d5805f11ee)))) (q (q (q (w 0x41c104405f809e 0x180c20583b914fa 0x9944408bc70be2 0x10ec2d48643122a) (w 0x1a9c35f85cd1016 0x23dc01680290d1a 0x235406884bb0fde 0x17c2f2804f00c6)) (q (w 0x1f64144856880cb 0x1fac3f8801f00ca 0x1fbc47b802f005a 0x34425387fb0976) (w 0x102a032c04f00c6 0x189409c88ef00b6 0xb428085071522 0x47c2054069805e))) (q (q (w 0x21e09c813300b6 0x19ec358865d164d 0x89c4098b1b060e 0x1a404386250d36) (w 0xbbc3ec8289100e 0x2204063818b0f9a 0xc6c19888430fca 0x1fac3f8801f0666)) (q (w 0x1b4017802d0052 0x1fbc47b807500e6 0x13c25387fb0976 0x19402f87e101a2) (w 0x1a9c70e841e80d3 0x4cc59684490fca 0x62c36186691026 0x1d4039806d018e))))) (q (q (q (q (w 0x1f94094884a812f 0x1b404b88430632 0x1fec47b807500e6 0x1f84068804f094e) (w 0x1a4408806500be 0x17f453d840a80bf 0x194024880280cb 0x286c70e80c10162)) (q (w 0x90c18b81bf0fca 0x4cc17784490fb2 0x1fc400f802b0216 0x1d4039806d0052) (w 0x13c0c587f711ee 0x1a63ee805f1086 0x41c50d820f0455 0xb40148069014e))) (q (q (w 0x1a60688843009e 0x19440986930a3d 0x27ba032cd1b0d86 0x10a04bc02d0052) (w 0x7741008203010a 0x1fac00f870b0df6 0x80404282028087 0xcf459681de8167)) (q (w 0x71c05880430eba 0x25c3ec8243159e 0x23dc03288030202 0x1a7c3fb804f01da) (w 0x120426283cf06ee 0xaa402f80d10ce6 0x42a021c069045a 0xac3f08a3105ca)))) (q (q (q (w 0x286a032c18b0052 0x13c03280a70456 0xa4015810b041e 0x1a6027818b005a) (w 0x1824090cb39100d 0x9dc1008c3b03ca 0x202c1db87dd037e 0x62c017802d0db2)) (q (w 0x38444018b0d020e 0x23dc03482ef0fb2 0x1fac3f8801f00ca 0x12bc3f7805f0fee) (w 0x10c3fd804f01a2 0x10e421804f00ca 0x102c034c5f11ab5 0x16c3fe87e51c3a))) (q (q (w 0x1d4039806d0272 0xac08582e90fc2 0x1f843d8804f0052 0xac08588d505d2) (w 0x27ea091c04f0052 0x19745b98345150a 0x1f6417b82cd054e 0xa4015810b0246)) (q (w 0x2354027802f005a 0x9fc09b41238ce6 0x1a4205811f0d4e 0xd0c1a287e505f2) (w 0x1b43ec83e900d3 0x18c346807500e6 0x13c091815b11aa 0x1cc0368068826f))))))) (q (q (q (q (q (q (w 0x2354031868d00ea 0xa409b81f3009e 0x4240ad88d5005a 0x1a6068804f0246) (w 0x9cc3f0816f0fb1 0x4de1bf83230622 0x1f9468e83230fc1 0x1a43ee8137068a)) (q (w 0x1b4091815b0212 0x13c068807500e6 0x1a602188d51086 0x200c1fa8b090fdd) (w 0x1afc4058bc70456 0x41c031868d005a 0x17c3fb84df01a2 0x29c19188811436))) (q (q (w 0x23540278a3111ee 0x414421804300d2 0x13b402f87f711ee 0x10e02f87f711ee) (w 0x13e3378adb093d 0x13e402fc6db1021 0x16741d640698086 0x1b8c39a880b0ede)) (q (w 0xf4c04180150302 0x11c45f680f701f2 0x10c1bb85250286 0x34622a80dd091a) (w 0x16ac082c6e31015 0x3440538ae90fb2 0x210c03288230086 0xcda068c2bf00d2)))) (q (q (q (w 0x18441ba41078ebe 0x4263f587f10c1a 0x26c416885710cad 0x18a42d987aa8247) (w 0x201c1e185810eea 0x19ec08482b90246 0xb43f587f10d52 0x202c06e8075005e)) (q (w 0x14c42868455091a 0x204406886e309ea 0x19441180dd0db6 0x10c0348843057e) (w 0x106c5508a8e81a3 0x14cc55d842b0fb2 0x1b8c06883cf0992 0x19cc036861f16e6))) (q (q (w 0x14040c9848108ce 0x19441180dd0a62 0x10c0348843057e 0x1a63678a9080cb) (w 0x1f92032c04300ca 0x1cc0368315173e 0x43400087d100ea 0xcb44218b81031a)) (q (w 0x1f4402180290056 0x34603288d50002 0x2a42084c3111a11 0x34440880430d82) (w 0x48c03e87be8247 0x235400080d11022 0x2812032c04300ca 0x1f6014802b0956))))) (q (q (q (q (w 0x27dc13181690fb1 0x94c5ed88810f4a 0x2dc5ef8c05063a 0xa43f8801f1046) (w 0x1a1c1f58525005a 0x194190881103be 0x12ac24b40b78086 0x77c3438501016e)) (q (w 0xbc01583211022 0x2de03287fb0086 0x12ac0cb82e50225 0x13f2068c0290056) (w 0x1fec06880b716e6 0x48205bc04300ca 0xb4371880b0c22 0x182403287fb005e))) (q (q (w 0x1fc43f583030d62 0x48605b80430a4a 0x48e017802d1671 0x18ea09bc5010241) (w 0x1eac13185d1087e 0xd7c5ed87a10f4a 0x2dec30884f5029a 0x7c2cb86e31016)) (q (w 0x10c29287eb0fe2 0x1b8c314415789a2 0x197c2c383070b92 0x55c4038671093e) (w 0x125c25487ef0242 0x2dcc36d8811026e 0xbc016802b0fca 0x1fec03a807300da)))) (q (q (q (w 0x1fac18186a900ca 0x2dc02185250fe2 0x22c1ce80948243 0xec2df80fd0f56) (w 0x12a408c87ef0602 0x125c3bb872b04c6 0x94c3d187a10f4a 0x2f6c06b850109a2)) (q (w 0x3014343835907d6 0xac1588bdf0c3e 0xc0c3fd802f003e 0x10c29287f10fd6) (w 0x1eac30b87fe826f 0x3f40458095073a 0x13443f587f10076 0x125c25487ef0c12))) (q (q (w 0x1fec017802b0a02 0x1e8c3bb87a10086 0x94c01a8e3a8117 0x22c0c0826301fa) (w 0x1e843d287a90e72 0xc0c359801f17b6 0x1fbc29287f10fd6 0xac28084970952)) (q (w 0x24c402187fb005e 0x1b6c1a1881115f2 0x1fc418181370242 0x34441185250fd6) (w 0x2dc02180650ff6 0x1f9c02180690fce 0x2a4428c804e8117 0x13e3fd802f0056)))))) (q (q (q (q (q (w 0x48c3d98b910209 0x276c1ac83eb0c12 0x22c053804f15ca 0x10c03287fb0fce) (w 0x2be43e98810809f 0x140428c881306a2 0x43e884ab092e 0x119c03287fb009e)) (q (w 0x13e021802f0056 0x1a144088cc10fc9 0xddc65e83730cf6 0xac24b812d0a02) (w 0x19bc4098269005e 0x24a425084611b52 0x1b403a8073009e 0x2c6c45d40658086))) (q (q (w 0x1b6c40886870fca 0x4b440980650fce 0x36a424b866f0a02 0xac13484610942) (w 0x13c4948043005e 0x196036807500e6 0xb8c41182470fb1 0xb9414c408b85ca)) (q (w 0x9542bb4095832e 0x16646a586531922 0x3e40a1808b03ca 0x277c57280a702ba) (w 0x3743f587f1003e 0x13c49480951046 0x10c036807500e6 0x27dc3ec80650ff6)))) (q (q (q (w 0xcd44408029005a 0x1cc03680750fca 0x22e3f388430642 0x24a40458d050fc9) (w 0x1b403a8073009e 0x22c30f80688117 0x1f9c04a882301ba 0x1d4039804f1252)) (q (w 0x1fec014804300da 0x10c3f3805f00ca 0x210c0b58cf28117 0x1cc4d98928812b) (w 0x2dcc04a806d00ea 0x1943fd80dd0436 0x1f42032c04f0116 0x13c49480651812))) (q (q (w 0x376c036807500e6 0x324086818d1086 0x22c03287d1096e 0xa4015804f1252) (w 0x10c03a807300da 0xa40158a42809f 0xc6c02f87e680cb 0x13c3f08043061e)) (q (w 0x348402f408b93b6 0x1f8402181c70742 0x190204ac7e7009e 0x143459e850f087e) (w 0x182435986b103b6 0x1a6c11385ef0b96 0x16c27a840b0b66 0x4e42db867b023e))))) (q (q (q (q (w 0x1b3c40888130266 0x202c04a88030db6 0x1fac3f8801f0dc6 0x1f43fd87ef0116) (w 0x42c1778b0d0fb2 0x64c014802b0fa2 0x49402187d50fce 0x1f74198805e80fb)) (q (w 0x1f9c02787e100fa 0x139437b407d8086 0x7c2f7880309ea 0x2562d987eb0fe2) (w 0x1f6468084e5156d 0x89c04a823d052e 0x16c55a840b0b66 0x220427a8117023e))) (q (q (w 0x204419881330272 0x1f405e8a1b0db6 0x1f843f587f1003e 0x1f9c0c9808b009e) (w 0x2345b0407d8086 0x1744359863b0c7a 0x34040a98ab70c1a 0x19ec3f587f1003e)) (q (w 0x1fe204ac1c5036a 0xb42d9853b0c52 0x2d8205bc075005e 0x2c7c0f283ad007a) (w 0xffc3d585410ede 0x1fac3f8801f156e 0x1804683840a81a3 0x1acc32e85610686)))) (q (q (q (w 0x3442d9860d016e 0x11640ea86570736 0x71440184e5012a 0x1f642d58acf036a) (w 0x19ec44084f5012e 0x2044409880b0662 0x10c36d86cf0dc6 0x33c3f3808b0552)) (q (w 0x1f40538a1b08ce 0x19203ec04f0fc2 0xc1a032c4b7018e 0x23fc23c82270cc6) (w 0xc1204ac193010e 0x1fe204bc23b0262 0x102c4778501175e 0xb4098805b1176))) (q (q (w 0x124c29140b7805e 0x102c20c841d0a66 0x2dc09a8245023e 0x25404b82270c52) (w 0x204c33d86e31016 0x208c3bf83430d9e 0xcc444080650552 0x204402781930fc2)) (q (w 0x1cc03e89290db6 0x22c3f3806d00ea 0x148407c40978086 0x7e3f8801f01ee) (w 0xc1c3e58d8d0969 0x29c043869b044e 0x12843fd80dd003e 0x4942928385012e)))))))) (q (q (q (q (q (q (q (w 0x1b3c409835f06c2 0x64c19888810686 0x204403288230efe 0x1cc03e89290db6) (w 0x22c3f3806d00ea 0x13c3f082a90086 0x7c1618348810f 0x1fec25980dd0fde)) (q (w 0x4942928645012a 0x1b3c409835f06c2 0xe2414b87d904ca 0x208c3bf8343010e) (w 0x22040c982a900ca 0x24a436d88110662 0x1b403a807300fa 0x1f84021808b0fce))) (q (q (w 0xe411c4095809e 0x6d40e282d710c6 0x2540538a1b003e 0xe2414b87d90b56) (w 0x14943f587f1010e 0xd84371880b024a 0xd0c367881306be 0x19cc0c983311102)) (q (w 0x204403288230efe 0x1cc03e89290db6 0x10c3f3806d00ea 0x7e02787e10552) (w 0x7c421833300bd 0x13c3f080430fce 0x13c6e087e0803f 0x1c3c440405f803e)))) (q (q (q (w 0x1f8434d85e50646 0x7c1bb808b009e 0x161c0b987b280fb 0x208c32e82bd0b0a) (w 0xd443e980650f72 0x1fc440983730c52 0x1cc017802d0fd6 0x1a4c1bb82a900ea)) (q (w 0x360440186c11016 0x179419188810dae 0x17c03e83770fc2 0x10c027808b003e) (w 0x10e0008822803f 0xb3a027c7f70986 0xb4641405f85ce 0xb600f880d005e))) (q (q (w 0x210a032cb731929 0x5e407d407d8642 0x1b1c548408781ba 0x22e00f880d009a) (w 0x203404586e10fcd 0x12e4027408b803e 0x1b401780291402 0x2a42027c01f101a)) (q (w 0x25600f804d042e 0x235404a803f010d 0x2562b283ca810f 0x1eca04bc6230f65) (w 0x160c3d940b78afa 0x3462c087b2819f 0x1eca082c6710f65 0xf1c3d9410d8cda))))) (q (q (q (q (w 0x47e0f787b2822f 0x1eca090ca230f65 0x29e43d9412384be 0x4c61c087b2825b) (w 0x2032016c02d0f65 0x35ec2b14133803e 0x22c27588f6826f 0x4cc36a8139801a)) (q (w 0xb62c9802c8287 0x13454886bd0271 0x1b4494814311aa 0x4cc00f807500e6) (w 0x323404387b680e7 0x210c5b98a2b1046 0xbc19685e5062a 0x1a7c04588f70266))) (q (q (w 0x211203ac07306ee 0x4cc017802b094a 0x4e630480d08057 0x2354364802d1521) (w 0x4cc04588f700ea 0xb6039802b0f6e 0x1b1403ac04d1521 0x4cc00f89f91996)) (q (w 0x1b7404388228287 0x50c016800d0daa 0x1edc04588f70266 0x2352015c0730056) (w 0x2a4436486c5009e 0x4cc015899b0116 0xa436f8a00805b 0x266c25c806d005e)))) (q (q (q (w 0x22c03981330056 0x7c016804d11aa 0x7c05387c4803f 0x1e8c226899a8053) (w 0x35c3db800f0946 0x181406e8a1b01b6 0x33e470f8bc70d52 0x5e407b83231102)) (q (w 0x19cc3b4838b0a4a 0x1a9c1cc8ccf0052 0x43fb869f1976 0x18f2014c01f11aa) (w 0x34ec548402b84ee 0x23dc24986c10f6e 0x43fb83950052 0x373444f801f11aa))) (q (q (w 0x1094361802991aa 0x1f1467b8a32805b 0x1b0c46a80010fee 0xb600f89db005a) (w 0x32017c4b70b8d 0x5ac0c2404f8642 0x5d43db80a71086 0x197441180010fee)) (q (w 0x32c6e6406d872e 0x43fb82ff00da 0x3662036c82311aa 0x2dcc039c89f0d82) (w 0x2a4403488d500da 0x1fdc065807280d3 0x1eda036c8230002 0x5ac5bf866f030a)))))) (q (q (q (q (q (w 0x2a44672806d1086 0x7c4118069014e 0xc545b989b280d3 0x43fb832d1086) (w 0x1b600687b5001a 0x220470f849304b9 0xc4c19480f713b6 0x29c67b884302d6)) (q (w 0x1aa41bb83950f8a 0xa400f80010fee 0x1b61bb867300da 0x23dc4218c2f0f6d) (w 0x29c0348cf70cde 0xb43e282ff1376 0x1fdc54880ed0732 0xddc014801f0002))) (q (q (w 0x34243da402980da 0xb618a8029001a 0x40168cf71459 0x3172016c327113e) (w 0x5ac07b4069894a 0x11ec0538cf71086 0x374193889f072a 0x13433380690f6e)) (q (w 0x43fb802d121e 0x7c1cb839901da 0x266c6498d9a80db 0x24c0fa806d0972) (w 0x199c03487b70d3e 0x1fdc016890f009a 0xe5c1cc80ed0002 0x134108402d803e)))) (q (q (q (w 0x1a6016800d0ce6 0x340348029121d 0x150c4374029805a 0xbc3fb81510206) (w 0x10041ca8b19080e 0xa441186a900c6 0x1f12016c01f06ee 0x7c23388431712)) (q (w 0x1a62518494805f 0x1e02036c3c109a9 0x7c5094073803e 0x22e00f8294810f) (w 0x293a049c01f1631 0x7c07f4133803e 0x50e00f87e881ff 0xa3a0abc01f0801))) (q (q (w 0x7c1cc415d803e 0x5ae00f840682d3 0x2b1a0b7c01f0729 0x7c6674175803e) (w 0x60600f87ae82f3 0x108a0c2c01f030d 0x7c3e24187803e 0x66600f8a16831b)) (q (w 0x35aa0cec01f1411 0x7c6c2419f803e 0x1e600f80788343 0x258a0dac01f0da1) (w 0x15cc068401f803e 0xa8458541d7877a 0x92c0428d4e83b7 0x2c7c0a48a811a8e))))) (q (q (q (q (w 0x7a60f282a905ba 0x1ae20f7c03b15b9 0x30437a41f38192 0x8bc31e41f983aa) (w 0x76455c42098466 0x85e0438308841f 0x2eda10dc0a714f9 0x301430f81ed01ae)) (q (w 0x89e02381128443 0x45c115c10518b9 0x8c42ab423388c2 0x48625181208463) (w 0x8e6138834d06fd 0x5d411b811d00f1 0xbbc579407982ba 0xeac26e844282bb))) (q (q (w 0xb8c560423d881a 0x29fc1ea8b74847f 0xa446a42439432 0x18c123c823048b) (w 0x94604983b480c7 0x5e212bc07511a9 0xa8c0ae425b82d2 0x1b54369806282bb)) (q (w 0x1b5c031425f8d7a 0x1bc0a140638d7e 0x12cc47b406f80ee 0x9a636d88f68287) (w 0x23da0c9c19311ed 0x1b8447b42798d9e 0xa3e36b88f684ff 0x23da14ac4b711ed)))) (q (q (q (w 0x111c47b42998a36 0xae625f88f6853b 0x23da168c4a911ed 0x128447b42df8956) (w 0x65e0cb88f685eb 0x10ba17bc53311ed 0x149422543018a4a 0xc4e29286ec8623)) (q (w 0x131219dc5250995 0x1494374433f8a4a 0xd8e29286e486a7 0x76a031c6d900c5) (w 0x16b401e4195832a 0x76e2ca85c4807b 0x67a1b9c141137d 0x1e9c216419f86ee))) (q (q (w 0x7e1bb801e86eb 0x1a21bdc16f08fd 0xae40cc4069822e 0x1eac1e083648703) (w 0x1e9c3d187a10eee 0x31402143858a2a 0xb542bc404391aa 0xb446a42d58ca6)) (q (w 0xe6602688d4872b 0x1e1a1cec2ab0589 0x1e9c43143ad8f4e 0xece3d384308763) (w 0x1c021dac7a716b9 0x1e9c55b43b78f4e 0xf1e3d387108773 0x2b12035c7a700d5))))))) (q (q (q (q (q (q (w 0x1e9c13143cb8f4e 0xf363d3870484c7 0x1eaa1e9c7a715cd 0x1e9c37f43e18f4e) (w 0xfb63d386f287d3 0xfba1fac7a707fd 0x1e9c09e43ef8f4e 0x3663d380d8827b)) (q (w 0x2d821ffc7a7138d 0x1e9c5e444018f4e 0xd563d383548807 0x2fa21d1c7a70745) (w 0x1e9c4d444078f4e 0x102e3d38c328813 0x261a207c7a70ecd 0x1e9c62644198f4e))) (q (q (w 0x10763d38ccc8837 0x31aa20fc7a71709 0x1e9c65744238f4e 0x6463d38190884b) (w 0x5f2215c7a71965 0x1e9c37a417d8f4e 0x10be3d38c4a885b 0xd2a181c7a70605)) (q (w 0x1e9c4a3434b8f4e 0x5ce3d381728863 0x12221cc7a71321 0x1e9c22740498f4e) (w 0x11263d3850e888f 0x11ca225c7a71769 0x1e9c144444d8f4e 0x113e3d3870c8513)))) (q (q (q (w 0x7a20b0c7a702c1 0x1e9c0fc41e98f4e 0x100e041840283f3 0xeaa10dc39b0435) (w 0x303402244518eda 0x11ce3b783b888e3 0x118403444758756 0x18240964069820a)) (q (w 0x11ee0ce8150825b 0x1e5a241c5e10c4d 0x332248c4ff07da 0xf2405b449399ee) (w 0x541ec823c8793 0x81c2ab86431946 0x16742ee81c304ee 0xeac3b6841c87b3))) (q (q (w 0x10dc22080150c96 0x81c5cc85570876 0x17741ec85b70c86 0x125613b81c30b3a) (w 0x145c1d587730f81 0x155c21d8437002a 0x18f41038bf117f6 0x16742ee83d90c86)) (q (w 0x125e60882770386 0x12660e783a50aa5 0x263427384f707a5 0x2f8429c8017015e) (w 0xe842a78d0f0aae 0xa741f940af8b46 0x16742ec8cb4853b 0x1286031831287e7))))) (q (q (q (q (w 0xaa46a38b2f05b9 0xec463e84188953 0x80c137828303ba 0x263a255c53f040e) (w 0x2b45f684df070e 0xe42e044b388b2 0xec464083ca896b 0x8140db826f096f)) (q (w 0x12d468b853f0956 0xe1c22444ab8b42 0x12cc02484df09d2 0x345c13781fd1756) (w 0x12ae25585a1096a 0x101c32188890c79 0x6dc69f84b509be 0x168468b84ab0402))) (q (q (w 0x7260e48b5a880f 0x202416c80d71309 0x1ddc03644ab981e 0x37406d83b70762) (w 0x71405c8a1a80db 0x3dc20180f88967 0x12e617f80d48807 0x382c25fc507170d)) (q (w 0x76409c44c38a0e 0x20429741399806 0x7640eb407f80fe 0x182416c84890103) (w 0x28fc35b8a610c9a 0x32441141d78a0e 0x452263cae9098b 0x22da264c04b0976)))) (q (q (q (w 0x2174461881d1a8a 0x131416644cb9132 0x133636c89f8898b 0x67446444cf91aa) (w 0x164416b8b1089ab 0x141c26784db9aba 0x136a267c1d706a2 0x233226dc1d70a0e)) (q (w 0x300a26ec8b70db2 0x38ba273c64b0ada 0x139c24444f79a92 0xb7227ec5070ca2) (w 0xb4c24544f789ee 0x13f427b82d38caa 0x4e2287c1e50b32 0x123c16e864d077a))) (q (q (w 0x141c06e82d30916 0x14ba09cc4cf03ae 0x741e88511824e 0xa2c27f80550252) (w 0xf1c20c87990ea6 0xd2c10384bf0802 0xd7c1b083510a0e 0x12fc6f8401d83ae)) (q (w 0xfdc00e40558a0e 0x116c6018a470c3a 0x122c247864d08ba 0x133c34f82d714ca) (w 0x1ac3e0848111f2 0xd842838deb00aa 0x111a00ec1d706be 0x13c421783e11726)))))) (q (q (q (q (q (w 0xf5c297817d09c6 0x37ac24088f9090a 0x16fc30e434b8a0e 0x19343288c030362) (w 0xdc0a9834b0912 0x1ac3e0848111f2 0x144201bc5071bd6 0x18741fb84ff088a)) (q (w 0x3154281864d1806 0xdc52384630697 0xb74101820101c2 0x1e643c487c1003a) (w 0x15420083c700d6 0x1a7c1af836106a2 0xb4c6f58139099e 0x54a00ec50703ae))) (q (q (w 0x7f414581c1134e 0x117416b888f006f 0x141c523846309b2 0x1d4c383840106a2) (w 0x1561b0835f078e 0x4c0a981b30671 0xa2e22e8d010eb6 0x81420c81c10671)) (q (w 0x117468080370516 0xf1c3a9875b076e 0x5f4278842e8517 0xf5c0d4852f0cae) (w 0xdc047820502a6 0x122c24480e105ae 0xf1c3a980550516 0xd841ac83510802)))) (q (q (q (w 0x37ac24088f906be 0x13fa02ac50705a6 0xce20d4c52f02e2 0x1d6c0a981c1038a) (w 0xff400d898c838b 0x18743ce8ce707ee 0x7143ba87bb0786 0x123c326845d1806)) (q (w 0xb5c0ee8a650916 0xd4402a84c31942 0x1a7c0eb835f06b2 0x120447c8139099e) (w 0x7600e85071bd6 0x23e40b0817d18c1 0x1562838deb0902 0x5866bb84f102f9))) (q (q (w 0x140c61b81c59842 0x23e402a8a4708c6 0x1562838deb0902 0x116c1f4879b0351) (w 0x299424585b5082a 0x110416b86410c86 0x7402a84c30506 0xd7c1b083510a0e)) (q (w 0x4e4267869f03ae 0x238200ec48111f2 0x156c2d282410db2 0x8662d585a50432) (w 0x29345c189e11045 0x6fc4ed86930d4e 0x6fe2d585a50432 0x76416b8c3d01a1))))) (q (q (q (q (w 0xd641a881be81a3 0x133c30480d103fe 0x141c65084bf03ae 0x7fa10cc01d0272) (w 0x193424582d7037e 0x12fc65082191806 0x75c1ac83510a0e 0xd2a0dfc01d0272)) (q (w 0x118c3cc87890f82 0x10041e3806b148e 0x742d585af037e 0xd7c1b085071bd6) (w 0x76267869f03ae 0xf3425f82350679 0x6fe34f83fd0ec6 0x286a0ffcd5b0995))) (q (q (w 0x1d4c14642198252 0x2632120c4bf078e 0x4ac1fe83cd00a6 0x8640ff4053846a) (w 0x1fc1e683fd0257 0xd7c1b0835906a2 0x4ac0df41ff8d3e 0xd640298cf903fe)) (q (w 0x120447c81390d3e 0x16d41fb82dd01c2 0x133c30480d10362 0x16ec32b84550b7e) (w 0x183412086ad05a6 0xd7c00e85071bd6 0x14e0eb835106c2 0x1ddc214843d18c9)))) (q (q (q (w 0x4ae3e183cd0f7a 0x194420a84130aa9 0x315424485030352 0x6a20d8c5b10786) (w 0x315428183df0826 0x10542f141a99942 0x1e140d78d75046a 0x168c0d484850cae)) (q (w 0x1fc09584dd0362 0x1eb43cf8799079a 0x1ef43dd87c30eee 0x23e434f82410c3a) (w 0x4ae2838deb0902 0x6d40d4c2251101 0x2da0d7c693060e 0x6c632e80b7872e))) (q (q (w 0x8d44278313035e 0x133c1a186a90ce6 0xc1a0d7c69303ae 0x1a4c0d782150362) (w 0x18d42ce862b0686 0x5c403f807b0c5a 0x14c09586330a5e 0x1ab430480d105ba)) (q (w 0xd7c267801d05a6 0x75c1a8835906c2 0x75c1ac89db0a0e 0x291c28181c4835f) (w 0x14c09585a9035e 0x182435680d105ba 0xd7c1b0835906a2 0x23e400e8139099e))))))))) (q (q (q (q (q (q (q (q (w 0x75c1698deb0902 0x58421740538a0e 0x168c2d482c081a3 0x18fc2aa82c08257) (w 0xf846bb8413082a 0x34409583c30eea 0x193434186810912 0x14c60186790c96)) (q (w 0x141c24088f91bd6 0x75c1af836106a2 0x205a029c139099e 0x3464e9881f05c6) (w 0x1192095c9db13be 0x20a40b0c1cb0372 0x20b44f589f11032 0x20c42d4859d104a))) (q (q (w 0x37ac40f881b0db2 0x21f40b088da835f 0x235c47089eb13e2 0x12820b0c5a90b3a) (w 0xf820d8c67305de 0x12fc2208775193a 0x13a423183c309be 0xd7c283845518aa)) (q (w 0x6d624088f903ae 0x17b40da82510fed 0x133c2af855b0b9a 0x119449d41b58b52) (w 0x44c0e581b90976 0x2b7c0c2888d01a6 0xa940ec811f052e 0x22ac48e804b1612)))) (q (q (q (w 0x37ac2d4859d036a 0x4ac0d789e70362 0x23e409c801d06b2 0xd4426780530902) (w 0x27e4354850703ae 0x2d34109411f8db2 0x226c0b08cd30b46 0x6bc4f381b1023e)) (q (w 0x120447c84cf0d52 0x14c09585071bd6 0xd6409c801d06a2 0x177426a405383ae) (w 0x356c41e8d6d10f6 0x356c42e411f8b9a 0x12fc32185cd003a 0x133c09c80550882))) (q (q (w 0xd64029836106be 0x207200ec1d706a2 0xc4c00e811f1ab6 0x14bc32181710b9a) (w 0x18ac02a84bf0882 0xd0c28386a90ce6 0xd7c1b0835906a2 0x14c09c84cf03ae)) (q (w 0x75c1a888d5099a 0x75c283850e803b 0x74339836280a7 0xb946b140558d52) (w 0x47c2028834823f 0xaec184811d0116 0x193447488cf10ae 0x141c6018ce10cf2))))) (q (q (q (q (w 0xd641a8801d0686 0x355c434408b83ae 0xe2208fc85d106e 0xd4446a41398546) (w 0x1e2c32b416183ae 0x13bc23c84531ad2 0x23e4356835f09c2 0x141c0eb82d30902)) (q (w 0x741ac80cb04da 0xcec02a808b0c56 0xf3c240816105ca 0x106202ac1d70ce6) (w 0x14b422e83e50032 0x3ec33f848b05ba 0x16bc01f80dd01f2 0x23e41b088691052))) (q (q (w 0x141c0eb82d30902 0x14c427588348117 0x210c02a808b02e3 0x7428382e505c6) (w 0x13ac3fb405582c2 0x34c0c589668117 0x250c2988a65106a 0x58400e85070116)) (q (w 0x1204339833f00aa 0x210c02a81f1079e 0x75c1ac8cec80ab 0x3740b68d0282c3) (w 0xb94171883510ea 0x75c1a884f311d2 0x1560b08055003a 0x13f42b3857309ed)))) (q (q (q (w 0xb4c1af8361148e 0x30bc41a41618a0e 0x12720c2c0a70192 0x21d406e80530cfe) (w 0xb2417282e3106a 0x233c4a182bb030a 0x141c27684f311d2 0xd7c1b0835906a2)) (q (w 0x227c02a801d03ae 0x123c169809c830b 0x21d441a80dd0cfe 0xaec6ab823f05ca) (w 0x23a446788571286 0x19fc0b0848e813b 0x54a0d7c50701ba 0x8d40d181ed0382))) (q (q (w 0x1d242df85b5066e 0x1dd43bd875b07c2 0xb7422e85730786 0xee20d8cdeb0916) (w 0x16ec1e181b58eee 0x12140dcc65709ce 0x12fc27784e10362 0xd641a8816100fe)) (q (w 0x61444f805506be 0xb4c24088f90cf6 0x1fe2838ce103ae 0xb9440e84c11051) (w 0x27467081af11aa 0x7444f8055030a 0x75c1a8835906c2 0x355c40a41618a0e)))))) (q (q (q (q (q (w 0x26720d8c829103a 0x34d441e88490576 0x37403f84d8837f 0x2740b081bf0362) (w 0xd841ac83510a0e 0x227c02a801d03ae 0x288441a4055830a 0x315403f88e910ae)) (q (w 0x227c1a88185003a 0x141c02a853103ae 0x1fe00e800c80ab 0x3e4200803502a5) (w 0x122c22e867f035e 0x68c56f409d8a0e 0x286c41180dd013a 0x7447281d7014e))) (q (q (w 0x141c67082a91506 0x11e204ec05500fe 0x122c1e784530676 0x120433980dd035e) (w 0x141c03f8ce103ae 0x204247409d813a 0x274411408195be 0x742838170813b)) (q (w 0x20a406e808082c3 0x3384304809d02c2 0x20602a850700fe 0x4e204ec6ad0371) (w 0x25ac43a813985de 0x62c1a184db00a6 0x23a44a184ed10ae 0x740eb83510116)))) (q (q (q (w 0x1a041f040538102 0x2741e18c030eea 0x1a045c98c02813b 0x5c6315836282c3) (w 0x4e443a85af0985 0x2741ff817112d6 0x1aa433984e909be 0x141c62a88e50686)) (q (w 0x62c029845502c2 0x13b4532885705ae 0x141c04588e91286 0x75c1af836106a2) (w 0x1541548a83003a 0x38424540538102 0x31c0c6409d88ba 0xccc42180530102))) (q (q (w 0x122a029c05500fe 0x35c41e940558a1a 0x206065818c80ff 0x2a6a065c29506f5) (w 0x4e6000846708f6 0x44e02582b90225 0x28e05180dd08bd 0x140c2bc80e10765)) (q (w 0x7dc31e416196d6 0x2eac270842282e3 0x16b465c89d91956 0x194c15e41858bb2) (w 0x361c2ab89d90ed6 0x61665c85a1030a 0x2b0c2a783d10c75 0x6120d7c5350c22))))) (q (q (q (q (w 0x2340c841858bb2 0x50c17a83c88363 0x6fe2d78a1e8373 0x1ac435983610a25) (w 0x71615a82588383 0x18ea0e5c7331969 0x80a0d8c63d0362 0x145a008c011002e)) (q (w 0x75e2a78be10a6a 0x7c628b83f50f81 0xeda0fbc4230869 0x9340c841ff8e8a) (w 0x34c3e442138c76 0x40a8410b8216 0x6400a80fc82a3 0x142c0a742158756))) (q (q (w 0x2620a3c0db028e 0xedc3a68153001e 0x2b7c3e381490796 0xd3c16d40998552) (w 0x110409982908293 0x1ee03d828502f6 0x53e0b3834f06fd 0x2e4a0b3c34d1259)) (q (w 0x16444e442258b7a 0xb74059806c847f 0x54c6078255036e 0x34fc1e087750956) (w 0x16940f2858f16ea 0xae40cb81148167 0x5941b08146822b 0x1544277842c828f)))) (q (q (q (w 0x642120c2c30156 0x2f468841918076 0x7342ab42518856 0x9b60b5860684b3) (w 0x177c60d8c410771 0xd8420d42858ba6 0x18f40468437079a 0x1dec3bb828514b6)) (q (w 0x276a142c6110782 0x2043fb428b862e 0x1b6413686a6851b 0x1a4c145889e84db) (w 0x9b6440819d04da 0x98212cc59d04b1 0x55c136426184fa 0x125a0abc8d5051a))) (q (q (w 0x954468426d892a 0xa36268852e8517 0x14146204291887a 0xb0611283e08547) (w 0xeba164c5a30931 0x112a169c38d08e6 0xdbc18342d78eee 0x75e0eb863c8627)) (q (w 0x2c020d2c1a503a5 0x2b421643398bb2 0x13ac16940bb8176 0xf8c04280150672) (w 0xffc3ba83c514c6 0x111a042c43b07c2 0xa0c63086b70282 0x15341a486311a2a))))))) (q (q (q (q (q (q (w 0x16ac21d803f07ca 0x3832169c5db0b9e 0x16a4580433b8a12 0xd2642c8246867f) (w 0xd2e4ef832113b5 0x76a1a8c4a30465 0x102429d8a0f1836 0x110421b85070a16)) (q (w 0x76e2ca86110876 0x15d41f0833b1849 0x192c3268681085e 0x2c4435b86b103c6) (w 0x110421b82a303b6 0x76e2ca86110876 0x936321824d0c75 0x189c2a885390899))) (q (q (w 0x16740808bab1c5a 0x17744da43618552 0xebe060878286ff 0xa1a16bc2d70789) (w 0x112c31d863d0882 0xa143bd87770eae 0x2b0c4be82a30782 0x1812142c5350c22)) (q (w 0x92c1d842878b1e 0x3c4077801112b2 0x3c6035860e81df 0x19bc4e28cf50129) (w 0xa1a1d9c4a708c2 0x2834297419d833a 0x71c00881e8850f 0x7946028a908023)))) (q (q (q (w 0x19dc39483d283d3 0xdf446a43c388ae 0xf260f48279078f 0x1b41ff843b0519) (w 0x79430584b509e2 0x1b0c0f443d382da 0x2f721ebc321001a 0x23a40b68c1707a6)) (q (w 0xc841eb881f11a6 0x2a4c1be819d0b32 0x2a0c0f282dd180a 0xf241588a8506ae) (w 0x18dc047806c87a7 0x79425a852f18c2 0x226c20f872287af 0xf5c07982031a02))) (q (q (w 0x182c25a8355079a 0x2f7417e88d3107e 0xd5c0f281f50d86 0x13842778a5485fb) (w 0x20418543df90ae 0x19cc30580d507be 0xda040c26503ea 0x80c3aa80811212)) (q (w 0x3cc03583cb040a 0x7942cc815b02ee 0x89201bc8d5033a 0xac41aa83ff08be) (w 0x2e1c4ac408186ae 0x138404040d58072 0x2a4c0ce83d712d6 0xb7406e8d3f1506))))) (q (q (q (q (w 0xf2406a8d7703ca 0x2062cc82b1150a 0x3561c783930af1 0xf5c04084eb12d5) (w 0xbf446a86cd006e 0xdf417f819d0ce6 0x2a0c16e8c051526 0xac454283570686)) (q (w 0x34fc1e9859901aa 0xf8201bc3c903ca 0x12d41e584ef09c2 0x1b0c4a5894f0c16) (w 0x2062cc88dd0d9a 0x3f407784b51851 0xe4019806c81df 0xf3c29e852901de))) (q (q (w 0xf9c366857916ea 0x127c46a83bd012a 0x19bc35d865f13fe 0x182401b85010102) (w 0x2a0c549837d033a 0x34c54283570686 0xb7406e859901aa 0xce1e481e50562)) (q (w 0x5f404180890409 0x2a440198822806f 0xb02019c1e5180a 0x1e8427784eb0146) (w 0x374143828d0f46 0x14bc3448afa80db 0x182c2b684870cae 0x584224808e8103)))) (q (q (q (w 0xb7454980810a06 0xac454283571506 0x20630581e501aa 0x7a402786c3078d) (w 0x20e3058afa809f 0x226453831b129d 0x325c29a889712c1 0x34c06384610766)) (q (w 0x19bc0f282b105ba 0x2563f68942811f 0x23e5108089011e 0xc6c2548a3b12c1) (w 0x28840c5889f0976 0x2282077c0c703ca 0x222079c9250636 0x3cc144808f094e))) (q (q (w 0x210c510809501de 0x79406a82b11506 0x7a402783c70b32 0xe12044c3c90066) (w 0xffc2978081007a 0x2a4c30580830786 0xd5c54182dd180a 0x79406a82b1150a)) (q (w 0xf4366896a807b 0x22427584df09d2 0x13c01b83c70d86 0xf2401980ed03d2) (w 0x2a4c5428a8306ae 0x6740f2859906fa 0x1a0427d40338562 0xf6308819c806f)))))) (q (q (q (q (q (w 0x2b3a027c23b1101 0xaa454181e50022 0x2060a6814a8023 0x20e12982550f8d) (w 0x2202044c4a70341 0x6045d8408f833e 0x25606980e70f92 0x220206ac039179d)) (q (w 0x16c44040e78536 0x3be116822880b7 0x2202079c2971101 0x8dc440414b8be2) (w 0x16602c888082b7 0x22020b0caf71101 0x5d444040ff81fe 0x676478888082eb))) (q (q (w 0xa7a0cfc22d07b5 0x7c44041e9845a 0x1e603c8880803f 0x55a114c2f91101) (w 0x35b44404157845a 0x9fc3398398845b 0xc5466f42379522 0x1d633980748477)) (q (w 0x235212accd5046d 0xddc1a442878002 0xa5e01488228513 0x1ad20a5c14b1b25) (w 0x129434283591be6 0x325433181791522 0xa6e12a89db0692 0xa6c15d8c9511a9)))) (q (q (q (w 0x1b241a442898512 0x12455642898512 0x448b88228093 0xa7e19088148537) (w 0xa243fb829b11a9 0x1b54324405f80be 0x9540668cf70086 0x956076805f0512)) (q (w 0x1b545c0807d0019 0x3203ec25500be 0x235403a86bd0476 0x8ee02f80c500fa) (w 0x20a441a8043053d 0x235403a86bd0476 0x95402f828900fa 0x10c066407599da))) (q (q (w 0x1d417682e700be 0xbb424940438512 0xa2402f80750086 0x17e180849e8087) (w 0x3243fb80c51bf9 0x1f64d589e680eb 0x2a24304852d0ddd 0x7644fc8ab90502)) (q (w 0xd1454882d90d7e 0x197446a839506fa 0xb344ed82e5054e 0x1f41cb8ae5059e) (w 0x181403a8043121e 0x235203ec16f026e 0x2b944ed831500ba 0x17603e800d00ea))))) (q (q (q (q (w 0x279a03ac09f0e29 0x1b7c12b407d85e2 0x52204fc6c50ce6 0xcc444f40c581c6) (w 0x38e1998834819b 0x169405981e50391 0x5263668a908167 0x21920c2c1c70309)) (q (w 0x7262a88d870b3e 0x8ee1628b211955 0x176c20d827b07fd 0x296c14181fb0b9e) (w 0x76c15181e30dde 0x76e2c586110df2 0x1f1c305834f07fd 0x93a0f1c97d0aee))) (q (q (w 0x7ee1bc834f047e 0x8e211fc1390d4d 0x26211cc27118be 0xd34070844f07ee) (w 0x294212ac7c715be 0x2d44687425780d6 0x3cc15242718b3a 0x486230812084f7)) (q (w 0xa2657280c9052d 0xb2a14dc39b1a19 0x89a14fc4bb05d2 0x1f1a113c29505de) (w 0x20c31e82490496 0xd8c06982268493 0xda404383830f92 0x274c42d42278686)))) (q (q (q (w 0x210a125c37705de 0x64c42142a59442 0xb062a682488327 0x55e19781571085) (w 0x5ec148844b14dd 0x3c0a987090082 0xdd456681d5037a 0x107a020c59d0742)) (q (w 0x6f44c684ad0b9e 0x4042ce81d50092 0xd940f6417b8552 0x25ec3e3841f0782) (w 0xedc3bd8743069e 0x6f4007898d02a6 0x66625781988523 0x3f20abc32302ad))) (q (q (w 0x2b62165c1771946 0x3e2166c1771946 0xb341d882d9875a 0x94421581bd0492) (w 0xe1c15482c5057a 0xb366a8847e84a3 0xb7642180c706f5 0xb9e021889f0666)) (q (w 0x1fda174c09f13f1 0x5340d842e785ce 0x37e4173414d8516 0x13446a86d5001a) (w 0x210a145ca910ce6 0xdcc63042e7946e 0x192411b42ed8102 0x19cc0268b550516)))))))) (q (q (q (q (q (q (w 0x54446a42379522 0x1b2411b428b88ce 0xbe666a823685e3 0xf8408c85bf0e25) (w 0xac428987a10e56 0xbf602688e68233 0x5e2081c1031b6d 0x3bc0374179852a)) (q (w 0x25424f830100ee 0x740c582ef0f6e 0x198c32e86a9072a 0x227c0b583970126) (w 0x1b0c0c4401d8576 0xcc4006801d1522 0xa4200ec2bb113e 0x1be1d483a10582))) (q (q (w 0x7d4037846f0589 0xe2c3b4817b0b3a 0x3140ec825480ef 0xe5c09887b7019e) (w 0x16743b4838b02de 0x1edc257849a818b 0x7ec16d80d301c2 0x17342a580c503c6)) (q (w 0x2c411f82c509be 0xea44cd807b00ee 0x16740bd83a70742 0x1b0c4fc860511aa) (w 0xe5c17f86bf026e 0x1de3b4838b02de 0xc9c46a83690459 0x19741538077001a)))) (q (q (q (w 0xaec44f86630cc2 0xd9c02f4077803a 0x62c11682ef012a 0xe5c04986630cba) (w 0x366202fc2bb113e 0x1edc02f88d5072a 0x7403b8a9100a6 0x1fda00ec2bb113e)) (q (w 0x76092801d005e 0x17e3fb8b890319 0xddc198807901fd 0x27e401e812280ef) (w 0xe5c36186d91522 0x744f3865d02d6 0x62c02f8077001a 0x3201ec2bb113e))) (q (q (w 0xaec44f832700c6 0x181203cc03d11aa 0x24e0b781c7026e 0x304058814f0831) (w 0x3404982c50402 0x197402f832700f6 0x16ac140838b0cc2 0x235403c89f90646)) (q (w 0xa9c15d889f007a 0x40a00ec01d13ce 0x745488395005e 0xf446a807913f2) (w 0x7615d889f024a 0x744878cd9046d 0x235415d889f064e 0x7600e890f05e2))))) (q (q (q (q (w 0xd74006402f85f2 0x227c13c88d5064e 0xe5201ec01d0576 0x1da02fc00d04d2) (w 0x198c0bc87f7146e 0x7402f82bb113e 0xbc487803d1522 0xf4548805f1b3e)) (q (w 0x7615d889f003a 0x2b3a017c03502e5 0x154201ec605017e 0x36202fc5370bae) (w 0x1de1d083a70752 0x1fda03cc3951521 0x37449b407b82a2 0x2560ab88a48127))) (q (q (w 0x2a4205fc3350549 0x10442ab40c597fe 0x7f402b40cf881a 0x2860a280a080af) (w 0x7b206cc1a90625 0x4cc36540ef83fe 0x2e94302410380e6 0x3a629e80e88247)) (q (w 0x1bbc5d584410131 0x24002859d037a 0x182445880070006 0xe3e383430d76) (w 0x195c39284d70f25 0x182c24383c301ca 0x164429e80e90af2 0xd342748003021a)))) (q (q (q (w 0x2043e38adf06f2 0x4e418785010002 0xab400380090fee 0x1afc4fc83230d52) (w 0x1a2c27483e88007 0x1812002c00909ae 0x16e45d286eb0b3a 0x11ac32b80050b7a)) (q (w 0xc0d181ad058a 0x1aa419186bf13f2 0xe15687f7061e 0x1afc002c3770941) (w 0x20c11c40098ce6 0x46c07080a48107 0x116405884df0a2a 0x98c37d872b0f4a))) (q (q (w 0x26615483b70796 0x29bc237854d1435 0x5ec08080830132 0xaa404083250b3a) (w 0x19cc00286a90246 0x58408140818fee 0x74053808381b2 0x2044108bbd1172)) (q (w 0x27e419182a91506 0x210c00080030012 0x4e43da830f064a 0x1fdc339889f000a) (w 0xee2001c7b5001a 0x137c1628aad1126 0x22c40bd89f88013 0x1409c846f0d7e)))))) (q (q (w 0x20a040c7f70ce6 0x22e44108083803a 0x286c54180a70102 0x418783230552) (w 0x1409c83251086 0x1fdc339889f0e3a 0x26621387f68103 0xd3c31e822507fd)) (w 0xa586f2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(1,7822230201712740393025),(2,1144053410216812609),(4,144297005587186668443736528811644871147526),(5,14942159955973048942596),(6,2064508),(7,119989614136321549866778630),(8,31435871794162691050119192),(14,102816350970009),(15,596745435509870818425693446188),(19,57179973951495),(20,532505),(21,4169459615997977010217),(22,16979583041),(23,255037713424245772007684309001),(25,66527366176809),(27,69826572542014),(30,1026867447841759261),(32,11053866261908865148816470165463585671000684019716),(33,2039989),(34,9740205152083120300036),(36,2109620691987296749317898945740804),(38,8523808833),(39,96768432898092),(41,69827109331031),(42,572007186294259734),(43,54710460599151134968643609),(44,86321394720812),(45,112710479093804),(46,99516070764588),(47,481942341511651364),(48,153826074712310752356334116195437035700228),(49,2072817),(50,136902151151674),(52,999917329072070758),(53,1823983139865886726),(54,171523084367174775449963292670292104781847),(55,84566139616379046313169611309538788977439705957269510),(56,1825629815405912092242252031639556),(57,11678236816),(58,14757800630218742456341),(59,20272877121229046041751966401144438790),(60,17047724224),(61,125358553686081),(62,136902151184424),(63,2515281261344770776888861727752220),(64,7822230201712740147236),(65,631425893817848861800879259692),(66,93546427826572506203282342564600376572585952835518470),(67,106115691405456),(68,14430150809),(69,14228103265),(71,477895938183556624260329283628),(72,463926291855884326),(73,963886874127179799),(74,1139527266037563437),(75,140203907735654),(76,116552729272357),(78,6308945939),(79,2040049),(80,3320801258230648078359),(81,14647120164676905934871),(82,10323059695462642630871922499262213049575375241222),(87,299614134230816770507564883974),(89,2454426608218495019179771135467526),(91,16510730342),(93,250093812170479058620862603270),(95,869294244153499693),(98,16174268512),(101,117108257226848),(102,12080619565),(103,468429892020183076),(104,833265441161150488),(106,3837125451857222901777),(113,1134990672538083352),(115,106114751537196),(117,99516071190556),(119,252553672137058329290873110534),(120,277317913421027124641863434246),(121,106114751733804),(127,435803255473469442647319289900),(128,454910295165779973),(130,16577650790),(131,14757683521233120231452),(132,99515734958125),(133,55616491349508645068455989),(134,17114783846),(137,60755311598650549368701024),(138,60755643707594021924831328),(139,118210990497894),(140,11602029742872475857151246355402682211214114914322),(143,55617266180278545673420828),(144,968391031363125350),(149,815186720818790424),(150,118210989776998),(156,139105065934913),(158,32040076400019976416149532),(161,119311307448416),(163,69825498177561),(164,16174817406),(165,626473226818993890659621290028),(166,1260141845905112989161106305695922293555134470),(167,53330676416543),(169,14499438098204019703812),(170,14966800539),(171,139093858492461),(173,97318255829036),(174,8892235973167320187033),(175,9297920205607601184797),(177,57181517660167),(179,61027257827375),(180,211),(183,197),(184,34156213174255427399245861),(186,106114751643692),(189,2454451367019686613702787073482758),(190,158470228893074475671022075910),(191,135803981824148),(192,106114751733918),(194,20771479596517730639047668738080055302),(195,117111478624409),(198,1745044),(200,12130503657084019167540846190651318278),(201,106113677393948),(202,7674714822310257369228),(203,106113677860960),(204,118210990252185),(205,1108004270019068056),(206,7121298989300558536748),(207,8412580081103282741285),(208,14497276117),(210,88253503491433621335875588),(212,102816082649132),(215,38387564223371075929284681),(216,18777576772944821306855459870476582918),(217,468400752545832995),(218,1472735358306844738),(220,9076870060287720210528),(223,4464440851153048338457),(224,105785695238774409134817366),(226,67076786659347),(228,60452489595706363444215844),(229,302090014420140059689654460436),(234,46733808017427),(235,7423673909982550660257055146115118),(237,21103948884453163779499441867626586118),(239,16980123774),(243,136903762026592),(244,138551351525421),(246,10847144907794660253730),(247,3837359656632313913361),(248,311994441502579295505718198318),(249,118211795656857),(251,20771479608898340474292981569543094278),(252,2048768509300564448245748093591558),(255,1328587180855132166),(260,508967238012084261),(263,1108016363505238055),(264,16980582526),(265,153825576535775970380410001822637191462918),(266,97926090784102505085403161),(267,9224241334399142150288),(268,3557064733),(269,120410817994773),(272,21103563402291030491521309228341968900),(274,61030076661810),(275,41875712499082156888915575068677054517),(276,139104999809068),(277,7969961829224420671590),(280,3837377668280635203620),(281,7969961830873889439846),(285,4381527869490330890824735386837028),(286,29017319088586640263872516),(288,170159130148033020083452654309792408453124),(289,4464575992129567137828),(290,1572889),(291,1573016),(292,508966138500522031),(293,869296443176157224),(294,508966138500743215),(295,18777536198219676280431294076728623120),(296,1349348909422963673008331297519610188582256646),(299,311994441502579271313374969862),(300,36574175493947480550580269),(301,1769685),(302,14361501719),(303,2072825),(304,4169450606599229251601),(305,1805968741356404742),(308,16980123744),(309,4169459613798752444461),(310,36574175462412935766548486),(312,455616642814978535109044117577),(316,17114341472),(317,905329639316201516),(319,16711688288),(322,1416251145018596117159293585375634891890556934),(323,12885598233),(324,117110539198529),(325,125357211508821),(326,53332421509152),(327,16980516960),(330,119311307055200),(331,1245249),(332,122609976205408),(333,117110136275013),(334,8892303531561588949088),(335,7859218306689658069145),(337,69826371133531),(338,106115020038172),(347,549494685379813411),(348,119310501748832),(350,454892702778204165),(356,4464566983281044987909),(357,34156139369260884686962705),(358,972894630654976028),(360,119311441666144),(361,172883549261455172962130883881838143807494),(362,468430990793400343),(363,279807395870671144855120961602),(364,1460447394036899638902293786656772),(366,118761551241244),(367,119311441272928),(371,88520954478620),(372,2039920),(373,92367097765989),(374,4685981954811332304927),(376,16711688345),(377,118761551454356),(378,119311441764448),(379,999917878492004448),(380,16711360608),(382,136352327786616),(384,1144036915529629793),(385,38387933104198906747781140),(386,104466155389082),(390,508962286250303526),(392,1080978823225868385),(412,37783101295547713162125360),(413,436896998114189343),(415,4464621031975742414896),(419,2147688455),(421,101167217483805),(424,968391031363141734),(425,1144052860461776993),(429,105565196886075),(430,17114832992),(432,1416262035549820494493150677289450666451042310),(433,1144052860462170209),(442,299612018463058492315960377350),(445,14497259668),(447,4169432590550311477289),(448,110512261242976),(451,53328394526740),(453,67),(456,116558433640501),(458,16980115583),(459,199),(460,12885942392),(462,32439150084116),(465,172882219932034959418422668585538846703622),(469,11953868503918762827780),(470,21762362033678585266511876),(471,3837377677626752442373),(472,19948973277232295430979588),(474,163421989345381918547571277828),(475,1783450743219552262),(476,1783483732595408962),(477,8412688191692790612104),(479,64383048193582087023665188),(480,179226167279687),(482,179227241136199),(485,1765436344710070278),(486,1841997538375368710),(492,36574175462419535453593641),(496,1769972933713297474),(500,1806001730732261442),(501,8523726907),(502,1751958535203815490),(503,973055026870090689722576289828),(504,57181383270436),(505,37783396483985288355938324),(506,1824016129241743426),(508,16174817376),(509,486445391383207977),(511,262470491963644309505084358662),(512,1765480877145587718),(513,1947269792179342745701316231856134),(515,18777394204017965253664563806349762566),(517,18777455066105985688982614147023896580),(519,311980235037580650697946431494),(523,69825498669118),(524,19948788832312304915841028),(526,118479416344720865287602182),(528,99515802222620),(529,262473817026188621641226010630),(530,544517586435401577992574348369483201396754),(534,30529029805961730265759748),(536,147019264542846490786566762669879754866728),(538,4612194980717195239492),(540,262470491963644302907209203716),(545,12396644407632368042000),(549,14610330273066020192322),(552,14499519186090680950788),(566,3837377677628765667349),(568,207996898847158481117142654980),(569,1463728159052103746),(570,262470492258837264976979705860),(571,88859811156718598131875874),(577,4612231010613926928420),(584,37480611523167281893359644),(587,38085627938888945582317609),(600,507911),(601,29139809804293),(602,4169432557562143907857),(603,14124386208149332750489883382655270916),(604,7822140146764233531433),(606,4612231016111485255716),(610,117110136520728),(611,959372835650084888),(612,64382716314351885700243604),(614,16980123760),(651,13503584176538450182190),(671,53328394526728),(675,3800358068347996520473),(684,4169459613798752591917),(708,508963389520125997),(710,486445391383535689),(717,436896996167753753),(723,436889297707253777),(731,69826572050473),(770,1867876),(777,10256777042040805589010),(783,8523309078),(784,36573991008493446672171013),(787,544994935452770340),(796,87971266199580),(804,16912228437),(818,16711868629),(821,1416251145018555525099057819221079660219727878),(830,21104030011618116343739582146469707822),(835,8523595835),(839,3006729),(853,69823149514799),(888,10219793473103403728900),(892,572019281996062758),(893,14647012050793696116740),(894,14794586003383372529668),(907,4169450606599229218833),(908,15052948535398095282194),(910,16912908353),(918,14610226646838981910546),(920,572024226845114394),(926,3252517),(927,3285285),(928,1026887243077804068),(930,3252519),(933,3186987),(935,3285291),(941,3219773),(944,11695532999000167858180),(945,3350845),(948,7),(949,207996898847158477818741964804),(951,3252549),(952,3285317),(955,3252551),(956,99517144965148),(958,10323059698186064803007398237336947566836132839428),(967,237708971094869580593655521284),(968,8187830331),(974,436900845800628241),(987,1753174),(995,4161183782),(996,4161183766),(997,117111143162004),(1005,106113677860892),(1017,1416263395516071695166875080784786096824303620),(1019,1736788),(1026,14227873821),(1028,14499438113597450928132),(1041,1245208),(1043,12483289155),(1047,117110136283164),(1057,1277980),(1064,540388671385284996306840201641253796888580),(1068,136903493329049),(1083,3837359656632314044433),(1103,1474612),(1112,139104998948908),(1114,125351573872676),(1130,1572928),(1142,138550545711169),(1146,172882219932034957302433594424354404433926),(1158,59380608049219),(1159,2031736),(1161,8412688192242478907533),(1169,572010484828979225),(1175,959366236700909633),(1178,21103969166863673719611631572235714566),(1199,810740300292562984),(1204,69824827318297),(1206,9076798001593969721415),(1214,508963939410526255),(1223,2150158272886626212480041504374800),(1229,1638472),(1232,3763523139640452431888),(1234,101166882299943),(1238,117110136447129),(1246,837753101963763736),(1248,116010826244244),(1256,101167217672250),(1257,833265447134036008),(1258,4464620998986635198472),(1259,972894630655205529),(1260,486445941138989091),(1261,1523770),(1263,12550865077),(1265,106115422920873),(1266,7121258456903374553112),(1267,1376296),(1276,1966192),(1285,138550947717149),(1287,2576128492272046993798200480104454),(1290,4169401049959085973529),(1292,544992186539212836),(1293,3557064724),(1298,959366238378991769),(1311,572024229395619902),(1315,3763460089245669244944),(1335,4169450606599229415441),(1337,4612194981816908029993),(1339,1085478024068276377),(1345,409607),(1347,10134478907),(1350,554002134774620196),(1352,2080894),(1353,3959808041),(1355,3837138964855463813125),(1361,2576145822525201603098079853150214),(1364,3578997135614385790996),(1368,4169450604949156732964),(1369,436901392335159316),(1370,46730989215763),(1373,106115020243113),(1374,71939019177761330239701044),(1380,463926292795432998),(1381,47832916967449),(1382,4169432588350818648072),(1383,55528894308372),(1389,14161453204),(1391,3557081110),(1392,16980590701),(1393,4169419053361002782728),(1394,12550840468),(1396,106115020169364),(1404,69827377741886),(1405,2292174757820739162940200003551238),(1411,109407246131222),(1413,62870636635070971071570060),(1417,21104030014093995831937954097104289798),(1425,96768365756455),(1439,106115691405438),(1441,837753101963665432),(1442,3984965149813551734820),(1444,4169419070954866581540),(1448,12349513749),(1450,16980582464),(1457,436871705521192977),(1459,4169450608248966471721),(1464,382835108740366361),(1465,12148170810),(1469,572024230469492798),(1489,1677885447),(1492,4685981960310971211824),(1493,508965588745101348),(1495,572024230469492830),(1496,869295894964731967),(1501,69826572148783),(1502,5704802324),(1503,302088805383567908729929359381),(1504,69825498406943),(1509,69827175915551),(1519,3959676953),(1520,486447590608248900),(1525,382823562593116179),(1532,8052374124126931631161220175904774),(1533,481942341511651369),(1536,563006585048506409),(1538,8523309094),(1539,9261373532570816012486),(1540,117110539198617),(1544,508963389520060457),(1547,184665178854596613),(1548,34156250072247176593457220),(1552,2576145827663652890332513010057222),(1558,102266662002753),(1572,17282033001073361610727133560252383248),(1579,8412553066102185599013),(1584,508960090515644448),(1591,4169419053361002782758),(1593,869295894963937313),(1596,118761551470740),(1599,118780098020886115820675078),(1602,12147122197),(1605,9187446939739324203160),(1612,1844859075298320367636),(1617,508966138500227081),(1621,3984965149812410720297),(1624,486445941139071012),(1627,8052280036755010774952832925745156),(1628,454892702174224403),(1633,138551350435869),(1635,69822948098070),(1645,572025879736934462),(1648,69827377872990),(1655,1067415241476603984),(1661,436871705521209361),(1663,12550840341),(1668,12147916858),(1669,69827176415279),(1670,117111143178388),(1672,4464598510128509558804),(1675,3837377677625947004933),(1676,3984965149811403948052),(1678,102816686710932),(1680,4612194982366663966756),(1683,102816686710805),(1695,2550341651),(1696,87970863480860),(1699,3837377660033761067016),(1704,117108257234972),(1709,16980476091),(1712,3984965149811403989012),(1714,959372835650158745),(1731,4169450604950028886052),(1733,12483272757),(1735,12482682909),(1740,16911966261),(1742,16845856894),(1743,12885925941),(1763,125357748953229),(1764,2576168110887181895000464695066690),(1774,16911966237),(1780,12080128045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2320383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8941e0857503d9 0x1ac1ff877b0e8e 0x1f1c3e480df079a 0x924037809d014a) (w 0x15342a5846914de 0x1674541804102f6 0xaa40de81c703a2 0x13a435f89f91162)) (q (w 0x1409c800109be 0x20404c87f70ce6 0xe44f80030e3a 0x16011802515bd) (w 0xe44f83230005 0x30b4196801d1085 0x1061ae8a90803b 0x1af4487800306b9))) (q (q (w 0x20a001c2bf1b32 0x276c3498003018e 0xc8c18783251086 0x36641bb80791b32) (w 0xa3c4fc4003852e 0x1be14a89d680d7 0x1e643a831510b9 0x1aca021c043121d)) (q (w 0x5423840818cf6 0x2662ee82588107 0xce204ec5a106fd 0xe3423a40a58b3e) (w 0x3662d48acc818f 0x2022015c5ab0055 0xd7c35540df8962 0x39629a862081c3)))) (q (q (q (w 0x612074cba30805 0x71c11d410389d6 0x49617882268247 0x2a42086c10d1521) (w 0x1afc54841318d92 0x25e04b8a908267 0x2a4209bc36b1521 0xdc4548413986da)) (q (w 0x5461b78a90828b 0xc020b0c2791521 0x1aa41a9416b8d52 0x5e6354836282e7) (w 0x210a097c12f1085 0x16c421411d823a 0x5ee0c7884280b7 0x210a02cc0591085))) (q (q (w 0x4d442141838306 0x6164868430826b 0x27420acc15902d5 0x5ae18f8335105e) (w 0x4d609a815b0609 0x9dc5dd84df0745 0x56e5e085a50bba 0x1e345e58beb0df5)) (q (w 0x27640678443049e 0x9dc186809d151a 0x35468b85dd1692 0x279a06ac1c30b4a) (w 0x62e0e1818995d2 0x1a20c7c6931b1d 0x1eda0acc12102b2 0x43405b41a380a6))))) (q (q (q (q (w 0x1ec46a4097812e 0x4e409b8072835b 0xa54064837a826f 0x78e147800c8273) (w 0x227a0fdc2f50455 0x2b9445e41fd8086 0x8ae6e38d40844f 0x682116c82f18f1)) (q (w 0xb400641a18946 0x8de2ce89f8805b 0x8ce25181870465 0x8c211cc3950019) (w 0x8ac1664231845e 0x8fe4898d408477 0x5e2127c2f50326 0x34c56f81d902ba))) (q (q (w 0x14c4a784af0222 0xbbc339804b022a 0x3062088ca1b014e 0x25ac1d08ab1090e) (w 0xb7c1fc8943129e 0x129c4a74115852a 0x4541ba80531286 0x43c467868707d6)) (q (w 0xb6c02380d3010e 0xbbc40783430216 0x249450d80a70552 0x47431c40478222) (w 0xe2418b8181119e 0x8643ed8047033a 0x11e1778a1b014e 0x80a085c1a9060d)))) (q (q (q (w 0x35c37e81dd036e 0xe61318cfb0072 0xc22087c05900e5 0x5440854111823a) (w 0x514088410b9b3a 0x20bc16741119b3a 0x5164178d1c822b 0x54610b811d00e5)) (q (w 0xf3458987a90381 0x2f2c07b415d8cf6 0x16c6a040e981d2 0x34340a1822a80b7) (w 0xffa0dbc82f045a 0x33ea0e0c27509c2 0x80e1ff843901ae 0x6ce0e08a970366))) (q (q (w 0x99c0f08d3f17f1 0x3c20d9c3b90366 0x38620c820501c2 0x3c614a8d510475) (w 0xbda0e0c11d0269 0x4bc027415582aa 0x13e03981a9060a 0x5ec0c1808702ea)) (q (w 0x5ec0c1804e80e7 0x12c0b7829c809f 0x5ee17c890e825f 0x444085810f1a81) (w 0xc540538c57003a 0x22841d083f31562 0x7630285d90006 0x18f40868609016d)))))) (q (q (q (q (q (w 0x176414085a50b1a 0x2dc18a8226816f 0x76302801d01d6 0x2354001c003113d) (w 0x42e0758ae4816f 0x10cc08581550c71 0x176414085a50c86 0x2dc17382b901d6)) (q (w 0x235417389f9003a 0x76062817b0c0a 0x7e41f6873b03a5 0x153c5f080170a72) (w 0xe842d18d110aae 0x257c0858078818b 0x7646a801d0d3e 0x1fdc14a822d016d))) (q (q (w 0x7646a832b003a 0x91c00e80410019 0x1e619088b6803b 0x3772035c06b0019) (w 0x7646a801d0082 0x42e07589d3059d 0x17641f980bb0a9d 0x1de400140bb8b3a)) (q (w 0x1de44764003865a 0x4411800302be 0x600e88d50fee 0x2352001c2e9121d) (w 0xe044cd401d8656 0x60208000821b 0x2020c295025d 0xa441180b70272)))) (q (q (q (w 0x4c4487400191aa 0x60b080008053 0x70c2ab839b00dd 0x25c4fc406f8bc2) (w 0x44611b8604821f 0x4be3fb86490001 0x4ba09cc4eb0001 0x55605b88d5125e)) (q (w 0x4bc0aa82891379 0x4be00680b711aa 0x14dc0aac4730429 0x13842ab855109de) (w 0x4be122812e82bf 0xa5c000805d016d 0x3ac084405d91aa 0x2dc02e82111066))) (q (q (w 0x95a05bc8d5025e 0x2a0c0a781671756 0x189c2ac82731962 0x16942ee8a6f0386) (w 0x42409989f88213 0x17446a8001016e 0x2354194812f0c0a 0x358205bc24500ba)) (q (w 0x4262d28cab0436 0xb6a05bc0b713cd 0x9240be8141027e 0x84c321412f8552) (w 0x4fe1208d188267 0x50605e859d04a1 0x26843bb844b0499 0x3641ee803b078a))))) (q (q (q (q (w 0x16741d0843b09be 0x137c27480c4829f 0x59e041854e82c3 0x1720bdc859121d) (w 0x235405b87791bd2 0x75c3478044816f 0x2de05b824682fb 0x14fa0c1c38705b1)) (q (w 0x31fc38483cb008a 0xeb425b40458306 0x1161d880448353 0x235405b832900b9) (w 0x2de6a884c880bb 0x162445984eb1149 0x27e40ef80b70216 0x7d41bb87db0292))) (q (q (w 0x29dc02e41d785de 0xa6014805c83c3 0x7844fc8589113d 0x77c02e41e18c0a) (w 0x17440281d683f3 0xa7a0ebc0010c0a 0x75e0f081d702de 0x27e40f0c14900b9)) (q (w 0x846178890e840b 0x320ebc1d713cd 0x75c0ef83fb0bc2 0xe220ebc05d0c0a) (w 0x162400141df967e 0x27e2109c89f0c0a 0x1f6c0ef42178292 0xcd413288990496)))) (q (q (q (w 0x22cc19f831f1822 0x85c2ee85891142 0x4302821303f2 0x25020efc1d700ba) (w 0x4c44b784eb02f6 0x402e81df03f2 0x84e19a800c82f7 0x17410cc3770215)) (q (w 0x77c0eb8925066a 0x7cc4a741d783f2 0x2b2410c83351286 0x190c132820b03b2) (w 0x17740eb843b0b1a 0xb9400081e113f2 0x162c0fc805d03be 0x5ee4f3817b0c0a))) (q (q (w 0x25ba098c13100b9 0x5244b541d79802 0x786608848303bf 0x5ec0e1813103ae) (w 0x4c6302805d03f2 0x5ee2c4833103bd 0x75e07d84ef0105 0x37e20780df0795)) (q (w 0xc41ea8b230121 0x59429f818103ae 0x102c27580df0276 0x402e837712fa) (w 0x18142c585350a9e 0x5ec44f409193f2 0x4ee02e860503f2 0x20a40bdc82f15d1))))))) (q (q (q (q (q (q (w 0x279a0ebc81709d6 0x243429a81630122 0x162c000805d03ae 0x6ec0e782610c0a) (w 0x162c0068483063e 0x7e40a489f90bba 0x181402e81310276 0x282a048c0010052)) (q (w 0xcd443a82e313be 0x7e409d805d0122 0x2440e181e08123 0x17430281f90052) (w 0x25e4fc80970123 0x4c60fc83310019 0x82409dc52d02bd 0xf2a0b1c5e10c76))) (q (q (w 0x13bc1f08165049a 0x138402f815f0276 0x4ee27585e104c2 0x37c29f808302f9) (w 0x20e32184370762 0x19c1298d3f00c1 0x8bc32184370106 0x58c09d81bb039e)) (q (w 0x178413084e1063e 0x4c444f406189d6 0x4c627584968107 0x34c06e8121114d) (w 0x17410c80828277 0x1fd40a287e282bf 0x8bc02f81f0828b 0x294126863b09de)))) (q (q (q (w 0x13840a280610876 0x13ac0eb831f121a 0x4442ee815f001a 0xddc000814913f2) (w 0xb8c302802903f2 0x17e02e80910106 0x17e02f81f90425 0x34c06e8121129d)) (q (w 0x17e02f89e680c3 0x4c4041c1f90019 0xa43028001012e 0x140a0405f80be) (w 0x53c0ec8abc8123 0x1104146844a812f 0x35c1d886fb0596 0xec40c140a581ee))) (q (q (w 0x10b2090c0a502ee 0x4c665885511506 0x263c1d88c991755 0x5165b184e909be) (w 0x2c2a09cc1390105 0x16c188813700b2 0x1f6c6a880b70712 0xbbc4f3414f81e6)) (q (w 0x2cfc027415f80ba 0x57e0af8822809f 0x16c18880590329 0x6746a880b7026e) (w 0x16e3ed885b114a 0x21a44618b3f0339 0x4dc0a789e6826f 0x16e02d831b0fb6))))) (q (q (q (q (w 0x2d0c59f804f0711 0x16c40d881701e6 0x409c815f0292 0x13e041805f00ba) (w 0x13c44f83330105 0x16941218010809f 0x13c014810f038e 0x145c31d40118c0a)) (q (w 0xeac19f843b04de 0xb143dd876f0032 0x13bc32983e10772 0x2eac3a0855109c2) (w 0x13ac2ec84bd14e6 0x169400081c70022 0x1814041804f0052 0xec406f4011913e))) (q (q (w 0x328c03680fa809f 0x6c402781770882 0x13c1618386809f 0x92415e813f037a) (w 0x1674486831b0552 0x4fa027c5d909c2 0x13842ce8d190172 0xddc027405b8bb2)) (q (w 0x17402f8217000a 0x404180110052 0x940df404f8c0a 0x16c05c84ef018e) (w 0x71c6558d611756 0x176427584e1009e 0x181402e82170b3a 0x404180110052)))) (q (q (q (w 0x5dc29681328023 0x4444f404f82ca 0xf2c2288be08023 0xa94411405b87fe) (w 0x1fda02fc01100ba 0x13ac1908b731aca 0x20c000805f1046 0x279a02fc05d0022)) (q (w 0x4543fb406d85c6 0x20c008806d09d6 0x1b41a5800100ba 0x17602e80110106) (w 0x2f8205cc82f0115 0x13bc54183ff0536 0x24341588a9317be 0x1c5c68485d909c2))) (q (q (w 0x2e404585a50bb2 0x18140418011040a 0x17c000802900ba 0x6000808309e6) (w 0x2008c35f0759 0x1b6400640298472 0x27e402fc02900bb 0x170a041c89f0662)) (q (w 0x169c0ff40b98c2e 0x37e69f80d703da 0x1cbc087c11b1569 0x208ac3e90872) (w 0x13ac02f411b8516 0x4de57281e88267 0x20a209cc01d00bd 0x2ba40a4c0eb105e)))))) (q (q (q (q (q (w 0x4e41528828829f 0xefa0afc0830266 0x14c2d2882b08c2 0x57c152818b102e) (w 0x40018149029e 0x4cc302805f0bc2 0x10820a4c0830272 0x4e457480830266)) (q (w 0x1084041414f8106 0x32c454181b282bf 0x58e2f085a517f6 0x58c036c06d023d) (w 0x13842778147116a 0x53c0af818b063e 0x178409981390292 0xc302808300be))) (q (q (w 0xcd402f40038002 0x2482001c9f90006 0x78a02fc94b06a2 0x270423c411f8006) (w 0x47c4fc41338192 0x1ec19a810a823f 0x47c000808308ce 0x4e44d687f68273)) (q (w 0xb7209cc08303ea 0x46c3fb83350572 0x1fda08dc11f0006 0x46c46b8b4500de) (w 0xbac195819f10be 0x417e88230272 0x47c2f080030106 0x20c05f809f0c0a)))) (q (q (q (w 0x1be1438823023e 0x1fdc34f882f026d 0x1bc19a811f0106 0x27e400183f9023e) (w 0x5140b283b48007 0x40268b5480df 0x2da041c90f001a 0x19446a409f8fb6)) (q (w 0x20c066804d063e 0x1aca026c90f0002 0x8f2032c67b025a 0x20e2a781cf04fa) (w 0x243a05bc40115f1 0x10ec04e40bf8daa 0x2c426f81308237 0x7341548a1b0202))) (q (q (w 0x134315811109d2 0x40630280030bba 0xfbc49a80670839 0x9842748a8d1756) (w 0x444000890d09be 0x181400185dd0c56 0x19ac0224067809a 0x73c0cc881b028e)) (q (w 0x229c26f80670376 0x98408087df10b6 0x18142ee84e9121a 0x14c001862b0222) (w 0x250a022c001009a 0x11c1a84095812a 0x189c0ab8875129e 0x44430285dd039a))))) (q (q (q (q (w 0x13402980030c56 0x1774313411f8002 0x4b6001804d0c0a 0x11404a811f113d) (w 0x4040ab40458052 0x11602288a1124a 0x1944244833b148d 0x404136409584c2)) (q (w 0x1343028c6f004a 0x9b2080c00304ee 0x70c001804d00ce 0x13b43be411f8c0a) (w 0xea43a886150446 0x155c1fa802b013a 0x13a40ad89d917f6 0x18ac08885dd09be))) (q (q (w 0x18140e18001009a 0x361a015c00304ee 0x1ac430a8a3f012a 0x4442ee8507151a) (w 0x460881c30c56 0x256302804d0006 0x229404a81a1114d 0x1f7c44e88a10056)) (q (w 0x184a015c0450202 0x1bf43a3872703da 0x2f405883610016 0x24341548a830b12) (w 0x286c04c80190492 0x177400085510a72 0x18ac0268111039a 0x11fa005c6050006)))) (q (q (q (w 0x55c49289430286 0x29c04c839b0016 0x734001804d1436 0x32c45b8400b8c0a) (w 0x2e015800a8033 0x5665180150f1d 0x2740678ae30132 0x2c13b83d90032)) (q (w 0x44430285dd039a 0xac001804d0c56 0x20c31d400b913e 0x184429a86270c7a) (w 0xc31581110bba 0xae000804d0c0a 0x81c2ab80cf0029 0x177413680d5013a))) (q (q (w 0x4026862b0222 0xc13b86050386 0xf8c07a812e802b 0xbb450789a118c2) (w 0x14c50d8a83065e 0x9845d5890d0c4e 0x2641cf843b049a 0x177400085510ca6)) (q (w 0x1340888605039a 0x401680030c56 0x37402a8422808b 0x93c411894f0156) (w 0x23a443a8943008e 0x2eac0ab86510a72 0x2a0c19780990aa2 0x177450d82a9014e)))))))) (q (q (q (q (q (q (q (w 0xf3c016862b0222 0x402681cd1692 0x11602286050006 0x114023c11b07b1) (w 0x13430281cd1692 0x31cc29740458006 0x227a02aca0f1546 0x4aa005c00b008a)) (q (w 0xb407682a5063a 0x11600580290002 0x29c0a3866b0241 0x6ec0e782cf1046) (w 0x114005806709be 0x4130890d09d2 0x1774315804d0222 0x2e8a041c0030c0a))) (q (q (w 0x1f3c66387e31a4e 0x40418023004a 0x2c01482e3008a 0x30145dd80ee8107) (w 0x22f411988c2812b 0x98429c89df012a 0x177441181470aa2 0x13431581110c0a)) (q (w 0x4b417180030002 0x26630a826a812b 0x29c41188270242 0x6ec0e789df059e) (w 0x18ac0888605012a 0xb8c0018001009a 0x14c04187b70ed2 0xa40058001009a)))) (q (q (q (w 0x9ac0d44083808a 0x13a40dd81cf1842 0xd44434806709be 0x205c142814704c2) (w 0x219443087d710d6 0x18142ee80450106 0xb4001862b0222 0x19e000804d00a6)) (q (w 0x47c010802513a9 0x20e0018277009a 0x34014826900ce 0x256134800c80cf) (w 0x6ba04ec02501a9 0x18ac08886050bba 0x33e0018001009a 0x54c3a281ed1a7d))) (q (q (w 0x181206ac3cb076e 0x13431581110132 0x86204cc0030002 0x312402a40af815e) (w 0x24340678053028e 0x18ec306809904c2 0x444000864304ca 0x177421d862b009a)) (q (w 0x1fda02ac6050006 0x2c17180ef84e2 0x181400185dd00ce 0x15426340f5809a) (w 0x19c00582e301ea 0x14e40dd81c88017 0xd41f140558bba 0x14c0a389a101aa))))) (q (q (q (q (w 0x2c02a8817004e 0x24341308099004e 0x18142ee843b019e 0x4026862b0222) (w 0xa403383cf0006 0x340148269008a 0x70c5a480468017 0x13430280670016)) (q (w 0x7600e800b8006 0x2292013c0cd0015 0x11e27580458662 0x34c1dd8b07114d) (w 0xae402581130332 0x65c17783311142 0x11400e800b008e 0xbbc04f40458016))) (q (q (w 0x12e0c3899a808f 0x2c022833110b5 0x11402589e6808b 0x2c045810c808b) (w 0xcd4023404b93ce 0x278c18f88bc808f 0x12c4f3800b008e 0x452022c01d008a)) (q (w 0x301c0a840479752 0xa840c082930532 0x2c18f89e48097 0x9f40dd804680ab) (w 0x36c06b815d0262 0x1540748ba301ba 0x2d4404c83f30752 0xc7c27284f5121a)))) (q (q (q (w 0x44430285dd066a 0x19ec001804d0c56 0xb8c1bb80010016 0xaa023c00b0116) (w 0xae023800b0116 0x45c032804b1761 0x12e0c982d1020a 0x12c0498b5101d1)) (q (w 0xc7c46182bb0132 0x2464414802b066a 0xddc33d82e3008e 0x279c000800b0116) (w 0xae00e8045004e 0x7400582e302d5 0x9e4f380270056 0x1d0c20081ed05c1))) (q (q (w 0x194c1f0809b087e 0x10d45f084390c86 0x13940dd81cf045e 0x344427a80990742) (w 0x1f7c44e88a51562 0x18142ee80cf0662 0xc026862b0222 0xae01380010016)) (q (w 0x18ac3ed817901e1 0x402686730006 0xf3c00e800b0d3e 0x51c47a4045804e) (w 0x138427782610876 0x1184082819a808f 0x9c067802b008a 0x8fa025c00b066a)))))) (q (q (q (q (q (w 0x229c06e80e9014e 0x2641e783770096 0x11440d80470326 0xcc43ef889d0056) (w 0x17743158111004e 0x18140018335003a 0x2c000867b009a 0xacc15a81f68097)) (q (w 0x1ad456584d10ca6 0x19ec0018605006e 0x8c202ac0010016 0x1abc31e863b07a2) (w 0x4442ee848d0916 0x13430280030c56 0x6ec37840658002 0x117416485510186))) (q (q (w 0x3a402a80650ca2 0xcc400e837701ba 0x11c04c867b066a 0x134088800b004e) (w 0xc30285dd0c56 0xbd402540558002 0x206c0238055114e 0xcd43ef889d008a)) (q (w 0x177401584670662 0x13431581110c0a 0x9c000800b0006 0x18142ee80ee8057) (w 0xb8c0138003009a 0xbca022c02b003a 0x632023ca250192 0x2c0228335105e)))) (q (q (q (w 0x2ec40b40458056 0xe8405784e509ea 0xcd403687d710c2 0x9c0158045063e) (w 0x13430285dd003a 0x5200ec00b0006 0x1f7c45284eb168a 0x70c2ee890d0662)) (q (w 0x18ac02681110c0a 0x9e00e800b0006 0x1d441fa84e50fed 0x350402882350446) (w 0xcd413b80eb05ce 0x2fec4ec890d063e 0x7404c81c307e2 0x44400580270116))) (q (q (w 0x18ac30285dd009a 0x1f3c00a40278006 0x2c045801d121a 0x18142ee804d0222) (w 0x5601380030c56 0x70c1ec809d0401 0x400e890d04ee 0x1774026862b0222)) (q (w 0x52015c6050006 0x9c0158829168a 0x18ac08885dd0116 0x70c0058003009a) (w 0x72005c605003a 0x2c23383d90106 0x1814001804d003a 0x243c12f800c8007))))) (q (q (q (q (w 0x1a1403f400b8116 0x5600180010d02 0x1ec4fc805d11a9 0x2ba444f401d8002) (w 0x35c5598ce0804f 0x6f4063876b0c2e 0x1a9431382410a9e 0x14d42c584e109de)) (q (w 0x430282a9057a 0x1161fc89f88057 0xb9c078404b848e 0x14644d8333009b) (w 0x1ac02889d30265 0x1460258295008a 0x1ac028832d0099 0x27e402580410096))) (q (q (w 0x5345d7404193ce 0xc29a861119b6 0x42ce85d90cf6 0x974074404b8c0a) (w 0xe5c0b4824903f6 0x16742ec80a71046 0x1814000867b0666 0x104002804b031a)) (q (w 0xd2c4174051913e 0x14446a8ae905c6 0x235413f890e80a3 0x2028c05100ab) (w 0x25446a405d872a 0x492028c29700a2 0xc640ce89db04d2 0x227c0cb80030c56)))) (q (q (q (w 0x1440268295008e 0x367c01440418082 0xa540208047113e 0xcb403c404180a2) (w 0x8b41ad8898808f 0xc13d4047808e 0x1960008239009b 0x227a033c04d1b3e)) (q (w 0x19403380471812 0x1040a18051009a 0x29c567404193ce 0x2b3c02040478c0a) (w 0x5fc0dc404d8c0a 0x48c35880a70c12 0x4f432984d1058a 0x2eac1f88d870736))) (q (q (w 0xccc6908a730e82 0x19ec0e384670bb2 0x10430285a50002 0x6da028c095008a) (w 0x16dc1da40658326 0xaec2624067982e 0x2434033881d1036 0xc84093812913b2)) (q (w 0x176400080410b4a 0x19e04a80510c0a 0x1440338065113d 0x189c0b886f880a3) (w 0x18142d280010c22 0x146028804480cb 0xe22033c3330129 0x47417d808702ea))))))) (q (q (q (q (q (q (w 0x350431c81e700b2 0x13202cc19306f6 0x7d40018059014e 0xc6c4ed8067057e) (w 0x1440fe80950082 0x10414a825a8083 0x2352014c0290083 0xa419680418082)) (q (w 0x10614b80408053 0xa40208d510195 0x10600081ad0053 0x14d4308897d0361) (w 0x13600180010c0a 0xdc5d482830801 0x4302843902a6 0x18ec046840080a3))) (q (q (w 0x112c30680371752 0x400781530872 0x227a02cc605037a 0x13e404a401f803e) (w 0x19e01487f70082 0x19ec5dd82b70441 0x17642ce8001121a 0xea423489db0c0a)) (q (w 0x2d445d183f30096 0x2694602404b8c0a 0x12c40b881d01e6 0x692025c0010006) (w 0x2f8430685c30036 0x1cf41f485371756 0xc000875d0ebe 0x12a035c605121a)))) (q (q (q (w 0x13d4035833705fe 0xc2ce85d909ca 0xafc000867b0c0a 0xfac06b81188097) (w 0x25a45ef861f0d0e 0x243402580d100db 0x139427a806b066e 0xc033859d0bb2)) (q (w 0xafc04a867b0c0a 0x42c000802900f6 0x19c000802900f6 0x72a025c041008a) (w 0x2f400c82a90606 0x6603380010c0a 0xc035806d066d 0x19ec033802900f6))) (q (q (w 0x17642ce8001121a 0x13d427280190c0a 0x2542ec859d121a 0x2a1c08940198c0a) (w 0x31417783371142 0x23c3ef881b00d6 0x12c014807b0006 0x139433d80670326)) (q (w 0x1674000890d09ea 0x6430280950bb2 0x47404381348033 0xc6c073817510ba) (w 0x1ec00c885b01fe 0x64c001804b0052 0x66000809500ce 0x12c00c801f13f1))))) (q (q (q (q (w 0x25403381930006 0x4014807b11aa 0x170c5b3821c8033 0x1d3c1f485370c1a) (w 0x7e00180010c0a 0x1694655846f1ac1 0xc00f81068097 0x227c03382a4803f)) (q (w 0x181404a85d90096 0x12c00f84b90032 0x176448689d909ca 0x19c0c9802900f6) (w 0x181400c85a509ea 0x11404a80010cf6 0x15401487f70082 0x66000802900f6))) (q (q (w 0x6200fc1c102e9 0x119c005402989d6 0xe9c03f400b8032 0x119c03d80030092) (w 0x1d0426f8bab0052 0x2c00086050b3a 0x2c416240418032 0x2efc21c4045855e)) (q (w 0x1041d386850012 0x2eac26f80450092 0x71c1d780050e82 0x2c30280190b3a) (w 0x2c402040098002 0x10600282c30182 0x1ec0018bab00fd 0x13a45de802908ce)))) (q (q (q (w 0x2c000859d09be 0x712022c6050032 0x16400a81d50a96 0x2ef4014846700f6) (w 0x42ce84df09d2 0x18140e880190016 0x140208045002b 0x11b403b80488083)) (q (w 0x2c406082c31756 0x167400084df0d0a 0x11600c800b0c0a 0x540028041073a) (w 0x560028041008a 0x227c17280eb1a39 0x10600a882313b6 0x4233807b11aa))) (q (q (w 0xd043a58758808b 0x14140508731043e 0x1a1c30f81dd0c1a 0xc0298c0507d6) (w 0x1a14014846700f6 0x64000800b1776 0x2282022c015008a 0x14c42d88a70332)) (q (w 0x126000800b0032 0xe840b082d707b9 0x181400c859d0006 0x1de44f3404b8016) (w 0x12457d804a80ab 0x6402980550fbe 0x141441180010016 0x1a1c1ac8b7b0c1a)))))) (q (q (q (q (q (w 0x2eec5e0879107d6 0x6400a80410d0a 0x1ec46a80450002 0x6200ac00108ce) (w 0x2200ac01509da 0x112c38b4009807a 0x6430284190df6 0xad4037403d83ba)) (q (w 0x101c0ee803d015a 0x227426f81470b6e 0x642ce80151a2e 0x24000800b0c0a) (w 0x1cbc087803c8083 0x51c2db8039080e 0x426f80151a2e 0x6400586050b3a))) (q (q (w 0x187c06b803c8073 0x137c00a8d17180a 0x181400c859d1782 0xe201ec0010016) (w 0xe600c803d09da 0xe44138cff1779 0x2a0a01cc0010082 0xe45d187df190a)) (q (w 0x2a004c009002a 0x181400a80190282 0xf644f80398012 0x276c020c9e313cd) (w 0x25a01ec009007a 0x301445386090c22 0x2f0400a805307d6 0x400586050032)))) (q (q (q (w 0x12600489e6808b 0xe5c3048611041d 0xb1c1f58c050cba 0xf4022804905c6) (w 0x227201cc0390002 0x119c41383910082 0x2400a80ed0002 0x1f8c02087de807b)) (q (w 0x8c0128cc70122 0x181400c803d0072 0x2400a80010016 0x4233807b11aa) (w 0x262338029003a 0x844411400b8fee 0x640298000802b 0xdec25387b6803b))) (q (q (w 0x5400e800b1aa2 0xe7c0da40159046 0x18141f180d9078a 0x40a00ec0190876) (w 0xa6302801909de 0xa401080251a8d 0xba400a86050b42 0x8600681fd121e)) (q (w 0xd0c00f807d0711 0xc00c80011246 0x7c33287b6803f 0x362c0018073002a) (w 0x84021889f121e 0x153a00fc00d0016 0x24302842d0ed6 0x3e40bb80108043))))) (q (q (q (q (w 0x4606b80f70f92 0x8600c80010042 0x4c2012c6fd0849 0x12cc27084ef0d4a) (w 0x642d281c71972 0x227a014c0150c0a 0xa40c68039905e 0x4fc0de80208053)) (q (w 0x138427786a50482 0x181400c82bd028e 0x1f22010c2a90002 0x1c06b80df06be) (w 0x9201ec0190002 0x4fc21681bd001e 0xf427084ef0d4a 0x51c02980090042))) (q (q (w 0x400c82a9057a 0x1dc41d5400f8c0a 0x10b44288555084a 0x14c0048a1b0156) (w 0x400c82a9057a 0x4403840218c0a 0x6f416185450cae 0x14c33d80090042)) (q (w 0x6415482bd028e 0x1a9430285a30002 0x6400784e109de 0xffc30b86b0801f) (w 0x3dc2d381eb0a52 0x6f403880d71a7e 0x13bc35286270482 0x162c015865709c2)))) (q (q (q (w 0xaa415e800f0a6a 0x18140048053028e 0x1400080190cf6 0x2140aa400f802a) (w 0xdc25881850a52 0xd645dd868719b6 0x1384277806b066e 0x24001859d0bb2)) (q (w 0x18140a380530cf6 0x19f2008c0010032 0xfac602868704a6 0xeaa010c0010032) (w 0x14dc5f085510036 0x1d743af876f07d2 0x1cb200dc0090c0a 0x89406b87310146))) (q (q (w 0xfac30f80210b7e 0x51c33d80090562 0x202010c0010032 0x7bc13184010c32) (w 0x6c3bb83e9078a 0xcdc3ae875f0eb6 0x640a380530006 0x5c07e401b8002)) (q (w 0x6a012c013002f 0x138401084ef0d4a 0x195a00dc0110032 0x74c00381a70e32) (w 0x2400183ab0aaa 0x14a405b40078c0a 0xae00c800102ee 0xac10a80250aa9))))))))) (q (q (q (q (q (q (w 0x1cf41f48537000e 0x1d7c3ad87630ede 0x2400183370eba 0x13bc00080530cf6) (w 0x4400c84e10042 0x1e302801b0b46 0x86051807501ed 0x2282012c02713cd)) (q (w 0x29c41780f70276 0x17546e48529004a 0x13bc00d85a3000e 0x64302867b09c2) (w 0xa400780110002 0x3ea003c377002a 0x85416a8a190026 0x6402980090782))) (q (q (w 0x46302858b0002 0xe9401a80171431 0xacc15a86fb0022 0x1ddc01580210cae) (w 0xfa41dc83e10ede 0x4029867b0012 0x13bc27086050a6a 0x1cfc3af40118032)) (q (w 0xfac0d581d3066e 0x2e431380e50aee 0x19ec00185d50c2e 0x18142c585350002) (w 0x3c1bb80070022 0x1f7a003c0150052 0x1c008c7d702f6 0x2c0068029001e)))) (q (q (q (w 0x1a44504007803e 0x2aec44c400f914e 0x4e000835910ba 0x195c29c8549196d) (w 0x1415483b7057a 0xa340bb81650026 0xa8c20b8d0b0c5e 0x198433c850509a6)) (q (w 0x173c6ad86a70922 0x1a7c00485cd082a 0x181400a8019099a 0x227a009c0070002) (w 0x5ec44c40178082 0x7200bc01710ba 0x141400783a30322 0x184402986870a02))) (q (q (w 0x2f045dd81b10c1a 0x18142ce80190006 0x20bc0c4400f8002 0xddc0088017001e) (w 0x3e0038015099a 0xcf405585390ec1 0x32c468c8551057a 0x11da008c6050006)) (q (w 0x54c29787430d5e 0x3540d880ab0882 0xc0a38249014a 0x6f400080190b3a) (w 0x13400bc60503a2 0x1a7c1bb8011028e 0x1c266859d000a 0x430280150032))))) (q (q (q (q (w 0x14e4630876a8037 0x15442ab80ab0fe6 0xaf40048d1907e2 0x181400080190b3a) (w 0x6c4308860d002e 0x1a141558bbb1782 0x3c002804f0036 0x16741bb80030026)) (q (w 0x5400c8007099a 0x3e00580010c0a 0x14c45e81591189 0x1f8c46682d303b6) (w 0x4e00086050032 0x2434385050921 0x176c00080190d3e 0x187a00dc6050b9e))) (q (q (w 0x6c4fc401f8046 0x356c35386910026 0x1b6400a800f0b9a 0x2b9444f4013800e) (w 0x285445e401b8072 0x31e446289a10946 0x14c2db8147105e 0x1c5c032801b1132)) (q (w 0x169400386d913f2 0x400a8605001e 0x4200dc0130032 0xddc00d8005038e) (w 0x3c2d280070d3e 0x4600980150c0a 0xd0200ac4cd000d 0x2eec38b83cb0eb6)))) (q (q (q (w 0x1a7c0018377002a 0x2f042d28013000e 0x181400c8011003e 0x1a9a008c001001e) (w 0x196c32f82290296 0x32ac1cd847d0f96 0x4c0088109008e 0x3c2d280070006)) (q (w 0x1c05f800b0c0a 0x2e651801c800f 0x62003c38b000d 0x4003867302e6) (w 0xe640038001072a 0x13cc003c0070002 0x24d2006c00d0032 0x1a9c00e86790076))) (q (q (w 0x14c30285cd0b9e 0x2a007c0190002 0x3c31d8c210c1a 0x1b6414289f88017) (w 0x162c000801900a6 0x8cc3db400f8c0a 0xd4443540119336 0x2a008c01110ca)) (q (w 0x27e427880110876 0x1c27186d90222 0x2e000801900a6 0x3f41ac803b005d) (w 0x277c05382a713b6 0x41718ae9058e 0x279c00c800702da 0x227c0a3800b001e)))))) (q (q (q (q (q (w 0x4003816d068e 0x2e411800d0032 0xffc10181dd0969 0x173c38b805a801f) (w 0x17c2db84f1001e 0x16940048053028e 0x5b42718347182e 0x640008605000e)) (q (w 0x21dc280896c801f 0x252c07081050f3a 0xd1c60b85a50006 0x3ec0698aa90152) (w 0x14c003816d007e 0x400c8605028e 0xb4c4ec80508023 0x305c2d2801109e2))) (q (q (w 0x2a40b684e3068e 0x400c86051552 0x2aa40538adb000e 0x6400386d9001e) (w 0x181402980b2801f 0x15a008c0190002 0x23342a381bf0576 0x1b6401981e50022)) (q (w 0xd1c44f800f03b6 0x2c006800702da 0x208c00080190c0a 0x2c02e800c8017) (w 0x1f1a005c0090fee 0x24940ec803b0802 0xc44078061041a 0x14d42788424801b)))) (q (q (q (w 0x3f45678875001a 0x24271859b0df6 0xb140de86fd02a6 0xaa415e8333101e) (w 0x407b80d70c0a 0x1c05a801902da 0x2d4567887501e6 0x181400380030666)) (q (w 0x3462001c00701c6 0x143028ae1002e 0x18c4fc8111016a 0x3600c800702da) (w 0x142c6108cef1ab5 0x138c21d8c610076 0x1c0b6800109e2 0x14d40b3400f8032))) (q (q (w 0x3c570800d0596 0x181400489f909e2 0x5b405a80fd000a 0x646c780630222) (w 0x63c5678005800e 0xc0038605016a 0x12001c8230016 0xc6456788b70d26)) (q (w 0xc41180b51986 0x1fdc00580070c0a 0x2240d140038012 0x1fdc00180010032) (w 0xcb401640038012 0xa002c001000e 0x10c001c0050716 0x2e001890e800b))))) (q (w 0x1e00c859b000d 0x1c0b48c8b0f6d 0xe641788823072e 0x227c00580010006) (w 0x157c00487f7000a 0x2de 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h44 h46 h58 h59 h64 h66 h73 h81 h82 h113 h116 h122 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3927,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1890 101),Z2798⟩,⟨⟨(R u7 Z338 7),Z4004,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1200,Z2170,(R u57 Z3116 57)⟩,⟨⟨Z576,Z4091,Z576,Z576⟩,(R Z1473 u157 157),Z2382,Z3325⟩,⟨Z782,(R u128 Z1639 128),(R (R Z2643 u113 113) u116 116),Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3946,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1047 u5 5),(R u101 Z1941 101),Z2834⟩,⟨⟨(R u1 Z398 1),Z4022,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1225,Z2250,(R u46 Z3166 46)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4110,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R u30 Z1510 30),Z2432,Z3417⟩,⟨Z810,Z1726,Z2660,Z3752⟩⟩,⟨⟨⟨Z162,Z3966,Z162,Z162⟩,(R Z1126 u94 94),Z2031,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z460,Z4055,Z460,Z460⟩,(R u30 Z1293 30),Z2268,(R u128 Z3293 128)⟩,⟨⟨(R u7 Z713 7),Z4137,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u30 Z1526 30),Z2511,Z3495⟩,⟨Z876,Z1787,(R u37 Z2719 37),Z3824⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3985,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u71 Z1175 71),(R u121 Z2093 121),(R u121 Z2941 121)⟩,⟨⟨(R u27 Z509 27),Z4073,(R u27 Z509 27),(R u27 Z509 27)⟩,(R (R (R u27 Z1367 27) u59 59) u155 155),(R u46 Z2332 46),(R u128 Z3309 128)⟩,⟨⟨Z762,Z4156,Z762,Z762⟩,(R u27 Z1572 27),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3603⟩,⟨(R u27 Z922 27),(R (R Z1842 u44 44) u164 164),Z2771,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3931,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1017 u82 82),(R u101 Z1901 101),Z2806⟩,⟨⟨(R u7 Z342 7),Z4009,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1205,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3124 57)⟩,⟨⟨Z591,Z4095,Z591,Z591⟩,(R Z1496 u94 94),Z2389,Z3352⟩,⟨Z795,(R Z1653 u94 94),Z2648,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3951,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1072 u69 69) u81 81),(R u37 (R u7 Z1974 7) 37),Z2856⟩,⟨⟨Z441,Z4027,Z441,Z441⟩,(R u57 (R u27 Z1239 27) 57),Z2254,Z3211⟩,⟨⟨(R u46 (R u30 Z671 30) 46),Z4115,(R u46 (R u30 Z671 30) 46),(R u46 (R u30 Z671 30) 46)⟩,(R u30 Z1514 30),(R u46 Z2439 46),Z3430⟩,⟨(R u1 Z821 1),Z1732,Z2664,Z3757⟩⟩,⟨⟨⟨Z186,Z3971,Z186,Z186⟩,(R u7 Z1135 7),Z2057,(R Z2908 u116 116)⟩,⟨⟨Z482,Z4059,Z482,Z482⟩,(R (R Z1337 u94 94) u122 122),Z2273,(R u128 Z3297 128)⟩,⟨⟨(R u7 Z722 7),Z4142,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1556,Z2548,Z3506⟩,⟨Z880,Z1813,(R u101 Z2742 101),Z3868⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3990,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1184,(R u46 Z2122 46),(R u121 Z3027 121)⟩,⟨⟨(R (R Z540 u73 73) u91 91),Z4077,(R (R Z540 u73 73) u91 91),(R (R Z540 u73 73) u91 91)⟩,Z1434,(R u46 Z2340 46),(R u128 Z3313 128)⟩,⟨⟨Z769,Z4160,Z769,Z769⟩,Z1583,Z2601,Z3613⟩,⟨(R u27 Z932 27),Z1851,Z2781,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3936,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1021 u116 116),(R u37 Z1908 37),Z2811⟩,⟨⟨(R u71 Z366 71),Z4013,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1212,Z2202,(R u121 Z3137 121)⟩,⟨⟨Z596,Z4099,Z596,Z596⟩,(R u30 Z1502 30),Z2401,Z3382⟩,⟨Z799,(R u37 (R u1 Z1677 1) 37),Z2652,Z3701⟩⟩,⟨⟨⟨Z141,Z3956,Z141,Z141⟩,(R u30 Z1091 30),(R u101 (R u71 Z2000 71) 101),Z2863⟩,⟨⟨Z450,Z4031,Z450,Z450⟩,(R u57 (R u27 Z1248 27) 57),Z2259,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨Z683,Z4124,Z683,Z683⟩,(R u30 Z1518 30),(R u128 Z2469 128),Z3469⟩,⟨(R Z833 u145 145),Z1749,Z2670,Z3774⟩⟩,⟨⟨⟨Z247,Z3975,Z247,Z247⟩,(R u7 Z1146 7),Z2061,(R u57 Z2926 57)⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4064,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R u27 Z1352 27),(R u46 (R u37 Z2278 37) 46),(R u128 Z3301 128)⟩,⟨⟨(R u71 Z742 71),Z4147,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u27 Z1560 27),(R (R Z2563 u58 58) u178 178),Z3524⟩,⟨Z884,Z1819,Z2755,Z3896⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3994,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1191,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3039 121)⟩,⟨⟨Z548,Z4083,Z548,Z548⟩,Z1438,(R u46 Z2344 46),Z3317⟩,⟨⟨Z773,Z4167,Z773,Z773⟩,Z1595,Z2610,Z3637⟩,⟨(R (R Z964 u81 81) u91 91),(R Z1869 u116 116),Z2788,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3941,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1032,(R u101 Z1934 101),Z2821⟩,⟨⟨Z386,Z4018,Z386,Z386⟩,Z1221,Z2219,(R u121 Z3144 121)⟩,⟨⟨(R Z621 u5 5),Z4105,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u30 Z1506 30),Z2414,Z3388⟩,⟨Z806,(R u101 (R u65 Z1703 65) 101),Z2656,Z3743⟩⟩,⟨⟨⟨Z158,Z3961,Z158,Z158⟩,Z1112,Z2026,Z2875⟩,⟨⟨Z454,Z4051,Z454,Z454⟩,(R u57 Z1254 57),Z2263,(R u128 Z3245 128)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4133,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R u30 Z1522 30),(R u57 Z2497 57),Z3475⟩,⟨Z869,(R Z1761 u66 66),(R u37 Z2708 37),Z3816⟩⟩,⟨⟨⟨Z287,Z3980,Z287,Z287⟩,(R u71 Z1169 71),(R u57 Z2074 57),(R u121 Z2935 121)⟩,⟨⟨Z497,Z4068,Z497,Z497⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u37 Z2291 37),(R u128 Z3305 128)⟩,⟨⟨(R u71 Z749 71),Z4152,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u27 Z1566 27),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3598⟩,⟨Z917,Z1831,Z2764,Z3900⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3999,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1196,(R (R Z2166 u110 110) u122 122),Z3105⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4087,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R Z1443 u91 91),(R u46 Z2348 46),Z3321⟩,⟨Z777,(R u30 Z1608 30),(R (R Z2618 u59 59) u179 179),Z3647⟩,⟨Z973,(R u37 Z1880 37),Z2794,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3928,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1891 101),Z2799⟩,⟨⟨(R u7 Z339 7),Z4005,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1201,Z2181,(R u57 Z3117 57)⟩,⟨⟨Z582,Z4092,Z582,Z582⟩,Z1487,Z2383,Z3327⟩,⟨Z787,(R u128 Z1642 128),(R (R Z2644 u113 113) u116 116),Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3947,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1049 u5 5),(R u37 (R u7 Z1962 7) 37),Z2837⟩,⟨⟨(R u1 Z402 1),Z4023,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1226,Z2251,(R u46 (R u30 Z3168 30) 46)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4111,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R u30 Z1511 30),Z2434,Z3424⟩,⟨(R u1 Z814 1),Z1727,Z2661,Z3753⟩⟩,⟨⟨⟨Z163,Z3967,Z163,Z163⟩,(R (R Z1127 u82 82) u94 94),Z2033,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z465,Z4056,Z465,Z465⟩,(R u30 Z1305 30),Z2269,(R u128 Z3294 128)⟩,⟨⟨(R u7 Z714 7),Z4138,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1553,Z2541,Z3500⟩,⟨Z877,Z1788,(R Z2722 u181 181),Z3825⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3986,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1177,(R u121 Z2096 121),(R u121 Z2944 121)⟩,⟨⟨(R u27 Z512 27),Z4074,(R u27 Z512 27),(R u27 Z512 27)⟩,Z1431,(R u46 Z2333 46),(R u128 Z3310 128)⟩,⟨⟨Z764,Z4157,Z764,Z764⟩,Z1577,(R (R (R Z2593 u82 82) u116 116) u122 122),Z3604⟩,⟨Z924,(R (R Z1843 u44 44) u164 164),Z2774,Z3907⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3932,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1018 u82 82) u116 116),(R u101 (R Z1904 u69 69) 101),Z2807⟩,⟨⟨(R u7 Z343 7),Z4010,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1206,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3129⟩,⟨⟨Z593,Z4096,Z593,Z593⟩,(R Z1497 u94 94),Z2392,Z3353⟩,⟨Z796,Z1659,Z2649,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3952,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1075 u69 69) u81 81),(R u101 (R u71 Z1988 71) 101),Z2859⟩,⟨⟨Z443,Z4028,Z443,Z443⟩,(R u57 Z1242 57),Z2256,Z3225⟩,⟨⟨(R u46 (R u30 Z672 30) 46),Z4118,(R u46 (R u30 Z672 30) 46),(R u46 (R u30 Z672 30) 46)⟩,(R u30 Z1515 30),Z2444,Z3443⟩,⟨(R u1 Z823 1),Z1734,Z2665,Z3767⟩⟩,⟨⟨⟨Z187,Z3972,Z187,Z187⟩,(R u7 Z1137 7),Z2058,(R u57 Z2923 57)⟩,⟨⟨Z485,Z4060,Z485,Z485⟩,(R (R Z1338 u82 82) u122 122),Z2274,(R u128 Z3298 128)⟩,⟨⟨(R u7 Z723 7),Z4143,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1557,Z2551,Z3517⟩,⟨Z881,Z1814,(R Z2748 u113 113),Z3869⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3991,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1186,(R u46 Z2124 46),(R u121 Z3028 121)⟩,⟨⟨(R (R Z545 u73 73) u91 91),Z4078,(R (R Z545 u73 73) u91 91),(R (R Z545 u73 73) u91 91)⟩,Z1435,(R u46 Z2341 46),(R u128 Z3314 128)⟩,⟨⟨Z770,Z4163,Z770,Z770⟩,Z1588,Z2604,Z3632⟩,⟨(R u27 Z935 27),(R Z1865 u116 116),Z2783,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3938,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1022 u82 82) u116 116),(R u46 (R u37 Z1910 37) 46),Z2813⟩,⟨⟨(R u71 Z367 71),Z4014,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1213,Z2207,(R u121 Z3138 121)⟩,⟨⟨Z597,Z4100,Z597,Z597⟩,(R u30 Z1503 30),Z2404,Z3384⟩,⟨Z800,(R u37 (R u1 Z1678 1) 37),Z2653,Z3703⟩⟩,⟨⟨⟨Z155,Z3957,Z155,Z155⟩,(R u30 Z1094 30),Z2011,Z2865⟩,⟨⟨Z451,Z4032,Z451,Z451⟩,(R u57 (R u27 Z1250 27) 57),Z2260,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4128,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R u30 Z1519 30),(R Z2483 u110 110),Z3470⟩,⟨Z865,Z1752,Z2700,Z3795⟩⟩,⟨⟨⟨Z259,Z3976,Z259,Z259⟩,(R u7 Z1148 7),Z2064,(R u57 Z2927 57)⟩,⟨⟨Z493,Z4065,Z493,Z493⟩,(R u27 Z1353 27),(R u46 (R u37 Z2281 37) 46),(R u128 Z3302 128)⟩,⟨⟨(R u71 Z745 71),Z4148,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1562,(R (R Z2565 u58 58) u178 178),Z3545⟩,⟨Z885,Z1821,Z2757,Z3897⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3995,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1193,Z2152,Z3052⟩,⟨⟨Z551,Z4084,Z551,Z551⟩,Z1440,(R u46 Z2345 46),Z3318⟩,⟨Z774,(R Z1604 u91 91),Z2613,Z3639⟩,⟨(R (R Z969 u81 81) u91 91),(R Z1870 u116 116),Z2790,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3942,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1041,(R u101 Z1935 101),Z2824⟩,⟨⟨(R u1 Z389 1),Z4019,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1222,Z2220,(R u121 Z3149 121)⟩,⟨⟨(R Z623 u5 5),Z4107,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u30 Z1507 30),Z2415,Z3390⟩,⟨Z807,Z1712,Z2657,Z3746⟩⟩,⟨⟨⟨Z159,Z3962,Z159,Z159⟩,(R (R Z1123 u82 82) u94 94),Z2028,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z455,Z4052,Z455,Z455⟩,(R u121 Z1268 121),Z2264,Z3263⟩,⟨⟨Z705,Z4134,Z705,Z705⟩,(R u30 Z1523 30),(R u57 Z2499 57),Z3488⟩,⟨Z871,(R Z1763 u66 66),(R u37 Z2712 37),Z3820⟩⟩,⟨⟨⟨Z293,Z3981,Z293,Z293⟩,(R u71 Z1171 71),(R u57 Z2076 57),(R u121 Z2937 121)⟩,⟨⟨(R u27 Z499 27),Z4070,(R u27 Z499 27),(R u27 Z499 27)⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u101 Z2317 101),(R u128 Z3306 128)⟩,⟨⟨Z758,Z4153,Z758,Z758⟩,Z1568,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3599⟩,⟨Z918,Z1837,Z2765,Z3901⟩⟩,⟨⟨⟨Z334,Z4001,Z334,Z334⟩,Z1197,(R Z2167 u122 122),(R u57 Z3106 57)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4088,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R Z1444 u91 91),(R u46 Z2351 46),Z3322⟩,⟨Z778,(R u30 Z1609 30),(R (R Z2619 u59 59) u179 179),Z3651⟩,⟨Z976,(R u37 Z1883 37),Z2795,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3929,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1898 101),Z2800⟩,⟨⟨(R u7 Z340 7),Z4006,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1202,Z2185,(R u57 Z3118 57)⟩,⟨⟨Z586,Z4093,Z586,Z586⟩,(R Z1494 u94 94),Z2385,Z3328⟩,⟨Z788,(R u128 Z1650 128),(R Z2645 u116 116),Z3668⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3948,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1051,(R u37 (R u7 Z1971 7) 37),Z2843⟩,⟨⟨(R Z410 u137 137),Z4025,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1228,Z2252,(R u46 (R u30 Z3178 30) 46)⟩,⟨⟨Z652,Z4112,Z652,Z652⟩,(R u30 Z1512 30),Z2435,Z3425⟩,⟨(R u1 Z817 1),Z1728,Z2662,Z3754⟩⟩,⟨⟨⟨Z164,Z3968,Z164,Z164⟩,(R (R Z1128 u82 82) u94 94),Z2034,(R u128 Z2887 128)⟩,⟨⟨Z478,Z4057,Z478,Z478⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2270,(R u128 Z3295 128)⟩,⟨⟨(R u7 Z716 7),Z4140,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u27 Z1554 27),Z2545,Z3501⟩,⟨Z878,Z1791,(R u101 Z2729 101),Z3854⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3987,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1182,(R u121 Z2102 121),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z515,Z4075,Z515,Z515⟩,Z1432,(R u46 Z2335 46),(R u128 Z3311 128)⟩,⟨⟨Z765,Z4158,Z765,Z765⟩,Z1581,Z2594,Z3609⟩,⟨(R u27 Z926 27),(R (R Z1844 u44 44) u164 164),Z2777,Z3908⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3934,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,(R (R Z1019 u82 82) u116 116),(R u37 Z1906 37),Z2808⟩,⟨⟨(R u7 Z344 7),Z4011,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1207,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3132 121)⟩,⟨⟨Z594,Z4097,Z594,Z594⟩,(R Z1498 u94 94),Z2394,Z3359⟩,⟨Z797,(R u37 (R u1 Z1666 1) 37),Z2650,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3954,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1076,(R u101 (R u71 Z1997 71) 101),Z2860⟩,⟨⟨Z444,Z4029,Z444,Z444⟩,(R u57 Z1244 57),Z2257,Z3226⟩,⟨⟨Z679,Z4120,Z679,Z679⟩,(R u30 Z1516 30),(R u46 Z2450 46),Z3445⟩,⟨(R u1 Z827 1),Z1735,Z2666,Z3769⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3973,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u7 Z1139 7),Z2059,(R u57 Z2924 57)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4061,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R (R (R Z1339 u82 82) u94 94) u122 122),Z2275,(R u128 Z3299 128)⟩,⟨⟨(R u7 Z725 7),Z4144,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u27 Z1558 27),Z2560,Z3519⟩,⟨Z882,Z1817,Z2753,Z3870⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3992,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1187,Z2126,(R u121 Z3036 121)⟩,⟨⟨Z546,Z4079,Z546,Z546⟩,Z1436,(R u46 Z2342 46),(R u128 Z3315 128)⟩,⟨⟨Z771,Z4164,Z771,Z771⟩,Z1589,Z2606,Z3633⟩,⟨Z940,(R Z1867 u116 116),Z2784,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3939,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1023,(R u46 (R u37 Z1913 37) 46),Z2815⟩,⟨⟨(R u71 Z369 71),Z4015,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1217,Z2217,(R u121 Z3142 121)⟩,⟨⟨Z598,Z4102,Z598,Z598⟩,(R u30 Z1504 30),Z2406,Z3385⟩,⟨Z801,(R u101 (R u65 Z1692 65) 101),Z2654,Z3706⟩⟩,⟨⟨⟨Z156,Z3958,Z156,Z156⟩,(R Z1099 u150 150),Z2022,Z2866⟩,⟨⟨Z452,Z4033,Z452,Z452⟩,(R u57 (R u27 Z1251 27) 57),Z2261,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4130,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R u30 Z1520 30),(R u57 Z2490 57),Z3471⟩,⟨Z866,Z1755,(R u37 Z2703 37),Z3810⟩⟩,⟨⟨⟨Z264,Z3977,Z264,Z264⟩,(R u7 Z1149 7),(R u57 Z2067 57),(R u57 Z2928 57)⟩,⟨⟨Z494,Z4066,Z494,Z494⟩,(R u27 Z1355 27),(R u46 (R u37 Z2285 37) 46),(R u128 Z3303 128)⟩,⟨⟨(R u71 Z746 71),Z4149,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u27 Z1564 27),(R (R Z2566 u58 58) u178 178),Z3550⟩,⟨Z887,Z1822,Z2758,Z3898⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3997,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1194,Z2158,(R u128 Z3097 128)⟩,⟨⟨Z557,Z4085,Z557,Z557⟩,(R Z1441 u91 91),(R u46 Z2346 46),Z3319⟩,⟨Z775,(R Z1605 u91 91),(R (R Z2615 u59 59) u179 179),Z3644⟩,⟨Z970,(R u37 Z1874 37),Z2792,Z3921⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z3944,(R Z61 u130 130),(R Z61 u130 130)⟩,(R Z1044 u5 5),(R u101 Z1937 101),Z2829⟩,⟨⟨(R u1 Z395 1),Z4020,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1223,Z2221,(R u121 Z3150 121)⟩,⟨⟨Z628,Z4108,Z628,Z628⟩,(R u30 Z1508 30),Z2420,Z3412⟩,⟨Z808,Z1723,Z2658,Z3749⟩⟩,⟨⟨⟨Z160,Z3964,Z160,Z160⟩,(R (R Z1124 u82 82) u94 94),Z2029,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z456,Z4053,Z456,Z456⟩,(R (R (R Z1282 u73 73) u81 81) u91 91),Z2265,(R u128 Z3291 128)⟩,⟨⟨(R u7 Z707 7),Z4135,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u30 Z1524 30),(R u57 Z2503 57),Z3491⟩,⟨Z873,Z1765,(R u37 Z2714 37),Z3821⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3983,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u71 Z1172 71),(R u57 Z2080 57),(R u121 Z2938 121)⟩,⟨⟨(R u27 Z503 27),Z4071,(R u27 Z503 27),(R u27 Z503 27)⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R Z2325 u110 110),(R u128 Z3307 128)⟩,⟨⟨Z759,Z4154,Z759,Z759⟩,Z1569,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3601⟩,⟨(R u27 Z919 27),(R (R Z1839 u44 44) u164 164),Z2766,Z3902⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4002,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1198,(R (R Z2168 u110 110) u122 122),(R u57 Z3111 57)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4089,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R Z1445 u91 91),(R u46 Z2353 46),Z3323⟩,⟨Z779,(R u30 Z1620 30),(R (R Z2641 u113 113) u116 116),Z3661⟩,⟨Z982,(R u37 Z1885 37),Z2796,Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3930,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1899 101),Z2802⟩,⟨⟨(R u7 Z341 7),Z4008,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1203,Z2188,(R u57 Z3123 57)⟩,⟨⟨Z588,Z4094,Z588,Z588⟩,(R Z1495 u94 94),Z2388,Z3351⟩,⟨Z790,(R u128 Z1651 128),(R Z2646 u113 113),Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3949,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1058,(R u37 (R u7 Z1973 7) 37),Z2855⟩,⟨⟨Z440,Z4026,Z440,Z440⟩,Z1235,Z2253,(R (R (R Z3209 u94 94) u110 110) u122 122)⟩,⟨⟨(R u46 (R u30 Z668 30) 46),Z4114,(R u46 (R u30 Z668 30) 46),(R u46 (R u30 Z668 30) 46)⟩,(R u30 Z1513 30),(R u46 Z2437 46),Z3427⟩,⟨(R u1 Z819 1),Z1729,Z2663,Z3756⟩⟩,⟨⟨⟨Z184,Z3969,Z184,Z184⟩,Z1129,Z2054,(R u128 Z2893 128)⟩,⟨⟨Z479,Z4058,Z479,Z479⟩,(R (R (R Z1336 u82 82) u94 94) u122 122),Z2272,(R u128 Z3296 128)⟩,⟨⟨(R u7 Z720 7),Z4141,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1555,Z2547,Z3505⟩,⟨Z879,Z1799,(R u101 Z2736 101),Z3866⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3988,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1183,Z2117,(R u121 Z3026 121)⟩,⟨⟨Z526,Z4076,Z526,Z526⟩,Z1433,(R u46 Z2336 46),(R u128 Z3312 128)⟩,⟨⟨Z768,Z4159,Z768,Z768⟩,Z1582,Z2600,Z3610⟩,⟨(R u27 Z928 27),Z1846,Z2778,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3935,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1020 u82 82) u116 116),(R u46 (R u37 Z1907 37) 46),Z2810⟩,⟨⟨(R Z360 u136 136),Z4012,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1210,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3136 121)⟩,⟨⟨Z595,Z4098,Z595,Z595⟩,(R u30 Z1501 30),Z2398,Z3372⟩,⟨Z798,(R u37 (R u1 Z1672 1) 37),Z2651,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3955,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u30 Z1087 30),(R u101 (R u71 Z1999 71) 101),Z2862⟩,⟨⟨Z447,Z4030,Z447,Z447⟩,(R u57 Z1245 57),Z2258,Z3231⟩,⟨⟨Z680,Z4122,Z680,Z680⟩,(R u30 Z1517 30),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3446⟩,⟨(R u1 Z830 1),Z1737,Z2667,Z3773⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3974,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u7 Z1145 7),Z2060,(R u57 Z2925 57)⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4063,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R (R (R Z1340 u82 82) u94 94) u122 122),Z2276,(R u128 Z3300 128)⟩,⟨⟨(R Z728 u143 143),Z4145,(R Z728 u143 143),(R Z728 u143 143)⟩,(R u27 Z1559 27),(R (R Z2562 u58 58) u178 178),Z3522⟩,⟨Z883,Z1818,Z2754,Z3895⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3993,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1189,(R u46 Z2135 46),(R u121 Z3037 121)⟩,⟨⟨Z547,Z4080,Z547,Z547⟩,Z1437,(R u46 Z2343 46),(R u128 Z3316 128)⟩,⟨⟨Z772,Z4165,Z772,Z772⟩,Z1594,Z2607,Z3635⟩,⟨Z950,(R Z1868 u116 116),Z2786,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3940,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1028,(R u101 Z1932 101),Z2817⟩,⟨⟨(R u71 Z370 71),Z4016,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1219,Z2218,(R u121 Z3143 121)⟩,⟨⟨Z599,Z4103,Z599,Z599⟩,(R u30 Z1505 30),Z2408,Z3386⟩,⟨Z803,(R u101 (R u65 Z1698 65) 101),Z2655,Z3742⟩⟩,⟨⟨⟨Z157,Z3960,Z157,Z157⟩,Z1105,Z2025,Z2869⟩,⟨⟨Z453,Z4050,Z453,Z453⟩,(R u57 Z1253 57),Z2262,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4132,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R u30 Z1521 30),(R u57 Z2493 57),Z3472⟩,⟨Z868,(R Z1760 u66 66),(R u37 Z2706 37),Z3811⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3978,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1167 71),(R u57 Z2070 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u27 Z496 27),Z4067,(R u27 Z496 27),(R u27 Z496 27)⟩,(R u27 Z1358 27),(R u37 Z2290 37),(R u128 Z3304 128)⟩,⟨⟨(R u71 Z748 71),Z4151,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u27 Z1565 27),(R (R Z2567 u58 58) u178 178),Z3551⟩,⟨Z889,Z1825,Z2760,Z3899⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3998,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1195,(R (R Z2164 u110 110) u122 122),(R (R Z3102 u116 116) u122 122)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4086,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R Z1442 u91 91),(R u46 Z2347 46),Z3320⟩,⟨Z776,Z1606,(R (R Z2616 u59 59) u179 179),Z3645⟩,⟨Z971,(R u37 Z1876 37),Z2793,Z3922⟩⟩⟩,⟨⟨⟨⟨Z88,Z3945,Z88,Z88⟩,(R Z1046 u5 5),(R u101 Z1938 101),Z2832⟩,⟨⟨(R u1 Z396 1),Z4021,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1224,Z2222,Z3158⟩,⟨⟨Z635,Z4109,Z635,Z635⟩,(R u30 Z1509 30),Z2430,Z3415⟩,⟨Z809,Z1724,Z2659,Z3750⟩⟩,⟨⟨⟨Z161,Z3965,Z161,Z161⟩,(R Z1125 u82 82),Z2030,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z459,Z4054,Z459,Z459⟩,Z1288,Z2267,(R u128 Z3292 128)⟩,⟨⟨(R u7 Z710 7),Z4136,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u30 Z1525 30),(R u57 Z2506 57),Z3493⟩,⟨Z875,Z1773,(R u37 Z2716 37),Z3823⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3984,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u71 Z1174 71),Z2086,(R u121 Z2940 121)⟩,⟨⟨(R u27 Z505 27),Z4072,(R u27 Z505 27),(R u27 Z505 27)⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u46 Z2330 46),(R u128 Z3308 128)⟩,⟨⟨Z761,Z4155,Z761,Z761⟩,(R u27 Z1571 27),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3602⟩,⟨Z921,(R (R Z1840 u44 44) u164 164),Z2769,Z3903⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4003,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1199,(R (R Z2169 u110 110) u122 122),(R u57 Z3112 57)⟩,⟨⟨Z575,Z4090,Z575,Z575⟩,Z1447,(R u46 Z2354 46),Z3324⟩,⟨Z780,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2642 u113 113) u116 116),Z3663⟩,⟨(R (R Z991 u28 28) u148 148),(R u37 (R Z1888 u5 5) 37),Z2797,Z3926⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
