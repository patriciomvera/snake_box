import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125359358771296) (lf 155653) (lf 155653)) (lf 127005875298467) (lf 745551) (lf 3424553)) (node (lf 1433759) (lf 16040583343) (lf 6241869851) (lf 3375481)) (node (lf 10805780617) (lf 855784546461073558) (lf 131407143526599) (lf 92369446043676)) (node (lf 2617548835) (lf 105015911309487) (lf 3080310) (lf 109963377180726))) (node (node (lf 1122437) (lf 128105521160359) (lf 14832771277) (lf 3391803)) (node (lf 7674638256168252833928) (lf 106114751766697) (lf 123709890977949) (lf 3383707)) (node (lf 51129505521691) (lf 11585104751532957909018) (lf 1941613) (lf 94569274638376)) (node (lf 55528357404707) (lf 869299194305118384) (lf 139104060407996) (lf 123157785346106))) (node (node (lf 22541666230281) (lf 102816082649251) (lf 101553310987325458780586000) (lf 3244363)) (node (lf 12147957893) (lf 12148170899) (lf 6510223393) (lf 12886007872)) (node (lf 10671579287) (lf 139100906021037) (lf 130307430383788) (lf 98967589650476)) (node (lf 99517145063587) (lf 125907840344261) (lf 3482023) (lf 13423370312))) (node (node (lf 24740957888517) (lf 1433647) (lf 5839052823) (lf 3457381)) (node (lf 118207768879251) (lf 12416622757) (lf 1876069) (lf 92369177608216)) (node (lf 123705863954589) (lf 35738356244511) (lf 1007735) (lf 105565196386356)) (node (lf 8412526040113757855876) (lf 4899528713) (lf 3244315) (lf 126457259802696)))) (node (node (node (node (lf 1335429) (lf 126459138850916) (lf 1335429) (lf 1335429)) (lf 8486322024707295297670) (lf 12175328519692063703106) (lf 3309867)) (node (lf 2214731785) (lf 3288719401) (lf 120960977617050) (lf 3473785)) (node (lf 32437539397651) (lf 106115288719529) (lf 1044962122311188646) (lf 102265050841116)) (node (lf 12013838499) (lf 140200551833775) (lf 13946297033705294348346) (lf 123157516910646))) (node (node (lf 1613957) (lf 128105521225897) (lf 15906611405) (lf 3408193)) (node (lf 1269907) (lf 797232803100295312) (lf 16980386013) (lf 10470088732)) (node (lf 14832345243) (lf 855787295844221098) (lf 68726792478765) (lf 105564391079976)) (node (lf 55528357437477) (lf 869298094524989600) (lf 17114710206) (lf 17047175226))) (node (node (lf 79791760605864921497911300) (lf 11068532859376786292772) (lf 12470404365078690807826) (lf 3211601)) (node (lf 1286277) (lf 12550824099) (lf 15101198496) (lf 1695879)) (node (lf 35736342749213) (lf 139101174472885) (lf 7449927727) (lf 11543273516)) (node (lf 125906229436579) (lf 15369609413) (lf 3227913) (lf 15033172035))) (node (node (lf 918828892453707908) (lf 4228243495) (lf 118211594469526) (lf 3211631)) (node (lf 118209782145171) (lf 11437512784544503578662) (lf 1603340847750348836) (lf 102264782405656)) (node (lf 88521223381137) (lf 34638576148511) (lf 1007667) (lf 12080242740)) (node (lf 56628540153895) (lf 128106595147973) (lf 3522845) (lf 15033172047)))) (node (node (node (node (lf 1335443) (lf 17047535718) (lf 1335443) (lf 1335443)) (lf 1333091880732508196) (lf 119860593524930) (lf 3424565)) (node (lf 9731940489) (lf 4362477613) (lf 68725987057741) (lf 3195259)) (node (lf 102815008792731) (lf 106115288703129) (lf 128108608659625) (lf 109961632350236)) (node (lf 15235080355) (lf 175926223028272) (lf 208915598884956) (lf 17047142454))) (node (node (lf 319495) (lf 8560118005452542083208) (lf 909391) (lf 3547567)) (node (lf 12013756563) (lf 3959857203) (lf 139103322218653) (lf 11543830572)) (node (lf 2214846491) (lf 855786745484361882) (lf 8389500973) (lf 11274936360)) (node (lf 29140078338053) (lf 811075) (lf 3227907) (lf 12885549120))) (node (node (lf 110512261111941) (lf 130304007577765) (lf 14698602707) (lf 3244381)) (node (lf 1237015) (lf 169328347856932) (lf 7181475939) (lf 15033491552)) (node (lf 35736342732817) (lf 139100905971885) (lf 131407076245678) (lf 13892943916)) (node (lf 99517145063557) (lf 56630687899719) (lf 3244303) (lf 16912449603))) (node (node (lf 647199) (lf 11879702695) (lf 712777) (lf 3408241)) (node (lf 7896026205551422750854) (lf 93696104730988573316399126) (lf 1062975421309026468) (lf 109961363914776)) (node (lf 123705863938193) (lf 106115691405487) (lf 1859763) (lf 125356405981236)) (node (lf 88859811120685952352403462) (lf 936859236700815496) (lf 3178789) (lf 16913129596)))) (node (node (node (lf 1089541) (lf 92919941079177) (lf 6241755205) (lf 3359031)) (node (lf 14026940553) (lf 4362477585) (lf 12839492372788972978204) (lf 3416479)) (node (lf 120409073868947) (lf 864792845495894168) (lf 128108541542568) (lf 125354795368476)) (node (lf 24741763391523) (lf 106115691421881) (lf 16980476092) (lf 109963645616186))) (node (node (lf 1368199) (lf 10994736874783114616866) (lf 1712209) (lf 3211591)) (node (lf 1286291) (lf 3691405331) (lf 139103053652125) (lf 12214919222)) (node (lf 4228112407) (lf 103916399665325) (lf 139104127590573) (lf 125355600674856)) (node (lf 88253503491431971867082756) (lf 1859779) (lf 3326211) (lf 125357211287616))) (node (node (lf 110512261243017) (lf 8707655931444491223180) (lf 1728709) (lf 3228003)) (node (lf 47832446984211) (lf 20669964324) (lf 15504023779) (lf 16912539772)) (node (lf 53330676293649) (lf 9298010295745849426076) (lf 202317522370608) (lf 138550008840236)) (node (lf 125905692565637) (lf 8486430125394151096454) (lf 3211543) (lf 13422420040))) (node (node (lf 1302673) (lf 12819226795) (lf 598041) (lf 3359091)) (node (lf 1261025489527685128) (lf 855785096552530086) (lf 13208400242012121219110) (lf 125354526933016)) (node (lf 123708011454617) (lf 106115691372703) (lf 974935) (lf 102266795671606)) (node (lf 100617059377319) (lf 1044949476249731208) (lf 3211559) (lf 125358687682646))))) (node (node (node (node (node (lf 286739) (lf 126458870415456) (lf 286739) (lf 286739)) (lf 127005875364007) (lf 876623) (lf 3457321)) (node (lf 927837191354318982) (lf 8781505959783715651750) (lf 6107586587) (lf 3408249)) (node (lf 12416458905) (lf 106115288719541) (lf 131407143526567) (lf 94568469331996)) (node (lf 6644080675) (lf 140200551866551) (lf 8389615723) (lf 12214460470))) (node (node (lf 11074084997) (lf 97318121808009) (lf 15906513101) (lf 3440955)) (node (lf 1204243) (lf 97318390276241) (lf 16980353243) (lf 10200743943)) (node (lf 1279039888305635340) (lf 11585104749883086422042) (lf 8389501035) (lf 98967321215016)) (node (lf 55528894275619) (lf 869299194305118368) (lf 2089198) (lf 125356808634426))) (node (node (lf 40134926016521) (lf 95669055742114) (lf 123709085556937) (lf 3260747)) (node (lf 1253509) (lf 12550856883) (lf 15101296848) (lf 1597575)) (node (lf 12819095707) (lf 139100906021021) (lf 138554371571884) (lf 100067101294636)) (node (lf 125905424130211) (lf 15369576645) (lf 3514795) (lf 1597519))) (node (node (lf 42334217805837) (lf 3288719399) (lf 47834326425623) (lf 3539301)) (node (lf 100615985504407) (lf 12685058213) (lf 1603340847750594628) (lf 94568200896536)) (node (lf 106113677910169) (lf 35738356211759) (lf 974947) (lf 12080144436)) (node (lf 1368103) (lf 44535120437257) (lf 3326235) (lf 138551887888456)))) (node (node (node (node (lf 1597573) (lf 138553766936676) (lf 1597573) (lf 1597573)) (lf 1384489) (lf 1679555) (lf 3457325)) (node (lf 3288473609) (lf 4362477615) (lf 1810525) (lf 3506553)) (node (lf 50031738724379) (lf 106115288719513) (lf 1071984270166769830) (lf 105563585773596)) (node (lf 15235063971) (lf 140200551833759) (lf 2072701) (lf 125356540198966))) (node (node (lf 13221798021) (lf 6789194545579406164104) (lf 8707854109071898083468) (lf 3440961)) (node (lf 1466515) (lf 864788446912544912) (lf 15101304989) (lf 11274616839)) (node (lf 10805813389) (lf 855787295844221082) (lf 8389501029) (lf 11274838056)) (node (lf 29139809902597) (lf 565315) (lf 17114710206) (lf 12885450816))) (node (node (lf 92918464454789) (lf 11068532859376786243596) (lf 1761491) (lf 3244369)) (node (lf 1482909) (lf 12550824083) (lf 123709823778976) (lf 14362001415)) (node (lf 35736342749209) (lf 106115557073053) (lf 13503516619794991923246) (lf 13087637548)) (node (lf 99517413531813) (lf 15369543813) (lf 3326217) (lf 15033983072))) (node (node (lf 253969) (lf 7449468967) (lf 14430027926) (lf 3285391)) (node (lf 118209782210711) (lf 11437512784544503578646) (lf 1062977070778040516) (lf 105563317338136)) (node (lf 106113677893785) (lf 11732417495893935505438) (lf 811059) (lf 13893009460)) (node (lf 56628540137507) (lf 110514274869385) (lf 3178785) (lf 15301640271)))) (node (node (node (node (lf 1597587) (lf 17047715964) (lf 1597587) (lf 1597587)) (lf 1333088032240467976) (lf 5436448837) (lf 3473717)) (node (lf 14026940557) (lf 35737416572945) (lf 68725987057693) (lf 3219847)) (node (lf 102814874558611) (lf 101716973658265) (lf 128108608430249) (lf 13892812828)) (node (lf 15235113123) (lf 175926223028256) (lf 1711436586065690716) (lf 105565599039546))) (node (node (lf 581639) (lf 8560118009301034123400) (lf 1712335) (lf 3178821)) (node (lf 12147957907) (lf 3557187619) (lf 16980353229) (lf 12080021511)) (node (lf 2214846487) (lf 106115557187765) (lf 68726792429645) (lf 13892911144)) (node (lf 55528894341157) (lf 1614019) (lf 3252619) (lf 13893107776))) (node (node (lf 92919001391241) (lf 130304812916909) (lf 14430134419) (lf 3277149)) (node (lf 30238247673875) (lf 20669964338) (lf 6778806307) (lf 15301640199)) (node (lf 53330676293661) (lf 139100905971869) (lf 139654017433774) (lf 117659287601196)) (node (lf 125906229469349) (lf 98530627489893313900199942) (lf 3260687) (lf 16913031292))) (node (node (lf 647215) (lf 12819243183) (lf 712729) (lf 3441009)) (node (lf 1253401) (lf 105015642841255) (lf 1062977070777794724) (lf 10201194520)) (node (lf 123708011454621) (lf 106115691405471) (lf 1728691) (lf 126455917625396)) (node (lf 96218610196643) (lf 8560226109437932765320) (lf 3227941) (lf 2080847)))) (node (node (node (lf 2483101701) (lf 128104447402149) (lf 7315497029) (lf 3408183)) (node (lf 11879587985) (lf 97318524526761) (lf 12839492374438441746460) (lf 3441021)) (node (lf 837756402579759250) (lf 864792845361676440) (lf 128108541313192) (lf 126454307012636)) (node (lf 29139809902627) (lf 106115691421873) (lf 16980345020) (lf 12482895930))) (node (node (lf 1630343) (lf 96218878664867) (lf 6510223437) (lf 3227975)) (node (lf 1482899) (lf 12282405043) (lf 1843297) (lf 12482723847)) (node (lf 10805829787) (lf 103916399665309) (lf 130307497500845) (lf 126455112319016)) (node (lf 88255274378863047984037892) (lf 1613893) (lf 3350935) (lf 126456722931776))) (node (node (lf 6198790635083801870468) (lf 8707709976289488486540) (lf 1810629) (lf 3375461)) (node (lf 47832447049751) (lf 12416622771) (lf 15369789603) (lf 2080775)) (node (lf 87046200935750735069642768) (lf 1564735) (lf 1657385143260282928) (lf 17047060524)) (node (lf 125906229436549) (lf 8486466157489704943750) (lf 3277079) (lf 117661166649416))) (node (node (lf 1433745) (lf 16040452267) (lf 1794139) (lf 3391859)) (node (lf 10805780631) (lf 855785096552530070) (lf 13208400238163494748198) (lf 126454038577176)) (node (lf 123708011454609) (lf 140200686117047) (lf 974903) (lf 105565330604086)) (node (lf 127005338443943) (lf 647245) (lf 3227943) (lf 126458199326806))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138553498501216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6715398561535624495238) (lf 745539) (lf 3522857)) (node (lf 1187857) (lf 1450033) (lf 14832853147) (lf 3424633)) (node (lf 828750302635278472) (lf 101717107974313) (lf 1071984270166999238) (lf 98966515908636)) (node (lf 11208532131) (lf 140200551866543) (lf 8389615707) (lf 13893025846))) (node (node (lf 13221601413) (lf 128104984289445) (lf 14832738501) (lf 3277119)) (node (lf 1812127763) (lf 106114751766673) (lf 14832853149) (lf 10201653272)) (node (lf 1279072873855819802) (lf 105016045559987) (lf 68726792478821) (lf 100066832859176)) (node (lf 29140078370853) (lf 869299194305052832) (lf 17114710206) (lf 126456320278586))) (node (node (lf 40134926082057) (lf 102266259734699) (lf 123709085524113) (lf 3342667)) (node (lf 1482905) (lf 12282388643) (lf 15101296800) (lf 13422878792)) (node (lf 12819095703) (lf 106115557138605) (lf 1957999) (lf 102266124582956)) (node (lf 99517413499043) (lf 13490495621) (lf 3547567) (lf 14362001475))) (node (node (lf 95118293082253) (lf 7449485359) (lf 14430126278) (lf 3359079)) (node (lf 118208171548823) (lf 846777897163571364) (lf 1603340847750594596) (lf 98966247473176)) (node (lf 123705863954585) (lf 35738356211743) (lf 974899) (lf 13087703092)) (node (lf 30239321546787) (lf 5436416009) (lf 3391773) (lf 17047289928)))) (node (node (node (node (lf 1204359) (lf 17047519332) (lf 1204359) (lf 1204359)) (lf 26940786663461) (lf 1794253) (lf 3375413)) (node (lf 5435957257) (lf 35737416605737) (lf 68725987057755) (lf 3539321)) (node (lf 10404368998033204142098) (lf 101717107875993) (lf 1071983720075411622) (lf 10469531676)) (node (lf 11476983971) (lf 9371810785588751483038) (lf 1711436586065690716) (lf 126456051843126))) (node (node (lf 73735) (lf 8560118009301034123428) (lf 663631) (lf 3473729)) (node (lf 10403111059) (lf 1466419) (lf 139103322218701) (lf 11275395112)) (node (lf 12684894365) (lf 855787295844155546) (lf 7315693613) (lf 13087604776)) (node (lf 55528894308389) (lf 581699) (lf 3162371) (lf 13087801408))) (node (node (lf 92919001325701) (lf 130304007577771) (lf 1794259) (lf 3342673)) (node (lf 1482885) (lf 6863008549520194945170) (lf 1859683) (lf 14362402902)) (node (lf 53330676293663) (lf 139101174472877) (lf 140203773452463) (lf 109962706092076)) (node (lf 95119098552453) (lf 8412634141899923931268) (lf 3162383) (lf 15301640259))) (node (node (lf 385041) (lf 7449600047) (lf 118211594469526) (lf 3309935)) (node (lf 6715326495144419672198) (lf 11437512780695877238806) (lf 1062977070778040484) (lf 10201096216)) (node (lf 123705863938201) (lf 11732412989545260630046) (lf 13651140118577370775602) (lf 117659824472116)) (node (lf 56628540203047) (lf 128107132035269) (lf 3244321) (lf 15435874383)))) (node (node (node (lf 1597603) (lf 1333091880732508168) (lf 6241787981) (lf 3506485)) (node (lf 10805715081) (lf 4362477609) (lf 68725718491165) (lf 3375485)) (node (lf 120409073885339) (lf 106115288604825) (lf 128108474212521) (lf 117658213859356)) (node (lf 8338730055520019054755) (lf 1441187619047604256) (lf 208915598770268) (lf 12482797626))) (node (node (lf 1122439) (lf 8560118009301034107016) (lf 1695943) (lf 3195205)) (node (lf 1253523) (lf 3557187603) (lf 14832738461) (lf 12080701492)) (node (lf 4228128799) (lf 106115557187757) (lf 68726792429613) (lf 117659019165736)) (node (lf 55528357404677) (lf 1630403) (lf 3285391) (lf 117660629778496))) (node (node (lf 110511187435657) (lf 6936768500368374268044) (lf 14698569875) (lf 3318163)) (node (lf 30238650343447) (lf 169328347856932) (lf 6913024035) (lf 15301927012)) (node (lf 35736342700049) (lf 139100905906333) (lf 7449976881) (lf 123156845821996)) (node (lf 125905424130181) (lf 127008023060679) (lf 3293455) (lf 2080835))) (node (node (lf 9961593105864873607174) (lf 16040468655) (lf 794697) (lf 3457393)) (node (lf 18143619768329) (lf 105015642742935) (lf 1892455) (lf 117657945423896)) (node (lf 106113677861009) (lf 140200686117051) (lf 15168323762) (lf 138550545711156)) (node (lf 100616656707747) (lf 1044945627757707400) (lf 3309861) (lf 2080975)))) (node (node (node (lf 4630585349) (lf 97318121824393) (lf 7315628109) (lf 3522871)) (node (lf 14027071633) (lf 106114751783085) (lf 15101305051) (lf 3473789)) (node (lf 981871590655615122) (lf 1531963) (lf 7449976939) (lf 138548935098396)) (node (lf 55528088969251) (lf 106115691421857) (lf 139104060407996) (lf 13893058618))) (node (node (lf 1122313) (lf 102816082665643) (lf 6510223433) (lf 3342663)) (node (lf 12147990681) (lf 12550840499) (lf 6510321745) (lf 12483354682)) (node (lf 10805829783) (lf 139100906021045) (lf 139104127393965) (lf 138549740404776)) (node (lf 88255274414894044026257412) (lf 11953832472922519257092) (lf 3416479) (lf 138551351017536))) (node (node (lf 7379382255801213173892) (lf 8707709974640019669132) (lf 14765670596) (lf 3391845)) (node (lf 84023517438318590189256710) (lf 12148170917) (lf 15504007331) (lf 2080903)) (node (lf 87046201075363972919787536) (lf 35738356244535) (lf 202317522141232) (lf 100067638165556)) (node (lf 6641602578041397330052) (lf 1646665) (lf 3490073) (lf 123158724870216))) (node (node (lf 1302663) (lf 12819226791) (lf 6241869907) (lf 3424627)) (node (lf 10268893321) (lf 828762948696850582) (lf 13208400242012120989734) (lf 138548666662936)) (node (lf 7084274890716363292816) (lf 140200686117039) (lf 7986798647) (lf 12214362166)) (node (lf 127005875314855) (lf 745549) (lf 3326247) (lf 138552827412566))))) (node (node (node (node (node (lf 1106053) (lf 17047486560) (lf 1106053) (lf 1106053)) (lf 8486285992611741450374) (lf 876611) (lf 3244331)) (node (lf 3288473613) (lf 35737416622121) (lf 14698569883) (lf 3449251)) (node (lf 1269787) (lf 101717107974297) (lf 1071984270166999206) (lf 100066027552796)) (node (lf 11476967587) (lf 140200551866527) (lf 8389615675) (lf 117659958689846))) (node (node (lf 1351813) (lf 128104447385737) (lf 15906480325) (lf 3350935)) (node (lf 1237139) (lf 106114751733905) (lf 15101305037) (lf 10469212167)) (node (lf 1279072873855819788) (lf 105016045559979) (lf 59930565189677) (lf 102265856147496)) (node (lf 24741763391493) (lf 869299194036617376) (lf 2089150) (lf 138550948364346))) (node (node (lf 79791760533807327459983364) (lf 1417261) (lf 941365585509941392) (lf 3178833)) (node (lf 12147990661) (lf 12282388627) (lf 123709823778976) (lf 1105999)) (node (lf 1318945) (lf 106115557138589) (lf 7449960551) (lf 105564659515436)) (node (lf 125905692565667) (lf 125907571875973) (lf 3211529) (lf 14362894422))) (node (node (lf 112711552966797) (lf 4228243499) (lf 14430126230) (lf 3162479)) (node (lf 118209782161559) (lf 1499191) (lf 1603336999258325028) (lf 100065759117336)) (node (lf 123708011454623) (lf 34638576148527) (lf 1007715) (lf 109963242962996)) (node (lf 30239724216359) (lf 114912455614661) (lf 3490077) (lf 14362001487)))) (node (node (node (node (lf 1335431) (lf 138553901154406) (lf 1335431) (lf 1335431)) (lf 26940786647049) (lf 1794243) (lf 3391797)) (node (lf 5436088337) (lf 3288703017) (lf 68725718605853) (lf 3187075)) (node (lf 10404369013426501148690) (lf 106115288703145) (lf 128108608659657) (lf 13087506460)) (node (lf 12013854883) (lf 1581121) (lf 208915598884972) (lf 138550679928886))) (node (node (lf 188423) (lf 8560081976655523119240) (lf 647239) (lf 3522881)) (node (lf 12013723795) (lf 3691421747) (lf 123709890863261) (lf 11543085063)) (node (lf 8117414157133615939724) (lf 846779546229620890) (lf 8389501005) (lf 109962437656616)) (node (lf 55528088969221) (lf 680003) (lf 3195139) (lf 109964048269376))) (node (node (lf 110511187370117) (lf 103915460059301) (lf 1728659) (lf 3342675)) (node (lf 810733705035399300) (lf 1482805) (lf 6913040483) (lf 15033171975)) (node (lf 35736342732825) (lf 139101174472861) (lf 139654017630414) (lf 11543371820)) (node (lf 125905692598437) (lf 1630279) (lf 3211535) (lf 15302418532))) (node (node (lf 647185) (lf 11879702699) (lf 794711) (lf 3342703)) (node (lf 7895918115861830975622) (lf 11437512784544503480342) (lf 1044961022799544484) (lf 13087473688)) (node (lf 106113677893777) (lf 106115691405495) (lf 1859795) (lf 123157382692916)) (node (lf 88858040197222780681601030) (lf 1044949476249747652) (lf 3277089) (lf 16912449615)))) (node (node (node (lf 873787397950718084) (lf 1333091880732491784) (lf 7315529805) (lf 3522869)) (node (lf 11879456905) (lf 3288670225) (lf 12839366271999406604316) (lf 3391869)) (node (lf 120409073901723) (lf 833265998702641304) (lf 128108541542600) (lf 123155772080156)) (node (lf 1351717) (lf 175926222913568) (lf 16980476124) (lf 13087752250))) (node (node (lf 1237127) (lf 1400875) (lf 1958095) (lf 3227973)) (node (lf 12147990675) (lf 3959873587) (lf 16980353181) (lf 12214255623)) (node (lf 4228112411) (lf 139101174472891) (lf 139104127590605) (lf 123156577386536)) (node (lf 55528894275589) (lf 1728707) (lf 3293443) (lf 123158187999296))) (node (node (lf 110512261177481) (lf 8707709976289488486564) (lf 1810643) (lf 3514795)) (node (lf 47832447000599) (lf 169328347856932) (lf 106993846205060452603936802) (lf 16912449543)) (node (lf 53330676293657) (lf 9298023808194401632412) (lf 202317522370640) (lf 125355869110316)) (node (lf 125906229502117) (lf 7896134315035445444742) (lf 3326223) (lf 2080963))) (node (node (lf 1187975) (lf 11745452199) (lf 794649) (lf 3482023)) (node (lf 2214797321) (lf 7010591510958326464662) (lf 13208400242012121219142) (lf 123155503644696)) (node (lf 123705863905425) (lf 106115691372719) (lf 974951) (lf 17047126068)) (node (lf 127004935774371) (lf 1044949476249747592) (lf 3326245) (lf 123159664394326)))) (node (node (node (lf 4630814725) (lf 128104984289447) (lf 14027432133) (lf 3359035)) (node (lf 14027202705) (lf 106114751783081) (lf 139103322218715) (lf 3539325)) (node (lf 1286173) (lf 11585104751532957909034) (lf 7315742763) (lf 17046929436)) (node (lf 29140078338083) (lf 7121298999747529801888) (lf 139104060407996) (lf 117660227125306))) (node (node (lf 22541666164741) (lf 102815948431523) (lf 6510223377) (lf 3195211)) (node (lf 1286297) (lf 12148170915) (lf 53332555735073) (lf 12885426183)) (node (lf 12819112095) (lf 103916399599773) (lf 138554371768524) (lf 17047027752)) (node (lf 95119098552483) (lf 13758963909) (lf 3449251) (lf 17047224384))) (node (node (lf 1155085) (lf 8707709976289488437388) (lf 1761367) (lf 3424613)) (node (lf 100615582834835) (lf 12685090997) (lf 1035953273856082082) (lf 85772107743256)) (node (lf 106113677910173) (lf 35738356244527) (lf 202317387923504) (lf 102266661453876)) (node (lf 8412526040113757855906) (lf 44535120453641) (lf 3522841) (lf 125357748158536))) (node (node (lf 1433735) (lf 16040452263) (lf 8255152219) (lf 3252619)) (node (lf 88520954929289) (lf 855785096552431766) (lf 131407277777123) (lf 17046896664)) (node (lf 1335331) (lf 140200686117023) (lf 7986667575) (lf 13087719478)) (node (lf 100617059360931) (lf 876621) (lf 3408169) (lf 17047404630))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd7440ac2910721 0x20661e1845c902f 0x206e23784770de9 0x20763fb84710fb9) (w 0x207e23784750fb5 0x152427c481d903a 0x584041482183da 0x1a64307482382e2)) (q (w 0x1a0a413c683104b 0x20ae34b88298d32 0x20be2c7882d8b02 0x1842418c5870b1d) (w 0x12a42cb46118b7e 0x16c433f86409067 0x104241ac0050812 0x18ba41bc4a30966))) (q (q (w 0xabc16948398b8a 0x20f6228846c9077 0x198241fc2b105a1 0x210e30988418cee) (w 0x16cc2d8484589ca 0x1a4c2e745b1800a 0x16ce00280750b5e 0x1a14423c6870c55)) (q (w 0x186635086189093 0x15d2332c6a10cc9 0x1a6434b484b88aa 0xb4a427c629109b) (w 0x184434d48518562 0x21560d682d090a7 0x11b242bc5c50d19 0x5ec041446d8896)))) (q (q (q (w 0x6cc168485982ce 0x21760d282d090b7 0x16ee03a85bb0bad 0x15f427c856b05d9) (w 0x19e633c856c8baf 0x1a5242fc1770105 0xdec2d348618d42 0x2196225846490c7)) (q (w 0xb4c433c5c50c2d 0x21ae23987da90d3 0x119a436c1e909f1 0x53c1cb486f8896) (w 0x50405680ec90e3 0x1364288850690e7 0x21de343868490eb 0x19c230ec5c50c39))) (q (q (w 0x18a41cb4879909a 0x21f6427839690f7 0x166a43fc35b0b4d 0x20dc2cd4881896e) (w 0x220e26d8574906f 0xbe417e814501dd 0x173c349863e910b 0x15d2443c0750812)) (q (w 0xc4c39448898316 0xd242cd488b8622 0x1e5c35e8016911b 0x197e343865e8f2f) (w 0x1d82447c0b5002d 0x167a448c313062a 0x209431448938a72 0x225e29c8598912b))))) (q (q (q (q (w 0x168629c834d0b41 0x19742de86830b01 0x226e1ea85089133 0x18be31788570b01) (w 0x136c4474857872a 0x22761a68598911f 0xdd42d3489f8a72 0x228e15f82e49143)) (q (w 0x1972452c1c105c9 0x22a633888a78d32 0x1972455c29f0105 0x19dc30548299052) (w 0x17a2456c69d0c17 0x170430945e98b8a 0x7d416282fc915f 0x22ce09f80829163))) (q (q (w 0xb1417b48b584e6 0xddc17f48b783ea 0x20a45dc1f91173 0x210c273437386e6) (w 0xed41fa48bd85aa 0x160245fc0170766 0x184c16b48c18aee 0x139a16bc6610b82)) (q (w 0xabc16a48c3899e 0x230e44c88c2918b 0x1a72463c3c309dd 0x22b42c748c98cee) (w 0xb1c17d424b8496 0x232e2c38590915b 0xe5a466c62f072d 0x16fe34285bf0c56)))) (q (q (q (w 0x21ea342c3d508d1 0x16f616c860f0b7a 0xb92307c5a7100d 0x7f4118487b86a2) (w 0x109c2128596919f 0x23461c582fa884b 0x1792469c4d909dd 0xf5439a45e58d32)) (q (w 0x23562bb85790e76 0x231246bc53909d9 0x166a46cc581104e 0x184c16c48db869a) (w 0x160246ec6610b82 0x15ec46c48df904e 0x238611f825691b3 0xbea471c1f90105))) (q (q (w 0x61411a48e586de 0xdfc04148e78466 0x23ae1d188e986fa 0x166a41bc8370e39) (w 0x14d42ca48ed8962 0x23c61c182fa91df 0x23ce25b83430b35 0xdca47ac29f0741)) (q (w 0x8fc197437186e2 0x23de1c187be86e7 0x23e61c283870105 0x183e0b2813f0c1d) (w 0xcaa2e1c5c30bcd 0x18fc20445e78672 0x23ee26d84ec8c7f 0x164247ec3c309d5)))))) (q (q (q (q (q (w 0x8fc19448ff8ad2 0x240e0bc83a89203 0x241613f82750465 0x241e2b385691179) (w 0xf5a484c1430235 0x1392485c3db0a26 0x39c342490d899e 0x9d4041490f8896)) (q (w 0xf5443249118136 0x245623c87111227 0x1b7c48bc0e710dd 0x1c6c38a8707122a) (w 0x16042bb85790af6 0x13c1e283f4922b 0x2466226845c809f 0x20a430c8610c3d))) (q (q (w 0x1144232491b81c6 0x7541e584ee923b 0x24862258574923f 0x13641e1850f09dd) (w 0x24961e4845c9247 0x163a493c09b0105 0x19ac312482b9056 0x1d41b686258ba6)) (q (w 0xccc15e82e486db 0xa9c18a83a69253 0x121408e492b82ea 0x240f0492d8152) (w 0xdbc19541df83be 0x209c16841e18586 0x842498c915125f 0x159c2c7493383d2)))) (q (q (q (w 0x197434b893589ca 0xbc01882ec8cbb 0x24de288822c8d2f 0xba249cc82705a5) (w 0x142249dc57d03d2 0x24f626c83d50a1e 0x217a49fc0e705f9 0xac442e485f82ca)) (q (w 0x250e1e384ee9283 0xba22eec6570bb9 0x13ea1b3c1e706ce 0x16d4321465783c6) (w 0x85a2dac6530812 0xf2427841a7834e 0x194e0fa82f88c87 0xc8a4a2c0ff0455))) (q (q (w 0x14442764947846e 0x252e2bb88109293 0xbea413c827107d 0xa441cb494d81ce) (w 0x254614a8396929f 0x254e267852d09c9 0x11a24aac03d042d 0x229c2ff495781ce)) (q (w 0xe4a4adc4e912b3 0x1904204495d829e 0x257e2bd87908c83 0x18024b0c0e905f9) (w 0x2432300c217108e 0x7f417c48479052 0x2596137824492c7 0x24cc2e0c5c10c05))))) (q (q (q (q (w 0x15ec2c04967852a 0x25ae26784f692d3 0x177a2e7c5cf00e9 0x14ac2c745c58b8a) (w 0x25b61a282e48bbf 0x20a330c8c90cc1 0x13ea464c2a5053a 0x5bc1b843d187a2)) (q (w 0x35c2bf82ea92df 0x22160fa88848aff 0x16ca301c8af0c05 0x1e422d9c0d501a6) (w 0x1641fa48af92d2 0x198633084e492e3 0x25ce2b4856b0b26 0xbf417d827d1165))) (q (q (w 0x25d625184889167 0x19724bbc2af05d9 0x2564272465d8d32 0x201a499c4cf1266) (w 0x1914204495988ee 0x161c24985908813 0x84080805c8c8b 0xc2445d4101812a)) (q (w 0x25e626e85749177 0x18da2e4c67f0b91 0x16b400246378cfe 0x15c11945ad8d1e) (w 0x25f611f819492f7 0x25fe0df823f04a9 0x169a4c0c0d108cd 0x1af404149838706)))) (q (q (q (w 0x261e0fe82fe930b 0x26260fd854d0a0d 0x2824c5c5310b29 0x20b42ca498d80a6) (w 0x111447485a6931f 0x264e07381049323 0x26561c4838b0105 0x265e233857305f9)) (q (w 0x1baa455c2a71155 0x69446c499990c6 0x2676157885c9337 0x267e1bc83770105) (w 0xbec17c80e311c5 0x234e0e788d291c7 0x119a4d0c52109e5 0x185c41d40e181c2))) (q (q (w 0x160430bc68d0c62 0x14ac4c749a38af6 0x269e1ad83a4934b 0x26a62bc857b0f0d) (w 0x24ea4d5c4850655 0x19ac2e949ad855e 0xdac31280748ba7 0xdc21b5c289052e)) (q (w 0x11aa312c3750fea 0x1b24208466b87aa 0xabc3bc46c38d86 0x1602364c2d310a2) (w 0x1a3c2f549af9272 0x16aa2f5c0750b9a 0x228438f49b18a8a 0x26d61ba85a89367))))))) (q (q (q (q (q (q (w 0x26de0c8818f0ae9 0xbfa4dcc37b100d 0x6b437c49bb86f6 0x1e744c249bd8dc2) (w 0x1b743fa899e930b 0xe417b49bf86f6 0x261404182c3006e 0x2706073846a85ef)) (q (w 0xbea47bc8f70f25 0x1a8433c49c381d6 0x2716089832a8cf3 0xbea4e3c2a30105) (w 0x15ac27249c981d2 0x273626d81949397 0x187a45ac09b1169 0x12c115461f8d42))) (q (q (w 0x16be2d780048d43 0xad415981ab0b61 0x174e2e98074939f 0x14124b8c3d512e1) (w 0x133c27c49d187aa 0x21ce01b887293a7 0x402094c1291259 0x9ec1214101806a)) (q (w 0xf661da83d8925b 0xf6a1ebc3b507ad 0xee426f43db876a 0x154e21b855289bf) (w 0xf322a7c4370a9d 0xe410443cd8766 0x81601c82048413 0x81a2a8c4370aa1)))) (q (q (q (w 0xdc07642078072 0x3c601b80f081db 0x111a077c03701dd 0xd402e44338866) (w 0x16e01a805a80bb 0x16aa223c4371221 0xbc06e49118706 0x1106216844081bb)) (q (w 0x11a1e9c03307a5 0xb40244047805a 0xef61d583bc8093 0x135a2a5c4310a95) (w 0xebc22444d78762 0x7be01881ee8893 0x242a0f8c03103e1 0x11344ba490b876a))) (q (q (w 0x20862be882092eb 0x169a4eac2c305f5 0xee444749d78716 0x20de3878836911f) (w 0x238a2d9c02f0b65 0xa541b548e3861a 0x16e62dc800486d7 0x1d2002c5b70009)) (q (w 0x173403a45b78ba2 0x1d62ea80748b9b 0x135a224c64f0891 0x19ec2b644d78cb2) (w 0x15b633e856c8ba3 0x19d22c4c6910b11 0x1a6431045d58cee 0x174634c85d08c43))))) (q (q (q (q (w 0x18122b6c6870ad9 0x1a3c33346058c62 0x173634785cc8c63 0x16ba31ac6930c69) (w 0x1a4c31f45af8d26 0x162634985888c7f 0x17ca31dc67f0c75 0x19fc2fd45f38cfe)) (q (w 0x135e33f84d68bf7 0x1d2002c6550009 0x189c2e540758caa 0x178e31385e28b97) (w 0x17f22fbc6270bed 0x189c2dc45fd8c4e 0xee61dc80168b73 0x5a1d9c3b3002d))) (q (q (w 0xedc00b440b8816 0xed61da8016876f 0x5a207c40f002d 0x1f0400b46278f86) (w 0x19563a580168c9f 0x5a32cc72d002d 0x1f3c00b46678fae 0x19de38780168ceb)) (q (w 0x5a33dc7c7002d 0x1eb400b467d8eca 0x1a1e3bf80168cff 0x5a347c6ef002d) (w 0x1f2c00b46918fa6 0x4e0098410802f 0x1042005c00b0821 0xeb41e94015802a)))) (q (q (q (w 0x10d41ec43d3885e 0xf5e21a83d687b3 0xed21edc43507b5 0x1b1c31343b58076) (w 0x10d621a890a8823 0x1952313c6c50c9d 0x1ab432c464f8d62 0x196636e86668cab)) (q (w 0x19da333c6d50ce9 0x1b3433d46758d52 0x19ee35a867c8cef 0x1a1a33ec6c10cfd) (w 0x1a94347467f8d72 0x1a3e36c86908d0f 0x20da00bc6d1002d 0x14cc0dd46918e26))) (q (q (w 0x16b42d885f10c82 0x46608c840e8377 0x103c08c82cb065d 0x1a4e15782ea8be3) (w 0x1a6638081ad0e31 0x12142f882c9065d 0x12542c18640890b 0x17c62ca858f091e)) (q (w 0xdc404181110659 0x1a96295873886e3 0xcd414e82a506e1 0xb0c1c1832886e3) (w 0x252c10086588d53 0xacc15a85b08d5b 0xb2c164840e8d63 0xb0c1c183308d8b)))))) (q (q (q (q (q (w 0x11dc23a86f08d8f 0x1bdc23c87dc8d9b 0x11e437a46d18d9a 0x21ac37846d588e2) (w 0x11e43f246d58daa 0x1b9a377c6ff0db3 0x1ffa378c78108f2 0x1cb6403870f88de)) (q (w 0xb4c30dc8250c35 0x1bda3a5c2af0d26 0x1d9640d87f708e6 0x19da3bfc4770dcd) (w 0x1f0634387ad88e6 0x1f0e1508315073d 0xe7c46480e313a9 0x1f1e1b783350616))) (q (q (w 0x20c02982a30455 0xbf417c80e30702 0x1f2e16181bf03ea 0xbde151829b05ed) (w 0x1f3e1458523110d 0x4923e9c86f1351 0xaa2092c49302a6 0x6a448642a980f2)) (q (w 0x5400986748faf 0x5400987969037 0x21ae1468390906f 0x193a485c56f08c9) (w 0x8e24eac013002a 0x11aa304c0050c12 0x541db49d9879e 0x119c01d845108a6)))) (q (q (q (w 0x10ec44349db88d6 0xafc0e282e493bb 0x278614a839093bf 0x19f24f1c28f0ab1) (w 0x279600a80130016 0x54009800b0cf5 0x275600589d493cf 0x84a4f4c5a70eb5)) (q (w 0x11410b49eb807e 0xea415288ea93db 0x20de005883691d7 0x154a4f7c5450ab1) (w 0x27c6282850904fe 0x22a627288a90ab1 0x5400580130cfd 0x53c38b47858f0a))) (q (q (w 0x6a427249f382ae 0x1dae3b589e693eb 0x27bc2d249e78a6e 0x206e005881a93ef) (w 0x27924fcc8950721 0xd6c4d847b38f66 0x27961c885591363 0x13aa4fdc89505a1)) (q (w 0x184a4fec3c10a1e 0xa444f249ff8baa 0x54009865493cb 0x19e2399c7330016) (w 0xe421d7c3af0762 0xe4a500c28706be 0x15d2501c14b06c2 0x1c0a502c3b70772))))) (q (q (q (q (w 0x1572503c35106a6 0x1c2a504c42d0862 0x1df2505c34906a6 0x2002506c3af056e) (w 0x1a1a507c75503ae 0x852508c0b7018e 0xe4a509c2110036 0xc0c1724a1582a6)) (q (w 0x6742724a178576 0xa3c14a8746833b 0x286e2bd875c9433 0x287627285630b01) (w 0x5400580130d1d 0x15dc27b47f18fe2 0x28860f88214943f 0x288e10b81810429))) (q (q (w 0x13c2512c14b0725 0x5542db4a2789b6 0x6640f282109453 0x16c401f81a68333) (w 0x11442ba41998332 0x7961488720834f 0x1c92515c8490721 0x221a516c57b10c6)) (q (w 0x28be3f587cd0da6 0x28c626c850f09d9 0x155a0cec4d30339 0x1ada519c42d0862) (w 0xb0433f46978d2e 0x193c05b8702946b 0xb940ed81d70392 0x5a51bc3030576)))) (q (q (q (w 0x31e38b80b7018e 0x28e61a383450e05 0x156224bc5b5092d 0x5541cb45b5850a) (w 0x1f544434a3b8526 0x75c4b64a3d8db6 0x136450f87ec92db 0x10be218842f099a)) (q (w 0x138a1b3c2b706cd 0x4c419047ed89a2 0x9ac13282108263 0xd840988392943f) (w 0x28fe26889f48263 0x1f763ee83d50fed 0x1a12438c29510e1 0x28da520c0e908a6))) (q (q (w 0xd144754a379472 0x4342f1840891d7 0x43618f83210a3e 0xb42102c27f0409) (w 0x6b428fc58f10a6 0x1a742c745e38a56 0x21e42ac48539082 0xd1e1a3870890f3)) (q (w 0x24ca51cc87d0b29 0x290e0d4828f0a5a 0x291616282c70765 0x291e15d830705f9) (w 0x246a293c527147d 0x267c17c82fb0406 0x1274262491b8616 0xf3601483cc947f)))))))) (q (q (q (q (q (q (q (w 0xb62524c13d01d9 0xb0c4724a4b90ce 0xaf419c82e491cb 0x6341214a4d8396) (w 0x271616589c48487 0xb52480c2c91201 0x9dc1214a4f836e 0x16bc31c83d28487)) (q (w 0x9f413f85a48c73 0x9fe2ea862c84fb 0x5361b2814d0725 0x1e3a528c56d0d35) (w 0x20da529c7790b0e 0xe5a52ac4a30966 0x136428446018c02 0x296614a89ec94af))) (q (q (w 0x221252ac79d14a9 0x166a52dc2bf060a 0x2d43cb4a5594aa 0x21fc49d4a5d8186) (w 0x127c41b4a5f8c32 0x154241bc79d095a 0x29862d385a30502 0x5bc531c2a70751)) (q (w 0x169c1c4855094cb 0x10a42cd4a678b46 0x29ae2cc854114d3 0x2152536c4a30b35) (w 0x14b42ac4a6f855e 0x29ce44a82d294e3 0x277253ac1ad1219 0x112c22e443f887e)))) (q (q (q (w 0xe5413f855a93bb 0x21ee0e5887a8ab7 0x29de0e381d90f2d 0x163253cc345142d) (w 0x112c40c4a7b8ad2 0x29de53b874494fb 0x29fe01080270461 0x273e16c89cf05a5)) (q (w 0x221c540c5830b1d 0x2a023e7c28b0f9e 0x241c4294a818a46 0x1902483c1ad09d2) (w 0x159c2c64a838a4a 0x14ac53a4a8589c6 0x2a264e582d0950f 0x16dc545c6b105a5))) (q (q (w 0x2a3e2b384e2951b 0x2a461498159072d 0x184a549c52b09d1 0x834168496792ce) (w 0x190254ac2e9041b 0x16442c7841d091a 0x2a662c28590952f 0xe42246c48d0b29)) (q (w 0x20e4433861d152a 0x15a42c74a95855e 0x3b40a285a69537 0x3b6232846b08a6) (w 0xe5a54ec3bb08b9 0x14a42c74a9f82ae 0x60416845298b06 0x7a42b584f88303))))) (q (q (q (q (w 0x11e43744aa19276 0xf5407387991547 0x1e7c225846508ce 0x16042bd87790af2) (w 0x2a9e4608aa58f4a 0x22e045808d0abd 0x1af442c837d0b4d 0x26442634aa98f3a)) (q (w 0x131e3ce86bd1552 0x136449e820513a1 0x5bc0af80829323 0x2aae0d185b09553) (w 0x2ab6168856b09cd 0x1602545c1b71515 0x15ac4d74aaf90ee 0x24bc2c04ab18ac6))) (q (q (w 0x24be2b1856b035a 0x21dc2c0856505a5 0x2ace314862b104a 0x265a55ac57308cd) (w 0x7f44cbc30d01ce 0x15e42bd879f0ef2 0x7f418682f8956f 0x2ae615682af0ef2)) (q (w 0xb4c1ad814f0dd2 0x20e44338391072e 0x11e455b86e89577 0x2aec3468abd8b02) (w 0x16da55dc1ad0e4e 0x5240a8898504c2 0x8ac1c980e300a6 0x2ae4186835b05fa)))) (q (q (q (w 0x7f415686bb0f36 0x1ac455182af0ef2 0x20e435d879505a6 0xa1455e868d10ce) (w 0x65c3cc87a51576 0x2a8e0d68727036e 0x98e132826309f1 0xe4c0a48151151a)) (q (w 0x1a34332883910ce 0x2ae62bb85810d02 0x48c0938481021d 0x1ae0358151010e) (w 0xf6423888650f3d 0x1e6435e8aa309ea 0x1a0c2bb8aa4810f 0x43e16c882511be))) (q (q (w 0x243c3bc4087810e 0x2a8e2bc857b0f3e 0x2a9618680e30209 0x2d445b80c30f2d) (w 0x1de23cbc30d01ce 0x11bc3cf87971076 0xe4c1ad84770dd2 0x2304346883910ce)) (q (w 0x43c0d6872702a6 0x2af614c83969577 0x7d452e4abf82a2 0xbdc42f8aa494bb) (w 0xc3452e822b0536 0x1af41ad883b0ef2 0xe4217bc0590f3a 0x160434688391572)))))) (q (q (q (q (q (w 0x4e407c4a5d8aee 0x171c0358049151a 0x1ac413185af0bc2 0x53c1698397056a) (w 0x17a452e82f70dd2 0x199441c88670b8a 0x1e842c086810d1a 0x1e543cd85771576)) (q (w 0x21c1ee8ab10d76 0x1c9c0db81a3032e 0x43c0d98745035a 0x177434585808093) (w 0x8bc068803d01f2 0xabc3bc81fd0602 0x21c2898197055a 0xe4c1cb828506b6))) (q (q (w 0x1c9c02487a5029e 0xf64d7810f035a 0x1ae2bc89130f3d 0x21c035862f0079) (w 0x233a01ec0490f4a 0x2a8c46f406b861a 0x1ac3bc82af05a6 0x144c01e86e900b2)) (q (w 0x6b439380490f4a 0xf6043810f032e 0xb42024c82909c9 0x18cc1de408791fe) (w 0x292c34642f78b5a 0x43a2eec1ad0b5b 0x1ea2087c727035a 0x1e4c23c8799098e)))) (q (q (q (w 0x240a263c837007a 0x178618a834d0542 0x15ac27285211065 0x17843a281b305a2) (w 0x229c3468867021e 0x178601e87930d06 0x131e2f084c70dd1 0x6cc29a8a9b05a1)) (q (w 0x123c24a8a828bc3 0x15a447f86b10b1e 0x20de2478a988d17 0xb640db868b05a5) (w 0x219c42684c70f4e 0x1e543cd868d0d06 0x267a263caa70d76 0x1a2e3cb810502ea))) (q (q (w 0x165434d8877154d 0x131c3d084930a56 0x164073868a8f2f 0x11d423787990f3e) (w 0x26ea345c79d0d7a 0x1e7c3d481fd01ce 0x1af62bb85790f4a 0x6cc3a2834d14a9)) (q (w 0x1e5c3d382af05a2 0x1e4c2c0868d10ce 0x1a2c3bc4797807a 0x131c3d083150f2e) (w 0x1a2e01e8793021e 0x20c3cbc0e305fd 0xc54153829f133e 0x1e9623b86e88f3b))))) (q (q (q (q (w 0x1a2e26387a10d16 0x1de418486bd0f49 0xf43c9868b0af6 0xf626387a1021e) (w 0x43e2c185250b1d 0x2c36182cd1409 0x69439242cd8026 0x2c06744c78e86)) (q (w 0x2a4244468b8026 0x54166445588aa 0xed401b883c859b 0x228a35ec40f0cee) (w 0xf5428547a58392 0x4ec493450b8a26 0x1c4e389881a8277 0x20944268a7b05a1))) (q (q (w 0x179e15e85e69037 0x7540e183b50a11 0xb1c4b0483d89b2 0x233e13989c69147) (w 0x25e11680970461 0x412481c2c50769 0x50407749278042 0x2586295890c8283)) (q (w 0xe824ddc8630f1d 0xe411949c786de 0x2ec1d94a4b806a 0xb1c33e4a5588ba) (w 0xa443a94a5d858a 0xafc4524a7b8f6a 0x1962541c677114b 0x2ec54cc1c103a2)))) (q (q (q (w 0x1440ea82349537 0x8cc02b899e9547 0x502525ca4b05f2 0x7f417e4141815a) (w 0x1441e383f2954f 0xf1e162865280a3 0xa8c02581cd0469 0x194e162888487e7)) (q (w 0x8e11680230465 0x214e295885312c1 0x22160fc838905f1 0x258611680970555) (w 0x2ac601b803905f9 0xbfa55cc48b0b29 0x169255dc0370072 0xb5c4864ac18aa2))) (q (q (w 0x2b162968ac38366 0x2b1e17e814505f1 0x194a564c84d0b29 0x7dc28346538022) (w 0x13641044acb89ba 0xa411a84ef04e2 0x86004802114fe 0xe841d1829f1551)) (q (w 0x254e0d98952959b 0xb0c0fc838105f1 0x25c02e82308703 0x267c4e1808280bb) (w 0xf5e01d83d69387 0x295a4e1c5711385 0x29944cf4a578a22 0x144c525499f959a))))))) (q (q (q (q (q (q (w 0x144c44d857103fa 0xa7c4e1489b83fa 0xf5444d8509054e 0x1a8244dc51303fa) (w 0xb0c17c46a1839a 0x7f452b49c386de 0x10ce20f84329497 0x1962483c52b120d)) (q (w 0x29963fa80150026 0x2b3e24e84a70029 0x1e402980f10209 0x2b4e290859495a3) (w 0xb4202dc09900b5 0x63410346038c06 0x1fd40058a64831b 0xf6601d83d894cb))) (q (q (w 0x10d21edc03b07b5 0x1d444ea44358076 0x275605e8a108ea3 0x27f2356c6ad12bd) (w 0x145455149fd89b2 0x14628a80509423 0x2642350c2a30d41 0x3c32949918a1e)) (q (w 0x20f6288883c8ca7 0x1f2a459cab11165 0x1fcc51e47cb861a 0x296e0088a5a947b) (w 0x267a17bc3ab05ed 0xc2444d499f8612 0x2a862be8aa09137 0x1f3a21fc42d087d)))) (q (q (q (w 0x3c3e547cf8532 0x296e0078a5a8f97 0x165a551c07b0aa1 0x15bc2754ad58946) (w 0x2b6608a848895af 0x25f230ec61d0cc5 0x198e16484dd037e 0xbea2f5c5eb02b5)) (q (w 0x66c2d8497d8616 0x9e41c64adb8356 0xe3656382f9032a 0x2b7629984910b29) (w 0x3820ddc1ad0375 0x45419540e188a6 0x28d615f8a3495bf 0x92e29a81a90495))) (q (q (w 0xca211dc23b04a9 0x21dc50e4ae186ea 0x1b141b94ae38cbe 0x1e1208ac33f022a) (w 0xb4a1b9c4a30966 0x2b96412884d11fe 0x173c2d782951425 0x15842c74ae78862)) (q (w 0x29a6534859895d3 0x2bae1c8889514dd 0x27b22dec14f0b79 0x1ee4394852b12b6) (w 0x256e37587af0f7a 0x229c54982d90ee1 0x241c3ef49ed904a 0x27b42ff8a590ece))))) (q (q (q (q (w 0x1b9448386f893db 0x2374549490793da 0x237648387230e72 0x52483c33f1201) (w 0x187449d49ed896a 0x14ec00a461d855e 0x167c29e801494b3 0x2408a833f096e)) (q (w 0x19c00a4a93801e 0x45419f897f00cf 0x19a576c00f0012 0x19e0078009022a) (w 0x1dbc3c48aeb0f6d 0x4ba575c8010e6e 0x2408a833f13da 0x14ec32149ed801e))) (q (q (w 0x24cc4074643838e 0x2bbe39e878f1016 0x206e1c8881b0c51 0x1d7439189330ee5) (w 0x206e577881b0ee2 0x1e2a499c2950e45 0x219c16882af12e6 0x1cf24b9c5950d3e)) (q (w 0x206c4998973052a 0x229c543880c9037 0x972499c9e10c52 0x2bba4b9c1c714b2) (w 0x2a1a577c7bd052a 0x1d843dc877b0c3a 0x9fe13f83908c3b 0x2a1e30e82950abe)))) (q (q (q (w 0x215a578c61d0f75 0x11dc37e4af3852a 0x204257bc80515eb 0x204c3df87771266) (w 0x2baa57cc73f06b6 0x2a1c14a881b097a 0x2bca25ecaf70c3a 0x12f43dd878d0af6)) (q (w 0x1cdc23b86e0897b 0xe0c4118169097a 0xd6c57c838511f2 0x14840cb896f028e) (w 0x22d4576825b04aa 0x8fc03389730196 0xcfc0078009022a 0x12f642388c082d3))) (q (q (w 0xdbc1d480bf062d 0x24cc3bb461d867e 0x2b8c315481b8f7e 0x206c40487bb13c2) (w 0x1cf240dc73f1026 0x20e44f0482395de 0x1e32423c8c10d1a 0x2bc4423877311b2)) (q (w 0x20a44b448239046 0x1ce439d8725121a 0xd6c40d83831046 0x206c464861c9037) (w 0x10aa30ec33f1102 0x139c1dd8015096a 0x23042678683114e 0x20c04f852b101e)))))) (q (q (q (q (q (w 0x148412d814304e6 0x8fc033816913da 0xcfc0078009022a 0x1ee4423880889cf) (w 0xd6c27387391037 0x25cc290825b06e2 0x2408a823f00ce 0x25cc30e833f001e)) (q (w 0x3c0048115047e 0x22040b489ed0286 0x139e0658067067e 0x2b9a30ec1ad1035) (w 0x7a415c82ef0266 0x1d7449d8aa11042 0xe0c30c86650c0a 0x1ddc42b86810d1a))) (q (q (w 0x1dcc2bb88c1099e 0x1acc3b187710ec2 0xe42099c35b0c3a 0x1cec39485770c5e) (w 0x20c042835b0266 0x954142827306e2 0x25cc0bf84e7032e 0x3c0048115047e)) (q (w 0x22040b489ed0286 0x4ce0658067067e 0x50c09988cf12fd 0x3c440816913da) (w 0xcfc4808067067e 0xd6c51589688267 0x1cfc35483290e4a 0xcfc14283710e52)))) (q (q (q (w 0x1aa446c872482d3 0x8fc12a81970e7e 0x5a40658723067e 0x5a6007823f0592) (w 0x1b92273c1f70cc5 0xbbc10a80f5017e 0x1a0434686190c0a 0x1d842bd858110ae)) (q (w 0x1a2450e40f58eba 0x8442ff85c1114e 0x2a5434642ef835a 0x1ee43c5857b12d2) (w 0xdc429080f505de 0x80412a825d050a 0x8fc4b981e3030a 0xcfc0078009022a))) (q (q (w 0x139c03381690196 0x3d6483835b0266 0x65c12ec8d90f1d 0x1dd426e80f5032a) (w 0x8fc09982c90196 0x1aa440942ef9526 0x8fc549833f05de 0xefc46e895a85df)) (q (w 0x4a400a842b0776 0x13740ca8197017e 0x197431441298286 0x4a4177442b93c2) (w 0x27b40a18083013e 0xdc412888b504e6 0x2408a8973050a 0x2a4c065833f001e))))) (q (q (q (q (w 0x65448384e700ce 0x8fc09984dd01ea 0x23643c841298592 0x1efa128cae106de) (w 0x1dea139c80d0856 0x25a2177c42b11b2 0x1e2c4f083719092 0x9cc35482ef0f72)) (q (w 0x96c290835b04a2 0x3d40ca81970252 0x4544b9890709ba 0xb2419f823f0012) (w 0x139c0338169001e 0x255405042518266 0x1a3421c81470c0a 0x25a4339855f10ae))) (q (q (w 0x1d7457182950af6 0x2b8435488f90ec2 0xd6c12887710eee 0x6540cb825b0a42) (w 0x4a448384dd01ea 0x139c0b482c90196 0x8fc03389730266 0xcfc0078009022a)) (q (w 0x204c354825c8013 0x6540cb80090eea 0x2a4c09984dd01ea 0xcfc11f82c90196) (w 0x16bc32484408013 0x3d60f3854a80cf 0x20ea08ac2c912f1 0x10f42ab4129912a)))) (q (q (q (w 0x2b1c1c080828267 0x79e0d982d682d3 0x94621b85a30fe9 0x96e2bb889912a5) (w 0x230212ec30f1149 0xb5c53a42739056 0x210c41f42d7835a 0xae406982ec85df)) (q (w 0x10de18282e48857 0xb6230ec35d1429 0x37c17e465d834a 0x1cee41282d28cc7) (w 0xeda3faca7313c1 0xadc174481b889e 0x208e298858e9043 0x1652133c2670c11))) (q (q (w 0x962304c52f092a 0x12043e74025804a 0xc841c881310b22 0x96630f8839109a) (w 0x1600285f50371 0x15720acc1591579 0xd5444041b9811a 0x20a61a085988beb)) (q (w 0x166a415c35d0721 0xd042cf4847867a 0x128c259871290af 0x12943f84881896e) (w 0x1d4a252c71d096a 0x178a25ac7f90a72 0xe5a467c5610aca 0x291246ec56513f6))))))))) (q (q (q (q (q (q (q (q (w 0x29cc43849078052 0x180c10b49338aca 0x14b44fa46038aca 0x211416a49558ac6) (w 0x694147860285ab 0x11741dd88bc908b 0x112c45ec5630aca 0x26404f823292b7)) (q (w 0x20f448f805c92df 0x10941e6405d89b2 0xa422e442588ba 0x176288805c92e7) (w 0xb524bfc83d126d 0x148440689ed835a 0x158c2b28599112e 0x20e1288082912f))) (q (q (w 0x217a42cc25110b1 0x944459485f84a2 0x238e12888e29167 0x23e2474c25111d1) (w 0x9444ca48f984a2 0x22d612888b4932b 0x523e3c2510f8d 0x9444ed401584a2)) (q (w 0x1f2e12887ca93b7 0x4a464c2511191 0x944005401384a2 0x246e128891a8017) (w 0x2aa2475c25111d5 0x9444cf49fb84a2 0xb3612882cc933f 0x2b32345c2510d15)))) (q (q (q (w 0x9443ce4a1d84a2 0x4ee128813a8f3b 0x2b3a004c2510011 0x94452c4a2b84a2) (w 0x22ae12888aa94b3 0x5a244dc2511135 0x12ac53e416984a2 0x29ce4268ae884a3)) (q (w 0x19da44bc34d112d 0x159439d4a87802a 0x2a4e434869e8e77 0x1eca554c4a90849) (w 0x2a8c4ca4abd8966 0x2a8e01d85a70b46 0x180a566c34d0e85 0x2a7a567c1a5051a))) (q (q (w 0x218c3c44ae78522 0x2bb62b085de95d7 0x11a601b803b08d1 0x2bbe48980f30ec9) (w 0x15dc57784771005 0x235443287349007 0x2bc607986d095df 0x148428f48039006)) (q (w 0x136449188fd032e 0x147e2b085650a1e 0x189a579c2c30ae9 0x1c4416282c70192) (w 0x543134af78f02 0x2bde57b857495f3 0xfd41f780c900b5 0x2bee1e1850f07aa))))) (q (q (q (q (w 0x33a57ec51f0da1 0x94438d4aff814e 0x29c09680ce84a3 0x119c4b9859b098a) (w 0x130a096c44b0952 0xb0c478471b8886 0x203c48987fc91e3 0x2b3c07b88dc901f)) (q (w 0x1c542fa8753034a 0xa54499880f025a 0x15e42bb80f3059e 0x1f8c09687da959f) (w 0x15e407982cf159e 0x233c3fc4acf88f2 0x15dc3fd851f1603 0x9444044b038af2))) (q (q (w 0x2c0c46789331226 0x9464018acf0aee 0x24cc3ef84d915ed 0x1f6c3f0844b119e) (w 0x15dc4018acf04a2 0x94623c857b0af2 0x1eec3da89130f5d 0x15e42bb847904a2)) (q (w 0x235423c872e84a3 0x1eee2bc873510ca 0x14ec279425184a2 0x25cc32c47e18792) (w 0x24ce2518a649013 0x165a567c59b14d2 0x2c0e2598af78a6e 0x15ec128847715d5)))) (q (q (q (w 0x218c3c6495992b2 0x4c00a83b295d7 0xf24583c6c3160b 0x2c0ee4b098796) (w 0x24c634c89309617 0x4c0058015002d 0x23b61a788ec961b 0x112c2ba890713b9)) (q (w 0xf544f849078952 0x13642bc87ff0a1e 0x21143ad49f19296 0x27c43f28045112e) (w 0x4c54348459026 0x218c4d448978016 0x2a1e2568af693e3 0x69c24480b10235))) (q (q (w 0x13643c2849f08a2 0xdec1bf83750f1a 0x23b454389f10b4e 0x15ec4dd857b0aee) (w 0x12a44ad4845908a 0x20342bc81ad0ffe 0x9444ac88451026 0x3b61ea80ec908b)) (q (w 0x3cc167812d13e1 0x944422857b1376 0x147c377484592b2 0x23b6422894b01e6) (w 0x131451f84a70599 0xdec1ba837d10b2 0x26a422584690b4e 0x23b416785a706f6)))))) (q (q (q (q (q (w 0x2032234c25112b2 0x11a62348845119e 0x216426248458b4e 0xdec1be857b0d72) (w 0x9444ac8469108a 0x4c1da8864908b 0x21662538a2b0016 0xdec4d488ed893a)) (q (w 0x256423488450b4e 0x28b4128446984a2 0x240a128c4690e7e 0x12cc4994469858e) (w 0x240e0cb883e908b 0x295a252c8810949 0xc02499c1fd08d2 0x2c324acc3830586))) (q (q (w 0x244c368495b8966 0x247c49985749377 0x295a516c51109b2 0x28b257bc51f07ae) (w 0x15144884b0f8896 0x142401184689623 0x1fea011c57103fa 0x27623fdc5770af2)) (q (w 0x151409949d981a2 0xecc52084248267 0x27744b98a2d09ba 0x944254844b120e) (w 0x15e43ff86dd1006 0x15644ff82d0920f 0x14f43a98a7b0366 0x29ea520c5650a42)))) (q (q (q (w 0x11142ad817d06aa 0x131426181470872 0x1ed41ad85a30a8a 0x20cc29084a90b36) (w 0x3cc167812d0daa 0xe2c2d385791006 0x2bb20bec9070b4e 0x156e2b2838b9526)) (q (w 0x1ff42bc8af70ff2 0x11e43f148038af2 0x11e42ad87de920f 0x200c4898907161e) (w 0x5f60be825103fa 0x141e28684350a0d 0x247c33f80af0ae9 0xf5437840af8896))) (q (q (w 0x3cc2bd89a910ca 0x299c4a5417d82fa 0x5f42bb857b0f1a 0x1ffc44d86ee82fb) (w 0x3cc36e895f1296 0x9462bc817d04a2 0x218c07684790f01 0x9442bd80f313e2)) (q (w 0x15ec1288aeb02fa 0x8aa076c17d0aee 0x13449388b5004e 0x946288891e82fb) (w 0x143618681fd14fd 0x1be22adc15311b9 0x3b437086fd119e 0x200e43c858e8de3))))) (q (q (q (q (w 0x238a02ac0550105 0x142243ccab1132a 0x20dc0ad48b58402 0x14bc2e988870bde) (w 0x163c5408269026a 0x18ac34d821113c2 0x184c30880430b82 0x1594168860311ba)) (q (w 0x180e14a80ed0ac2 0x238e0738aa308d5 0x15c4483c54d0a0d 0x7f418688790106) (w 0x165c56a895a9227 0x543334a679066 0xe4253fc00b0026 0x2bae1b18aa38516))) (q (q (w 0x235a57bc0130d0d 0x58c04148d7839e 0x7642784b1382ea 0x80417c41d98796) (w 0x1986330858e8797 0x234258ac1fd0f39 0x11d43f248d181c6 0x15e448b87fe962f)) (q (w 0x2c664af80ed0dfe 0xbf24c3c30d130d 0x7f42868a5708d2 0x80c45c450d861a) (w 0x156a101c30b1626 0x2bec49186df032e 0x3b42bc86f50416 0x3b437b82950da2)))) (q (q (q (w 0x1a1c23483ca9173 0xf2c47689728797 0x3a443289e106b6 0x18a42bd86e708ce) (w 0x1bd422588b90e76 0xb3c18d80ed0af2 0xc6e07686eb0416 0x156c36f84b71179)) (q (w 0x82c4de82950de2 0x1bd422586eb0df2 0x1bdc18d80ed0af2 0x4b437843cb81da) (w 0xb3c37a831b0796 0xc6e105857901da 0x65c05f855b0e29 0x1fdc40e85791246))) (q (q (w 0x20721e5c2950af2 0xf2c18d44b78a3e 0x1e040cb89228797 0x15ec14a84750ab6) (w 0x245c3c480bf0e0e 0x11d43c046f18af6 0xf2c378831a8e77 0x1ed448b877a8797)) (q (w 0x15ec2bc83cb0de3 0x29a43a843cb8636 0x28c429b80149173 0x24f40c78185034e) (w 0x1eba0c7c4d91322 0xa542ad41a788ea 0x15e405f87150ab7 0x2fc38a48bd835a))))))) (q (q (q (q (q (q (w 0x15e445e87f691db 0xf2c18d85790ff2 0x2fc2ad8930917b 0x245c3c58789035a) (w 0xc6c105857b0aca 0x25e21e5c8bd0796 0x30c05a83b508d2 0x1ed418d844b1382)) (q (w 0xf2c2bd877b0af2 0x156e4c1879e8797 0x69451f814711b9 0x14e425a889714f6) (w 0x20cc2bc84e1150e 0x27b43fc48bd8796 0x15944198521117a 0x22f61e585790ac6))) (q (q (w 0x1314256800b13b5 0x11ac228803b10be 0x12b43c2445188ce 0x39c42f84c5093e) (w 0x168c2a68451006e 0xc6c58c857b117a 0x14ec27844518796 0x1af2235cb09112e)) (q (w 0x30c2ba82c5058e 0x1d4c26c846b089a 0x1f6c3018197034a 0x1b2c4d484bb0a3e) (w 0x2c042bc87c50fce 0x11ae2bc87fd0af2 0xf043c246bd922e 0x143c48e846515ae)))) (q (q (q (w 0x180c3c043c187aa 0x1a6c2c785210782 0x15842b282d10c22 0x1e0c3be86b70976) (w 0x28ac24443c18af6 0x45405f811b002a 0x39433f86430c07 0x38422587d30186)) (q (w 0x15ec1e084c709b2 0x11ac35e878f0416 0x15ec18d84510796 0x11ae467878a8783) (w 0x11441e086bd0f1e 0x1bc41e5831b0af6 0xc6e2bd85790636 0x2bda1e0cb1913e2))) (q (q (w 0xc6a1e5c00b002a 0x1cea228cb1910c6 0x63e105857b031e 0x14842cc89551599) (w 0xb44309884109ca 0x1e240c7878b035a 0x158c2b283c108a2 0x1be20c7c31b0af6)) (q (w 0x15842b285e315fa 0xf06076818f0dfa 0x39c4e0892708d1 0x178c25b87f8898f) (w 0x63c3fe85610aca 0x80c26344b78af2 0x2aec25b80e712fa 0xc6c58c837b0616))))) (q (q (q (q (w 0x147c39d42038782 0x1e243c7846b0af6 0x63e0c7857b0406 0x5e42628a3f10b1) (w 0x15ec07689a90dce 0x63e228831b031e 0x1bd2101c4b30795 0xc6e07685791376)) (q (w 0x1d4c29681b31151 0x1a842a287f914f6 0x19dc489850704a2 0xf1c06f80e30ae2) (w 0x158c4c38abb05f2 0x1cd40fe830d1632 0x20fa1e0c579031e 0x8cc0cb828513f2))) (q (q (w 0xc3402c851300d6 0x1e7c40e823383fa 0x1cd41e0835b0706 0x63c58c85790f6a) (w 0x11d439744518636 0x114448b831a88d7 0x15c412889328637 0x2c64431831a84a3)) (q (w 0x107c48e87848637 0x164289897107ee 0x11d43c4445187aa 0x63c39284510f02) (w 0xc6c4d480ed0dce 0xf0437a431b8af6 0x1cd21e0c0ed0af2 0x15e407686e1122e)))) (q (q (q (w 0x151452044b7831e 0x15bc2268507112e 0x1fe42548833084a 0x2adc11983d714ae) (w 0x1bd41e0835b0706 0x12dc0fe87b501da 0x109658c831b0af2 0x1a7c263c86710a1)) (q (w 0x1fe421287fd15da 0x2adc11983d714ae 0x7f41e0835b0706 0x1ed407686f5096e) (w 0x244a119cb190af2 0x261c4958abb01c6 0x1bd4186823306f6 0x12dc58c857901da))) (q (q (w 0xf0625b8b0f0467 0xc6c11982cf0259 0x4b41c586fc825b 0x3b42b283c10df2) (w 0x12dc0fe8233132e 0x13bc1e48602825b 0x1f4c05780e50386 0x26a4070857b0896)) (q (w 0x1c9418d84d90a22 0x4b407686e7031e 0xe2c3c740af8af6 0xc6c2b2844b1552) (w 0x1b9c0c7872508a2 0x2bc3c589a901da 0x1e32057c12d0af6 0x1fec4a586fb11c6)))))) (q (q (q (q (q (w 0x3b42bb857b015e 0x2ec0668a04815f 0x3b626e88b481c3 0xaec26e81c10719) (w 0x119a096c30503fa 0x224a074c45301d2 0x5442db418f8682 0xa341cb42338292)) (q (w 0x2cc060867c8637 0xd601a80548717 0x63202ac0890bd5 0xca417c818d84ee) (w 0x72400b42778586 0x30433b43c183b6 0x74433b44258166 0x74433e44518382))) (q (q (w 0x17e40f744b78382 0x74400b451f8b5e 0xa8c04145638382 0x15960df822b0536) (w 0x15cc234c46912ad 0xa4e14985b68bd7 0xbda301c1ad107d 0xcf4172441b8836)) (q (w 0x1af615a82d28cff 0x1d02378c4a31579 0x159c16a46fb8682 0x14541fa42d58ad2) (w 0x1e3602c873b8786 0x7f4288883d00d5 0x1f6e061867c8fa7 0x1fee05a80c30769)))) (q (q (q (w 0x136c1c683270329 0x1d6a193c1f5078e 0x21443d480090cba 0x1cb648b872c871b) (w 0x15d242cc5391051 0x614102485f857a 0x14162848505040b 0x256a449c2951055)) (q (w 0x284c02348978946 0x22d60e288e09153 0x175a45ec1e913a5 0x233e0f484fd13b2) (w 0x472425c2cb1095 0xb242ba48dd8286 0xca446e832e91c3 0x167c29e871291bb))) (q (q (w 0x238e1a0844d1102 0x8ba489c0b50fb5 0x22941c5422f839a 0x16dc54582d88717) (w 0xf361e689dc9263 0x5a224c5b90891 0x52449849338166 0xe5c4e78292927b)) (q (w 0x1672149c83910ce 0x256e25c89578a7a 0x1cb639689a30f21 0x1dda4c8c0c3111d) (w 0x1cb63968997818a 0x26ee3d280c10cb1 0x18644e9c6810b01 0x276e572868293b3))))) (q (q (q (q (w 0xef24d0c1971341 0x172c32649ed8c6e 0x193629b859e8b97 0x27524f8c53d0f65) (w 0x21ea4eac353114a 0x19324fcc2bb060a 0x75c17244b98972 0xaf433f464d8672)) (q (w 0x1e3c182873c8cff 0x23ee0e488fa9457 0xcc20aac1550b9d 0xec427b4a318152) (w 0xf3c32b43ad875a 0x13740608a048caf 0x2374243832e9483 0xa44538485f90be))) (q (q (w 0x2a1e022821494e3 0xec61d583b109c5 0x28a2510ca231441 0x2c57c4a238296) (w 0x14dc3a84a298026 0x2aa612385409517 0xe4c14c828b1279 0x24f641c88670722)) (q (w 0x1daa0a5c14b02a9 0xb402a41558a76 0x2ade14d808280ab 0x20a55dc151072d) (w 0x110255ec03701d6 0x105e2ac855d082e 0x8aa37dc33d0df5 0x136446b4acd80a6)))) (q (q (q (w 0x28d615d8a3491af 0x225a12ec34904b9 0x2bc2c048978952 0x1a4e057869295af) (w 0x234a321c4db0c85 0xce445a48d38a22 0x256e1aa895a916b 0x159243cc30d10f1)) (q (w 0xc4c1c54565801e 0x1d2e057874a8717 0x5a2010c1d50041 0x144428641699562) (w 0x5f6003817c8a1b 0x217a54ac0af1529 0xb14193485f857a 0x193615e864c864f))) (q (q (w 0x22f24b8c51312e1 0xb0c0b448bd8afa 0x2ac62958ae282d3 0xc9a42fc33d10bd) (w 0x15f446743278386 0x233e28888d68afb 0x235e00580151409 0x2a9a0c9c19309bd)) (q (w 0xc144b144df860a 0x21c40f28396940b 0x17f433741e5829e 0x43620e810c8bfb) (w 0x19be06680bb0d0d 0x2a9e05c80c90d0d 0xb0c19f8adf0795 0x225644a89ce95c7)))))))) (q (q (q (q (q (q (q (w 0x186e537861b1359 0x30c1db86430029 0xac1d949ad889a 0x14544c888c68057) (w 0x29564b98a549323 0x5a300c28d0c01 0x2bde05c8a6f8192 0x2be606680bb002d)) (q (w 0x2952300c1a90c01 0x2c1a57dc56f09ba 0x2bf64b9845d077e 0x167a580c8970b35) (w 0x7ac2d94b07867a 0x7ae17482eb03da 0x7b63b983d50ed9 0x221a0f9c1f30329))) (q (q (w 0x14ac49a47738ec6 0x179e2f389e8961f 0x221a4f4c84d1045 0x244258cc7c50d96) (w 0x1f9c58c492d925a 0x1a5c3b487729633 0x1c7425788048ee7 0x2c6e0d48210895f)) (q (w 0x2c76361801311ad 0x1e3a13dc27b0aa1 0xd743c44b1f86ba 0x2a641724b218f42) (w 0xd4c15d8305016e 0x8a61148318816f 0x10de15d81cb086d 0x2b0254cc38305f1)))) (q (q (q (w 0xac43bc4ac18706 0x15a42ef4b23855e 0x154627a8550964b 0x13c2593c2b90009) (w 0x6dc5554b2994b2 0x208e2c388229557 0x2312595c48b14f9 0x105424b4b2d8366)) (q (w 0x2b7c4e288d6882b 0xd0c16183830972 0x6cc17789528687 0x12e6225898085df) (w 0x285246bc4a30e65 0x213e1ae8645109e 0x8b24a9cb0909e1 0x3824c0c097156e))) (q (q (w 0x49a55bc2bd09ce 0x2722093c48b00be 0xb2c51849c9858e 0xe044b18ac09463) (w 0xd7c55143818706 0x258c2b885089547 0x12cc1664ac183fa 0x235e46b859a95bf)) (q (w 0x15fe15b835d0afd 0x2cbe3468839129d 0x2cbc2c04b3192d2 0x2cce23987fc965f) (w 0xbe2512c3651449 0xf4259ac2bb0606 0x96434143d18af2 0x161c2c086810d1a))))) (q (q (q (q (w 0x7240ed83b484b3 0x11cc3da4b379246 0x2cee59986fc9673 0x2cf60ed81c9076d) (w 0x24d20fdc1fb120d 0x14d441849078a6a 0x1ee43de87470f26 0x2d062bd882e967f)) (q (w 0x19f25a1c1f50ac9 0x2c6a5a2c0c90172 0x2ec25b4b1b851e 0x2d1e5748580896f) (w 0x2cfa242c48511b9 0x1ee43de8ab10d36 0x16025a4c31d167f 0x255632f887712aa))) (q (q (w 0x152a5a5c7290d36 0x18c61de86330c62 0x714171859b1691 0x9c05d867d0392) (w 0x2ba444c4633832e 0x22662968b4b126a 0x237449ac40d0a81 0x1e4c44c87bd160e)) (q (w 0x1d1c3dc80cb0c66 0xb8c16e81c9030e 0x2ec33e81c5032e 0x121225bc4b7004e) (w 0x1bc459f44858d82 0x7140c384b7090a 0x2ec065867d0392 0x9c0cb82e305ba)))) (q (q (q (w 0xb8e2d68ad685bb 0xb5605782d5105d 0xb52242c6f10b35 0x11dc37544b78a56) (w 0x1d82360c0bf0c67 0x2c0c3d946f195ae 0x1a0c378489995aa 0x1d840cb82d9104a)) (q (w 0x14b425e42dd85ba 0x1b1c0c689588de3 0x1b1e0a98396831b 0x1f3a583c2b110b5) (w 0x20dc1c883930292 0x80e2518202967f 0x70c40d4b498b36 0x13644918819123e))) (q (q (w 0x15d415f8a549037 0x243714b4b8896 0x2d3e27a8a60969b 0x1632325c6370c95) (w 0x164a5a8c5830a4a 0xcec3854a5194a2 0x2d4e054832a8677 0x8425aac5870cf1)) (q (w 0x14ec3d94b57834a 0x2d6614b82148f67 0x4c1d983b708b9 0x1b0e36180150016) (w 0x115406781650235 0xd042fa8a3f12ea 0x20cc2cd854106a2 0x113440c8973081a)))))) (q (q (q (q (q (w 0x1c6c36141658952 0x15bc57e471b8952 0x2d6e23986ea947f 0x1d1a0b2c1650e35) (w 0x210c53a471b93e2 0x77c0c285069087 0x2bc2bc876c93e3 0xf141df8b0494eb)) (q (w 0x2c1659182d0878b 0x292607d80a71491 0x182444387cf1575 0x2cfa3e7ca81106e) (w 0x2bac30487cf06ca 0x14ac0d682d49577 0xba409c80dc96bb 0x2bc4d740dd85da))) (q (q (w 0x18924d7c2b105d3 0x2d7e1d483a102ea 0x174a4c5c4931315 0x1fea5b0c289052e) (w 0xc3407389c11162 0x252626c89488ff7 0x2d8e02c85130461 0x20ba5a2c0091689)) (q (w 0x2d9629882d10ad2 0xc82263c4c70d19 0x125c240832304ce 0x2a0435e882f0a5e) (w 0x232c2c382b1015e 0x1eac3a38b450f26 0x1ef408f86bf0f62 0x2bc0d28b6484cf)))) (q (q (q (w 0x1ece3d984f0968b 0x187c4268b4504cd 0x2bc2c086810d06 0xb42133c7bd0976) (w 0xb6225dc19b0566 0x237c25d82670356 0x219c5a24267815e 0x1b043db44bb8d1a)) (q (w 0x32c3b0426784ce 0x2c9c0f5426784ce 0x186445384e3003e 0x12f42c086810d06) (w 0x241a0f5c4cf0af6 0x1b0642688a70352 0x85c09a826900a9 0x181441c83910422))) (q (q (w 0x113c59483b6920f 0x29645134b278ade 0x161425f841494b3 0x2a0441785950abe) (w 0x1754341884d0a62 0x163a20ac5810d12 0x24e225fc32110c2 0x4840864861856e)) (q (w 0x20bc2c880a50902 0xbac19081310726 0x186430f8839109a 0x15ec340868d0d06) (w 0x2962c3835d056e 0xb140fa8acd10f1 0x2984408410d861a 0x4c61dd84e88243))))) (q (q (q (q (w 0x11662268459164d 0xea41d183791155 0x24e615e8ae09023 0x2aea530c35b05d5) (w 0x1a0c426868d1072 0x13ac34d8ad29577 0x30c16c888f0c22 0xc8e1588322911f)) (q (w 0x166a566c31516bd 0xa5454f4ad3866e 0x2c9e14a86c695c3 0x216c0d9852d1395) (w 0x264c45d8b129397 0x276a4c9c05901ce 0x6dc41a8581091e 0x1af416982d90566))) (q (q (w 0x123e2928533015e 0x2c1a292c9cf0c81 0x229c4e549db91be 0x2ca6346868310ce) (w 0x2a0430488250a49 0x1a7c3148525906e 0xe5a54aca9513c2 0x16043468839120e)) (q (w 0x2d16295882e920f 0x18922fec5fd0a95 0xcdc5af83a3054e 0x12ec56b4625862a) (w 0x2d7e2c3882e8977 0xe4a025c04b045d 0x256436e422f8c5e 0x1dc01c8037130a)))) (q (q (q (w 0x1de35c807f00fa 0x1f601d803708d9 0xdc52389af0d69 0x1f0403b80390d72) (w 0x1f40078007001a 0x1de43186588073 0xe203ec46d0f81 0x1f406286b51346)) (q (w 0x3c0038037001a 0x7c27140078076 0xabc561400d897a 0xde27a851a801f) (w 0x145a01cc4f507b1 0x13d428c403b89ea 0x1fe27a83da80fb 0x4821ecc4d90241))) (q (q (w 0x13fc09043db8a06 0x13fe27a854e89b3 0x822281c5090241 0x13d4103420989ea) (w 0x14262878120840f 0x482287c5130241 0x7f409045118a22 0x137626e812083fb)) (q (w 0x482280c5010241 0xf5409045138a9a 0x806100812087ab 0x4820fbc1f70241) (w 0x24dc09045178d0a 0x146e49181208a33 0x4822a6c9790241 0x27f4090454f9312))))))) (q (q (q (q (q (q (w 0x1ad63ee81208d0b 0x48235cc91b0241 0x2744090406b80d6 0x1f0641e81208dbb) (w 0x4823eeca570241 0x139c090450b8a16 0x20f644d812089cf 0x48202ec05d0241)) (q (w 0x25fc0904115822a 0x19ae33581209137 0x482283c5070241 0x25c4090450d8a1a) (w 0x3b607681209237 0x482469c8d30241 0x261c0904923945a 0x252e27a894a926f))) (q (q (w 0x482011c0230241 0x21d4090425184a2 0x243e487812090eb 0x4824b8cb150241) (w 0x1414090412d825a 0x1f4e3e981208a0b 0x48213bc4f504ed 0x292c09048cf919e)) (q (w 0x258e4b1812092f3 0x4824bfca050241 0x290409044df89be 0x261e5658120930b) (w 0x4824c4cafb0241 0x2b0409049d1956e 0x281659b812093fb 0x632516cb630241)))) (q (q (q (w 0x2524090418d89ea 0x27c64f881209293 0x4820fdc1fb0241 0x13d413d41219036) (w 0x64e27a819284f7 0x1eb227ac1fd0a05 0x1a1c1dac3b510ca 0x16140d181ba8f5b)) (q (w 0x16442ca82d1149e 0x43c35e85e111fe 0x20e00380828377 0x23a2223c007088d) (w 0x1c47c45e1800e 0x23a600389949037 0x102a3e3c0070f8d 0x1c1db440b800e))) (q (q (w 0x22fe00388be876f 0xee2207c007081d 0x1c1d943b9800e 0x232600388c88767) (w 0x462362c0070d89 0x1c35c4119800e 0x23ae00388ea8d73 0x27ea47cc0071489)) (q (w 0x1c4cf4995800e 0x27ee0038a1c933f 0x4ea3cec0070f39 0x1c455413b800e) (w 0x20f6003883c9157 0x2c4a070c00701c1 0x1c4b84a1d800e 0x2616003898492e3))))) (q (q (q (q (w 0x26b2520c00714a9 0x1c4c849ad800e 0x262600389889323 0x26024e8c00713a1) (w 0x1c1a14981800e 0xae003802a8687 0x2d2a1e2c0070789 0x1c59e4a45800e)) (q (w 0x4860038120948f 0x223a22cc00708b1 0x1c566488f800e 0x264e00389929497) (w 0x2042312c0070c49 0x6cc25e4007800e 0x8fc00488dc9023 0xa9c4c648dd8022))) (q (q (w 0xb2412081f2949f 0x4f404d808283e7 0x8ca04dc3a304e2 0x4f64338293139e) (w 0x18243e788950c81 0x4f434f8a81106e 0x90654a836506c6 0x2672138c3411601)) (q (w 0x2442149c1a512ce 0x38c04148958aa2 0xc340fe8a2c92cf 0x29561868962933b) (w 0x105a52bc28f16ad 0x26fc1d346498c92 0x292e19b8a4a952b 0x1c4e3826f0275)))) (q (q (q (w 0xcdc1b7832903c2 0xc2415682b10f42 0x1e244c188068277 0x26bc3d0883b03c3) (w 0x2bc2c0868d10ce 0x1aa40c98af284df 0xd840a48392956f 0x219c42887a09583)) (q (w 0x2b0e05785810d1a 0x27cc37b89e50e59 0x1a2441c85d5072e 0x1d5414885810d1a) (w 0x2bc533852104e2 0x12c0414acb823e 0xf6c2898117049a 0x15d42d5832b0652))) (q (q (w 0x2ca42c0404b89b2 0x2b2c5614117815e 0x1c5c4798ac2849b 0xe42126c805049a) (w 0x2b04498835f04c6 0x1a34332883910ce 0x133c05785810d02 0x136601c89c084c7)) (q (w 0x93444b88db0f6d 0xb142ba48db900a 0x70c5134acb89ba 0x28740824acd8a6e) (w 0x20744c38059120a 0x1e242968315001e 0x2632482c3151162 0x239c50e80910132)))))) (q (q (q (q (q (w 0xf1c3ce8377137e 0x154a048c31503ea 0x2040a289870b4e 0x2443c480f1001e) (w 0x2072048c52d120a 0xf1a007c00f0a1e 0x24400787891372 0xc5456688010a5a)) (q (w 0x3c061840a801f 0x1d5422e844f0896 0x3e44b8b0d0f6e 0x6cc29681e709d1) (w 0x113c44d4091855e 0x2072078c1fd1246 0x2443c441e78ff6 0x2c241e2880103ce))) (q (q (w 0x3e3aa800f0776 0x2c02048c6831181 0x15cc0ca41e7866e 0x5c22e81df09ba) (w 0x2d421380c31606 0x92411b8897161a 0x78c53387550a42 0x694167828f14ae)) (q (w 0x1cdc309860b0b82 0x79c3d041df8eaa 0x2440ef41e79282 0x1cdc3aa81e7104a) (w 0xbe2007c7b7001e 0x3c40240918322 0x2bf2007c8db049a 0x112c3688191912e)))) (q (q (q (w 0x3e402800f0eca 0x219c4a08ad30f41 0x1edc05785810d1a 0x1e220efc7550946) (w 0xba43db82af0276 0x236c00781df0e6e 0x2be2007c805049a 0x3c3b7880504ba)) (q (w 0x77e06089328277 0x79e14583630729 0x1d9444b8a7d0da1 0x1dba126c8050493) (w 0xe56007825d8196 0x1e242a281fd0a15 0x16044b48a710aee 0x18ac31688770baa))) (q (q (w 0x27cc3688765072e 0x1edc37b8291072a 0x142e12688010276 0x27442ba81930651) (w 0xe4c1ad8b21057a 0x25a4346883906a2 0x142c3aa89f90f12 0x934007876f100a)) (q (w 0x4ec3db87650896 0x1bdc09d87b713e6 0x314007876f0196 0x18aa09dc00f0ede) (w 0x1cdc40b824d92aa 0xcf4535450b8276 0x91c007876f100a 0x142e28587a109c2))))) (q (q (q (q (w 0x2622305c9f30635 0x112c4608575112e 0x11cc31587f710ee 0xaec09d87370c16) (w 0xe54402800f0ede 0x1bda09dc50b0f12 0x1dbc09d8395818a 0xf642ba413b801e)) (q (w 0x182e062876e8a17 0x4ec4008249001e 0xd44580413b900a 0x3c3b788050eaa) (w 0xd24580413b8276 0x1dbc402813b0f6e 0x91c535400f801e 0x2812124c3490277))) (q (q (w 0xb0400b46138176 0x1cda010c021057e 0x1a0c56b48058976 0x20b244dc825103b) (w 0x6cc25b48db815e 0x75405a88be920b 0x22fe02c89910386 0x15a40cb82730a35)) (q (w 0x241440082d305b2 0x1b4444d800f0a62 0x14c416a49338eaa 0x1eda4c3c1b3001e) (w 0xe0c4f288791256 0x1e8441c85d50586 0x2b5c2c3868d0d12 0x12ec39b853104e6)))) (q (q (q (w 0x268c3c48755001e 0x1434402498d9266 0x3c07389871002 0x1cdc25d800e9323) (w 0xc344788ac29373 0x1e2449987551372 0x1641eb49b99346 0x261c40089790fa6)) (q (w 0x26e406f88051322 0x1e240078755131a 0x201640389331346 0x1ae2499c6c10d05) (w 0xdc4415498782ea 0x264615b8b54931b 0xdd449c827b0b55 0x7dc51649b98666))) (q (q (w 0x2816402860a93cb 0x1eda535c4db118d 0x20e43d081e51372 0x9cc34688070b0e) (w 0x29ac28a85091182 0x1dbc2988a050dee 0x26e63aa800f100a 0xc3c4948b5f0f41)) (q (w 0x15dc00787550a62 0x16fa535c8050ede 0x2b0e2c08291029e 0x143c2bb8a6b0f6e) (w 0x29ae3aa8a050dee 0x1192566c2010329 0x29ac03e846587aa 0x26e450287650896)))))))))) (q (q (q (q (q (q (w 0x1a0c34d8b4680fb 0x29ae29886c112aa 0x13740fb86b50a05 0x27b235ac5770af2) (w 0x139430485f1003e 0x159c453884d09c6 0x2b4e2c0882f0d06 0x1f453587370d6a)) (q (w 0x1fa43e489b91002 0xf7400787550a62 0x1c5c402825c80fb 0x32c38b407d80fa) (w 0x200453587368d6b 0x1d5403e83c10ac6 0x20143b78011001e 0x2d0203eca050da2))) (q (q (w 0x2be43b743c18b0e 0x110203ec07d100a 0x104e20983bd0c96 0x27244518377040d) (w 0x2d0c02b86d086ef 0x2be42b1cac711d2 0xaec18281fd12fe 0x25a2325c07d01e6)) (q (w 0x1e843258789014a 0x1f43f487c913a2 0x18bc4ae464b801e 0x1d562bb87171642) (w 0x9542f2805f0245 0x41c1c982a30c52 0x2404197835b1036 0xaf419c8af9047e)))) (q (q (q (w 0x1f40e5871713e6 0x7d42b183c680bf 0x1d5415d830515f2 0x1f4079864b00be) (w 0x123c417405f900e 0xba4346856910ce 0x1b42083c0af0b02 0x1a0c57287651656)) (q (w 0x200400780f315ae 0x1b3c3e487e9020e 0x3c38b805f0ede 0x13bc26d8af680bf) (w 0x1f40e783c30a2a 0xbda083c05f15e2 0x138c35e81bb0832 0x159c43388a7109a))) (q (q (w 0x1a3434181b70346 0x2bc56b84b7105e 0xf7412e81238a56 0x1fa43e486cf15e2) (w 0x41c400805f001e 0x41e2ef800e80bf 0x41a0ddc2c70cc5 0x200441f86110d36)) (q (w 0x65c0e581cf0ede 0x3c3d0858700fa 0x21e413e820884bb 0x13b42b884db0e5a) (w 0x8d402982099292 0x2c844104235845a 0x9213ec7a10f12 0x1694278801704f6))))) (q (q (q (q (w 0x21e44748571058e 0x5e396810d00fa 0x77c012c9af0edd 0x9740f1827d021a) (w 0x17c37b872d0f42 0x15dc2c086810c32 0x2c8415b8258821b 0x8ac02980170f12)) (q (w 0x8d42888577021a 0x9743f487c90d9e 0x16442c7841d0a42 0x1e842c381071002) (w 0x5e007805f0dee 0x38c17f821f0411 0x20ac1c8878906b6 0x1e842c0868d1072))) (q (q (w 0xa1412e805f0dee 0x1f4151829b0106 0x77e2bb8948821b 0x20040ef810d002d) (w 0x161c2c78521020e 0x5e12e800f0f42 0x1e2415d80e709bd 0x15e42bd876f0fee)) (q (w 0x1604083c0af0aee 0x1e22086c05f0dee 0xc4c186876f10c2 0x434341884d002e) (w 0x5e3d0805f0dee 0xc34086c0df11e1 0x82602f839483bf 0x20bc10fc56905d1)))) (q (q (q (w 0xb0c1868380846b 0x1c5c2c08abb0f12 0x5c3f487c90d9e 0x17c37b872d001e) (w 0x2fc104876f015e 0x201a00bc05f0dee 0x8ea02fc0650bc2 0x4ae1a589950256)) (q (w 0xe7c02fc05f04a9 0x72c08f80c70256 0x1edc1a582a1061e 0x2142063c07d002e) (w 0x1dbc18f86230c22 0x9e44ca83a9061e 0x3c2c382a1046e 0xd2c4cf8789056e))) (q (q (w 0xd6c00b87b700fa 0xd2c150805e8257 0x4ac00b87b700fa 0x73c25b880080bf) (w 0x4ac063876f032e 0x17e03e805f001e 0x27ec18782e90edd 0x267c3c482b700be)) (q (w 0x1f400b87b70696 0x1f40048af680bf 0x1e2202fc05f0f42 0xdd440340c79346) (w 0xa844e3412b8742 0x1edc03e83350612 0x4aa063c0c7002e 0xcd4063876f061e)))))) (q (q (q (w 0x5c3db807d0542 0x219c428860a818f 0x1e8408385810d1a 0x4ae3688107818e) (w 0xc3c4b68a790041 0x1454012807d039e 0x31c3d080170f6e 0x20f43c440218256)) (q (w 0x2b4c08387650af6 0x84400852b04e6 0x1fa43e4812b07ba 0x1e842c380170f6e) (w 0x17c38b800f018e 0x7e44a288ba802f 0x14c54a4021943a 0xa8c14d8082804b))) (w 0xbf 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1338767792904755849467804898082820),(3,7121289990349184639136),(4,102815948365981),(5,14631403653),(6,13134568225872584392709),(7,15033401440),(9,14631403667),(10,14631403683),(11,15033770080),(16,477900472504160116484951253145),(17,70124486763724767159984230),(18,477900472504160116484682752137),(21,108312969625746),(26,905319193217540233),(27,128106527785063),(28,13423403111),(29,128108407095399),(30,837725059920863261),(35,9740205143287027277828),(36,1697916439925375012),(37,190835487593577634169932974801314183357422198263423078),(39,1044945627757355141),(40,8449545644995675234437),(42,237708063293524588113074257929),(45,941344691298836612),(46,567036991072847916094341660774),(47,97318390276254),(51,15952379012785535331404239574199746564),(53,70124449807177977076711526),(58,14942214005766452543494),(59,869295344269279364),(62,15033794656),(63,14362927207),(65,11678236816),(67,14020912673430140526628),(69,202317387407369),(72,8375677594560688963747),(75,8560118005452542083217),(77,58337681405931764204232855),(82,113945870536014286285135927),(87,974901),(91,9372085500767638986909),(110,6288235307460345269194200354848786),(112,12148162722),(116,14429905043),(118,1044943977483362406),(119,963857191877664914),(120,8449437548707537297510),(122,110620808149360572291686439),(128,13423091849),(134,9408681751889541537939),(135,208915598762085),(138,115461271609446),(139,6778429485),(140,986391133604241540),(144,8560320695475669114982),(145,37782658456580408822112262),(146,10478313637151122890778),(147,1279143799670702109),(148,21542395957),(150,628931575259327735518048051302),(152,1603389776487817252),(153,1657456061760413769),(157,139103523274797),(158,71946047463235388637012618972120719366),(160,117658147291287),(165,118477608307068424572575750),(166,1441205211435032607),(170,8744788135111843749940),(172,175928370536465),(178,16980385993),(180,6899911046515465175184),(190,57732997049617274966818949),(192,1387137825644011555),(198,77075920906967278381351015),(199,1139536614571597997),(200,1139530566586671200),(201,125359560679527),(204,65968943047493840774076926791644233734),(206,1603340847750127651),(211,109964048474176),(220,1657385139233234953),(221,828762947891437715),(236,1062975421308838021),(239,9408681751338846199955),(240,123157852454966),(242,11806690918673359806489),(243,1441187618577834016),(245,80824604080933737044191304989248878136249008674439174),(246,7416487432919978786868),(247,10846928735012546469922),(248,10847144912193109418018),(249,8338770590665645785251),(251,92919941062758),(253,9408857408767146664038),(254,100616656707686),(256,100616522457190),(257,139103053217816),(258,1076460377775333541),(259,783718705347706983),(262,11363433067676413796391),(271,1007669),(276,8597047531194147020952),(279,64875548622880),(281,119686534126683053747314694),(282,68727396466741),(288,2535494339052261670414373613707270),(289,11544125607),(292,1139536063003795501),(293,37783433323401100503883788),(294,176478394621993),(296,1031424931995656294),(300,20771580951614159565586997725375119366),(301,56631627259949),(305,17115859162239356485234769938396348422),(307,1135012669750247465),(311,15033172021),(312,139100771688544),(313,68727664902247),(315,57430913249740898260287591),(317,16040419431),(319,202864257908784),(329,3800322043400073617449),(340,797232803100295327),(358,981896881436541108),(362,563009333827641380),(363,3984960646211776692265),(366,12886253632),(369,434212),(372,434226),(375,463926290916220973),(397,1441187617906696224),(401,11585104749883287748634),(403,628942758044547122970399940771),(413,7084401007450525270044),(417,9408979014204228296861),(419,7121294495048188510236),(435,11437512782895236112425),(437,23576378033474275484352518),(438,193137688850243785514731831302),(440,2629687),(441,139103053463606),(443,532372554352735994291076358247),(453,7084396500551558438976),(454,11364338353331170091049),(470,1612353545167495235),(471,1860053724232704050),(472,195720318328899),(473,108312768168068),(474,89070240825369),(475,116009349562500),(476,124805442584708),(478,1459208065542299652),(480,68726724976695),(482,14631379141),(483,855785096552456355),(485,119860458881048),(486,1026941675749605576),(488,13208332681419566948390),(489,179226167279687),(490,118210990497894),(491,14362935495),(492,15369789542),(493,131406874599526),(505,8560118007651766509701),(516,15053020595190753755202),(517,112710814679172),(519,120407396073604),(520,89070240825423),(521,3542139693309100163076),(522,309520676011013039750830628892),(523,111233572112012157292773392),(525,32945885226412326380421124),(530,963869836932489302),(533,11437512780695071825939),(535,196827951161423),(537,114912388489360),(538,128107467563177),(539,846777347407716521),(543,262472608100405034160608231430),(544,12396644407632368042000),(547,131403519107230),(548,222855202038946936513196244996),(552,7896021708000048857174),(554,14765744275),(556,1031440324755751044),(562,118211594494054),(564,7933045808234182680708),(565,109962437861416),(566,14430027926),(578,139101107355712),(582,1711436585126076507),(587,262472305979671133941301526556),(594,14832074780),(599,9298154421375527026716),(602,9335119972063175688236),(603,68726255165476),(604,1761303),(605,68723033874473),(606,59380540940324),(607,37783433354933995416469530),(611,25300525109),(619,14647192232167689969698),(620,968383883329609831),(622,15235047526),(627,842268249416818790),(634,8560307172580951138406),(639,17047609447),(640,131406874861670),(641,1044959371652808806),(642,70126036357782601903415398),(643,8781668110260619231334),(644,128108474212454),(645,125908175700070),(646,8449433037409784873062),(647,128106594902118),(648,128108473950310),(649,140203772993638),(651,968389382095683686),(652,69217792367483099658092646),(653,125907571605606),(655,1338772745269375909803418336673796),(658,8458705676934413308094302736588806),(659,1603340297994346537),(660,208915598762029),(677,1648378493627318318),(678,115460667629670),(679,9408884436961980653670),(680,16040444007),(681,17047609518),(685,1148535565005275194),(690,55616971036922052972101768),(694,15532708014095745040434),(702,108210298805169410995052585),(703,11437373174605591011353),(708,14499699355916580896826),(720,1139536614571647149),(726,25300475940),(727,14499438098204019703812),(728,14647012050793696116740),(729,1582191373794443236556237485244420),(730,202322018680940),(731,14610172612439680614406),(732,15089733908562725355524),(733,15089787958356128956422),(734,2398315446753187569689),(735,207262304305184),(736,3481897),(737,3514653),(738,3547417),(740,3252489),(741,2760969),(742,14351918195407746891782),(743,14462598659850004201478),(744,15385134061506068627506),(745,14794640053176776130566),(746,3481969),(747,108210298332287598609088534),(750,207264720265257),(751,208915598884965),(752,140200686117008),(753,4612235513110821486633),(755,855786745685557292),(756,3547421),(757,968374537212338308),(760,119697676230353639839383581),(761,3252517),(762,16979959965),(763,3350821),(765,3252519),(766,1328622920084013102),(768,3726535061606871859208),(769,1387164214527172649),(770,3547433),(772,208915598516253),(775,88521357598816),(777,1031434828942581862),(779,25300492341),(780,3383607),(781,3800484176835083935785),(782,11806353092076055748637),(783,3383611),(784,3416379),(786,9334921798840795529369),(787,900808995714924616),(791,2629750),(792,274854729019052312896213467140),(793,105563317608512),(794,3219781),(795,3252549),(796,212947450041573385342862540804),(797,3252551),(799,14499618272979467206722),(800,14610298737421724516418),(801,125907840114851),(802,1711436584387567645),(804,118488307621320649752313872),(806,1031427131354554541),(807,774708206148550700),(809,7896035226495780937880),(810,756693807639068712),(811,13208765064919026294882),(812,139648849559684),(814,169328347815977),(815,3449189),(816,4612235516962333802532),(818,3383655),(819,1026909785281298532),(821,118210990096486),(823,99516675194904),(826,729668911339962396),(827,963859390498111574),(828,15237560108916392214578),(829,810737003167514676),(830,864780198695960640),(831,1139513522411446436),(834,1062975419899781222),(835,729666712316706840),(837,981896881033674904),(839,1134996176338190460),(840,103364563009564),(841,1396149973036736534),(843,1396215947962236935),(844,8412471988114417819676),(848,6789181034780523896965),(850,1026913082406707240),(852,1148521271623344298),(854,1144006124372000887),(856,14647012061241271173124),(858,123157449801756),(860,7121267469050499432550),(862,20669964307),(864,1878069770868596777),(865,14765736140),(866,120409074065540),(867,1441205211434975261),(868,169337274417205),(870,13423018081),(872,15034024088),(874,14362935448),(876,17047289881),(878,8781695138458540515430),(887,17047290008),(888,56631627194404),(893,1139514622123343916),(903,17047404641),(905,119860458913820),(909,9335119974268372779052),(921,119860459012136),(925,1031434828875374728),(933,34088551882774),(936,119860459044908),(949,119860459110452),(953,3456863261245388522103767670001652303042691088),(959,100065759469622),(962,119860459126838),(966,1031434828875374745),(971,7010591510957521100953),(974,7121267468501817540761),(978,1031427681110368419),(982,89070643593348),(985,567044850345175619681226358848),(989,92366963015705),(992,8449369985366539518054),(993,58337681405925716353351833),(995,7121285486199130292377),(997,6899906537418279641241),(999,63144820480365258807557029473636556806),(1001,69217755442460957411967078),(1003,13134568225872583958569),(1005,864780199165837376),(1006,1031433177661751398),(1008,1044961021390069924),(1014,1603340848153272388),(1016,138553096503420),(1018,292768064196722729),(1021,118209782292633),(1025,563017031013466160),(1028,1144035265725350034),(1031,1135017615338291286),(1032,486445391383273517),(1034,175926223028269),(1035,1441187618846335021),(1036,125908847050953),(1037,140200551866512),(1038,3407925),(1039,14362935393),(1041,208915598368813),(1042,3416373),(1043,207261901692964),(1044,139104060137645),(1045,1441187618846335024),(1046,3121270),(1047,68727664984172),(1048,208915598770235),(1049,16980476129),(1050,2150158270771006118228631549427716),(1051,208915598630941),(1052,3547457),(1053,20669980725),(1055,169328750534692),(1056,3481957),(1057,11400574282943886172201),(1058,17047724253),(1059,139102986395829),(1060,3088705),(1061,124259512311955),(1062,3416445),(1063,4612122903329330618397),(1064,20670013493),(1065,563017030543646756),(1066,1387164214124494889),(1067,1139540462862295213),(1068,139103590375597),(1069,1387164214124494893),(1070,1387137825644060713),(1071,76472896861219259547877522),(1073,17114341559),(1074,1761478),(1075,3547445),(1076,29058572338),(1077,1441187619047579689),(1078,108203214782563297027088425),(1079,1761430),(1080,1441187617638162457),(1081,100065961246871),(1082,1071982616738316390),(1083,3449209),(1084,9408663734191557648528),(1085,9334881263146218397865),(1086,209461327560736),(1087,2089023),(1088,16980353052),(1089,125908175700131),(1090,9408668240540568248489),(1091,2150158270771006118235229424582662),(1092,115460667646115),(1093,833265447134036008),(1094,139102986444981),(1095,574473396463402181436228673572),(1096,833258850064269364),(1097,1441187618846335017),(1098,1148520721599021159),(1099,16980353120),(1100,1139540463466315840),(1101,2531381),(1102,139104060186797),(1103,139103590424749),(1104,17114341563),(1105,968375087236694163),(1106,846777897163497635),(1107,3416421),(1108,6004246896784072951436411433779209),(1109,106114751733918),(1110,855785096552300691),(1111,25235013814),(1112,828762948092846230),(1113,6789226075724264423568),(1114,8707705475438841536675),(1115,7010591510957722460310),(1116,1139530565110038572),(1118,13208364209366676987945),(1119,1044961021121601689),(1120,3080295),(1121,531481387657101348),(1122,169328482099236),(1123,1044961022799585444),(1124,106114751766686),(1125,208915598639163),(1126,64875548508192),(1127,1139536611417333862),(1128,9408668240540568117401),(1129,1031432078418583654),(1130,905332937783697448),(1131,1139522868528611368),(1132,3691421732),(1133,3121205),(1134,8043627195683594150051),(1135,2531446),(1136,124258908332195),(1137,9335002863634356600860),(1138,869297544769233046),(1139,8560118009301034098824),(1140,140200551833744),(1141,9408708773487171707040),(1142,117658012532764),(1143,1711436584656273453),(1144,1148520721666203798),(1145,16980074653),(1146,7121298999747529793705),(1147,864796144097034298),(1148,108314177724548),(1149,1062977070777671843),(1150,1062977070778040521),(1151,208915598639155),(1152,855787295844180131),(1153,169335864123445),(1154,68726255165485),(1155,2393562041294891678448731950383128),(1156,860289793879400594),(1157,15235473606),(1158,1603340847884836900),(1159,968384433085423718),(1160,140203705983159),(1161,105563989155904),(1162,25234210844),(1163,14429905049),(1164,14765744324),(1165,7933005282983690838118),(1166,14698602694),(1167,1044961022799323269),(1168,15168364722),(1169,1031439775671066726),(1170,125908847050957),(1171,828750302635278469),(1172,869297544769216676),(1173,869299193029795985),(1174,9408681751339047674018),(1175,55531981414441),(1176,6247232245389138828810352618242054),(1177,1697925785773776937),(1178,130307430506668),(1179,7010586999660439847014),(1180,9408708775686597681322),(1181,11437445230550093021225),(1182,8782533445845597685855752194072582),(1183,7932928714643804045465),(1184,1387141124380270633),(1185,8560320698774203957381),(1187,11585325460900047896602),(1188,1062975417483559014),(1189,17046626407),(1190,7932955736791659724953),(1191,175926222888992),(1192,175926222856224),(1193,1062975421309206692),(1194,231453976010793),(1195,1139531665762648237),(1196,1148520721598955670),(1197,139101979648157),(1198,1441187619047448601),(1199,17047142519),(1200,574462213456943489783199744164),(1201,7010591510958326489190),(1202,102266461061291),(1203,824254399589310608),(1204,3080247),(1205,13208400242012121243718),(1207,8560230603689764896913),(1208,7121267468501817434214),(1209,14765670533),(1210,16980336794),(1211,11437512780696078565398),(1212,1031433178601300070),(1213,70125113957525223174881425),(1214,7121298996998347890838),(1215,7010587006259187490918),(1216,70124486718683272657010846),(1217,17114292407),(1218,8375637058863494217830),(1219,7121267469051036377190),(1220,124809335185510),(1221,1711436584387452957),(1222,35738087776304),(1223,68727396466780),(1224,124826203092707527279206455),(1225,64987179264699844814774425),(1227,17046904884),(1228,1148518520494489624),(1229,30240126902313),(1230,7416415369282788204646),(1232,1044961020785565733),(1233,450613),(1234,68727396409436),(1235,869298093987987519),(1236,14362787959),(1237,8154447273364238590130),(1238,1031440324755660946),(1239,483381),(1240,17113669695),(1241,106115422715932),(1242,140203706032315),(1243,14094229667),(1245,76775239001092608731848850),(1246,8412471985915394564120),(1247,106115691372688),(1248,118210789040281),(1249,869297544769233062),(1250,855787295844049043),(1253,1603450798913003565),(1254,8449410519962276364451),(1255,14648101939498054918150),(1257,3375222),(1258,9334881263145614286872),(1259,17114259615),(1260,2547830),(1261,531480285326778413),(1262,14765711556),(1263,846777897163530403),(1264,175926223028265),(1265,1657385143259996201),(1266,60755311598652749063069798),(1267,9335119980317432512564),(1268,229256563998765),(1269,10920657160113913798661),(1270,1787970838340345860),(1271,202326179414064),(1272,4827778054639216519737397866684518),(1274,13134568224772871004201),(1275,1657464863356452912),(1276,1139511323186798761),(1278,70125003304086777667854438),(1279,3023157),(1280,1441187618846269481),(1281,1441187618846138393),(1283,1139514621720625180),(1284,24696709168),(1285,1139514621720789020),(1286,15237830327094399754299),(1287,8264956587270854148140),(1288,8449514110450958409861),(1289,1333091880732508165),(1290,1441205211435089949),(1291,869298094457921700),(1292,105564659392553),(1293,100067638698036),(1294,106114550341785),(1295,1333126515751460900),(1296,732949363068065809792615391240),(1297,119686534126683053747281926),(1298,1441187618577702937),(1299,1062975419295498403),(1300,119860459274312),(1301,9297992278594801811496),(1302,60755311598653848641806438),(1303,564532698138107373520033136656),(1304,104466155389075),(1305,24696946767),(1306,99517815881782),(1307,8449478081104518152220),(1308,4612172457769041264672),(1309,1441187617638129681),(1310,76770700660638330011238416),(1311,124809335488713),(1312,120960373399714),(1313,463926290647719977),(1314,124259579650229),(1315,1031440325292630162),(1316,12215132311),(1317,9334921798841265365145),(1318,842274297536159913),(1319,62871263824369477196325004),(1320,309521886412761358952064237618),(1321,1135009372893569078),(1322,7010587004609315938406),(1323,1333094629780037670),(1324,8449590678241492107427),(1325,7896030721796641939608),(1326,864791745782644800),(1327,15238159079417609338921),(1328,11437841578103627202582),(1329,7121289990348245041297),(1330,17047437516),(1331,16980476000),(1332,16980222140),(1334,16980336828),(1335,1008895387510128736),(1336,1657385142790397997),(1337,229256563974252),(1338,14362771575),(1339,8449446546009173213228),(1341,963875884916981809),(1342,125908847091913),(1343,125358956970084),(1344,25502392427),(1345,529895163116881708804236935254),(1346,114861087508179586625798212),(1347,10920801280799883444249),(1348,13135468948546837192740),(1349,9335119980317432447020),(1350,6247175296520074595593908861845508),(1351,1603349094557589572),(1352,1441205211434917905),(1353,25568911410),(1355,980563363679120083354257047618),(1356,9408681751889541742758),(1357,139650124816549),(1358,14765670469),(1359,1441205211434975257),(1360,108210298332287599078989865),(1361,175926223003695),(1362,6752269527286323290248),(1363,89070979186712),(1364,130307430383661),(1365,119989614136321549866778630),(1366,13135468944696331903012),(1367,3448950),(1368,231455587082276),(1369,2629685),(1370,14429872278),(1371,77077433661589509834727527),(1372,208922041360492),(1373,933444571431029033247564865542),(1374,968374536876777616),(1375,175926222757905),(1376,1441187618846138397),(1377,531460493177757721),(1378,463926290513543213),(1379,828762948696850591),(1380,229256563884124),(1381,115461003173990),(1382,68311061118291729234288742),(1383,17047724220),(1384,529893954117221069737363128465),(1385,309520677117975326654848319517),(1386,16980476123),(1387,3080245),(1388,990912328639144093),(1389,119988322805682997972582406),(1390,1711436584656314445),(1391,9335047916673933164724),(1392,1441205211434917913),(1393,505136966904773384462115471384),(1394,229256563753013),(1395,1441205211434950681),(1396,208915598860396),(1397,175926222970927),(1398,208915598860389),(1399,905315892064862248),(1401,124258908332215),(1402,138548666663009),(1404,123157450342496),(1407,810733705035440260),(1408,16980082784),(1409,16980418765),(1410,1387210952025743396),(1411,1387164214527172653),(1412,15369715909),(1413,65893984251321865720864930),(1415,1711563579859968036),(1416,140200283398255),(1419,17047289953),(1420,529870376669163829950157144080),(1421,1333121018059104294),(1422,14631403698),(1423,9297978736455878959163),(1425,102266795630643),(1426,208915598712883),(1427,1441205211434917917),(1430,1387164214258737197),(1431,64875548483616),(1432,35737819258912),(1433,138552827412505),(1434,869299193969549478),(1436,117660629598233),(1437,138552827641980),(1439,63144820480365259176496424994962907142),(1440,68727664902199),(1441,55617339989819574940057736),(1442,68727664984165),(1444,139100838625304),(1446,6899816456628497383448),(1447,2089063),(1448,1711436585059000412),(1449,855787295844221075),(1452,1333088032240312328),(1453,105563317526592),(1454,68726255165481),(1455,68727396466747),(1456,14794640054826781884422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2419f89c514dd 0x224c4f087a106b6 0x3c120871700fa 0x1f2436780170e6e) (w 0x1ad2063cab30fd2 0x31c3b789691576 0x3c3f487c90d9e 0x213429240c783c2)) (q (w 0x4f434f87ce820f 0x41c3148a011582 0x2004507851a820f 0x21dc36885df1182) (w 0x21c4314862b109a 0x41c3b780c50dee 0x1fa43e486cf0e2e 0x5c39b807d048e))) (q (q (w 0x3c06387a10b0e 0x4ae15887f4820f 0x13b426b83c3006d 0x8e4266860709e2) (w 0x120423e83230ba2 0x66c290852f092e 0x2a042c8858f032e 0x2094310884d107e)) (q (w 0x2bc08f807d048e 0x161c15885e31002 0x32c3b7812b06be 0x1f243f48737020e) (w 0x3c06387a1002e 0x41c065876f103a 0x8fc49c8806802f 0x1edc03e834515f2)))) (q (q (q (w 0xde137876f002e 0x200451383c30da1 0x15ec41785210a56 0x2be40e28a170f12) (w 0x1edc03e8345018a 0x161c137876f002e 0x3e00780370f42 0x282200bcb4f0fe5)) (q (w 0x1e0c15782ed041a 0x112c23380d101ce 0x219c34086190fce 0x160434485d50d1a) (w 0x11e43798471015e 0x1f60e78948806f 0x12a442b89af0f35 0x1f43f5852b0fde))) (q (q (w 0x282429082910e9e 0x160434485d51466 0xdc3988017015e 0x1672063c475001e) (w 0x1d3c3f7834d0952 0x1fba083c52d0a56 0x1f43a785311066 0x1e6a083c1070fd6)) (q (w 0x19c442688311142 0x20cc3f78a330fe6 0xdc3988017020e 0x31c3d88475001e) (w 0x31e5578672806f 0x1484083c0af1466 0x5943ec4037806e 0xf54281412b806e))))) (q (q (q (q (w 0x5962258464827b 0xf5448d891d0789 0x5c23787e7038b 0x4ac00784770de6) (w 0x1042095c0370fb2 0x78600a80130016 0x1a12090c50f0241 0x23643c142098a6e)) (q (w 0x113401381dd1596 0x23f40f081970a72 0xb3c1ec82090a36 0x4ac01b87d9002e) (w 0x148449784e483bb 0x1a0c45381ad0b2e 0x2bc09587310b02 0x12cc25181e0841b))) (q (q (w 0x774106c7eb041a 0x774284820c83bb 0x77601b87d9002e 0x1754106c2950ab9) (w 0x10b405785810d12 0x4ae09587310862 0x3a0b9c173001d 0x5c400742378962)) (q (w 0x5b60b6800e82e3 0x3a11cc4ab001d 0x12b4007423b8886 0x956253800e8483) (w 0x3a12ec445001d 0x1274007417982f2 0x9e624f800e84df 0x3a13ec4a1001d)))) (q (q (q (w 0x584007416782ce 0x5ee0bd800e82c3 0x3a0bbc177001d 0x130c007429b8996) (w 0xc7e262800e85ef 0x1a007c4c9001d 0xc2c4c940078612 0xcbe0ba8a4e8647)) (q (w 0x147a010c3150041 0x161c25f43818062 0xe7e2958ad2872b 0x1bca1e2c1790535) (w 0x782208c477018a 0x1044446824104f2 0x1f9a0eec1dd0ed2 0x225c4c48a4508e6))) (q (q (w 0x110e06286f308ee 0x1ec4221812b0ed1 0x1542095c01703ba 0x27417b41dd8502) (w 0x9bc0f0409d863e 0xa04041809d04aa 0x119c2d385a3028a 0x155a0a2c7f30896)) (q (w 0xf6447e41e1818e 0x14ac51784438a12 0x1cc038806f0a42 0x1fbc201840107f6) (w 0xdc3ec80170256 0x31402d4445820e 0xfd41f781d303b6 0x16e30983c30a36)))))) (q (q (q (q (q (w 0x10c4216857903c1 0x1fbc29581450fce 0x3a0f0c7eb0256 0x16a42f0817b0126) (w 0xd1412b825f04f6 0x14c4142874f03ae 0x10b42ab8a090a42 0x31c09587ef0862)) (q (w 0x1f9c2bc84450ed2 0x16a049c14503c2 0x11c43ec405b8a12 0x1da4049805b018f) (w 0x5140f087e7088a 0x145406340938fe6 0x1d3c39881d709da 0x28242908531052a))) (q (q (w 0x19942ea842f0aae 0x1ec42c086810d12 0x1da4218842d0126 0x7843f38579088a) (w 0x24e09587ef028a 0x243c10240c78822 0x1bcc09e86dd1236 0x1bc23784771632)) (q (w 0x10041fd807300e2 0x14241ec80930806 0x1f641e180170a36 0x5e0638769006e) (w 0x14ac08380c70ed1 0x5c3f5812b0fde 0x22ac02b822a802f 0x7d41e38ac7137e)))) (q (q (q (w 0xde18282bb0382 0x1be12e817b001d 0x15d2038c1670105 0x545854073890e) (w 0x31e08f80ce8127 0x21d2083c0810551 0x228c1eb412b83fa 0xc7a0a2c97903fa)) (q (w 0x5c1b641e182f2 0x97e00b85b2840b 0x17c213dc01706d5 0x5c2db42a9802e) (w 0xdb600b864086d7 0x1d21f7c0170b99 0x5c2e74075802e 0x100600b85d287f7))) (q (q (w 0x1022201c0170b75 0x5c31f4409802e 0x10b600b84968823 0x2a32217c017110d) (w 0x5c54b4431802e 0x8ce00b8232888b 0x152243c0171261 0x5c5114055802e)) (q (w 0x52e00b814a891f 0x20d224bc0171279 0x5c12c449d802e 0x127e00b8b3e84b3) (w 0x2d82250c0170f9d 0x5c48344a7802e 0x105600b84148953 0x7aa052c0170149))))) (q (q (q (q (w 0x5c55d41eb802e 0x98e00b82628957 0x48a1cfc017073d 0x51c18f4017802e) (w 0x12b65818b1c8247 0x1602258c0a512d1 0x9b425044bf8d12 0x17545748559082a)) (q (w 0x14c43418689109a 0x2912261c397026a 0x18dc1b644c59312 0x5943c044c9877a) (w 0x135e15d85748997 0x3cc37781650ffd 0x299226fc8c108e6 0x2062272c25504de))) (q (q (w 0x19aa28fc44d04de 0x14964af80e70aee 0x39c49380b30d59 0x257c15d8307127e) (w 0x1ffc2928b168ac7 0x160426f86ff0af2 0x1ddc2b187fe8a4b 0x22ca2b1c0af0af2)) (q (w 0x5dc15d830701ce 0x15e42b187770ffe 0x14944578581015e 0x191226fc4df0dfe) (w 0x12ac4b44525905a 0x159c02485808ac7 0x2ac434d858d0ac2 0x5ec04140498a56)))) (q (q (q (w 0x103429f456182ce 0x16362a885a28acf 0x1a022cec0a50b01 0x12ac2c045b394be) (w 0x936126831a8b6f 0x22c00e83e30825 0xa3c10b84e90abe 0x22aa045c52d0352)) (q (w 0xc3c1d083a302ce 0x1814453808a87c7 0x255434686830ce6 0x42c24e408b8b02) (w 0x10e4007410b8212 0x10ec00e86308b77 0x287c29384e9087a 0x229c2af8559042e))) (q (q (w 0x1a3434186730c0a 0x14b44b489550116 0x290c14781a90af6 0xc7c210800e803b) (w 0x10f615d88d08843 0x15ec25584151199 0x54c466441592d2 0x173e26183908b9b)) (q (w 0x17462c0868d1072 0x143628680df0fa5 0x123c1b582991199 0x157a2e9c0af1556) (w 0x175442084e90826 0x7e00f82d88827 0x2234534827914c9 0x53c4a744e98692))))))) (q (q (q (q (q (q (w 0x1e441b880c50dfe 0x179654d867e8bc7 0x293438f85e30eb5 0x1f5425845f18196) (w 0xd741b8895c8c0f 0x1ea43c880c50dfe 0x1efc065871f0be2 0x181c42288128be3)) (q (w 0x1d6c13788dc8c17 0x182c3d485e308ee 0x2ec066871f076a 0x1bfc16d82df0196) (w 0x17c43df8791018a 0xb7e16f859a85b7 0x1c7a2f1c6071026 0x211c40980cb0ac6))) (q (q (w 0x17c416d85e30f52 0x1e443ea86db0f7e 0x2294066865885b7 0x14c45a045e38176) (w 0x161c1a2875b0f22 0xc3c2f183330f52 0xd2440945f185b6 0xb6c18785e30be2)) (q (w 0x33405d865885b7 0xb6c06286ef006e 0x29cc1cf40378f7e 0xd6c1c986290a56) (w 0xc143ea8479078e 0xed4065871f029e 0x31437f80cd0176 0x2032187c2db006e)))) (q (q (q (w 0x2ec1da830f064e 0xdc2f1838f019a 0xb6c18280c50dfe 0xaec09680e0861f) (w 0xc3c40985e5071e 0x4b601b82db060a 0x27e43ad894b165d 0x204c05b871f029e)) (q (w 0x31437f812d061e 0x258201bc2db006e 0x113c13a805f0f82 0x14440788251158e) (w 0x17e0fe89230256 0x168205bc515118d 0x2bc11a40f1908a 0x1045ac412b8a56))) (q (q (w 0x9d60578976825b 0x2cc06089df0cb1 0xc3e0d789ea85b7 0xc9e05d80cd0ce9) (w 0x16fc48a45a193be 0x13b61ec84ec8b7f 0x2872055c0ab16a5 0xd1c3c9429f853e)) (q (w 0xd1c199833a868f 0x99e133870a8677 0x1ba436f8b4d154d 0x4fe09f8082868f) (w 0x178e26e81f70279 0xeda2f2c25d0535 0x1fc28643b7889e 0x1643fd85f18f1a))))) (q (q (q (q (w 0x5dc30780828c0f 0x18460e180b68c17 0xc3411580210049 0xc3407d83a68c27) (w 0x19da310c93712e2 0x18ae013862708e2 0x154a318c9bf0c41 0x7f4283862106f6)) (q (w 0x18862b8863100f6 0x15cc310802708d1 0xee42a9850688d3 0x18c403d80270c43) (w 0x29541bd82fd01be 0x7f41868469127e 0x13742a989f08c7f 0x24fc1bd863f037e))) (q (q (w 0x7f4186846914aa 0x11a6318807b0a1a 0x74449f837b0c41 0xaec4bf80b30382) (w 0xc34318807b08d2 0x8c35c407b83fa 0xc3403d8053044e 0x7f44b8861312e2)) (q (w 0xc3401083a680f7 0x1e72113c053137e 0x1c2210ec227043a 0xa447c4227807a) (w 0x1436061868e88d3 0x22aa2a9c4930b29 0x188618683a7154a 0x20a010c29f0041)))) (q (q (q (w 0xbd607182f51256 0x184c455839b0f2d 0x1e0108007061a 0x1e00381f905e9) (w 0x41217ac0590209 0x8741868021000e 0x14c4df82fe800f 0x86003830d0432)) (q (w 0x1ea10ec9bf0c41 0xe6e00381c30076 0x1ec00381d50075 0x184c1cd80768c27) (w 0x116c14d439b816a 0x1a4197821c8c27 0x13fc1414069817e 0x1a40ba8a1d137e))) (q (q (w 0xdec1e3406980f6 0xefc0c381bf00d2 0x86c112802b07da 0xae18680b5000e) (w 0xfc40bc825d0439 0x1a603d832300fe 0xac03488630e1d 0x1c1cd8323004e)) (q (w 0x1a605a80768057 0x22ac03bc3790f2d 0x1c186818511ce 0x1c013806880f7) (w 0x92013c02b00f6 0x88c186802101fe 0x8c2003c007004e 0x2592010c1f50382)))))) (q (q (q (q (q (w 0x273443c8a990546 0xec0618627058a 0x1f94186822b0462 0x7d40618626804b) (w 0x45c3a64025804a 0x7540e687670fbe 0x1bc43a6402783a2 0x189c0e181bf0fbe)) (q (w 0x21e2013c197004e 0x14c313802b858a 0x9c0124069809a 0x9605a87e500d2) (w 0x134029802b0ced 0xae33289d2804f 0x2a640f18b1109f2 0x15ac158879f009b))) (q (q (w 0xba42bb830d055a 0x1ffc034c0391382 0x3fe060876d00f7 0x146508809f00a1) (w 0xf1c03f867701fe 0xe0c0ef887914aa 0x3fe3ff830d0586 0x1db41eb807b12f1)) (q (w 0x2d433b407b8182 0x91203dc07b030b 0x221456389cd0aca 0xb140fa81c3004e) (w 0x1ffc186807b0022 0x1642f8407b81fe 0xfd203dc07b01ff 0x70602c81bf80fe)))) (q (q (q (w 0x7040fe896f07f1 0xaaa0e0c059061a 0x153c5168023039a 0x15c4003830d03fa) (w 0xb1433b81bf10f2 0x1640e08879058e 0x2b143fc40238ffe 0xaec3b682ad00f6)) (q (w 0x23a403489fc837f 0x8c1eb87ff061a 0x13d2034c2bb0eda 0x1a41f98753037e) (w 0x15c416382c50cee 0x1a601183d7061a 0x1ac07681bb0c55 0x14c1eb830d03fa))) (q (q (w 0x1db2035c7ff10f2 0x1e7a076c0c1022e 0x2a640dfc76d05de 0x1fe418681f50042) (w 0x1ffc43c805300f6 0x1d4c07681848383 0x1ec3a981c10ff2 0xfcc0c2406b80d6)) (q (w 0x1e4029806b1686 0xc34011806910f2 0x98c2ad40238ffe 0x5643ff87c50d96) (w 0x15dc2c0868d1072 0x1c3da807b0ff2 0xab4174406991da 0x1ffc1f8825d10f2))))) (q (q (q (q (w 0x8c01d8059086a 0x1092034c06900f6 0x1a43b6843d1686 0x1ffc186803b00b2) (w 0x19da034c02300f6 0x21e456386a11686 0x1ffc18681bb004e 0x20c0718936804f)) (q (w 0x7ec33b86a111d2 0x6ec0138571058a 0x1ffc186806903fa 0x2c1c4ff8a7080d3) (w 0x141c3b6879f0a8a 0x7f42b882bb0586 0x151413f8a7080d7 0x276a03cc35b0a0e))) (q (q (w 0x1e44c2876d14ea 0x1ac52a8a990f3e 0x1ffc18681fd0376 0x1d4c3da807b0ff2) (w 0x1ae003806914f6 0x1144115809f07e1 0x2a643cf82ef0eda 0x1d4c21a87f910f2)) (q (w 0x1ac01d805900d2 0x1ffc0dd802300f6 0xb0c0df4023861a 0x3b433b41858576) (w 0x7d4408876d0166 0x14b403581850046 0x1ec3fc80690ea6 0x8c1d980290047)))) (q (q (q (w 0xa4403c4023816a 0x1fe400387b509ba 0x1d4c18683c700f6 0x8c16281f5004e) (w 0xbbc062876c8053 0x2a643cf80270ea6 0x1ffc01181f5058a 0x1ec3fc8029061a)) (q (w 0x39c22984668047 0x2ad44a640278046 0x22c401387da8053 0x1c011830d01ce) (w 0x39c1868028804f 0xbcc45940298046 0xc34493817d02ee 0x1a6011802901ce))) (q (q (w 0x1ae02981770209 0x1ac45982f509b1 0x1a42f5893f03fa 0x1a601180e7061a) (w 0x17ac49f84d903f9 0xc34082892700b2 0x17aa03cc02301ce 0x39c18682f302fa)) (q (w 0x8ba03dc0290046 0x51c1ad80270aee 0x24fc0fe80790052 0x8e011830d00f6) (w 0x6ea013c30d02f9 0x22c433d4029861a 0x9e013830d0052 0x1ddc0fe81f90b19)))))))) (q (q (q (q (q (q (q (w 0x22b433d4027804e 0x9c18688b70186 0x1a845a1867a804f 0x38c06f830d00a6) (w 0x1e623780228053 0xfdc33d81f512dd 0x13e029830d009e 0x2a644e680290489)) (q (w 0xa60e1888510f2 0x22c203dc4710ecd 0x6ec33d82c50052 0x21e2014c30d0eee) (w 0x19ec16380df00d6 0xc343bb802903ea 0x1dda014c0c300f2 0x19ec16280ed90f2))) (q (q (w 0xb1402980ec82ef 0x3b606180b50cf6 0x5de06180b502ed 0x28b41fc81970261) (w 0x11c43b3825d0a1e 0x14b45388671114e 0x117c26e85070a8a 0x1e401487710046)) (q (w 0x38c5a1874103ea 0x30c05a867b004e 0x4c60bb80ed061a 0x5dc05a804f00f5) (w 0x8c22f813100fe 0x5f612e803a809f 0x1fc01d861307e1 0x5dc098804f02fa)))) (q (q (q (w 0x117c076802701f6 0x9e01480790046 0x8c012c4710049 0xbfc0fd89668053) (w 0xc3443c88e90ae2 0x940fe802308be 0x9602980590046 0x1c72027c3d909ad)) (q (w 0x9e414d40ed940e 0x5de245831e8263 0x25ea0bec0730911 0xc241bc89bf1156) (w 0x6fe4b98afe830b 0xe9a0e0c17b074d 0x1a2a038c1c100e2 0x70628a87e10a3e))) (q (q (w 0x15b434a847d0b25 0x29420e8c6230c3e 0x74419084810906 0x77e251891883a3) (w 0x165c56a84b30ea1 0x9e4120875083f7 0x6fe0df84668437 0x1d0210ec5870bbd)) (q (w 0x15dc1cf4223818a 0xf743ab84650e92 0x9543a842258896 0x1d4c112851f14fa) (w 0x32c3a0422588e6 0x1c0c23b822484c7 0x1d6411186e304c6 0x9fe54c875a844b))))) (q (q (q (q (w 0x178a141c4db016d 0x222452042ab8a1e 0x11cc44b87530896 0xbce37182bb08ee) (w 0x24451f890912e9 0x225c3a9844b0aea 0x3341da847708e6 0x32c05d82f30cfe)) (q (w 0xb7a048c6e30576 0x2443718477112e 0x2463a08223044a 0xc14062865301c1) (w 0xbce22582258576 0x1d3411184790dc5 0x26bc3a240918122 0xd7c24342238122))) (q (q (w 0xbfe0fe827e85eb 0xb0c04880af0099 0x1c84267830d0446 0xad400f841a809b) (w 0xb445568a890566 0xbfc026875a803f 0x1c8418682230586 0x5a43e08096809b)) (q (w 0xc3428881fd0376 0xc34161827e812f 0xa20b4c7210446 0x43443c864f00a2) (w 0x25c03f830d0586 0x117c111804d0eae 0x1c840b481f50046 0x22544bc40298eb6)))) (q (q (q (w 0x2dc0f9844b07ae 0x13626d81c315e6 0x15bc22580b70da9 0x602028c7210052) (w 0x98435e83810566 0x2bc2a2855109f2 0x1d2432780191222 0x2bcc266804d05ce)) (q (w 0x1a3443386810cca 0x88c3ad89230b02 0x6604880af0e42 0x6403fc92d1461) (w 0x1d6c026838300a2 0xed200cc7210446 0x13400c81d500fe 0x88c390875b0706))) (q (q (w 0x7ba00cc0290dc6 0x5c3ac404d84d6 0x2443a486af0322 0x1d3423b80190eae) (w 0x11cc3a9844b08f2 0x13ea028c0290dc6 0x1d62026c4f7009a 0x8e444b8703073e)) (q (w 0x11e423b80af0e92 0x14456c81be80ff 0x11cc3a9844b00fe 0x1b8c1118091059e) (w 0x6600c87570052 0xa613682650721 0x1572028c9af0121 0x1a242ea826d07ca)))))) (q (q (q (q (q (w 0xb9c3578051040a 0x27844a88089026a 0x16043468a191072 0x24400c8747015e) (w 0x171c35e85ae80ff 0x219c3a4807f008e 0x9a4108819b1426 0x1abc02882050c0a)) (q (w 0x2544044813505ce 0x2864346883913c2 0x1d1c05780190b02 0x16bc32440478122) (w 0x11c35e8ae1008a 0x9b41088a130336 0x1abc028820504d2 0x219c50c82e70e92))) (q (q (w 0x4d434485d50c0a 0x20e44a8808913c2 0x1d1c05785810d1a 0x1af2023c0190122) (w 0x2bc2c0868d10ce 0x54405f870280a3 0x1604346883912a2 0x273c1b5407f815e)) (q (w 0x1d2435786e300fe 0x9a44a8813510ce 0x11c41c89e1042a 0x160434686051432) (w 0x24400c8747015e 0x1fc51d843080ff 0x85410b82690356 0x25444f08135008e)))) (q (q (q (w 0x20e450c87490d5e 0x1604346860510ce 0x2443a380af0032 0x2a041b6401990c6) (w 0x1824023c837139e 0x7f4287818480ff 0x6600c875a8113 0x21b2048c09b0741)) (q (w 0x9bc3a840978af6 0x144c305831f04aa 0xf7443280390b46 0x1d4c23c86e308ea) (w 0x152a04dc75b08e2 0x2de27187ed099e 0x7a086c4db11c1 0x1a343418867114e))) (q (q (w 0xd74091839282a3 0x48e10d80190e86 0xe4c0ab80bf0dc5 0xd74091861d0e06) (w 0x1d62091c0190e86 0x643a181230962 0x14bc12c41238e92 0xd7415b857b105e)) (q (w 0xdc409141578b0e 0x1502091c0190e86 0x1034251844d1032 0x2bac1b2848682d3) (w 0x219c41c8497157e 0x60437d88b88303 0x2a2c3ab89690d1a 0x1d0c3a486af02d2))))) (q (q (q (q (w 0x1d1447987030032 0x26c3a641238246 0x48e0fd81230137 0x16d20b4c8a90429) (w 0x16dc38141858a8a 0x1d0c2bd87490d5e 0x48e09187590032 0x643a189a304c5)) (q (w 0x229c54741238246 0x16042958683105e 0x644d187428323 0x169c03785e08033) (w 0x1b8a091c1230e8e 0x643a080c508ee 0x6604d875b0246 0xe9204dc29f0c49))) (q (q (w 0x70c1414123830a 0x6ee23787b4830b 0x113c2268a4712a5 0x1b142ba41bf8ade) (w 0x1b8405f870083ab 0xcd41a687a683df 0x7ee440859a83e7 0xe8c1d4837f1155)) (q (w 0x1c1458380188437 0x219c0fd8a0b069a 0x1c641c789150d1a 0x1a6c43b89148447) (w 0x161c38c85df04b3 0x62111c2230e3a 0x22941934261869a 0x28741be88f484c7)))) (q (q (q (w 0xdaa10dc3150436 0xe1419442658c76 0xa7e47482f884ff 0x148429688290031) (w 0xbfe21c829a8567 0xe94190c3350031 0x172191c285051e 0x179202ec14503fa)) (q (w 0x206c2d5414582e2 0xc9c10e875e864f 0x213427b8545028a 0x160434086830cca) (w 0x8e453e8771099e 0x15dc43283cf0eea 0x29f41cf8770828b 0x1c142bb87750ec6))) (q (q (w 0x1daa0a2c767028a 0x7b40a2826f04aa 0x11e43b3847710ca 0x5163bb84730eda) (w 0x21940f6c3e705ed 0x514193c89713ba 0x11cc23c876d0ece 0x1a044b4414588ee)) (q (w 0x21ac14684c28653 0xcd614885d0865f 0x1d842bd87630d66 0xdc60bc83a686bf) (w 0x1c4a128c25112c5 0x12ba11bc7f1046e 0x6211bc2370482 0x15242ac41cf839e))))))) (q (q (q (q (q (q (w 0x14ac0ce825f0512 0x97e0f4830f025a 0x62187c4dd0771 0x9f411b41c7838e) (w 0xde60ed865884fb 0x2406480b90ccd 0x10042f7815c870b 0xe4e013875c82bb)) (q (w 0xb921cdc57712d5 0x11dc37f43bf85ba 0x2b9c36386de87cb 0x1f0414143ed8522) (w 0x112c22783b707ae 0x76c28489428507 0x15e448586f483b7 0xfc428085a287e3))) (q (q (w 0xaec49086ff0aee 0x2bc37285790dea 0xfce0eb801887e3 0xfd6290853109e2) (w 0xfde13c82410795 0xc7c04e8281027d 0x1bfc1fb85a70b46 0xbd656082f4827f)) (q (w 0x2752044c08904a1 0xfc45974251860a 0x6412886df02a6 0x2b8a128c13f13f2) (w 0x32c36f43f792b6 0x94437082950b9a 0x1b92128c13f07e2 0x1b7a1fcc251135e)))) (q (q (q (w 0x80c0c74401954e 0x54c46682910032 0xfe4374813f07e2 0x106c1a186de8837) (w 0xd0e1fc86e90dfe 0x1cc3708ab70095 0x2c9c22685ab0232 0x215c4ab86df0796)) (q (w 0xcac480820307ee 0x229c4e580190682 0x1a34341883910ce 0xb0c1a186f90b02) (w 0x1b941fc86e90706 0xfc409f86ff04a2 0x2502025c6ff1332 0x227c00c407391be))) (q (q (w 0x9461a880188407 0x22f21a1c34d1691 0x1bd2015c57b0056 0x175c27e84610afa) (w 0x160434086190cca 0x1fa1a8c1e90af6 0x1a0c433807f909a 0x284c31c43f78d1a)) (q (w 0x199419443f9950e 0x10961a68b008837 0x10943da83270f5d 0xc9c3fc442588f2) (w 0x10d6332857c8863 0x10f640c85730959 0xf4c06a828904c9 0x175c26a803307f2))))) (q (q (q (q (w 0x10ac1d6809709fa 0x4b42bd86190cca 0x1a04346860503d2 0x11cc1a8847912d2) (w 0x29f43f140d586a2 0x15ec4ec42658ffa 0xfe62e4836a86a3 0x106e1a8841b1541)) (q (w 0x35406282e90ed9 0x199423780970ad6 0x296400c44518652 0x19942be845088a7) (w 0x1db2194c3510652 0xfe40b4407b80f6 0x157410a808d07be 0xfe60198363052a))) (q (q (w 0x11461e1851f0f65 0x83c41f876103ae 0x1a344338a1904f6 0x19a0ebc57b0b02) (w 0x1574509852f011a 0x1a3430281d70ab2 0x15ec2c086890baa 0x114450c40678f5e)) (q (w 0x19c1098215032e 0x1ee423880d90f5e 0xeb401583290f6a 0xcc04b84d5099a) (w 0xd442eb813907f2 0x1754340866509fa 0x160434686050d12 0x354079841b0af6)))) (q (q (q (w 0x3140aa406783d2 0x2361e1851f09e2 0x1dc40ebc31106e1 0x2340eb807a84f7) (w 0x35406c8adb04f6 0xeb41ad802b0652 0x65c0338097099a 0xa3c00c82850426)) (q (w 0x175c09c829706d6 0x854144841b06a2 0x13f4019868d0c0a 0x7a42c086810cca) (w 0x20ec0de40678af6 0x17cc03380dd0002 0x129c144836b0bb6 0x84c10a828f052e))) (q (q (w 0x13542b588670056 0x175c09c8033012e 0x1a0433284fd06a2 0x15ec2c0868d0c0a) (w 0x3540f480f30836 0x19e14b81b88003 0xf7c22085cb02d1 0x19c2ac855d0a5e)) (q (w 0x18f423083d280f7 0x181403d82890806 0x35407983290d1a 0x175403384fd0066) (w 0x19942eb81390d12 0x7a42bd85810d02 0x41f0841b06a2 0x1604340866509fa)))))) (q (q (q (q (q (w 0x2272000c1e90af6 0x643fe87b5096a 0xa144d3841a80f7 0x6e606a832902f2) (w 0x7cc3ba882712d1 0x40dc834d068a 0x22620ebc28f0032 0x75c3de87b90a72)) (q (w 0xa54147820f0032 0x12fa0ebc02b0002 0x105a0f9c57b0b82 0x15741ef81690b96) (w 0x19942ea84fd00ce 0x75c4b486810d12 0x35407981e90af6 0x1d82033c1f30652))) (q (q (w 0x2343f14169818a 0x5a40dc827b069a 0x4e406c836b15b6 0x13f42eb84cd0066) (w 0x1a0433283ad012e 0xd6c1a880d50af6 0xa1410981970836 0x11c400c8289052e)) (q (w 0x854147829500f6 0xac0f981e900ce 0x15ec2c083290002 0xae18888ea8003) (w 0x2041bf810700e1 0x19e05381048067 0xd444b484350d01 0xd743df40018002)))) (q (q (q (w 0x18644d8893a80e3 0x1b6203dc681056e 0x8e412f880d14fa 0x28f2040c0d70ffe) (w 0x20dc540812d0c12 0x1ec37f80810e3e 0x229c34686050002 0x1a242ea8683109a)) (q (w 0xda40f482ed06ce 0x283415b86191276 0x15ec17385870d02 0x2fc062870480f7) (w 0x118c33c4081898e 0xc0c180dd09f6 0x284c2ec85f7037a 0x11c20884090422))) (q (q (w 0x2a0441186090aaa 0x20441b85df0b1e 0x161c506807b01e6 0x181443386650002) (w 0xbb4341884d0d1a 0x1a0430c869703d2 0xe15b857b05ce 0x1c2023c2b70b65)) (q (w 0x1dda03dc35b0b4e 0x16a4409885109d2 0x42a2800300f6 0x24ec1ad868d10ce) (w 0x1ee15b86810c32 0x1dda040c04707ca 0x1494263871f017a 0x1ee040857b00f6))))) (q (q (q (q (w 0x6b400c80f11019 0x204c4cb883f034a 0x1a34433807100f6 0x1a0415b86191276) (w 0x1b92023c0470102 0x11c2c04071828a 0x8c394407b8af6 0x11d426540818ef6)) (q (w 0x1b22046c46f0f0e 0x64271852110ae 0x1a0c0d98867114e 0x133c2c088c30d1a) (w 0x29f44ee878b0776 0x11d43c08373015e 0x236046846f0f0e 0x22fa04bc5ad0b01))) (q (q (w 0x2fc38340d58a2a 0x3662458ae481af 0x1604341849315c9 0x2343c780d7015e) (w 0xea046c4770dce 0x35e115822d00b2 0xeca04dc09b1495 0x112c4ee80b512e6)) (q (w 0x3c611e801881bb 0x258a096c8b50031 0xdbc13b41398706 0x239419980908307) (w 0x620dcc36f1386 0xcfc00c41bd868a 0x7ce1a5801883af 0x62107c2a50031)))) (q (q (q (w 0xa8c00c41cb8396 0x84e12780188423 0x620e6c1cd0031 0xd0400c42158672) (w 0x8f629c8018845b 0xd5a127c24706b1 0x95c00c425f848e 0x9de29e801884af)) (q (w 0x91213dc53b0031 0xa8400c4245848e 0xa5e1aa80188513 0x6211fc23f0031) (w 0x91c2a1425384a6 0xa7614e80188543 0x62032c0650031 0x1f2c00c42a38f8e))) (q (q (w 0xbb64648018854b 0x90a194c7c30031 0x21ec00c4243848e 0xcfe32180188673) (w 0x621a0c9010031 0x17d400c40098012 0xd2e3f08018868b 0x621a6c5650031)) (q (w 0x238c00c435193f2 0xd5e326801886ab 0x621acc8cf0031 0x216400c436990ae) (w 0x63e0c7801886df 0x7921b8c9ad0031 0x260400c41e5848e 0xeb621b801886e7))))))))) (q (q (q (q (q (q (q (q (w 0x621efcb430031 0x277c00c43e189ce 0x100e22c801887f3 0x62204c8d30031) (w 0x91c049407d80fa 0x106e46e80188127 0x41a138c2710031 0x76400c4107848e)) (q (w 0xb6e16d801883b3 0x6221ac5a10031 0x70400c443792ae 0x110612389348383) (w 0x620aac1550031 0xd0c00c4385870a 0x109621280188687 0xca00cc02b0031))) (q (q (w 0x10a422e402b848e 0x9445804033884e 0x10a612a8a7e848f 0x15d2228c0c50cdd) (w 0x2c3d64459876e 0x106c1db44618026 0x2a1220dc215019a 0x30437344638a56)) (q (w 0x13c2241c2bb146a 0x1e4a243c3f3047a 0x382253c215037a 0x12be15d82f31596) (w 0xa6a230c01508c1 0x8c3c341038206 0x8de13c8236897f 0x33405d83f90cb1)))) (q (q (q (w 0x1ddc1c686588987 0xe3606480cb0172 0x261a229c1c708a5 0x1982151c2a30586) (w 0x26cc38444cb8a56 0x162c11b42238446 0x94108822a846f 0x960fe830d10f2)) (q (w 0x6209cc1390e3d 0xaf409c401982f2 0x84621382a08273 0x109e1ec84ef09da) (w 0x1c1a26ac1d30a22 0x1c2428c815703fa 0x162c26a821504a6 0x98c385870d0d4e))) (q (q (w 0x94e0e9851109da 0x1c1c41588491229 0x19fc148870900be 0x74c129871d01da) (w 0x1c1a02fc70b04c6 0xa44384898d095e 0x98c38e80ed067a 0x105438341d38e16)) (q (w 0x1a9c12f82910272 0x162c131870b0e1a 0x964418413983a6 0x14ac09c82150e12) (w 0x98c02f871903a6 0x1a3441c832e80bf 0x1a9c19e871d0273 0x1c720e9c9150e1a))))) (q (q (q (q (w 0xc3c0c3813910be 0xb9436f80cd076a 0xaf40e980c50176 0x4e648a870d0d4e) (w 0xaec17c820101c1 0x205c435870706b6 0x1c2448a868d1072 0xed433740e18272)) (q (w 0x31405d8139819a 0x1c04070870a830f 0x80452040e180be 0xd6c38c82f9037e) (w 0x122c15d89e10bbe 0x2942c885210e0e 0x85438485871062 0x2134070843501da))) (q (q (w 0x245434686831072 0x1c2c386805f0e02 0x14741de80b680bf 0x16c2a5871907fe) (w 0x11401f8711082e 0x17ec33686471442 0x123c03a83ef0c6a 0x1b7c54f8a3b0296)) (q (w 0x28043838361060e 0x1a9c4a8882b0722 0x229c34686051072 0x245434485d50d06) (w 0x1c2c02f8709052a 0xc3c11f8acc80eb 0x31405d81870632 0x1d406682bd05c2)))) (q (q (q (w 0x61a03ac05f0416 0x11e438840a587c2 0x1c54068844b0a2e 0xd7415b857f05d6) (w 0x1c1c2bd80a50e12 0x1c0418983050dbe 0x2454340861900ea 0x17a03ac70b00be)) (q (w 0x17e38e888105be 0x20e438686a70b9d 0x17c14889150d1a 0x3ba02fc70b00ea) (w 0x1d64ac8a5513ae 0x65c28d83d70fb9 0x1c1c59688c50e32 0x20541ad886700ea))) (q (q (w 0x1c1448a868d1072 0x45203ac70b00be 0xf8416480750896 0x4638f81f70022) (w 0x1c1c01184790dbd 0x117c15587111346 0x1c54238871080eb 0x11cc36f40a580ea)) (q (w 0x2944d18707133a 0x20fc0cb80750e2a 0x1a3443380110e12 0x4602f8705122a) (w 0xb142a6844d0e25 0x250419f89a30e0e 0x1a3443386030e32 0xd5408a4075922a)))))) (q (q (q (q (q (w 0x229c587871c814b 0x29448a8683109a 0x1d438481c70e32 0x44380805f0e0a) (w 0x1a34433865d032e 0x1c0402f8705122a 0x20ec38340a58022 0x197411f81950402)) (q (w 0x1d438482c9014a 0x219c26e80110e02 0x17c38289150d1a 0x1b40218a208023) (w 0x4d42d7815b0bf2 0x15a415a85ed088a 0x20ec16989cf0b7e 0x1a9c38e89e11502))) (q (q (w 0x181443388390e1a 0x2454341884d0d1a 0xdbc385805f0e0a 0x1a3443388510e12) (w 0x1c440d5819b122a 0x82c34c82950a36 0x1c2c0cb805f0e0a 0x1a6428d871108f2)) (q (w 0x65c02f87050416 0x20c40ea87088087 0x148438e8713076e 0x1f41ac891f0696) (w 0x1a0c42683d90a22 0x1322036c011122a 0x161420c842d08ea 0x177c08781910b2a)))) (q (q (q (w 0x2134057870d0a56 0x1a4203ac9150d06 0x174a03ec71d045a 0x100435e8a031546) (w 0x1f4384871f004a 0x20e438686a700ea 0x65c48a868d10ce 0x1b438c81b70e02)) (q (w 0x44385805f0e0a 0x960218701032e 0x1c14021c6171229 0x96012870700be) (w 0x219c01282ad05a5 0x17c38289150d1a 0x15d40ec83b6804b 0xab42b4858f0a42))) (q (q (w 0xf641b7871d05a2 0x1c240088683109a 0x1a344338025107e 0x1b602f8705122a) (w 0x17c3828025096d 0x1c2403e806d0e32 0x1a344338025107e 0x9602f8705122a)) (q (w 0xb442b489e90d05 0x1b648a868d10ce 0xab4285844d0959 0x219c036871d05a2) (w 0x1b638289150d1a 0x219c03689cb0e31 0x245434188a70d1a 0x9b41b5406d8e0a))))) (q (q (q (q (w 0x157c2ac8135011e 0x16c414888150b7e 0x148448f86750146 0x1c644a4851107b2) (w 0x6c40cf81b30e02 0x940368197034a 0x1a2441c85d50022 0x17c38289150d1a)) (q (w 0x46385870d0d4e 0x10e423d843f0261 0x157c38985490a8e 0x1a9c29085370ab2) (w 0x11d438840258e1a 0x2504102405f81aa 0x152402f87010526 0x4d400888670d4e))) (q (q (w 0xfb440a82910b7e 0x2454346883902b2 0x13042df405f8e16 0x1572036c70b0522) (w 0x1a242ea806d00be 0x299c3858291122a 0x51c09a871d004a 0xa4440a85bf0ba2)) (q (w 0x442bb870d0d4e 0x1a242ea868d1072 0x1c52012c70b122a 0xe4432805f88e2) (w 0x2c0c389851f0e22 0x15dc19a406d8022 0x23e38686a700eb 0x1c2c036871d0022)))) (q (q (q (w 0x31423b86de80db 0x96012870500da 0xfcc15d84030ae9 0x113c1b880ce80db) (w 0x219c428870915e6 0x1b438289150d1a 0xf4438a406d83b2 0xf0c388803908da)) (q (w 0x6340f1822109e6 0x29c10988f112b2 0xe0c51880a90156 0x122c57284a48147) (w 0x1c24051867512e6 0x1a0c332886710a2 0x1c1448a86810d1a 0x13342b784db030e))) (q (q (w 0x1c7c012801100da 0x100c15f888280db 0x1c12051c0cd030e 0x1c040e780a310a2) (w 0x219c012801100f6 0x1b438389150d1a 0x1b4021870680f7 0x4b411488fa8087)) (q (w 0x1c14062818706ae 0x1b403d87090086 0x4343844043804a 0x2454341884d1062) (w 0x1c4c2268521030e 0x10c11e871d04f6 0x8d4382406d804a 0x148411e871d00da))))))) (q (q (q (q (q (q (w 0x442bb80250086 0x1c6459282e8804b 0x2454341884d004a 0x219c428870900fa) (w 0x10e38289150d1a 0x281c348406d818a 0x7aa03dc0430b16 0xd6c40d820b010a)) (q (w 0x1aa41a087070632 0x61c0bf823f0e3e 0x20c4384806d0dbe 0x1c64008870d0d4e) (w 0x1a0c42682cf004a 0x10d403d871d122a 0x9438c852b0086 0x106a036c07b0e3a))) (q (q (w 0x874384407d889a 0x1ec38e806d042a 0x10c48a8683109a 0x138a021c0250e32) (w 0x126c453865113da 0x12f403a8683036a 0x1c34353852d122a 0x1c6400884cf0e16)) (q (w 0x11bc1fe8043004a 0x10a036c71508e2 0x1ee3858011011e 0x23e43283270071) (w 0x23c23a8a3f0e21 0xab4036844b0aea 0x122c26785770cf2 0x4423e847f08f6)))) (q (q (q (w 0x1ec38e80250e32 0x1b4340891480db 0x94296871880db 0x296c0c3407b8086) (w 0x194429484988147 0x10641de84c90c6e 0x2944ee805e814b 0x2134271800d0776)) (q (w 0x1c3448a8683114e 0x9438c8011099e 0x1b403d848b0086 0x1c1c2bf86de80bf) (w 0xcf41128709018a 0x20443eb87050e02 0x2c04047807b0e2a 0x229c42688ef0e3a))) (q (q (w 0x245434086830c32 0x9438c80110e16 0x1c52036c05f0086 0xeec4ee806d08de) (w 0x245434188a709c6 0x9438c8011099e 0x1a0c42688ef094a 0x1c64021805f122a)) (q (w 0x1c12008c07b004a 0x1c540628a7d01b2 0x11dc23787110dbe 0x9648a868308ea) (w 0x1c4a021c8230675 0x17e21683c908f6 0x1b638484c71229 0x1074540805f07e9))))) (q (q (q (q (w 0x213438685910b1e 0x161c1ec89150d06 0x228403687050e12 0x17e38f80250022) (w 0x1c7c2c588a1049d 0x131c384406d8022 0x2454008806d0642 0x10c0de406d8e0a)) (q (w 0x2134008838f00da 0x42021c9150d06 0x1ee384806d9366 0x1a0c42685311062) (w 0xc03d408f922a 0x17c01289150e02 0x251c12b40038e0e 0x107421685210902))) (q (q (w 0x161c15b85910b1e 0x73c144806d0e12 0x4438687070006 0x10c01286810c3e) (w 0x1a0c4268a81011e 0x26bc03d4003922a 0x440018a370e0a 0x963488003811e)) (q (w 0x1c1403688510e11 0x1c74008838f1416 0x1a3443380250006 0xe0088223122a) (w 0x1c8a008c26103f5 0x961c783151116 0x7c2021c6030079 0x287c293819d0bfa)))) (q (q (q (w 0x1a0c30288a71636 0x137c29681a90d1a 0x255425e86730ab2 0x17e0d4852d051e) (w 0xa036c01d0e7d 0x20e4438807b8196 0xdc39f84df0d1a 0x10da047c0c50dfe)) (q (w 0xe7c00140a58482 0x6f418184c2814f 0x1f5406580a68157 0x2ac4af881307ba) (w 0x2de0b98002814f 0x32e0de831105b5 0x1efc05381bd159d 0x17c01b806c814f))) (q (q (w 0x23c05380370e7e 0xfe40c3405f901a 0x17c36c406d8632 0x29e06286fe80bf) (w 0x53c001405f80be 0x1efc1a48ace819f 0x29f43ff408f811e 0x17c05989ba81b3)) (q (w 0x3b623887e481c3 0x1f92053c477014d 0xa077c4791032 0x213441140bd817a) (w 0x23c40984df0d06 0xc4407083330f52 0x2ec1bc40cb8196 0x1ea419989290f4a)))))) (q (q (q (q (q (w 0x17c18180ab1046 0x204c26f8683109a 0x7a407a40ab811e 0x10440cc86690856) (w 0x2a0441b82a90ab2 0x386298828f0c12 0xaf403e84e501dd 0x17544af80e1014e)) (q (w 0x1e4434086190d12 0x1ec06586ff0156 0x1a343028683109a 0x17c047881309be) (w 0x1b6c3ea80370e7e 0x11c02d86ee811f 0x137c02f808f0f52 0x1e4401b873f0196))) (q (q (w 0x21c437f40478156 0x1ec02387bf018a 0x1cfc26f868d1072 0xfdc26f4037806e) (w 0xdc3bb87d50db6 0x11c1018812808f 0x26ac0528a6480bf 0x295c161818f045a)) (q (w 0x8cc50082690f52 0x2c9c4f0895106b6 0x1b6c4e786051072 0x160434688670faa) (w 0x204c01b8777015e 0x197402f408f808e 0x2bc2c0868d10ce 0x1efa02fc0370eee)))) (q (q (q (w 0x2a2202fc05f011e 0x20340d680430566 0x1e44023881300be 0x1a0c453868d10ce) (w 0xdc3bb80af0b02 0x17e412807e808f 0x137a03fc0bf0005 0xc1c688250d06)) (q (w 0x117c07f4047808e 0x3b4034408f80d2 0x1a6023873f0f22 0x8e400140a78c0e) (w 0x1a404787908157 0x2032034c0470e7e 0x1ddc40980690256 0x1b6c00b4069806e))) (q (q (w 0x5e01b87770faa 0x20642b78611076d 0x5c40682390192 0x11c39f881307ba) (w 0x73c14885bc811f 0x1d40e040bf832e 0x1f5436d80bf0a36 0x5c40680370eee)) (q (w 0x2fe00186ff07ba 0xf0c2c789a105b1 0x1a0c2b48867109a 0x22446082e90d1a) (w 0x23c05f87bf0612 0xf7400b880d0a2a 0x1ddc409873f0f22 0x1bbc0238069006e))))) (q (q (q (q (w 0x133c026401780d2 0x1ffc1e9886507aa 0x17e423c84730dde 0x1af42dc85af0c7a) (w 0x3cc05787d50db6 0x1a0433281b70346 0xdc3bb804715ae 0xda43d4404d901a)) (q (w 0x272c1588521112e 0x1a0c45382d11512 0xdc3bb801715ae 0xdc3bb81b300d3) (w 0xa9405a8808811f 0x1134023873f0f22 0x8b444b843714ca 0x13403440bf802e))) (q (q (w 0x23c05f404d901a 0x1a442887a880d3 0x1ddc406804d0dfe 0xdc3bb889b006e) (w 0x11c39f80a7009b 0x23e37780698f22 0x5c239889701b1 0x23c03486ff009a)) (q (w 0x248c48f8282802f 0x25e428881fd07b2 0x1cfc03c8790809b 0x5a023c017008e) (w 0xa00bc04707ca 0x65c46c404791e6 0xdc4d1877680d3 0x240014017802e)))) (q (q (q (w 0xde1a280028013 0x127a047c1f30005 0x2bac30484a106ca 0x2fe249807e814f) (w 0x14e029806715a1 0xa7a065c16d0005 0x1ce206cc08303fe 0x31437040e1873e)) (q (w 0x114a077c47301db 0x38407ac3c30a3e 0x61c37084790e5e 0x162c12f872b018a) (w 0xc741c7807b023e 0x3b623b80ec81c3 0x39c07fc4790dc1 0x112c46a84670e5e))) (q (q (w 0x15ec39a872510ca 0x38607680e10af2 0x1b8423c83270e5d 0x386070873d018a) (w 0x3b407080ef0e69 0x1cbc06280fe81c3 0x16042398aee81db 0x1a3441c81e481ff)) (q (w 0x85403d86e101fe 0x31407680e10e4e 0x161c139805a81c3 0x6f419987270a62) (w 0x38439483490e7a 0xf742bd839e81ff 0x3fc39c807b0e56 0x1ca41a4873d0e4a)))))))) (q (q (q (q (q (q (w 0x11cc37040ff81c2 0x4540b28734822b 0x1bc06c4115818a 0x1952015c0170056) (w 0x1cd423b802b06ee 0x45406280ef0dc2 0x3fc18182bb019a 0x3b40708729037a)) (q (w 0x36613c87328057 0x286a070c2670e51 0x169400b40ed815e 0x3fe2d3801681df) (w 0x27ba08ac11f04f9 0x225c361412d8646 0x113c0ec86768263 0x206453e80f50ade))) (q (q (w 0x3e400d86b081eb 0xdb40a782d905d2 0x1b0a00dc477085a 0x24920a5c2f70476) (w 0x107c17b415984aa 0x11dc0adc25508ba 0x5b607986d50896 0x189a0b9c87f002d)) (q (w 0x1b54225897301d2 0x161c5a2418d81e6 0x219401c8aca831f 0x3cc36a844b031a) (w 0x21cc2448a288073 0x5b436a844b08ce 0x28a201cc0f30072 0x11dc0b6803904de)))) (q (q (q (w 0x5b628980168073 0x63653385370261 0x135a08ac1150005 0x6242ba4195889a) (w 0x136c0e488c68313 0x66e1c180168333 0x5a00cc019002d 0x67e338819d93ee)) (q (w 0xa3436086290721 0x6ae4da8016834b 0x5a0d8c8a1002d 0xe1400141b38436) (w 0x1a0c298884d106e 0x16140578581105e 0x3d20e0c9af0f46 0x163c24585210a62))) (q (q (w 0x11dc2c288db0b22 0x70423c803908e6 0x7062c280af168a 0x2d14346856910d1) (w 0x56423041d395ae 0xe43e2851f0896 0x1f34079847908e6 0x2bb20acc4770256)) (q (w 0x21c44668629109a 0x7a62d1801683ab 0x9fa0f5c0d10e95 0xa342e841f181e2) (w 0x75e0eb800283e7 0x5a00dc01b15c9 0x3400241fb9306 0x5fc1f084cf121a))))) (q (q (q (q (w 0x9d435b40058416 0x5a006c02f0062 0x24417d403190c6 0x24618182bb166a) (w 0x10da0bfc1f1002d 0x12cc2cb41f18966 0x18720fec46104ee 0x1b9c00186e90252)) (q (w 0x166c0258297045a 0x4a60fe84a3027e 0x3e20ffc14f006d 0x89a016c02f005a) (w 0x280c23b834504e2 0x2334016828b0ba6 0x229c35e8a890762 0x1a0c41c88670b8a))) (q (q (w 0x14840578ad70d1a 0xb60ff84a30b2e 0x11cc01c83270969 0x165c016847708f2) (w 0xb60fe84a30252 0xbe206851f0a7d 0x3e605782351015 0x1182094c27b08c1)) (q (w 0x148407c41fd84aa 0x11e401c802f0252 0xe0451285d2805f 0xe6c27d86bd0052) (w 0x1a34332883910ce 0x6b40d181b70d02 0x12f426788c101f3 0x112c4328465079e)))) (q (q (q (w 0x4ac3e886d70ffa 0x11cc0578521005e 0x12f2017c4790072 0x1f4405788c101f2) (w 0x3e6267812b0dae 0xe5a0ffc26f0fe1 0xa42aa8aab091e 0x229c1cd86bd003e)) (q (w 0x1a0c332883910ce 0x3e446086810d1a 0x112c4328465079e 0x4ac3e886d70ffa) (w 0x219c2e2801a803f 0x148c297868d0d06 0x119c06881c115ae 0x87c139401b8896))) (q (q (w 0x1fe422584650036 0x7c40587cd0da6 0x6e23c84730072 0x6c07a851f03f9) (w 0x11e401c8473005e 0x4a40fe80f48037 0x3cc016401f8a3e 0x6e23b80f30036)) (q (w 0x1f34369807508c9 0x10c401c40298896 0xbe23c847708e6 0x1f7c01780291015) (w 0xa623987f908f2 0x6a017c0eb08cd 0x6e00d81170052 0x99411c82550d15)))))) (q (q (q (q (q (w 0x3cc239851f059e 0x11dc00d84790072 0x147c44b843c8053 0x1cd403a812081d7) (w 0x28e203aca7d0d96 0x1d42458239019e 0xa40ac85310976 0xe400f829101d6)) (q (w 0x3cc23c847708e6 0x1514077401b8036 0xa612a81fe803f 0x8c4bc845f07ad) (w 0x45c239876c80eb 0x11e401c40cf827e 0x3ae15d897e8073 0x1f203bc30b00ed))) (q (q (w 0xc14010407d857a 0x3d61ec81da8043 0x22207cc3030371 0xeac26440898612) (w 0x17603a805c8243 0x74203ac4730849 0xdec00b41298b0a 0x6e61ba801682b3)) (q (w 0x5a0e0c389002d 0xdfc00b41d186fa 0x5e1c3801683b7 0xa089c1130005) (w 0x2e400141118222 0x7f61a780028173 0xa0ffc3530005 0x5bc001416b82d6)))) (q (q (q (w 0x326064800282df 0xa032c0650005 0x5c4001415f82be 0x5860b0800282e3) (w 0xa100c2970005 0x47c08d4003825e 0x47608f811c8237 0x97a097c11f049d)) (q (w 0x15140f4411f823e 0x20a102c5d50aae 0x58618f809d02c2 0x7760f481dd01fd) (w 0x84e2a2835b01dd 0xce22580330799 0x3ba10dc01f0aad 0x87e2a2821d8336))) (q (q (w 0x11c43dc851b0f5d 0x8861718197035a 0x88611089170f69 0x88611089a30ef5) (w 0x1afc3de805f04cd 0x2bc2c086830f56 0x11cc0b287b480bf 0x88e11086eb0072)) (q (w 0xf7a001c0650005 0x23da032c0e301fa 0x6144ce87b905de 0x3143b0891305ba) (w 0x89612289cc830b 0x2b2c22b84750535 0x8ac04f82250076 0x3ec07e80830462))))) (q (q (q (q (w 0x22c4563819b0382 0x297418682dd05f2 0xf7448981f50186 0x1ebc0c283c68077) (w 0xee489830d0076 0x7d401d806505f9 0xc34061891314ba 0x76c0e880828077)) (q (w 0x3ee111872880cb 0x61a07ec8a5030d 0x86439d41858682 0x86640583d50a36) (w 0x1ff406a84730df9 0x202c39e87e30432 0x145409e8b3a8433 0x3541ec873d0fc6))) (q (q (w 0x1cf43f1880b0432 0x2bc46f8042827b 0x5b60b680ee8433 0x1ae416282c70a19) (w 0x89625c82ea8447 0x19ea113c01b0289 0x55a114c2cb0592 0x8ba0abc6b30ec6)) (q (w 0x2c7c3d3422b8af6 0xafc16081388463 0x61209cc22701e6 0x5640774185842a) (w 0x8d6226876a8467 0x4460eb81110655 0x9440f88a6d14fd 0x5c08842399016)))) (q (q (q (w 0x61098000802f 0x1604346883910e1 0x44606286f90e72 0x84e43283d50071) (w 0x15e43fc823b8aee 0x1ec06286f90222 0x8fe2b1807a8223 0xdca0c2c35b0309)) (q (w 0xc140c381f5158e 0xbe20e5c1cb0576 0x70417c42418486 0x90e06286f88383) (w 0x66c17d424588ee 0x9141378428849f 0x84524829a848b 0x61c1f483eb07ce))) (q (q (w 0x1fe4437886513ba 0x91401c847308ee 0x8608880c50df2 0x1664534844114fd) (w 0x41c22380ee8223 0x1ee2083c3a10746 0x1ee4048802102b2 0x5ec53142458042)) (w 0x1e8c29883c084a7 0x1e2c01087b90372 0x245848a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,56629077139497),(1,66497856775236931906011164),(2,484593164627948668495037572253617276207110),(3,106115154387097),(4,102815276302364),(5,14631403653),(6,170436516552711),(7,13959954528),(8,139101173284892),(9,14631403667),(10,14631403683),(11,842270997523824668),(12,869294244153262124),(13,4362510361),(14,55529028558889),(15,1556591),(16,125356473090113),(17,100616656592982),(18,869296443176157224),(19,6752319071829623316532),(20,138553297174624),(21,103915996905512),(22,1139494272970956844),(23,118211594346655),(24,1581239),(25,1067478470778085576),(26,905319193217540233),(27,16978903068),(28,1638425),(29,864791745111728192),(30,837725059920863261),(33,11364032074464669016093),(35,16980074524),(36,68726255484964),(37,139100503080984),(38,125906363687014),(39,1031439775671165030),(40,434195),(41,64684320570949837614424209),(42,29015916919841163728584713),(45,125907571744870),(46,8449509606851800801382),(47,1135012663509033001),(50,12953575568),(51,828750302635253896),(52,11073413173),(53,6789163011584847650912),(54,58035376137028564436582444),(55,110513871790176),(56,12080840756),(57,531457195179876393),(58,1139463486578196505),(59,869295344537821337),(60,100616656592993),(61,1482780),(62,116011027570732),(63,1253404),(64,7084238822330750910504),(65,11678236816),(67,14020912673430140526628),(68,8449514115399230496870),(69,531480287809740841),(70,100062068129845),(71,106115556016156),(72,869299194305110197),(73,8043699249428670226477),(75,7919280164),(77,1139516821147558041),(78,14765138016),(81,963870937719316632),(82,1139523418283835436),(83,940931148534441470997924388870),(85,14831845404),(87,974901),(91,106113677393948),(92,1204252),(94,12147957788),(95,84121028927581),(99,810731505609375773),(100,1089564),(101,88520954478620),(103,76472454107820345577439277),(106,125907571646617),(107,564556274995850791849297125479),(108,9335047908976143106088),(110,120960708788377),(112,1135012670488444956),(116,14429905043),(117,855784546662424678),(118,12215287927),(119,1949886),(120,102816082649132),(122,1031434827734229094),(124,106115422937269),(125,864783494277496885),(126,103366442524841),(127,190),(128,13423091849),(129,990906279647191136),(131,7121298999747529736237),(133,2150123604822501335320604474130436),(134,125908175773859),(135,208915598762085),(136,1139536062667587629),(137,102814740275228),(138,121504357154844),(139,6778429485),(140,986391133604241540),(141,837756402512576541),(142,981871590588432413),(143,9298023808194400591901),(144,3911115109379162546180),(145,111229993817512311543562348),(146,10478313637151122890778),(147,1279143799670702109),(148,309520677117961823002120642610),(149,8389435445),(150,911196109353060855615106940969),(151,9298010295745848385565),(152,139102852317280),(153,1657456061760413769),(156,12013019161),(157,139103523274797),(158,9297717515585212448808),(159,139098422247448),(160,117658147291287),(162,12080021529),(165,120960910434400),(166,1441205211435032607),(168,13909299934725342003206),(170,8744788135111842758700),(171,6641390852226947670068),(172,12953575607),(173,14094540896),(174,237703832053155936910694285318),(175,106113677910044),(176,120957956784156),(178,14430052454),(179,106113677910112),(180,105563384447028),(181,106113677860892),(182,12752117862),(183,106113677795356),(184,88520417607708),(185,63),(187,10738204765),(188,106113677860960),(189,106113677795424),(190,1017934476763349170),(191,846779546229661740),(192,1072086601833347569394869575686),(193,58337607614451870141317223),(194,102816484417580),(195,1482914),(196,124258908151971),(198,139103590629472),(199,68727396409403),(200,68727396409412),(201,125359560679527),(202,124259512279221),(204,1044961021121700003),(205,12819325111),(206,202322891079728),(207,228711170146352),(210,4612140917728041345065),(211,109964048474176),(213,15973490875),(216,1581243),(217,106115489931417),(220,12953575611),(221,117660629868608),(222,106115557138476),(223,129757741736117),(224,828762948696924326),(226,968384432145899622),(227,125905155678252),(229,1044935731011985452),(230,92919806599212),(231,125905424130092),(232,12953575599),(233,68727396409397),(234,309515537596583263017933971481),(235,103916398542876),(236,1062975421308510252),(237,12953575583),(238,103),(239,16980336836),(240,120959232319584),(242,11806672847648659316761),(243,1441187618577834016),(244,238),(245,83017289097269),(246,990902432296378464),(247,92361661317144),(248,139101979770924),(249,37783285591831869718339590),(251,92919941062758),(253,1532087),(254,139101174472732),(255,139100905971740),(256,139100904849436),(257,139103590424620),(258,28522152016),(259,783718705347706983),(260,1139536613565079654),(262,1657385141381111849),(263,106114751537196),(264,138554371514413),(265,14429241369),(266,103916399665196),(268,837725059585220637),(269,202322891079760),(270,15973441719),(271,12550856815),(272,7084238831126843924521),(273,76169447903176944006430822),(274,11437949664495153897522),(275,12080128025),(276,842272098378350644),(277,35738289102880),(278,139100906020908),(279,64875548622880),(280,9297996782744185086015),(281,15973490871),(282,116012168413236),(283,139103052759068),(284,1026920229165105196),(285,14429380633),(286,139104127590444),(287,6678284340924525240326),(288,7010591510958326505517),(289,125356473090072),(290,68915819221046264144363565),(291,139100368404524),(292,1139536063003795501),(293,37783433323401100503883788),(294,454899299512557600),(295,842274297670418582),(296,139100905971756),(297,7121289990348244918368),(299,8707709976289287110700),(301,56631627259949),(302,114912455172192),(304,139101174472748),(311,14832853088),(312,139100771057708),(313,68727664902247),(315,139104127393836),(316,139103053766752),(317,130307497500716),(324,106114751733804),(334,106114751782956),(336,138554371571757),(337,7121285486197787639852),(358,981896881436541108),(362,563009333827641380),(363,3984960646211776692265),(366,12886253632),(372,434226),(374,106114751643692),(375,463926290916220973),(377,116010759135401),(378,435612606985325750195599801331971679977478),(379,14765654112),(383,120957017260113),(397,1441187617906696224),(399,14765260896),(400,106115557187628),(401,7121298999196162334761),(404,58337681405923516726059052),(410,4612217479471663783942),(412,9334881263146218364972),(415,125907840032812),(416,855787295844098092),(417,1139516818797723672),(419,684579032150540312),(422,55616823449457014810411052),(424,1139511323186765868),(428,1139536611148349484),(431,7084360440960562659373),(435,11437512782895236112425),(453,7084396500551558438976),(457,6641589058989466239028),(458,4612172441275964211226),(463,4612217498713587204125),(470,846777347407683628),(471,1860053724232704050),(473,108312768168068),(474,89070240825369),(475,14161297540),(476,124805442584708),(479,7084396502201631391808),(480,68726724976695),(482,990906280184062048),(483,855785096552456355),(485,119860458881048),(490,118210990497894),(491,14362935495),(492,15369789542),(493,131406874599526),(495,55617339971801877559967788),(496,842266049990410284),(497,7121298999747328417888),(504,100615515463704),(505,125906229436460),(507,113945870481963942320250886),(509,1765436344710070278),(516,1031432078149599276),(517,112710814679172),(519,120407396073604),(521,8620291507129364616734062768422916),(528,13758627936),(531,9298203974168252039213),(535,262470491963644309505084358662),(537,114912388489360),(544,130307430506541),(545,129757741654118),(547,131403519107230),(548,222855202038946936513196244996),(552,12148031512),(553,1031444174589943852),(554,14765744275),(556,124256760643716),(560,14631403672),(561,14021128846212858609732),(564,13221945523),(565,109962437861416),(577,99517815242776),(578,139101107355712),(579,9335083949869669720108),(582,1711436585126076507),(587,1072086601833347573243160272902),(590,262470491963644302907209203716),(592,7708107968794144530410048858595334),(595,851279839670779948),(596,292182865889313420883146276888),(597,113945870481970540329541638),(599,100617462030438),(600,562986241667588151),(605,68723033874473),(606,59380540940324),(607,963863239258193974),(610,120960708943974),(613,563017030409404452),(618,9298190436981426405421),(641,1044959371652808806),(642,70126036357782601903415398),(644,128108474212454),(645,125908175700070),(646,1134996176808067196),(647,128106594902118),(648,128108473950310),(653,125907571605606),(655,125908779868256),(658,563014831117393949),(680,16040444007),(681,1711436585126076445),(688,106114550341728),(689,4611983291740613484550),(691,138554371768539),(708,14499699355916580896826),(718,4612217479471663898679),(726,25300475940),(733,10738204753),(737,3514653),(746,3481969),(750,207264720265257),(755,855786745685557292),(756,3547421),(768,3726535061606871859208),(773,95668317397088),(775,88521357598816),(780,3383607),(781,3800484176835083935785),(782,11806353092076055748637),(787,900808995714924616),(791,2629750),(793,105563317608512),(802,1711436584387567645),(811,13208765064919026294882),(815,3449189),(818,3383655),(829,810737003167514676),(830,864780198695960640),(835,729666712316706840),(841,1396149973036736534),(843,1396215947962236935),(850,1026913082406707240),(864,1878069770868596777),(865,14765736140),(866,120409074065540),(870,13423018081),(909,9335119974268372779052),(921,119860459012136),(949,119860459110452),(953,3456863261245388522103767670001652303042691088),(959,100065759469622),(962,119860459126838),(989,92366963015705),(1025,563017031013466160),(1031,1135017615338291286),(1039,14362935393),(1047,68727664984172),(1048,208915598770235),(1051,208915598630941),(1052,3547457),(1053,20669980725),(1055,169328750534692),(1057,11400574282943886172201),(1061,124259512311955),(1062,3416445),(1063,4612122903329330618397),(1064,20670013493),(1065,563017030543646756),(1066,1387164214124494889),(1069,1387164214124494893),(1070,1387137825644060713),(1074,1761478),(1075,3547445),(1079,1761430),(1086,209461327560736),(1095,574473396463402181436228673572),(1096,833258850064269364),(1099,16980353120),(1107,3416421),(1109,106114751733918),(1112,828762948092846230),(1120,3080295),(1122,169328482099236),(1125,208915598639163),(1126,64875548508192),(1131,1139522868528611368),(1132,3691421732),(1135,2531446),(1148,108314177724548),(1151,208915598639155),(1153,169335864123445),(1154,68726255165485),(1158,1603340847884836900),(1159,968384433085423718),(1163,14429905049),(1167,1044961022799323269),(1168,15168364722),(1177,1697925785773776937),(1188,1062975417483559014),(1193,1062975421309206692),(1194,231453976010793),(1204,3080247),(1210,16980336794),(1214,7121298996998347890838),(1221,1711436584387452957),(1222,35738087776304),(1223,68727396466780),(1224,124826203092707527279206455),(1229,30240126902313),(1233,450613),(1234,68727396409436),(1236,14362787959),(1239,483381),(1243,14094229667),(1246,8412471985915394564120),(1248,118210789040281),(1257,3375222),(1262,14765711556),(1265,1657385143259996201),(1266,60755311598652749063069798),(1267,9335119980317432512564),(1274,13134568224772871004201),(1280,1441187618846269481),(1286,15237830327094399754299),(1290,1441205211435089949),(1294,106114550341785),(1301,9297992278594801811496),(1316,12215132311),(1321,1135009372893569078),(1325,7896030721796641939608),(1328,11437841578103627202582),(1331,16980476000),(1334,16980336828),(1336,1657385142790397997),(1338,14362771575),(1339,8449446546009173213228),(1345,529895163116881708804236935254),(1352,1441205211434917905),(1353,25568911410),(1358,14765670469),(1364,130307430383661),(1372,208922041360492),(1374,968374536876777616),(1375,175926222757905),(1377,531460493177757721),(1378,463926290513543213),(1379,828762948696850591),(1380,229256563884124),(1381,115461003173990),(1387,3080245),(1390,1711436584656314445),(1391,9335047916673933164724),(1396,208915598860396),(1398,208915598860389),(1401,124258908332215),(1402,138548666663009),(1408,16980082784),(1410,1387210952025743396),(1412,15369715909),(1421,1333121018059104294),(1422,14631403698),(1425,102266795630643),(1427,1441205211434917917),(1431,64875548483616),(1432,35737819258912),(1433,138552827412505),(1436,117660629598233),(1440,68727664902199),(1442,68727664984165),(1448,1711436585059000412),(1453,105563317526592),(1454,68726255165481),(1455,68727396466747)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1ee412283e3020d 0xa742b041078042 0x1582122c3a10746 0x95601087b903a2) (w 0xea412cc20f00c9 0x1ee4083824504aa 0x56404841078042 0x41e23b81068123)) (q (w 0x1fe212ac53104e5 0x6f412a84730426 0x41c19987a30b0e 0x892083c0210f72) (w 0x15ec2c086810c32 0x1e8c15b84730ff2 0x1e2c07f835b0372 0x843dc81070606))) (q (q (w 0xd2408841078486 0x843dc81071016 0x8408382388043 0x41e03280fe8043) (w 0x6ca088c27903c1 0x183c08d41b384c2 0x18bc59341e1863e 0x268c3b84225815e)) (q (w 0x108c08142398042 0x40e44b8a671552 0x8e611c81fb0f15 0x1dc411c89af0f45) (w 0x9641d140218042 0x90e0b986928473 0x15212ac3f715ad 0x85c2ac813504d6)))) (q (q (q (w 0x17fc33883971636 0x14d436081a50c52 0x8202ac28d0352 0xbfc2af413596ba) (w 0x24089867a834b 0x29d448b80ec8227 0x97e0ff859a84b3 0x832131c2950951)) (q (w 0x3c0f484390a8a 0x9961008b00841b 0x4d4133c07b0ec1 0x1fc37580750f7a) (w 0x2d7403d86e4826b 0xc064811284d3 0x5fc00b808302e2 0x512001c75f03ae))) (q (q (w 0x1fc134807b16ba 0x6c13140178042 0x1bf2041c0af035a 0x1ec3ba40c9827e) (w 0x99400b80830227 0x25a00bc021026a 0x99a041c0af035a 0x58204bc0170976)) (q (w 0x8dc0f480ff0502 0x85a04bc0970f7a 0x18a42ff831b01ee 0xa340d480550d82) (w 0x3de03d822680ab 0x8400b80550192 0x1cf200bc09700fe 0x1ec39140559602))))) (q (q (q (q (w 0x5c39486e10036 0x1afc12a401780fe 0x3ea04bc7610f56 0x299c29082d91086) (w 0x1d840d680970f7a 0x4d64d28020812f 0x8400b80c5012d 0x15e410987b482e3)) (q (w 0x1bac09a857703af 0x66c1a0413582e2 0x2741f384328427 0x1ed443289dd05ee) (w 0x5c409a848b16b6 0x27740f68032826b 0x31409f8b3910ca 0x4d43de8a67112e))) (q (q (w 0x25e0108017012e 0x4d60cd82410661 0x182c31685d50419 0x3fc1ad82810722) (w 0x5c604b829503d2 0x29a0f4c5dd0eb9 0x20e442683ab0d2e 0x1a0c0c885690c32)) (q (w 0x15ec5a086810d1a 0x29e29582e712d2 0x7b624a8533131d 0x15ec0a48365045d) (w 0x85e5ae8070841b 0x85e10b82270191 0x1e1a11bc21500d9 0x53c23988cd0476)))) (q (q (q (w 0x8405382950dce 0xfc40c786e8814f 0xa540a781d4831f 0xd04054868683ab) (w 0x22c10a80cd0bce 0x7541f8818f0336 0x1ba2053c021014e 0x2a637686e70962)) (q (w 0x2b42a883db0601 0x5fc1a083b50aea 0x854066807d0bce 0x63e15d819b043a) (w 0x5c401080a7042d 0x18b2053c017012e 0x104022803f0826 0xa340d48601072e))) (q (q (w 0x84064814f0a5a 0xe42bb880e807f 0xa540a788cd08e6 0x25c00b8217048e) (w 0x840b880a70192 0x25c0b880a7007e 0x1cac2b1403f802e 0x11c41cf40418d56)) (q (w 0x1272022c5790e56 0x6dc41b810f00a2 0x1a0c2d6884d0346 0x1cd2028c58103da) (w 0x1043928917008a 0x8401f8729002e 0x29406c859a8083 0x5cc24b40458056)))))) (q (q (q (q (q (w 0x1c8c05785810d1a 0x5c020873d008a 0xfc39486ab0e56 0x1eec5a240418042) (w 0x1c8c0c787270b0e 0xac03680210036 0x104370801b0e46 0xac02a803f0e52)) (q (w 0x104370801b0e46 0x1b82020c03f0e52 0x1a7c48b883903ca 0x1c942bc8aed0e6a) (w 0x1aac3958563066a 0x10401f8729002e 0xac09d40178042 0x5c39e81170e46))) (q (q (w 0x5e0208021007e 0x14201fc1f90381 0x4ac0104041815e 0x34c53040458ec2) (w 0x141a0857b0572 0x2ec1d6867d0ef6 0x20c43c984a7019a 0x1a0c30c88a7109a)) (q (w 0xb3c3d586bf0d02 0x23040eb40058a56 0x31437580050b02 0x1600b80450042) (w 0x11644b80b503c1 0x25d402280750dd5 0x99453382710e36 0x90a002c0050f7a)))) (q (q (q (w 0xabc42d860d0c32 0x1ed443780d10ec2 0x843bd8005018a 0x1ef202ac7af08e2) (w 0x2244002812b0206 0x2792036c021002e 0x30c33e8ac505ba 0x5a43bd82af016a)) (q (w 0x14010805500da 0xee00b803b002e 0x143de890504cd 0x59401940558042) (w 0x1e4c3b080cf05de 0x154533804704be 0x2ac01d80050042 0x1eac23c839e80ab))) (q (q (w 0x1bac01087bd0af6 0x1b602a803b0ef6 0xec37580331671 0x1d60368a67112e) (w 0x110403a88970295 0x1b6002806d14ce 0x93a03acb390dd5 0x8204bc1350282)) (q (w 0x29600287bd120a 0xc141df8097023d 0x5c05287610576 0x154036803b000a) (w 0x2960958760812f 0x19f408f819b078d 0x33415d8305077e 0x1ef404b80e9014a))))) (q (q (q (q (w 0x1b400280170042 0x52c019405580aa 0x225c533844100ea 0x1601d800500aa) (w 0xc4c06080b31505 0x25d2019c76d04a2 0x158a01dc131008a 0x1fc4d187630d66)) (q (w 0x6043464045800a 0x1dd403f805592d2 0x8402286d70fa2 0x74c0104045800a) (w 0x93c06f850c80db 0xf1c17a87a70586 0x219c24b8abf06b6 0x1b5c2c0868d1072))) (q (q (w 0x1e3c03f830d0fa2 0xe4c12c802100da 0x1400b80c5008a 0x268c11f86e4808b) (w 0x11437e86a30dda 0x264007406d800a 0x2af41a680570202 0x7d44588a5b158e)) (q (w 0xc1415d803f030e 0x45c02bc12b0dca 0x11437e806d0dce 0x3f203ac021002e) (w 0xf1c0c34097860a 0x1ec04b811f0336 0x15c03a86e5060a 0x11437e806d0dce)))) (q (q (q (w 0xa022c0170042 0x6c055807b02ae 0xeac1cf40038272 0xf7400180578322) (w 0xd7a001c57b0072 0x6c010800300f6 0x840018ac3000a 0xe2bd8005008a)) (q (w 0x8bc17381850461 0x1dd42bd807b029e 0x14022801b0006 0x6c001811280db) (w 0x1b45618005008a 0xe00280450af6 0x112036c07b00e1 0x26a203ac00501ee))) (q (q (w 0x15dc28781cb02ca 0x89c01c847900ae 0xa4443e8ae8814f 0x53c0538535165e) (w 0x114010801700ea 0x2540074075800a 0x2af40c383df0132 0x3cc051886f005e)) (q (w 0xbe09c803f05e6 0x64c1dc80ad0661 0x93c2ba80eb078e 0x1ec017811f0336) (w 0x28ac06682f3012e 0xc03a87750f1e 0x82c022801b0272 0x1c2001c005002e))))))) (q (q (q (q (q (q (w 0x45c3af898d0726 0x80402381ff0522 0x9c401d402f9602 0x51201dca6704ee) (w 0x91c01d813f005a 0x51c2ea81a4807f 0x15ec4b48b2f0d12 0x3141c940458522)) (q (w 0x11e08b8897008a 0x15dc26284af0f0d 0x53c2398b2f008a 0xfc023813f044e) (w 0x225c5338521005e 0x8400b80050006 0x1601887248007 0xc7a00bc0310f1d))) (q (q (w 0x242017c86f1492 0x122c0b0403f837a 0x160434181d11592 0x672022c52b0af6) (w 0x175402283a5050a 0x15ec2c0852b0d12 0x582022c08f016e 0x114010404783a2)) (q (w 0x4ac39140458006 0x24610c875e80eb 0x5e419185bb0abd 0x6e41908245062e) (w 0x21342ea88310122 0x160429586830d12 0xc01082e70af6 0x1160108075008a)))) (q (q (q (w 0x1ba42c3857b1689 0x8402281b10032 0x45402340458006 0x282023c00301fe) (w 0x97401a83c5024e 0x11c406d87e302ba 0x1a4c068886f0ffa 0x185430c85c306ce)) (q (w 0x10c17680850c1a 0x76c03281d10f4e 0x15ec1c7835b0372 0x643ba81790dae) (w 0xa418f40358192 0x11c01a80fe8053 0xc01080450e7a 0xd42bd808a806b))) (q (q (w 0x241439140438042 0x19404f800e808b 0xc4401583a30752 0x10c3708179008a) (w 0xae01a80030042 0x32400181790051 0x3b45a2402b8056 0x2d74018875c806b)) (q (w 0x7c40140198032 0x64010401f8b0e 0x4ac37240198006 0x8400c86e7007e) (w 0x25f200cc02b0006 0x38c03b8207058a 0x83c176829d0446 0x5e40ac830b074e))))) (q (q (q (q (w 0x1400c80c90f1e 0xd200cc02b0006 0x42c1ca403582b2 0x1344269806100c6) (w 0xa3c265824b0ad6 0x1adc3be8035017a 0x6e40ac877914a6 0x14d4015800306b6)) (q (w 0xd601080190352 0x14d414786c1033d 0x1400c8021006a 0x1ba2002c02b0006) (w 0xa3c37280f9003e 0x1b9c0ac85350976 0xc01080050dc2 0xac00b80190056))) (q (q (w 0x1bc01c40058006 0xc07f8065002f 0xc540294005800a 0xe840b384468033) (w 0x46c244401f8746 0xae137844d08aa 0x10e42ca82050d39 0x14ac04e800f0916)) (q (w 0xc032817b0042 0xd601e875e801f 0x1bf2007c00f01fd 0x1418a803d802e) (w 0x3fc0018065001e 0xf40f5806a807f 0x1941ad878f0eea 0xc002800f007e)))) (q (q (q (w 0x14062803c800b 0x3fc001800f00ca 0xb32002c0030062 0x2c02007c1110842) (w 0x3fc00280030732 0x83c09d8004807b 0x1940bd803d0752 0x7c077403f8006)) (q (w 0x7e01e8003007e 0xd2419b800f027d 0x564032839d002e 0x3fc0028003003e) (w 0x1602f87288007 0x1eac35f804102d1 0x3843de86eb0042 0x8341b18772801f))) (q (q (w 0x2a4441b88ff10aa 0x7a450a8b5103da 0x20e434086190926 0x1a0c426868d10ce) (w 0x5e03f80ed0b02 0x5c00fc0830dc9 0xf64878766802f 0x16043b3890f14e9)) (q (w 0x49201fc8c108ea 0x2b74143842f026e 0x20dc5a883971522 0x10e2498153142a) (w 0x20e42f4884d00fe 0x1acc01f868d0d06 0xc01080830ec6 0xc0108017003e)))))) (q (q (q (q (q (w 0x7e0628017801e 0x2a44b48933046d 0x3c010801f0dce 0x10c03d403f802e) (w 0x1a0c41c85e9109a 0x1a8c1f885810d1a 0x5c01f801f0dda 0x3e00780030042)) (q (w 0x6b42c0847502a1 0xc0108775015e 0x3c37e80c50dae 0xac45498830801f) (w 0x7e4d18724802f 0x1c8c057805100fd 0x8437086ab0e56 0x1b84062800f0e7a))) (q (q (w 0x11dc001400f801e 0x1baa007c00f007f 0x430d404380fe 0x121411682188003) (w 0x3c06280210ec2 0xc02021c0430dd6 0x39c4e0819b0cae 0xac433287b50f26)) (q (w 0xb5c32d846f055a 0x88426780af13ea 0x884000877b0a5a 0x1bac02180c50ec2) (w 0x1b92000c0210006 0xf40764043805a 0x233423a857714ea 0x89414a804582a6)))) (q (q (q (w 0x402180370006 0x26343744043801e 0x31402582370dce 0x3c0008043052a) (w 0x45c03f86e48087 0x1b92023c0210086 0x54c46680af008a 0x10c1468003008e)) (q (w 0x7fc09d40478002 0x11e00780470086 0x402381530499 0x11dc00180430042) (w 0x7c446b40018006 0xcac06181188087 0xb0c10981f10e66 0x219c17a8727045a))) (q (q (w 0x1a341ad82991072 0x160411788cd0e4a 0x1aac39580af00aa 0x11e00181530042) (w 0x11c028c0c50e45 0x1ca4370800f03de 0x45c028400f8002 0x4010800f0dc2)) (q (w 0x1ef2000c00308ee 0xfc37580c5014a 0x7143c0400f8042 0x15e42bd8023097e) (w 0x1fc24989a50aee 0x4cc10e404788ea 0x1b9c37485d50242 0x1a242c285830922))))) (q (q (q (q (w 0x26944d18017036e 0xb542c08191105e 0x1ba200bc52b015e 0x1b9a028c84d1062) (w 0x158c02b805387e2 0x5c372847500f6 0x8402386a30dda 0x5e00780030002)) (q (w 0x8e23780230119 0x1dd2023c07f0df9 0x1b5c0238055018a 0x1e3a023c6fd0fa2) (w 0x5c37e804700f2 0x3c00080030042 0xe2a007c00308ee 0x268c040401784a2))) (q (q (w 0x3c00b87610416 0xc23786eb0002 0x3a00bc00308ee 0x16241d74047806e) (w 0x1541fd8405080e 0xabc0068abf029a 0x1a0430c857b05ce 0x20e430e815303ce)) (q (w 0x1daa006c9690d1a 0xca02ac4a3018a 0x1d7c1f080dd08de 0x15434688390c3a) (w 0x7c42c5800d12d2 0x2a742714033818a 0x1dac2cf844d0a42 0x31401984cf00aa)))) (q (q (q (w 0x25a434188a703e2 0x1182006c58b001a 0x8400681f114da 0xc023800f0002) (w 0xd74115400d802e 0x34128822d006a 0x3c010804702a6 0xe4a006c0170006)) (q (w 0x120c19c40238046 0x8e07980230626 0xb6011802d00e1 0x8c01683510efd) (w 0x3c0008003001a 0x45c036400d802e 0x3e010800d00fe 0x5e373801b0eb9))) (q (q (w 0x11dc02283f101d9 0x54c08b8291165e 0x3c00680030042 0x1b9a016c0c50047) (w 0x47a019c04b1662 0x175404b8a71043e 0x154c2b1869d0dce 0x1bb435180330dfa)) (q (w 0x42968477005a 0x8c007800d02a6 0x5a2007c0030042 0x8e23b86eb04b6) (w 0x18cc01181c50375 0x3400080030042 0xc00781a7001e 0x35c0c581888003)))))))) (q (q (q (q (q (q (q (w 0xe9c1ad82f103c6 0x19ec06880e51156 0x1d7418a8067020a 0x5d4083400d800e) (w 0x1db422580c3001a 0x243432d846f0c32 0xadc2bb852d00b2 0x26c01a80070eba)) (q (w 0xc12d800100fe 0xa9c083400d8042 0x26dc05a867a801f 0x112c061800f01ae) (w 0x62007c001062a 0x1db200cc00702ea 0x340cb800f08de 0x36010800304b6))) (q (q (w 0x4a41ca81090891 0x6e401a82b71322 0x6840da80ff06b6 0x1a6c237865f121a) (w 0x343ba898b0d2a 0x133c35987630eba 0x14b4000807f000e 0x84001825b0aee)) (q (w 0x6a425e400d818a 0x84296825b0e46 0x1d9a006c0c5001a 0xc12d800f88ea) (w 0x360628021001a 0x84006825b00e1 0xb600082490047 0xe841d4816f00c9)))) (q (q (q (w 0x8e03d80228067 0x8c57a84931349 0x84016800d0006 0x64083400d8aee) (w 0x48c0d54019838a 0xb608b80208047 0x1c8c23a80190ecd 0x34000800300e2)) (q (w 0x743ae4019805a 0x19cc4f185450466 0x400c852d12aa 0x66062802d0042) (w 0x11bc23b81650de9 0xc00c801d8d9a 0x6c410c400d801a 0x840d980430033))) (q (q (w 0x29b40f8876b0022 0x31c006800104c2 0x7c4536800b0026 0x3400082610022) (w 0xc03f8af48023 0x268c3c740138022 0x1cf437e8007005b 0xfc00080110eea)) (q (w 0x6600c8774807f 0xfa021c1830545 0x8400880130032 0x3141a140118002) (w 0xc23b8001001a 0x6603283a28027 0xfe019816b0471 0x4c022c0c50df9))))) (q (q (q (q (w 0x4600184770022 0xfc01982890dc1 0x23c0114013811e 0x1a9441887270372) (w 0x1a0c344884d0baa 0x940b580af0b02 0x440068001062a 0x219c42883468047)) (q (w 0x1b9405785810d1a 0x4009800d0046 0x1aac0204013801a 0x8e18a80250e56) (w 0x1b9437686a30081 0x4c00080210046 0x2bc4d240238022 0x2192023c493004b))) (q (q (w 0x35c0f184fb079e 0x7142678853032e 0x11bc3b386650eda 0x161c32284750d2a) (w 0x1c8c00380ed0512 0xc000800d008e 0x95a003c0110042 0xcb40e6811d0ace)) (q (w 0x5fc07882290596 0xc841948a1d02c6 0xa2400380350372 0xc01080470e46) (w 0x442c5800d0002 0x1c01286e4800f 0x8400984930046 0xfa003c0110006)))) (q (q (q (w 0x6b40434013811e 0x6ac50e812c8047 0x19ea012c1b902da 0x86a01fc0b50186) (w 0x3c1ee81210876 0x118c24681af008f 0x6e4011852b0092 0x124c2928b51006a)) (q (w 0x229c42685d500fe 0x1a34341868910ce 0x418580ed0b02 0x1c01080030022) (w 0x219c41f83468047 0x2bc02085810d1a 0x1b9437686a3137a 0x44105800d0046))) (q (q (w 0xd1a011c0070042 0x1a34433883f0026 0x4e0d680af0b02 0x21340098493010d) (w 0x1604346868310ce 0xf2009c0af035a 0x9cc53a80ed08ea 0xd629585870a4a)) (q (w 0x12345a8804708c5 0x1a24453884d0baa 0x14ac07685810d06 0x10c2498049035e) (w 0xd43af81b90642 0x4c372807f0416 0xc01080070046 0x1e008800d0002)))))) (q (q (q (q (q (w 0x23c0ed82ed0065 0x57c17683a08027 0x4e04780130746 0x1e0018477000d) (w 0x15ec029402180f6 0x6e41a084508047 0x6f401185250dd2 0x440018021018a)) (q (w 0x11dc000800d000e 0xf5428240018006 0x1e23489dc8007 0xe2006c4e10001) (w 0x2008c00100b6 0x440a2402189aa 0xd621380008067 0xf6137844d02f9))) (q (q (w 0x428d81c7007d 0xf644a94041801e 0x71c22c40438002 0xf40aa81d90086) (w 0x232a023c00107b2 0x30c114875f02ee 0x1604341884d008e 0x106076804102f2)) (q (w 0x144401a81c3007d 0x175401240358002 0x16041e086890ebe 0x10401a87230a62) (w 0x1fa012c0ed0eba 0x943b085810956 0x1acc372875d01da 0x1f42ba40258066)))) (q (q (q (w 0xafc01e4035857a 0x1914290804308a2 0x1a0c426807b1062 0xfcc01a86e90b02) (w 0xfe000802307b2 0x14c41e081b10dd1 0xcc06286e7007e 0x1674374403f804a)) (q (w 0x8c37583d9006a 0x7cc37040418002 0x8c02080210087 0x8637586e70d46) (w 0x20e44268a010941 0x233434686830292 0x82011c2950b02 0x94019803f018a))) (q (q (w 0x8402287748043 0xc2402e40218066 0x2bca012c0010112 0xc40104033889a) (w 0x19ec19f876a807f 0x15d40aa844f03b2 0x41ec82c30066 0x1d7c011807e8083)) (q (w 0x1c8c35982590082 0x1d843ba8071004e 0x7ca011c021007e 0x9c391802304b2) (w 0x1dd401f876100e2 0x2011c0210d66 0x13c400040278786 0x11627580008083))))) (q (q (q (q (w 0x2023c5370001 0x724000404984f6 0x1560e1800080a7 0x202bc4ef0001) (w 0x279c0004059923e 0x17653b800080b7 0x202fc33f0001 0x223c00040619612)) (q (w 0x196229800080c7 0x2033c51b0001 0xf64000406b8a12 0x1be4a4800080db) (w 0x2038c5110001 0x147c00040758412 0x1e60df800080ef 0x203dc4430001))) (q (q (w 0x434000407d8a16 0x20e07a80008103 0x2042c4090001 0x80c000408783b2) (w 0x22e1ac80008113 0x2047c23d0001 0x121c0004091839e 0x25e06a8000812b)) (q (w 0x2026c04d0001 0x63400040998332 0x602780008137 0x2006c00d0279) (w 0x1ac04c8083076e 0x11840248040809f 0x13c01c408380c2 0x27603681948133)))) (q (q (q (w 0xfc435183350dd5 0x27402980830132 0x14e062818700da 0x31402780390df9) (w 0x84011803f00a6 0x8e03080568043 0x1b4037821100ad 0x7dc1d9403f80e2)) (q (w 0x16404280b90a06 0xbc18b83d700e2 0x19c03680ab0026 0x76c058811a8027) (w 0x9bc36280ff0912 0x164011844d007a 0x82017c06d00e2 0x954392404f9346))) (q (q (w 0x1dec35b8013005e 0x1c92009c2cf002e 0x13c009803f0976 0x2c12009c01d0042) (w 0x2bc0cb88df0362 0x4c03480170ef6 0x4e2c58021059e 0x4c37680670071)) (q (w 0x1a40088762802f 0x4c376877d002e 0x94422d859e8023 0x1d43614013811e) (w 0x2cca00bc89700ee 0x34105850507aa 0x1b41ee806b00ce 0x1bf401c80110dfa))))))) (q (q (q (q (q (q (w 0x4c04a40118022 0x1d8408d81fc8027 0x4e419281430162 0x16c01e80ff12ea) (w 0xe2017ca671602 0x4400e813f002e 0x104481805c8023 0x5e16388f90586)) (q (w 0xedc33d82c700f9 0x1b404780870026 0x17c11a8aca8073 0xe603680130072) (w 0x201ec1970081 0x17c00a400180f2 0x15d400ac44d076e 0x5e3468867002e))) (q (q (w 0x42027c0310021 0x13c07d8053809a 0x3ea027c0210036 0x1443414057809a) (w 0x1241e585810066 0x5c2c040518a42 0x2bc008806d010e 0x2bc008806d00a2)) (q (w 0x5e02786fd0042 0x9601284bb0dc1 0x9437580530085 0x13c37e86a3002e) (w 0x5e01080af0022 0x1d8c00d80310f55 0x5c37680110132 0x960238b1c802f)))) (q (q (q (w 0xbc53382bb032a 0x5c025801d00da 0xc402b401d8022 0x5c025801d0036) (w 0x1d8c01040118022 0x2fc0cb8062802f 0x44013806b00ce 0x5a00ec0170037)) (q (w 0x274a017c011018a 0x15ec3ca8587141a 0x5c3be87d1006a 0x165201ac06d0042) (w 0xba2021c521017e 0x9bc18f40479646 0x13e0d880468097 0xf84011884b0765))) (q (q (w 0x1c402c8091010a 0x18401e402380da 0x15d415686c505a2 0x240218087076e) (w 0x11aa004c01100da 0x2134004803d844a 0x1604346868310ce 0x13c0578023000a)) (q (w 0x1e64427807e800b 0x4423a808d0f5e 0xb3c027801d000a 0x30c2074005806a) (w 0x113442580810013 0x23640ad8784803b 0x1040328197076e 0x4400e808700c2))))) (q (q (q (q (w 0x2ae4361402380da 0x7401185210092 0x952011c01100da 0x8c02340418f2a) (w 0x142c08683109a 0xd40168035015e 0x8e03f8010800b 0x219c23a883b0f01)) (q (w 0x25c011898b0d3e 0x12ec23540358022 0x1401780350036 0xd60cb803e8037) (w 0x3610584750019 0xabc006885d0e79 0x15ec2c0868d10ce 0x6c3c787d10042))) (q (q (w 0xa84022400d800a 0x1b1416580610816 0xfc02a83b70aea 0x6e036807100b2) (w 0x86355872b0669 0xfe00d899b0e79 0x8605784bb0041 0x3ec010803f0f1d)) (q (w 0xbc002801b0362 0x4bc12980188037 0x440bc807f062a 0x14c45af87268033) (w 0xa401fc0af0976 0xb3c00c801102f2 0x3400d802f000a 0x6601a88c4801b)))) (q (q (q (w 0x1adc3be83350ef5 0x1405788df0032 0xbc016800d005e 0xb401080fa8033) (w 0x14017800d0032 0x21c024800a800b 0xb0c0198575002a 0x26bc3d3400d80da)) (q (w 0x1c9c35d8040802b 0x8c00b8015135e 0x13400880c5001a 0x7ec002400d800a) (w 0x1cf403987a6802b 0x13400a80af007e 0x16002800d005e 0x2c9c07d400d8112))) (q (q (w 0x16043468839003e 0x23c03d80ed001e 0x1b4009808b006e 0xdc008800d0076) (w 0xf401d4013800a 0x23c03d80370022 0xe400680570116 0x19a006c0050026)) (q (w 0xe036806b0006 0x19c03a81df0125 0x4e0068005004e 0x5623380e50235) (w 0xe00880970005 0x1fc05a801512e9 0x189a00ac44b003a 0xb24165801788ea)))))) (q (q (q (w 0x2b7c03089dc8033 0xc06189210032 0x44002806d002a 0x4a001c011018a) (w 0x207a009c011012e 0x42001c0130006 0x32a001c003018a 0x12c00e860f0056)) (q (w 0x4403680030136 0xb1c0044003800a 0x442268acb00fa 0x1b400389208013) (w 0x23340a98022800f 0x29d400780570522 0x340188013000e 0x2458e40078006))) (q (q (w 0x5a006c0050966 0x3416282c70016 0x2400980070966 0x2003c0050006) (w 0x1400482bb004a 0x4003809a8003 0x77400280030012 0x0)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h52 h56 h58 h60 h63 h64 h74 h106 h111 h117 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u10 := (R u74 Z440 74)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4147,(R u1 Z5 1),(R u1 Z5 1)⟩,Z958,(R u37 Z1879 37),Z3510⟩,⟨(R u71 Z330 71),(R u71 Z1175 71),(R u37 Z2285 37),Z3858⟩,⟨(R u74 Z583 74),(R Z1393 u123 123),Z2632,Z3960⟩,⟨(R u1 Z814 1),Z1590,(R (R u60 (R (R (R Z3074 u28 28) u52 52) u58 58) 60) u64 64),Z4038⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),Z1005,(R u101 Z1933 101),Z3591⟩,⟨Z386,Z1219,Z2359,Z3881⟩,⟨Z656,(R Z1470 u30 30),Z2753,Z3980⟩,⟨Z871,(R Z1654 u128 128),(R (R Z3210 u122 122) u128 128),Z4058⟩⟩,⟨⟨Z158,Z1060,Z2033,Z3665⟩,⟨(R u74 Z480 74),(R u121 Z1271 121),(R u44 Z2453 44),Z3910⟩,⟨(R u71 Z742 71),Z1535,(R (R Z2802 u117 117) u120 120),Z3999⟩,⟨Z892,Z1750,Z3335,Z4080⟩⟩,⟨⟨Z264,Z1129,(R u44 Z2179 44),Z3780⟩,⟨Z523,(R u74 Z1328 74),Z2541,Z3940⟩,⟨Z788,Z1556,(R u57 Z2919 57),Z4019⟩,⟨Z916,(R u44 Z1827 44),Z3445,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4153,(R u65 Z22 65),(R u65 Z22 65)⟩,Z969,(R u37 (R Z1888 u5 5) 37),Z3524⟩,⟨(R u7 Z339 7),(R u56 Z1189 56),(R (R Z2325 u111 111) u125 125),Z3862⟩,⟨Z605,Z1425,(R Z2644 u123 123),Z3964⟩,⟨(R u65 Z845 65),Z1597,(R Z3129 u63 63),Z4043⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z1014,(R u101 Z1939 101),Z3615⟩,⟨(R u74 (R u65 Z418 65) 74),(R Z1231 u120 120),(R u106 Z2367 106),Z3898⟩,⟨(R u74 Z685 74),(R Z1495 u125 125),Z2762,Z3984⟩,⟨Z877,(R Z1658 u128 128),(R (R (R Z3262 u111 111) u123 123) u128 128),(R Z4064 u63 63)⟩⟩,⟨⟨Z164,(R Z1098 u30 30),(R Z2086 u42 42),Z3690⟩,⟨(R u106 (R u74 Z484 74) 106),(R u121 Z1279 121),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3920⟩,⟨Z761,Z1539,(R u56 Z2813 56),Z4003⟩,⟨Z899,(R u106 Z1755 106),Z3353,Z4089⟩⟩,⟨⟨(R Z298 u69 69),(R u7 Z1146 7),(R (R Z2220 u108 108) u123 123),Z3820⟩,⟨Z535,(R Z1363 u28 28),(R (R Z2567 u52 52) u58 58),Z3944⟩,⟨Z795,Z1565,(R u57 Z2925 57),Z4023⟩,⟨Z926,Z1847,Z3458,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4161 u63 63),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z992 u28 28) u52 52),(R (R u101 (R Z1904 u69 69) 101) u117 117),Z3566⟩,⟨(R u71 Z361 71),(R u56 Z1197 56),Z2343,Z3867⟩,⟨Z628,Z1432,Z2677,Z3968⟩,⟨(R u65 Z853 65),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4049 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1020,(R u37 (R u7 Z1974 7) 37),Z3620⟩,⟨(R u65 Z430 65),(R u57 Z1242 57),Z2371,Z3902⟩,⟨(R u7 Z707 7),(R Z1499 u125 125),(R u56 Z2768 56),Z3988⟩,⟨Z881,(R u37 (R u1 Z1678 1) 37),Z3321,Z4068⟩⟩,⟨⟨Z183,Z1115,(R u121 Z2102 121),Z3745⟩,⟨Z493,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u57 Z2493 57),Z3926⟩,⟨Z772,Z1544,(R (R Z2855 u117 117) u120 120),Z4007⟩,⟨Z904,Z1773,Z3385,Z4099⟩⟩,⟨⟨(R u7 Z315 7),(R u71 Z1161 71),(R u60 (R u44 Z2231 44) 60),Z3827⟩,⟨Z545,Z1367,(R Z2592 u122 122),Z3948⟩,⟨Z799,Z1581,(R u121 Z2943 121),Z4028⟩,⟨Z943,(R Z1866 u108 108),Z3488,Z4129⟩⟩⟩,⟨⟨⟨Z35,Z999,(R u37 Z1910 37),Z3572⟩,⟨(R u71 Z367 71),(R u56 Z1202 56),(R Z2354 u42 42),Z3875⟩,⟨Z644,(R Z1445 u124 124),(R (R Z2695 u120 120) u124 124),Z3974⟩,⟨Z865,Z1633,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4053⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1046 u5 5),Z2011,Z3644⟩,⟨(R u106 (R u74 Z473 74) 106),(R u57 Z1251 57),Z2375,Z3906⟩,⟨(R u7 Z722 7),Z1531,Z2797,Z3993⟩,⟨Z885,(R u101 (R u65 Z1704 65) 101),Z3327,Z4073⟩⟩,⟨⟨Z187,Z1125,(R u106 (R u74 Z2152 74) 106),Z3769⟩,⟨Z509,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R u121 Z2516 121),Z3936⟩,⟨Z778,Z1551,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4015⟩,⟨Z909,Z1814,Z3424,Z4103⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1169 71),(R u60 (R u44 Z2243 44) 60),Z3833⟩,⟨(R (R Z567 u10 10) u28 28),(R Z1389 u123 123),(R Z2616 u52 52),Z3954⟩,⟨Z803,Z1585,(R u60 (R u57 Z3002 57) 60),Z4034⟩,⟨Z948,(R Z1870 u108 108),Z3500,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4148,(R u1 Z15 1),(R u1 Z15 1)⟩,Z961,(R u37 Z1880 37),Z3512⟩,⟨(R u71 (R Z333 u69 69) 71),Z1177,(R u37 Z2294 37),Z3859⟩,⟨(R u74 Z584 74),Z1421,Z2633,Z3961⟩,⟨(R u1 Z821 1),Z1592,(R u57 Z3110 57),Z4039⟩⟩,⟨⟨(R u65 Z64 65),Z1008,(R u101 Z1934 101),Z3593⟩,⟨Z387,Z1220,(R u106 Z2361 106),Z3895⟩,⟨(R (R Z673 u10 10) u30 30),(R Z1472 u30 30),(R u56 Z2755 56),Z3981⟩,⟨Z873,(R Z1655 u128 128),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),Z4059⟩⟩,⟨⟨Z160,(R (R Z1072 u69 69) u117 117),Z2048,Z3666⟩,⟨(R u106 (R u74 Z481 74) 106),(R u121 Z1274 121),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3914⟩,⟨(R u71 Z745 71),Z1536,(R (R Z2803 u117 117) u120 120),Z4000⟩,⟨Z894,(R u106 Z1752 106),Z3337,Z4083⟩⟩,⟨⟨Z267,(R u7 Z1135 7),Z2185,Z3783⟩,⟨Z525,(R u74 Z1331 74),(R (R Z2562 u52 52) u58 58),Z3941⟩,⟨Z790,Z1558,(R u57 Z2920 57),Z4020⟩,⟨Z917,Z1831,Z3449,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4156,(R u65 Z23 65),(R u65 Z23 65)⟩,Z970,(R u101 Z1890 101),Z3531⟩,⟨(R u7 Z340 7),(R u56 Z1191 56),Z2329,Z3863⟩,⟨Z609,Z1426,(R Z2645 u123 123),Z3965⟩,⟨(R u65 Z847 65),Z1598,Z3158,Z4044⟩⟩,⟨⟨(R u65 Z71 65),Z1017,Z1957,Z3616⟩,⟨(R u74 (R u65 Z421 65) 74),(R Z1232 u120 120),(R u106 Z2368 106),Z3899⟩,⟨(R u74 Z689 74),(R Z1496 u125 125),(R u56 Z2764 56),Z3985⟩,⟨Z878,(R u37 (R u1 Z1666 1) 37),(R (R (R Z3263 u111 111) u123 123) u125 125),Z4065⟩⟩,⟨⟨Z179,(R Z1102 u30 30),(R u121 (R u106 Z2093 106) 121),Z3691⟩,⟨(R u106 (R u74 Z485 74) 106),(R u121 Z1280 121),(R (R Z2487 u108 108) u128 128),Z3923⟩,⟨Z764,Z1540,(R Z2832 u63 63),Z4004⟩,⟨Z901,(R u106 Z1758 106),Z3359,Z4090⟩⟩,⟨⟨(R u7 Z304 7),(R u7 Z1148 7),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3823⟩,⟨Z538,(R Z1364 u28 28),(R Z2588 u122 122),Z3945⟩,⟨Z796,(R Z1577 u63 63),(R u57 Z2927 57),Z4024⟩,⟨Z932,Z1848,Z3469,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4167 u63 63),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z994 u28 28) u52 52),(R u37 Z1906 37),Z3568⟩,⟨(R u71 Z364 71),Z1199,Z2345,Z3868⟩,⟨Z631,Z1434,Z2683,Z3970⟩,⟨(R u65 Z856 65),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z3183 u30 30) u58 58),Z4050⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1021,(R u101 (R u71 Z1988 71) 101),Z3632⟩,⟨(R u74 Z469 74),(R u57 Z1244 57),(R u106 Z2372 106),Z3903⟩,⟨(R u7 Z710 7),Z1527,Z2770,Z3989⟩,⟨Z882,(R u101 (R u65 Z1692 65) 101),Z3322,Z4069⟩⟩,⟨⟨Z184,Z1117,(R u121 Z2106 121),Z3746⟩,⟨Z496,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R u57 Z2497 57),Z3927⟩,⟨Z774,Z1545,(R (R Z2856 u117 117) u120 120),Z4009⟩,⟨Z905,Z1787,Z3386,Z4100⟩⟩,⟨⟨(R u7 Z316 7),(R u71 Z1163 71),(R u60 (R u44 Z2233 44) 60),Z3828⟩,⟨Z546,Z1378,(R Z2593 u122 122),Z3949⟩,⟨Z800,Z1582,(R u121 Z2944 121),Z4029⟩,⟨Z944,Z1867,Z3491,(R Z4130 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1000,(R u37 Z1911 37),Z3574⟩,⟨(R u71 Z368 71),Z1209,(R Z2355 u42 42),Z3876⟩,⟨(R Z646 u69 69),(R Z1446 u124 124),(R (R Z2698 u120 120) u124 124),Z3975⟩,⟨Z866,Z1634,(R (R (R Z3207 u122 122) u125 125) u128 128),Z4054⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1050,(R u56 Z2025 56),Z3645⟩,⟨(R u106 (R u74 Z476 74) 106),(R u121 Z1265 121),Z2435,Z3907⟩,⟨(R u71 Z733 71),Z1532,Z2798,Z3994⟩,⟨Z887,Z1712,Z3328,Z4074⟩⟩,⟨⟨Z188,Z1126,(R u106 (R u74 Z2161 74) 106),Z3775⟩,⟨Z512,(R u74 Z1317 74),(R u121 Z2523 121),(R Z3937 u63 63)⟩,⟨Z780,Z1553,(R (R u56 Z2883 56) u64 64),(R Z4016 u63 63)⟩,⟨Z910,Z1817,Z3427,Z4106⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1171 71),Z2276,Z3835⟩,⟨(R u74 Z573 74),(R Z1390 u123 123),(R Z2618 u52 52),Z3955⟩,⟨Z804,Z1586,(R u60 (R u57 Z3003 57) 60),Z4035⟩,⟨Z950,(R u37 Z1873 37),Z3501,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4151,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z964,(R u37 Z1882 37),Z3515⟩,⟨Z334,Z1182,(R u101 Z2311 101),Z3860⟩,⟨(R Z597 u108 108),Z1422,(R Z2641 u123 123),Z3962⟩,⟨(R u65 Z840 65),Z1594,(R u57 Z3111 57),Z4040⟩⟩,⟨⟨(R u65 Z68 65),Z1009,(R u101 Z1936 101),Z3610⟩,⟨(R u1 Z398 1),Z1222,(R u106 Z2362 106),Z3896⟩,⟨(R (R Z675 u10 10) u30 30),Z1474,Z2758,Z3982⟩,⟨Z875,(R Z1656 u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4060⟩⟩,⟨⟨Z161,(R (R Z1073 u69 69) u117 117),Z2055,Z3670⟩,⟨(R u106 (R u74 Z482 74) 106),(R u121 Z1276 121),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3916⟩,⟨(R u71 Z748 71),Z1537,Z2806,Z4001⟩,⟨Z895,(R u106 Z1753 106),Z3339,Z4087⟩⟩,⟨⟨Z287,(R u7 Z1139 7),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3784⟩,⟨Z526,(R Z1336 u122 122),(R (R Z2563 u52 52) u58 58),Z3942⟩,⟨Z791,Z1559,(R u57 Z2922 57),Z4021⟩,⟨Z919,(R u44 Z1836 44),Z3452,(R Z4113 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4157 u63 63),(R u65 Z25 65),(R u65 Z25 65)⟩,Z971,(R u101 Z1891 101),Z3563⟩,⟨(R u7 Z341 7),Z1193,Z2332,Z3864⟩,⟨(R Z621 u5 5),Z1428,(R Z2646 u123 123),Z3966⟩,⟨(R u65 Z849 65),Z1603,(R (R Z3179 u58 58) u64 64),Z4045⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1018,(R u37 (R u7 Z1962 7) 37),Z3617⟩,⟨(R u65 Z424 65),Z1235,Z2369,Z3900⟩,⟨(R u74 Z690 74),(R Z1497 u125 125),(R u56 Z2766 56),Z3986⟩,⟨Z879,(R u37 (R u1 Z1672 1) 37),Z3317,Z4066⟩⟩,⟨⟨Z181,Z1106,(R u121 (R u106 Z2096 106) 121),Z3696⟩,⟨(R u106 (R u74 Z486 74) 106),Z1282,Z2488,Z3924⟩,⟨Z768,Z1541,Z2850,Z4005⟩,⟨Z902,Z1761,Z3382,Z4091⟩⟩,⟨⟨(R u7 Z305 7),(R u7 Z1149 7),(R (R Z2222 u111 111) u123 123),Z3824⟩,⟨Z540,(R Z1365 u28 28),(R Z2589 u122 122),Z3946⟩,⟨Z797,(R Z1579 u63 63),(R (R u57 Z2929 57) u58 58),Z4026⟩,⟨Z935,Z1856,Z3471,Z4122⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z995 u28 28) u52 52),(R u37 Z1907 37),Z3569⟩,⟨(R u71 Z365 71),(R u56 Z1200 56),Z2349,Z3873⟩,⟨Z635,Z1437,Z2689,Z3972⟩,⟨Z859,(R (R Z1631 u28 28) u64 64),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4051⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1022,(R u101 (R u71 Z1997 71) 101),Z3633⟩,⟨(R u106 (R u74 Z470 74) 106),(R u57 Z1245 57),(R u106 Z2373 106),Z3904⟩,⟨(R u7 Z713 7),Z1528,Z2771,Z3991⟩,⟨Z883,(R u101 (R u65 Z1698 65) 101),Z3324,Z4071⟩⟩,⟨⟨Z185,Z1123,(R u121 Z2109 121),Z3756⟩,⟨Z499,(R (R (R Z1312 u10 10) u28 28) u58 58),(R u57 Z2503 57),Z3928⟩,⟨Z775,Z1546,(R u56 Z2863 56),Z4010⟩,⟨Z906,Z1799,Z3388,(R Z4101 u63 63)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1165 71),(R u60 (R u44 Z2240 44) 60),Z3829⟩,⟨Z551,Z1384,Z2594,Z3952⟩,⟨Z801,Z1583,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4032⟩,⟨Z945,(R Z1868 u108 108),Z3495,(R Z4131 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1002,(R u37 Z1913 37),Z3579⟩,⟨(R u71 Z369 71),Z1210,(R u106 Z2356 106),Z3877⟩,⟨(R Z647 u69 69),Z1447,(R u37 Z2703 37),Z3978⟩,⟨Z868,Z1635,(R (R Z3208 u125 125) u128 128),Z4055⟩⟩,⟨⟨Z141,Z1051,(R u56 Z2028 56),Z3651⟩,⟨(R u74 Z478 74),(R u121 Z1268 121),(R u44 Z2446 44),Z3908⟩,⟨(R u71 Z736 71),Z1533,Z2799,Z3997⟩,⟨Z889,(R Z1734 u42 42),Z3331,Z4077⟩⟩,⟨⟨Z189,Z1127,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3776⟩,⟨Z515,(R u74 Z1322 74),(R u121 Z2529 121),(R Z3938 u63 63)⟩,⟨Z783,Z1554,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4017⟩,⟨Z911,Z1818,Z3437,Z4107⟩⟩,⟨⟨(R u71 Z327 71),(R u71 Z1172 71),(R u37 Z2281 37),Z3837⟩,⟨(R u74 Z574 74),(R Z1391 u123 123),(R Z2619 u52 52),Z3958⟩,⟨Z805,Z1588,(R u57 Z3014 57),Z4036⟩,⟨Z952,(R u37 Z1875 37),Z3506,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4152 u63 63),(R u65 Z19 65),(R u65 Z19 65)⟩,Z966,(R u37 Z1883 37),Z3521⟩,⟨(R u7 Z337 7),Z1187,(R u101 Z2320 101),Z3861⟩,⟨Z599,Z1423,(R Z2642 u123 123),Z3963⟩,⟨(R u65 Z843 65),Z1595,(R u57 Z3112 57),Z4042⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),Z1012,(R u101 Z1937 101),Z3613⟩,⟨(R u74 (R u65 Z415 65) 74),Z1225,(R u106 Z2366 106),Z3897⟩,⟨(R (R Z678 u10 10) u30 30),Z1475,Z2760,Z3983⟩,⟨Z876,(R Z1657 u128 128),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),Z4063⟩⟩,⟨⟨Z163,Z1076,(R Z2060 u120 120),Z3689⟩,⟨(R u74 Z483 74),(R u121 Z1277 121),(R (R Z2485 u111 111) u128 128),Z3919⟩,⟨Z758,Z1538,(R u56 Z2807 56),Z4002⟩,⟨Z897,Z1754,Z3352,Z4088⟩⟩,⟨⟨Z293,(R u7 Z1143 7),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3818⟩,⟨Z529,Z1341,(R (R Z2565 u52 52) u58 58),Z3943⟩,⟨Z794,Z1564,(R u57 Z2923 57),Z4022⟩,⟨Z922,Z1845,Z3456,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4160,(R u65 Z26 65),(R u65 Z26 65)⟩,Z982,(R u101 Z1898 101),Z3564⟩,⟨(R u7 Z343 7),(R u56 Z1195 56),Z2339,Z3866⟩,⟨(R Z625 u5 5),Z1431,Z2676,Z3967⟩,⟨(R u65 Z851 65),Z1606,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4048⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1019,(R u37 (R u7 Z1971 7) 37),Z3619⟩,⟨(R u65 Z427 65),(R u57 Z1239 57),Z2370,Z3901⟩,⟨Z702,(R Z1498 u125 125),(R u56 Z2767 56),Z3987⟩,⟨Z880,(R u37 (R u1 Z1677 1) 37),Z3319,Z4067⟩⟩,⟨⟨Z182,Z1107,(R u121 (R u106 Z2100 106) 121),Z3706⟩,⟨(R u74 Z487 74),Z1288,(R u57 Z2490 57),Z3925⟩,⟨Z770,Z1542,(R (R Z2853 u117 117) u120 120),Z4006⟩,⟨Z903,Z1765,Z3384,Z4092⟩⟩,⟨⟨(R u7 Z306 7),(R u71 Z1158 71),(R u60 (R u44 Z2229 44) 60),Z3825⟩,⟨Z541,(R Z1366 u28 28),(R Z2591 u122 122),Z3947⟩,⟨Z798,Z1580,(R u121 Z2942 121),Z4027⟩,⟨Z938,(R Z1865 u108 108),Z3472,Z4128⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z996 u28 28) u52 52),(R u37 Z1908 37),Z3570⟩,⟨(R u71 Z366 71),(R u56 Z1201 56),(R Z2351 u42 42),Z3874⟩,⟨Z641,(R Z1444 u124 124),(R (R Z2694 u120 120) u124 124),Z3973⟩,⟨Z864,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4052⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1023,(R u101 (R u71 Z2000 71) 101),Z3635⟩,⟨(R u74 Z472 74),(R u57 Z1248 57),(R u106 Z2374 106),Z3905⟩,⟨(R u7 Z719 7),Z1530,Z2796,Z3992⟩,⟨Z884,(R u101 (R u65 Z1703 65) 101),Z3325,Z4072⟩⟩,⟨⟨Z186,Z1124,(R u106 (R u74 Z2150 74) 106),Z3763⟩,⟨Z503,(R (R (R Z1313 u10 10) u30 30) u58 58),Z2511,Z3935⟩,⟨Z777,Z1550,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4011⟩,⟨Z908,Z1813,Z3390,(R Z4102 u63 63)⟩⟩,⟨⟨(R u71 Z319 71),(R u71 Z1167 71),(R u60 (R u44 Z2242 44) 60),Z3830⟩,⟨(R u44 Z564 44),Z1388,(R Z2615 u52 52),Z3953⟩,⟨Z802,Z1584,(R u60 (R u57 Z3001 57) 60),(R Z4033 u63 63)⟩,⟨Z947,(R Z1869 u108 108),Z3496,Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1003,(R u101 Z1932 101),Z3589⟩,⟨(R u71 Z370 71),Z1213,Z2358,Z3879⟩,⟨Z652,(R Z1469 u30 30),(R u37 Z2710 37),(R Z3979 u63 63)⟩,⟨Z869,Z1653,(R (R Z3209 u122 122) u125 125),Z4057⟩⟩,⟨⟨Z155,Z1054,(R u56 Z2031 56),Z3663⟩,⟨(R u106 (R u74 Z479 74) 106),(R u121 Z1270 121),Z2450,Z3909⟩,⟨(R u71 Z739 71),Z1534,(R (R Z2800 u117 117) u120 120),(R Z3998 u63 63)⟩,⟨Z891,(R u106 Z1749 106),Z3333,(R Z4078 u63 63)⟩⟩,⟨⟨Z247,Z1128,Z2170,Z3778⟩,⟨Z522,(R u74 Z1326 74),(R Z2537 u117 117),Z3939⟩,⟨Z787,Z1555,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4018⟩,⟨Z912,Z1825,Z3439,Z4108⟩⟩,⟨⟨(R u71 Z328 71),(R u71 Z1174 71),(R u37 Z2284 37),Z3854⟩,⟨Z577,(R Z1392 u123 123),Z2621,(R Z3959 u63 63)⟩,⟨Z811,Z1589,(R u57 Z3015 57),Z4037⟩,⟨Z954,(R u37 Z1876 37),Z3509,(R Z4146 u63 63)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
