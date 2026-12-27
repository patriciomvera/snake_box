import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2313460 : Store4 := (node (node (node (node (node (lf 286739) (lf 14564335817) (lf 141304358772929) (lf 286739)) (node (lf 7895918115861830975622) (lf 6241869851) (lf 1695900) (lf 7895918115861830975622)) (node (lf 12282355879) (lf 59380406698020) (lf 117661166649416) (lf 12282355879)) (node (lf 1107989974220161174) (lf 2007251) (lf 1107989974220161174) (lf 1107989974220161174))) (node (node (lf 1613957) (lf 13758931085) (lf 3342667) (lf 1613957)) (node (lf 14832378013) (lf 123709890977949) (lf 139649520484396) (lf 14832378013)) (node (lf 1053937981860438178) (lf 7449976939) (lf 138552693194836) (lf 1053937981860438178)) (node (lf 8389107757) (lf 17114783975) (lf 8389107757) (lf 8389107757))) (node (node (lf 9961593105864873607174) (lf 5839167571) (lf 1695879) (lf 9961593105864873607174)) (node (lf 123708011454623) (lf 69825498701911) (lf 13087752250) (lf 123708011454623)) (node (lf 12819243183) (lf 132507057823949) (lf 139653412798566) (lf 12819243183)) (node (lf 140200551866527) (lf 17114816731) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 10403111059) (lf 47834259308566) (lf 13423018056) (lf 10403111059)) (node (lf 15235063971) (lf 123709890961617) (lf 15436611686) (lf 15235063971)) (node (lf 16174817457) (lf 132507192107217) (lf 16174817457) (lf 16174817457)) (node (lf 811075) (lf 1139548161054703836) (lf 811075) (lf 811075)))) (node (node (node (lf 1335429) (lf 1794253) (lf 141303419248833) (lf 1335429)) (node (lf 972865490711134344) (lf 14967070931) (lf 1966236) (lf 972865490711134344)) (node (lf 1368229) (lf 9003074083391570215076) (lf 14362992726) (lf 1368229)) (node (lf 4501284810151336230954) (lf 2023635) (lf 4501284810151336230954) (lf 4501284810151336230954))) (node (node (lf 1630343) (lf 647239) (lf 3309935) (lf 1630343)) (node (lf 12819112095) (lf 139103322218709) (lf 1597622) (lf 12819112095)) (node (lf 97318390292621) (lf 15906726059) (lf 16107880534) (lf 97318390292621)) (node (lf 106115691405487) (lf 16577650871) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 1302663) (lf 14430150867) (lf 15301927012) (lf 1302663)) (node (lf 106113677893777) (lf 140202833862871) (lf 125356808634426) (lf 106113677893777)) (node (lf 16040583343) (lf 139104127590605) (lf 16040583343) (lf 16040583343)) (node (lf 9371810785588751483038) (lf 9372081034554964132026) (lf 9371810785588751483038) (lf 9371810785588751483038))) (node (node (lf 10537345157) (lf 9076770979996205891734) (lf 15033630816) (lf 10537345157)) (node (lf 6778298403) (lf 123709622460577) (lf 13423370312) (lf 6778298403)) (node (lf 12550856883) (lf 132507057660081) (lf 12550856883) (lf 12550856883)) (node (lf 1859779) (lf 69827176546366) (lf 1859779) (lf 1859779)))) (node (node (node (lf 1335443) (lf 1794243) (lf 3285391) (lf 1335443)) (node (lf 120407060603027) (lf 1810525) (lf 102266124582956) (lf 120407060603027)) (node (lf 1450149) (lf 56631426072614) (lf 15436734566) (lf 1450149)) (node (lf 855786745484361882) (lf 2056371) (lf 855786745484361882) (lf 855786745484361882))) (node (node (lf 110511187435657) (lf 1827023) (lf 1491079) (lf 110511187435657)) (node (lf 12819095703) (lf 139103053717709) (lf 15033876576) (lf 12819095703)) (node (lf 792728653582860428) (lf 1941613) (lf 16107962464) (lf 792728653582860428)) (node (lf 106115691372703) (lf 8389615707) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 11879587985) (lf 50583239802948) (lf 16912539772) (lf 11879587985)) (node (lf 123705863905425) (lf 9371954918371161129118) (lf 1597632) (lf 123705863905425)) (node (lf 16174686383) (lf 1957999) (lf 16174686383) (lf 16174686383)) (node (lf 106115624206496) (lf 68727664771132) (lf 106115624206496) (lf 106115624206496))) (node (node (lf 116558702723204) (lf 123709622509721) (lf 16912679036) (lf 116558702723204)) (node (lf 15369281699) (lf 9445746397715736690848) (lf 15033983072) (lf 15369281699)) (node (lf 12550824083) (lf 1007715) (lf 12550824083) (lf 12550824083)) (node (lf 125908377182341) (lf 9445881521099733975230) (lf 125908377182341) (lf 125908377182341)))) (node (node (node (lf 1122437) (lf 7315628109) (lf 3326251) (lf 1122437)) (node (lf 981886983952621714) (lf 68725987057741) (lf 117659287601196) (lf 981886983952621714)) (node (lf 10994736874783114616866) (lf 1974501) (lf 17047347326) (lf 10994736874783114616866)) (node (lf 1126002723126591642) (lf 16980549861) (lf 1126002723126591642) (lf 1126002723126591642))) (node (node (lf 95118293049477) (lf 132506252353737) (lf 1105987) (lf 95118293049477)) (node (lf 88521357631641) (lf 9298167940976811344028) (lf 16912924796) (lf 88521357631641)) (node (lf 1062944631225090188) (lf 139104396091627) (lf 138553766936676) (lf 1062944631225090188)) (node (lf 105015911309487) (lf 16980599019) (lf 105015911309487) (lf 105015911309487))) (node (node (lf 1237139) (lf 16443482325) (lf 1491096) (lf 1237139)) (node (lf 2885984291) (lf 53332622835744) (lf 14228652116) (lf 2885984291)) (node (lf 16174686381) (lf 140203907735783) (lf 16174686381) (lf 16174686381)) (node (lf 1153027620231053472) (lf 9445872513900345131228) (lf 1153027620231053472) (lf 1153027620231053472))) (node (node (lf 118209782161559) (lf 123709622395033) (lf 12483526714) (lf 118209782161559)) (node (lf 15369281669) (lf 8634112179769926238370) (lf 16912449603) (lf 15369281669)) (node (lf 105015642742935) (lf 67076786634802) (lf 105015642742935) (lf 105015642742935)) (node (lf 8486430125394151096454) (lf 141304359002337) (lf 8486430125394151096454) (lf 8486430125394151096454))))) (node (node (node (node (lf 9518817198302440767492) (lf 12175328519692063703106) (lf 141304224686305) (lf 9518817198302440767492)) (node (lf 10805780631) (lf 14967087323) (lf 14362574934) (lf 10805780631)) (node (lf 15503646887) (lf 55531914428452) (lf 138551887888456) (lf 15503646887)) (node (lf 1107986125593821334) (lf 2007219) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 1122439) (lf 15906611405) (lf 3277139) (lf 1122439)) (node (lf 14832345229) (lf 139103053766869) (lf 12483739706) (lf 14832345229)) (node (lf 1053944579064422562) (lf 7315742763) (lf 139652204838996) (lf 1053944579064422562)) (node (lf 1564735) (lf 17114783959) (lf 1564735) (lf 1564735))) (node (node (lf 1187975) (lf 6107603027) (lf 14228185172) (lf 1187975)) (node (lf 88521223381137) (lf 123710025195735) (lf 109963645616186) (lf 88521223381137)) (node (lf 11745452199) (lf 139104396091597) (lf 17047617662) (lf 11745452199)) (node (lf 140200551833775) (lf 17114816699) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 10537345171) (lf 51682885550102) (lf 1695896) (lf 10537345171)) (node (lf 11476983971) (lf 123709890961569) (lf 1966272) (lf 11476983971)) (node (lf 16174686353) (lf 17248952557) (lf 16174686353) (lf 16174686353)) (node (lf 1614019) (lf 1153060609204256988) (lf 1614019) (lf 1614019)))) (node (node (node (lf 1597573) (lf 1925325) (lf 1157564759124345056) (lf 1597573)) (node (lf 102815008792731) (lf 16846151899) (lf 16912711804) (lf 102815008792731)) (node (lf 11879637129) (lf 1892455) (lf 15034081376) (lf 11879637129)) (node (lf 4501284810151336230938) (lf 2023603) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 9731907717) (lf 909391) (lf 1245319) (lf 9731907717)) (node (lf 14966595743) (lf 139103322218701) (lf 13423263816) (lf 14966595743)) (node (lf 95119232770189) (lf 16846282987) (lf 138552827412566) (lf 95119232770189)) (node (lf 106115691405471) (lf 2056315) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 1433735) (lf 14698602707) (lf 15436144742) (lf 1433735)) (node (lf 123705863938193) (lf 140202833862815) (lf 126456320278586) (lf 123705863938193)) (node (lf 11879702701) (lf 139104127393965) (lf 11879702701) (lf 11879702701)) (node (lf 9371810785588483047582) (lf 2072701) (lf 9371810785588483047582) (lf 9371810785588483047582))) (node (node (lf 14295474329) (lf 9076798002144061472918) (lf 15302066276) (lf 14295474329)) (node (lf 6778363941) (lf 9445746397716005191888) (lf 14227767363) (lf 6778363941)) (node (lf 12282388643) (lf 17248952529) (lf 12282388643) (lf 12282388643)) (node (lf 1613893) (lf 69827176415294) (lf 1613893) (lf 1613893)))) (node (node (node (lf 1597587) (lf 1925315) (lf 3350935) (lf 1597587)) (node (lf 120409073885339) (lf 68725987057755) (lf 12886310956) (lf 120409073885339)) (node (lf 1351817) (lf 9076870067985174806694) (lf 1966159) (lf 1351817)) (node (lf 1126004372998078634) (lf 1859763) (lf 1126004372998078634) (lf 1126004372998078634))) (node (node (lf 13490135177) (lf 1958095) (lf 12483354682) (lf 13490135177)) (node (lf 14966579351) (lf 139103053717661) (lf 15302312036) (lf 14966579351)) (node (lf 1062946280693907620) (lf 68726792478821) (lf 138553498501216) (lf 1062946280693907620)) (node (lf 140200686117047) (lf 8389615675) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 14027071633) (lf 6174711890) (lf 17046757502) (lf 14027071633)) (node (lf 123708011454617) (lf 9371950412022486253726) (lf 13423345736) (lf 123708011454617)) (node (lf 132504104607919) (lf 69826438291503) (lf 132504104607919) (lf 132504104607919)) (node (lf 140750441922736) (lf 563017030879117372) (lf 140750441922736) (lf 140750441922736))) (node (node (lf 1237015) (lf 119311441666201) (lf 17046896766) (lf 1237015)) (node (lf 125905692565667) (lf 9445746396616225063072) (lf 15302418532) (lf 125905692565667)) (node (lf 499763) (lf 1007699) (lf 499763) (lf 499763)) (node (lf 1630279) (lf 9445881521099197104318) (lf 1630279) (lf 1630279)))) (node (node (node (lf 1155205) (lf 14027432133) (lf 3350935) (lf 1155205)) (node (lf 88521223397517) (lf 68725718556749) (lf 123156845821996) (lf 88521223397517)) (node (lf 102816082665643) (lf 1876169) (lf 117661971955796) (lf 102816082665643)) (node (lf 4094124077) (lf 16980549845) (lf 4094124077) (lf 4094124077))) (node (node (lf 112711552966797) (lf 132506252353681) (lf 1597575) (lf 112711552966797)) (node (lf 106113677910173) (lf 9298154428528259072156) (lf 17047142526) (lf 106113677910173)) (node (lf 1062946280693858444) (lf 132507057873069) (lf 139653278580836) (lf 1062946280693858444)) (node (lf 105015911309471) (lf 16980599003) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 1269907) (lf 1761367) (lf 12483493946) (lf 1269907)) (node (lf 6644129827) (lf 123710025212121) (lf 14362869846) (lf 6644129827)) (node (lf 106114751766673) (lf 140203907735727) (lf 106114751766673) (lf 106114751766673)) (node (lf 140750441808032) (lf 1153060609606975724) (lf 140750441808032) (lf 140750441808032))) (node (node (lf 118209782145171) (lf 1008925627905638600) (lf 1573020) (lf 118209782145171)) (node (lf 125905692565637) (lf 1876069) (lf 16913031292) (lf 125905692565637)) (node (lf 135802505322663) (lf 2023669) (lf 135802505322663) (lf 135802505322663)) (node (lf 8486466157489704943750) (lf 141304359002305) (lf 8486466157489704943750) (lf 8486466157489704943750))))) (node (node (node (node (lf 1106053) (lf 1695949) (lf 141304224686273) (lf 1106053)) (node (lf 88520954929289) (lf 14832853203) (lf 15033663584) (lf 88520954929289)) (node (lf 127005875364007) (lf 15906676963) (lf 139651399532616) (lf 127005875364007)) (node (lf 1107989974220062870) (lf 2056439) (lf 1107989974220062870) (lf 1107989974220062870))) (node (node (lf 1237127) (lf 14832738445) (lf 3244381) (lf 1237127)) (node (lf 990879889489084556) (lf 121510733455517) (lf 1573046) (lf 990879889489084556)) (node (lf 1417261) (lf 7449960547) (lf 125358687682646) (lf 1417261)) (node (lf 69823216705583) (lf 17114783927) (lf 69823216705583) (lf 69823216705583))) (node (node (lf 1302673) (lf 5704933395) (lf 14362402902) (lf 1302673)) (node (lf 106113677893785) (lf 140202833862875) (lf 13893058618) (lf 106113677893785)) (node (lf 12819226795) (lf 139104396091565) (lf 139654889193596) (lf 12819226795)) (node (lf 140200551833759) (lf 16846250171) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 14295441555) (lf 9076798002144061571270) (lf 14228324436) (lf 14295441555)) (node (lf 8338730055520019054755) (lf 141302345474209) (lf 16913006716) (lf 8338730055520019054755)) (node (lf 132504104607889) (lf 16175177937) (lf 132504104607889) (lf 132504104607889)) (node (lf 1630403) (lf 2089087) (lf 1630403) (lf 1630403)))) (node (node (node (lf 1204359) (lf 1794255) (lf 3227907) (lf 1204359)) (node (lf 120407194837147) (lf 14967070875) (lf 17046929534) (lf 120407194837147)) (node (lf 1450151) (lf 60480052543558) (lf 15301640271) (lf 1450151)) (node (lf 4501275802401721630746) (lf 2056419) (lf 4501275802401721630746) (lf 4501275802401721630746))) (node (node (lf 10268778629) (lf 1712335) (lf 1278087) (lf 10268778629)) (node (lf 10671579287) (lf 123709890863261) (lf 1695926) (lf 10671579287)) (node (lf 130303739125901) (lf 16040943787) (lf 125359358771296) (lf 130303739125901)) (node (lf 140200686117051) (lf 8523849851) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 927837191354318982) (lf 14430134419) (lf 1966215) (lf 927837191354318982)) (node (lf 123708011454621) (lf 140202699612375) (lf 16107651130) (lf 123708011454621)) (node (lf 106114751783085) (lf 9298240007368016167116) (lf 106114751783085) (lf 106114751783085)) (node (lf 9371806279240076607646) (lf 68727664902236) (lf 9371806279240076607646) (lf 9371806279240076607646))) (node (node (lf 14295474309) (lf 9076798001593970114710) (lf 15436284006) (lf 14295474309)) (node (lf 6778298373) (lf 9445746397716005191840) (lf 14228676692) (lf 6778298373)) (node (lf 12282388627) (lf 16174948529) (lf 12282388627) (lf 12282388627)) (node (lf 55531042054213) (lf 9445881521099734106334) (lf 55531042054213) (lf 55531042054213)))) (node (node (node (lf 1597603) (lf 1925339) (lf 3293455) (lf 1597603)) (node (lf 120409073868947) (lf 68725718605909) (lf 13087637548) (lf 120409073868947)) (node (lf 96768164659336) (lf 1974503) (lf 1966287) (lf 96768164659336)) (node (lf 1126004372998078618) (lf 1728691) (lf 1126004372998078618) (lf 1126004372998078618))) (node (node (lf 95118293082253) (lf 1712209) (lf 1572871) (lf 95118293082253)) (node (lf 14966841503) (lf 139103053652125) (lf 15436529766) (lf 14966841503)) (node (lf 8707655931444491223180) (lf 68726792429613) (lf 126459138850916) (lf 8707655931444491223180)) (node (lf 140200686117039) (lf 8523833403) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 7674638256168252833928) (lf 5704925252) (lf 1278104) (lf 7674638256168252833928)) (node (lf 123708011454609) (lf 1843297) (lf 1572943) (lf 123708011454609)) (node (lf 12953460909) (lf 13503584176538449985582) (lf 12953460909) (lf 12953460909)) (node (lf 140750441922720) (lf 68726725247036) (lf 140750441922720) (lf 140750441922720))) (node (node (lf 100615582834835) (lf 123709622493337) (lf 11544002604) (lf 100615582834835)) (node (lf 11611185285) (lf 6913040483) (lf 15436636262) (lf 11611185285)) (node (lf 4026941476) (lf 1007667) (lf 4026941476) (lf 4026941476)) (node (lf 56630687899719) (lf 9445881518900173848766) (lf 56630687899719) (lf 56630687899719)))) (node (node (node (lf 11074117765) (lf 14832771277) (lf 3260747) (lf 11074117765)) (node (lf 10537361549) (lf 12839492374438441861196) (lf 126455380754476) (lf 10537361549)) (node (lf 102815948431523) (lf 1974473) (lf 126458065109076) (lf 102815948431523)) (node (lf 8389107771) (lf 16443547861) (lf 8389107771) (lf 8389107771))) (node (node (lf 918828891648401540) (lf 8855446076609906966728) (lf 13422878792) (lf 918828891648401540)) (node (lf 123705863954589) (lf 9298167940976408625308) (lf 12886425658) (lf 123705863954589)) (node (lf 7449468971) (lf 139104127639725) (lf 16108011622) (lf 7449468971)) (node (lf 140200551866551) (lf 16980598971) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 1466515) (lf 51682885648454) (lf 1573016) (lf 1466515)) (node (lf 11476967587) (lf 123710025212113) (lf 15033958496) (lf 11476967587)) (node (lf 132504104607917) (lf 8855513644349823500462) (lf 132504104607917) (lf 132504104607917)) (node (lf 565315) (lf 1153060609606975708) (lf 565315) (lf 565315))) (node (node (lf 118209782210711) (lf 977398781112287384) (lf 1597596) (lf 118209782210711)) (node (lf 1368103) (lf 59930162274341) (lf 17047249022) (lf 1368103)) (node (lf 855784546461073558) (lf 2056437) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 43985364631620) (lf 141304358904033) (lf 43985364631620) (lf 43985364631620))))) (node (node (node (node (lf 1204357) (lf 1679555) (lf 141304224555201) (lf 1204357)) (node (lf 119307817394327) (lf 16846135515) (lf 15436316774) (lf 119307817394327)) (node (lf 8486322024707295297670) (lf 15369789637) (lf 14228774996) (lf 8486322024707295297670)) (node (lf 9076653868811560468630) (lf 2023651) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 1368199) (lf 15906480269) (lf 3318163) (lf 1368199)) (node (lf 6375596055) (lf 139103053766813) (lf 1491011) (lf 6375596055)) (node (lf 59926403964965) (lf 7181459499) (lf 126458199326806) (lf 59926403964965)) (node (lf 106115691405495) (lf 16577781943) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 1433745) (lf 102157552558725185994768402) (lf 15033491552) (lf 1433745)) (node (lf 123705863938201) (lf 123710025195679) (lf 116560715481146) (lf 123705863938201)) (node (lf 12819226791) (lf 132507057627309) (lf 12819226791) (lf 12819226791)) (node (lf 7084410014100092207262) (lf 16846119099) (lf 7084410014100092207262) (lf 7084410014100092207262))) (node (node (lf 14295474323) (lf 8191327264458147414166) (lf 14362542166) (lf 14295474323)) (node (lf 1351717) (lf 141302345441489) (lf 17047224446) (lf 1351717)) (node (lf 483379) (lf 141303419347153) (lf 483379) (lf 483379)) (node (lf 1728707) (lf 69827176546398) (lf 1728707) (lf 1728707)))) (node (node (node (lf 1335431) (lf 1925327) (lf 3252619) (lf 1335431)) (node (lf 102814874558611) (lf 9224371956933029675162) (lf 12215222316) (lf 102814874558611)) (node (lf 1368201) (lf 60480052543526) (lf 15302516836) (lf 1368201)) (node (lf 105015911211163) (lf 2056403) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 10268844169) (lf 1695943) (lf 11543830572) (lf 10268844169)) (node (lf 12819095707) (lf 139103322218653) (lf 14228570196) (lf 12819095707)) (node (lf 130303739076749) (lf 9224444023324234498218) (lf 126458870415456) (lf 130303739076749)) (node (lf 106115691372719) (lf 8389615723) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 5435957257) (lf 1744981) (lf 16912449543) (lf 5435957257)) (node (lf 106113677861009) (lf 8265145767599913156766) (lf 1572931) (lf 106113677861009)) (node (lf 12953460911) (lf 9298226494919463764140) (lf 12953460911) (lf 12953460911)) (node (lf 141300197744817) (lf 68727664902204) (lf 141300197744817) (lf 141300197744817))) (node (node (lf 116558434287748) (lf 119311441764505) (lf 1966232) (lf 116558434287748)) (node (lf 11611185315) (lf 9445746397716005126304) (lf 14362894422) (lf 11611185315)) (node (lf 12550824099) (lf 9445818464107209818288) (lf 12550824099) (lf 12550824099)) (node (lf 125908377247941) (lf 9445881521099734106302) (lf 125908377247941) (lf 125908377247941)))) (node (node (node (lf 873787397950718084) (lf 1053962173398220994) (lf 3309867) (lf 873787397950718084)) (node (lf 981871590655615122) (lf 68725987057749) (lf 13892943916) (lf 981871590655615122)) (node (lf 1400875) (lf 1892553) (lf 16913129596) (lf 1400875)) (node (lf 1126004372998013082) (lf 9224480056518695862450) (lf 1126004372998013082) (lf 1126004372998013082))) (node (node (lf 112710479126669) (lf 132506252353741) (lf 1572999) (lf 112710479126669)) (node (lf 1318945) (lf 9298167940976811344076) (lf 1966262) (lf 1318945)) (node (lf 1062946280693907596) (lf 132507057873125) (lf 16107995236) (lf 1062946280693907596)) (node (lf 140200686117023) (lf 17114833147) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 5570256915) (lf 6174711876) (lf 11543969836) (lf 5570256915)) (node (lf 8265006124671624773776) (lf 53332622934048) (lf 1695936) (lf 8265006124671624773776)) (node (lf 11879686289) (lf 140203907735787) (lf 11879686289) (lf 11879686289)) (node (lf 1153027620231053472) (lf 141304224768221) (lf 1153027620231053472) (lf 1153027620231053472))) (node (node (lf 100615985504407) (lf 119311307448473) (lf 1491100) (lf 100615985504407)) (node (lf 15369347237) (lf 15772442787) (lf 1966275) (lf 15369347237)) (node (lf 105015642841255) (lf 811091) (lf 105015642841255) (lf 105015642841255)) (node (lf 7896134315035445444742) (lf 141304359002353) (lf 7896134315035445444742) (lf 7896134315035445444742)))) (node (node (node (lf 1351813) (lf 15906513101) (lf 3293515) (lf 1351813)) (node (lf 121506572230797) (lf 139103322218715) (lf 16107536428) (lf 121506572230797)) (node (lf 129205167038635) (lf 131956832239816) (lf 16107864148) (lf 129205167038635)) (node (lf 68723570860077) (lf 138554908639444) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 918828892453707908) (lf 1728595) (lf 1105999) (lf 918828892453707908)) (node (lf 106113677910169) (lf 1826911) (lf 12482797626) (lf 106113677910169)) (node (lf 7449468967) (lf 139104396091621) (lf 138553901154406) (lf 7449468967)) (node (lf 140200551866543) (lf 17114816747) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 1728659) (lf 51682885648406) (lf 1597592) (lf 1728659)) (node (lf 12013838499) (lf 123710025212065) (lf 15302393956) (lf 12013838499)) (node (lf 12953460881) (lf 16175194349) (lf 12953460881) (lf 12953460881)) (node (lf 680003) (lf 1153060609606910172) (lf 680003) (lf 680003))) (node (node (lf 6715326495144419672198) (lf 1008925627771322520) (lf 13423050824) (lf 6715326495144419672198)) (node (lf 12282290339) (lf 59380406698052) (lf 116561655005256) (lf 12282290339)) (node (lf 1107989974220161190) (lf 2007267) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 40136872591368) (lf 141304358904001) (lf 40136872591368) (lf 40136872591368))))))
set_option maxRecDepth 524288 in
private def p2313460 : Prog := (q (q (ReplayFast.packedGroup 6 0xf34198855f0812075c0d1857307d208ec2d7415382a6173a0e6c3d306e60ecc2614143833a11e208fc45900b20a44252811f0285065e20484b6823f11dc25684310952047c25684a9095610c404f833b096d047e0a6815b0ae6176204fc4ab023e0f1404f813680b3034402c848e82a70f0c0d6815307fe0c940458191032a0e2c0b7832d07dd016625283cb049e173415c829108b210c42a78059028715f4251405982aa07440ed81ad0ae6102c01a836b07e900c6068856d0062016422c4045808e01140e641078ba604da02cc31d093e0f2c127831d0a9e09ac25481550066156402c8197041601c400480f50036045418d8317020e050c09a82230699065e0198155014601a40e88017032e051c2ca426b804a008c2ac426784ce0e2413544c1852215f426042bb840a083415d4031806211622edc57d099900c6068831d093e15b40aa80308bb3013404581910baf04742db40318ada0c741e5824f006215462a781d08063055401884310796093c2a785cd0b16102c0ed40318796093c15c85c50086011c0ad8031006a018c0348017032f03bc2ca8131062e15420c8c197072206422e9c3310799165e2cb81368b9b081410682b68983130425584788b9302dc0eb4251848209422b3c3c5042d027e01c809f0b0a06621eac03507e9034606883d50ace0a442d5c1a10b85162614885c28acf0c7414885670a0915fe0c0817f00ee16222b3c1a10b9207b42d5454f818a034c15c44c7803e01c21eac0d103420a442e18542850b0a14141826486bb06c40d7804c85bf100416e82cb064a0dba068c3d50b9a0e942eb80d108ba10ac23181b305be0fc41c8817f0202153c0ea42df85be0b2c0ec832b82be159a068c0d101a606cc07d81d902c2053c15082dd05b6174a150c3a507e60fc41198391065605fc081835c81a310dc26b812509c60a8416f80d10bb50a8626884d7086e15fc1d282910bb20b8416d85db02c60fd411284c707da0d5c10b82a10bbb006c01f45db874a070c1f983f106b60e440268077030115fe1d2802f005a154c0e1818102fe01d42bf41c38386071402645d9811201e42a384da8baf0ff42eb45d180f202222e6c3d50ba217342ebc40109c517362e8846f0ba20f5427180d30b9a057c22685150b160752130c24103ea09822eac4f7042d174e1788231059601340128023011117461ea83fd094a058422c85cd81a6076a1a7c319069d0fd6017805487e70fd41c283f28a970c74269420b8416152a2e5c37b07d90f562e583190b960a442e683ff07aa058422c81b303a50f561ff82910796093c15c81a1018a15f41ea8335099205842e7c1ad03b117360d084df066a0f522e5c4e308de0f2c12782910572031425b81b3074a15f4266816902fe04340e845c987a20dcc12845c7848209822e2c20704220ada15ec15f03b50ae615e8209057114b618c852c8b870eb41e845c1886601322b1c56304aa136c11f83a9072d0cb619681208b7f03bc08e81308b7b0eb41f545bb870a0dec1a183d88b7309a4135824b05a115f60ce857c8b6f01a42dac063002d0dd61ba83d284a70a5c12943d783da0f5a2d9c1f5062116c60ad814d009916be1a8836e8b5b0bd418645a9820605fa2c6c1090305151e1208252883b10142a1422184420c221f1c07b03050f5e17a82fe86fb01e4134425786060ddc12a40b183da095a01bc3b7091a0df41eb83bd076e13f428c858d08a60eec1c88385097611cc0348063002e03fc273817f0306031405881af0b52013401b80a486fb0edc27e851907720df42468547083a0f8a2d5c3190a7510761db84fd0a3216341a18542810b021408a44118406104420e45a9815a02622d3c07903050dc61d6858e86030c041b883ce81f7033c0af81d8815702ac028804c81e703ec07980168b4b01dc02645a38812034c179415182a20132192c16502a601320fdc2f5060107de0fd831703ed0c860b3819d02e907fe190832505fd07f6120825e809f07fc02781fc818f031406384dc8b2b05542ca43df87be0df41f145a18b3a013404581bb0329167608d859c8b2f046c2cb459f871a0f822cec1b9032504b609680a48b3706ec0264599874a06020e0c4a30336123a0dfc1bf038201322a9c16b0aa5165e045804c8b2b03bc08a4593823a06622c8c093042d104e20984208ae706a42b9458f85820faa0a5c14b009916361dc83bb042d155e1cd85568b1706d40db804c8b130404026458780c615fa2c2c17102de005a2c1c3b707b116061d68335079d15fe07f80168afb0ecc1e8457b870a06522bcc56d09a515de07f816b030515d60d983a507dd15ce0d5804c8ad304042b481af0ae30e2c0c2456f802e03fc0b5817c8adb0c74271456b828202a40264569835e05f22b3c14f009915961a283da8ac7090412a455f8abe15860aa815909c5157e2498161093d13b627680168abb130421980168ab70c7428f455984f2034c044455785660f72124c24904d11556056806100fd0b5e16082d68aa705b400b44ab855a0a8410b440d881a12aa2a8c0e3020d153e06080d5009910361d2840d07e1103e09d813701ba048a206c1b309a5000e001840f0819153617a80eb0601152e10a82ba89ff0ecc0ce83ce88ff13fc035847e898f0efc1e082168987130c26484c703da09422a4c213002d151e15382b5042d) (q (ReplayFast.packedGroup 6 0x4821f1c1a703a50ebe0da835b07dd02b6119823107d90206056808080330064044421782da0f8a0bec481042d051e2b8817c81cb05140a380e48443089c1104333875e0ccc1e7426f84aa0ddc17f418582be053c1ae804d00ee0612124c079075209bc124442785220f7a082c3a70209108e1ab8574884301dc044441f819202ec026441d87320f7220dc0c503b5099e0fa826280fb099c13485b9072a02d403e441983ea0c321c7c38f07b5105606482bc88270c64266416389460ecc25c415182c60542082c35d02fe060408285a4852b0a541e8440f857e16f21fcc357077e0fb21eac15d00710f4e0d98598873b145c00a800b0026080a1c4c399067e0f6215cc36705710e1e15b834309c50d2e1a2834b06a90d9e19f834906ab14542ea42b98a6e143c1a1801500160ae21a6c3f907ee14c219bc15302660e5a196c407080a14c2191c31709ce0fdc271431787f6107217ec1df03c20de217cc59f06110b960ed81d5036216c215bc4d7056d085e005821685bf12b400a800b002607da169c3b50b1d0b4617a8310859f07b412b42478016091a15dc34507bd0ae600981e2856f0054009800b03d5091e00a80130ab9085e00a801303c906560d3815503a1063e08e818f0029056e0b8816f031501561e38217032900ae0158054829b05340ad8246850f0e2c2bd4281873a0c22123c573009a022c0c8423d82de066210bc0950315005e2268016840f111c103420388a2080a0fcc42b03f107de21881f683d710dc0f54213888613b20f4c44503d1079e22581e683cb10b40f241e38892078a0ddc4530375065e21e8196825708bc0954211888208420abc02902ad023e117808e842310ec10b4015802a085a005c00b042d004e0098216802f13dc00b420789e2005a101c4fb002d07e622f801683ef12a400b41eb89a2005a0f4c4ef002d079e27a801683cb11f400b41e389e6005a0ddc4fd002d065e27480168317084400b415783ca005a0a9c1e7002d052e1038016826b078c00b413383d2005a098c427026101062138040820f108c0834131883e080a020c415008104b60b485a0825707940fb412382d21672083c1df048d03d61158354815708c405540f3845a08f2040c025010101fe012807e81c708c416840d183d20be2061c23105a5026611882ce811f07940fc405b804a155201cc03900b6023c04c409f83660ffc0ec409988f215f414b8485023e1222047c05b007207440d3847680b700e4018824f013e11640e88463011e06bc0d8835d006a029402d809900de085400480f5024604c2047c08f0ae5027e01c803103b6074404f822d095a054c06880f30a15027e0e881db0796027c061835d035e06c401a80a500c601a404c8209042a0844207801701c600d40d9810681870f2c04f81db094603440cb84b0813f07440d38573095200d415b809f00c601a406140f388121452071c409069a03cc09880e3022f00bc2ca41078796102c1b383f481b30a5c1e640c387ea16fc07b81db06ce087c00b821306990146028856a8173055c0a540398ac200e422e408f806a027c052801f011e01ba01cc47b007212f40ce83b3094a0f3c05c8039097a129421b84d10642039c0348553018600bc2c381148187039c198843709ae15fc1c3837b070a158c0f582fd0612137a05cc3b3033a0f4414d81670346062c14081a3033a0ecc0b3843709ae1354267812503120f3c190811706620c8c07380d9026a080c01a84210386106c273841907d204f408c40398072129423d8169086e135c26880c7018602e414b85a1009a0eac1e383c50236085c01d81068073138c252843709ae1344018847b007206e40dd804d006a0adc05283470676164201cc12d02660adc15c803b007204ac14342b98b2e029215bc0350bae04da143c5850322064c0498566825b0d1c19d8217012604b40c8418f878a064a099c13b026600e408e85b481a30a5c2be409f814a063c09840598232080c2098418806303440188059013e124a105c3f5044a177204fc47508ae082c148809f092e10bc24a815f029e0134031806900ee15ba105c4570522027c1e5824f0aa1027e0d3857d092101660188059013e0554105407d875201f40c0426b850e0a0c1f8420b84160f2c127826b05710a8615083f102020e440bf426b83a20b940e94071801a0014038420b834e0f2c12782bb0416130415c411f8812076a04fc47b00b300c408f805902aa027a0e6c4c50b81027e066809f03a1054e0d384c50866116c1ea835c813f03340d3829103b610242ed405980b203442af4059823e138c26b84d109560cec21b84d709a20a4404f8058823f047c0aa811f0062073414881530796093c0e6826b03a2074c2a7845b08de06741ff858908e509ae1e5824f039a17340d981af06ba032401a81db081609ac15b845b08e606742c442b78796093c2e6835d01920fd2135c21d06ce0adc10a840e839b069c05081d082a715f4219411f8522016421b83cb049e173401880d102d211742af811f0b420e142bf81b90b35047e2e280350b7e16da02cc57d097900c6068811f08ea0164068811f092e12542558031085e124c148824f093e10240a98491033a170c2508357039a0b7c1f9858b02ca08ec1b741cd86620cdc0e6415381a2047c2498059093e102424b80cd085e0a440a984a1075a) (ReplayFast.packedGroup 6 0xfdc2c1423583ae08141ad836f07e60afc11a836d0b920b6208fc0cd023d06b61d983ad099606b42a042c1829e074a15ac1db03aa06c4107423f847e14d2156c187014909660b383b506f101b61f78145065d002622b800900d9061e102811b04b104f60d28189027a0fa2056c3a507de0e44056818681eb0cd418040418456010407a42a38632147a14ec109042d08be1db822e84ef0cd42a641c7862a023a02dc24b059a016a054c0a9038d09be24582ad0a6506661e2819883cf00240f34267863211ba12fc31d0a0507e6006800503f10666194819880b709b402d828e80db019c03681f884bb01a40f34257874a09ba126c21d043e0f7a111c3a705bd08461db821083e7018c00b41c98752169a0abc2410241054e18e846082730c64235412f874e16a200cc01908b9000e00184250539024e04982a481af018c03481ba80330064252407d863212da00cc4e709ba054c21b807d003204e203ec4e100fa136c16081c90af101f62708153075201f4097808f075201e40a980330112035c07e807d03e60c6c16884de8033040c1d3807900fa085c15a85770032055a097c0630445035e09780d7028d08ce0f680eb04ad088e03c807d0aee01a40ab41fd858207260fa80ad044501f603c807c80770a8c01d415382a6139a06bc0a901ae07220a9c4dd046610dc0fe82bf0582136c1d4807904e615dc047826d00f6097c0a941fd84661384126807300f2136c0fe84d904ee099c26941fd83fa136a126c24d08f5088e12e837306ee0fac1118310849b093403584d8849b093c126856d04f50bde0f5825f80d211ea126c47b075215dc034824c8273136c1608103074e0bdc1b983b504be04e425e42f78582040c1d3858f07ce068c1a8817f07260252172c0e304d90a96005801505490b7e0818184856b040c0a342a7819e02fc02642a5802607e2145c00b002600540f1426f8856063c0ad40d7808e035a028c2bf07e50066016801900a2098e00f8114821f043c044424d80c607aa04ac0950625091e29783150a6108fe18c853c84670c54271421187ee0f720f8c00b002600540f441ef83e207bc1088013002a04d2118c4e306720e1a117c3f7071108b60128027028d088e07e81a3028d00ee15882b6801300ec004420f80760caa0c2c03b0309083601d824c80fb00ec03e42058076107a082c03b0209054601d8150839700ec172400b8076002a009c03b0025070e01d85b0829b00ec0a64015807600520dfc03b06b9014601d8050831f00ec0e14173807606fa0b7c03b0b15056e01d857e82b300ec192404d80760132050c4a5014211da09dc28b072d04e6039812f82d2060a096c155007104860fa825c810305fc0408146823b03140e840e5858207f205cc3bd07c102b60398262807700ec28a822d0466135c18c831502c2143c288836f05ea0ffc20484050a32142c28b822f095a118c05c85c3052e141c12480ad0a1102e61d6822f046205cc05683790a1208fc1d4807904d902b61d6858f034602e40e8403b8a2a00ec106824706960564198811d095a02b407283ce815b0eac1d680ad0a310396106820f040a06740728120823b0d8c28a403b892e145401d820f040a0d3a01dc515041a083c01d40ad874a02b201dc2b900760cc42a640e587c6135a05cc20d041e0814062817c80770c542884035855e0f72004c009001e047401a80e50b7e014407780b90272022c01d40e5823a00d407281908013003c004815b023a00d400a80e5027500ee11180a4806b003c004815b007600d40c740e5811602e600780b90b7d00d608e800f0012056c0b7803b006a00542b981bf05ee04ec1e280af025a072c0728149025e0cba0adc093078e056c2c940a1814212da12cc1a9032107de1c8833c814302840628458814706842c040a18142028c09584b902ba10c401c84af00d61162051c0a302ca07dc25c81db081212c424781a108b20c6403584b3095e0cd4075829706ea05d20fbc0a302ca10140ed419f83da09ba051c431095a028c25185730479028e2568431014612ec247816103b6101425c819f03ed08f60b081d083ef0c642c084b282c70ce41ef40a387fe10b405180bb0649010602084288147076c0ea81650b15028605080a301bb0ffc0fb40a38146123c14884bb047a03742d584b881bb101415382b501ba058c1ed423d814209642578031097210140fbc16103b5058e1dc82de82770f1411e40dd84460eba051c2a501460d140b1834509720cc414883cc81470ec40ae80a3026e04ec06e81f6854b0ec40ae80a3054a04dc08e81f783ee018c22c42a5868a088c19d84b905be0a9401884ae87630574051806d003e12bc09d8345006212e21d7c2a706720b7a1bec3370a92062c1e4434b868e0cec1ce4007801a001a0c7c16f031d0a561d8829485f30e6417c4007878e001a19ec3ff075d0c0e1d4837c842f0ea410b407b875201ea123c33d069504ae20282ba824313141234095805204aa047c029011d015617a81ed060500460fa8504800f02540b88011000e085402a8121033110560d3816902fd02061d48080849b093420a835c88770a4405841b982d204040dc817e88670ad41ef424d83a607540a7841e80f7093403d826c885f0bd42d941bd878606f41f7442d83b6074c0da841e885700940138182810301840404121828a))) (q (ReplayFast.packedGroup 6 0x8d4063824704e901060fa82f503da055c2e3842f061a013c053813f03fe01020bac3d7001d04d61cd81cf07b104c60a8836e8197032c026412f875209c4141824b050a09b403c827e8253047c06a81aa8183074c0ea80c101a1045e0db80d081ef030406a804c81eb002c1c4409d8472045a03ec23906dd01be1d1820f07e1012602481cc8027172c1ed400b801601bc078801280df03e4005401380260ee41dd82b7024e002c1c28391094a04bc22e4067825204c202ec1290821005610682748027004c1dd83b906320d52009c05d05460ef400981670825004e00580e701f203c409380f7077a0e141c881750382004c00c8109030601d42374013801603e4078812700ce0f7c1268291044a151c04e829d08cd002e1dd83b9071a0e6417d806f00260054005813505720c22037c07d00de0e641c6822106920c2410d8267013b033c1c2839101e901be18c84e280cf0eec1dc836680bb0ee41dd81ef071a0bec15c8281003e0c64078848906aa019c0934007813a006c113806f00ba001c0cc801282770a2409d4053852a014c13c42a7841e0fb20afc1cf07b9033e067815e812b0ffc04a4019880a006214fc2d5081509ee16a827a84ff0b5413f40f385aa03ca071c2d501c5026616a8098822f0bc408b429b85de045a14ac2ed022d09e6175811684eb0bcc08b40d581aa045a05ec0bd022d0306060811684e70b0c08b4271853e045a12ec2e3022d034e069811684af09c408b424784f2045a11fc2e1022d08ee1748116847308ec08b423785ce045a11ac239022d08b616e811684570b2c08b4229858e045a111c2c5022d083e1648116841b08dc08b42078556045a0fcc3fd022d032e065811683ef0abc08b41eb85b6045a0f3c409022d079613a8116839f0aa408b41af8806045a0c5c401022d0336066811680330fdc20180188253144c007812905ea143418c8512825308a4115830c81bb0ffc06e411788d212c426e84850252018c0c580c503a201a408f820701fe045a0c5c12902aa1372097c0750b1902160c48101010a15a207dc0430829037606e81d3019e03ea094c247093614c40d782770a59022e097814d0252022c0c541cd806a0fb20e5c3d903870cc40fd800e81eb047c07a4089831202220d7c4dd038612c40b7848482cb05840b281d3035e062204fc1b3013d05960ea81db02ca047a0e1c533065a13720dfc1cf01a206b603b814682bf057c1fa4005800a0f520d5c0050569066e00281f6810f0014043409f800a027a04dc0050135063e0028234831700141564187800a061a096c005025901c60028070831300141534185800a0df20b9c005030905be002820c80b3001402c4151800a05420adc005066d056600281ca829b00140e14135800a04d2099c0050265052e002818a827b00142a4412f800a0532093c005029500e60028038823f00140df4105800a063a081c00502e503ee002816e81eb00140ad40db800a0562055c00501550136002804c81a3001410740ad87520c0c03c827105c9014602880ac812b0d6c0da83f2811f04bc07a4071844603d202dc09501e9016608280f48097040c07a4049874203d2021c3a701e900d61ac80f4804f0c2c068402586160c7a011c30b011d003e18a80f4801b0e8c02d4005801e003400281eb0862008c02183a508a60ed40128027028e068c2268035075211142c7844702c2047a01ac00f000a00340f24029870a0dec2028564804710c4011804b001e001400681bb036608b2011c04b004610c40148059004a009c0c18391001e0014006855703c900a62188025004e012c021814703060e541c883830046068c0388029080e00d2014c3b5001e001400682070052163c222402987ca0124014802504da038c14183dd00b3101422640238086114421b80fb0862009c0128147034606cc229819d088a0ecc011800f000a0094006819b035602241b8844704ea084c120829507a20a6c0ce8167076610e421f8259031204f406d832706420f3c09380588357003c002800d01a606aa0cdc00f03f103ee228800f000a00340f584310052009c0128183028e0e540d181b301f609b2025c00f001a00140f5404388620124021804b039a003c002800d0336069c0f541ab86e2081a0cdc22d086103ee207845281eb03ec29784e101ea101c23680d308960ad425a40f58a7a11b407d852f09c2034c204819b01ea168c11d844b02c207640df84b4833703ec297829109c214f4204853f033611b4069816103b206b41e840f581ea066e270846d01f614bc0cd840703ce14fa0cdc46d09c203ec29780d30896076c0ea820f02aa06ac24e819b099503d607a84e101f614bc23682750a3a112c069825d0a7e04b412b40f589c203ec297846d04ea147422580d304ba14fc096849d01ea08fa12ec0fb0a5e12d4270844b080e08342434257893a03ac11f41f7806601e40fb8569054d08161d283b703660fec1f84087854e021c2b441f784e617420f3c19d0342132c24e848700c601a40f340fb81f614f208ec3fb0ae902e61cd80b881f712d408e846c813f05841ff809f074a03ec15381f704ad047624384e102c2031409b809f099615041da831d011e04740d1858f07d6149c15f83a900f201ec2bb825c826f069c08e409b840a061c08d809b026d06360b3818c846b0ffc0ae823485a3) (q (ReplayFast.packedGroup 6 0x554012403d824a00f2043c33b004902161a3802481070d14012408187460a9a03ec46f09c6004425b407b825a0092027c11b0049005e00b84a4806300c423d804f09a501de237845d080a05bc22a402188e611bc1fb831d00421182013c11f03a5002e23781af004e0f7c22e812b004a002c23580eb038500ae1db81af004e00ac19c83570b060dfc1bd832f07f20fbc0a2822b009a054403e402b804e00ac037c37b042100ae0d783b7004e00ac1f6835f07bd00ae0d782bf041e088c1158467054a0d0c03b8465048200ac01a831d02421182015c20d0261009e0fb8454804304e4010802708e1008603d8021001e00ac1988335004a11540c7845c80570e9417a84ff08b605a40de8351061e03f40bf4021874a003c03d806f077e0f04152820d0786116c01384710afa11741488021005501ee0d9845c80df0fbc037835100a2119a013c02708b901c619883450a9a0092028c1f50b59009e1db800f074a06cc1028027023a0d4402882a5059a09ac233822f03ea16b42354051868610cc22a4021804e003c15f820f044608ac23382a501b60834010846b06820dbc038807a804307d40d982f500f60144080802080f70d4420c40798576009203bc39b05620b4203ac03101b2022c198809b007101ce039820704dd01ce1ce81f702f901c61bb812080d30564012406582ba0092031c10507e1017e0a083ee8097012c0c481b50581016e22a801108ed012e0ea811703b5010e05e80ca807f0044257403388760f7a017c1af029100b60f380d303b50096012848e8017002c20e402b87fe025407b829a804f0ffc1df8422804b124c00884568043062c07b81d8803f0204143401d84520a6a00dc22304e20a6a00bc011002e0ea403c857705ee0044031847a802f136c008c03f003600b402f805b0022066c03c83a90392085c011804b028e15dc1ca826d003e095c0d9814b01c5004602f805b01a200cc00d8017009601cc03a801d0022007c0a581e90482039412981bb04060fec038401180be016c0688011063a00cc00e8017009601cc04181d10366150c07285288023006c0788033003a005c0258073005a039c012809f0042171c0728010804314941678500803b005c02f805b01a2006c01680d3003a03c40108025013e01dc09481e701860a0c08f823904e9008600b801d063a009c0108528804f034c0d540218066090402f805b01a20c7400d804b00ea093c263813701e200b4073832d0316010c17a854304b2133200ec01b002e007c0258075005a00cc07381e9003a078c02a8026803b00cc00d801f00ea01cc016831b04c2065a00bc021003a005c0318488804300cc1278064803b00cc1278065003603c4043805f00b603440168025048e07440d181b3034e00bc2944017810e017c02d80d10066093c016801b002e008407c801d040209ec11c8024802f07a402f8033005a005c03985c703ea009a00bc1e9028e068c0d981a70376157416980fb002d007600e802a80cb03ec18e827a80bf042400d405b836206b2019c033063a057c2ad80338036042423f805b00be007c00d8109022200b410980df01de03c40e480250a36027c29181fd01a604a40f3811f02de08e401980ce80bf00b40b68075042e0f4c28d852303fa03ec28f405b80ca016c034805f0376027c00b4071874a06cc04f82a103b20264069405f805a006c07780f1004a027c250805f0a7501a602d8065005a008c124847f003601a40f480ef01e212640128525014614ac202816f090501a61f28065005a008c124801b022201a406981e5084201ac038814b0186005c03bc0d30252079c04e811e80e3034c00d8111005a03bc07880250252079c08f8239041609d2034c1fd0059017e0b2831704ee151202dc01f0035012e2b48088807f044c00d4033807e089405a402f8a860b4c266401b803606ac0a78084804f04f40a58127032e0c741aa401b804e040400d807701a206240bc81d08037006c01381010312043a013c1bf010a04540178021823e074200dc0870042079c11b806903a2047c01783f5022a03fc00d81f3091100860348027005a00cc01180870096074408f81b1036600bc14f811501fe05ec012800b073200840ad805f072e0c1418382f900ca09ec09780ac8043008400d802b01e6087c10e82f8804f00cc01680870096058411e80dd080a047c0d881a7005e045407f817b06320dac1fa801b004e008c124805a804f008c13d839f030a017c03d80ad042a009c09d4033863a00cc034c10d037d00ce0cd8033010e074408a81a30366069c07f829f0a5201a4169813e80d3035c246405b80ca07a40cb81fd0375016614180988097012c02c8115010a05dc0e84059871604340b9404b8716012c0858172809700bc08f808503a1010e29c8321099100b600780430096029c03884cd00d200b404780590306068c0d9802f00ea150c08a83b507d20d4402d80e1003e04ca016c071009605b40b58017005a098a034c04b0392085c0b5801700d212220afc06b091105261cd815e82070dec054c3ed07e2041408181490151070614d8295046a09f205ac209041a0a6c05a80c283330674238400988b6002422a414f829e06220abc01b014904fe22d84bd099a11e40b08405083504a60f380d303b103ee0b080fb03ce074a07dc1e70251029e02580fa809f) (ReplayFast.packedGroup 6 0x1f418c8001000a010c26c4001800a000427581e103ba077c00d800d0006014417f83310172096425f4003800213e40008021000e00440018015097d001e25380008007069c00f806e8003002c009800b0036001c00682f500420014001800f08ca11c41d68027009e00240cc85c305260a6412c80170666017403384170002006408340018002015c03240198006006c0fe8152801f0044005c459012600140058464800f003c0038013802201da003c00f0042000c00d8007004d003e007809308b1003e00780050a3d002e0098002800f003c0274005849e0014001c00b000613640108089010a00640ed40038006001c0108038800f000c042802100f5000e006807d000602c40154003801a000c0cf802a8007001c27c844f04320c7428181ed059e095407480ed04860914001401983ce147a00bc1a506a60072005c09308ba01f4005807d01f61162009c005007e1362002c0170032001414b801b004215f4009845a800b006400b807d052e006c00285c28033005c14b807d00e6003200bc07d0036008400b852109b2020c04a8029080a003c148802d063a008c13f80250032146c16b84af016e01a200cc285003100961c0838e8033012c132401780fa00840198017004a0284013801908e10096010800d09ca020c0174017801a07b403e80310662009427280170032109c12840338042006c03e85790142009c00c806a8063067c006402f803200ca016c405005d00ae003825e803f007c01540218042006c051800c80430084050807708e10086047807d0042009600880a0804300d400680eb00aa152a00dc02100360094016807c804b0224012402f8112014a015c05b00990086010808e804b074c0ed805f00790086012800d004209dc2384021804a00840504025803601f40168062803700c400d800d09c603ac01b802b004a13641cd80510395009607582cf0a95006e018801b001a117403e8083064600dc2528017004a096c01d84d9073600ba01dc00f086a01042a540318036003422e8031006b024c26c403189ca0a5c039807c805f0f6401d802f008e012401a80588037006c0188045018100c600d804500da00f200dc45d0126006c26c806100e200c4006833502ea138a038c061008601c2039c31d0162134a00dc01b00f901c626c803988ba021c2af8038801b003426f406f81120742013c06900b6017c04c8026809b017c026406d81aa0af200fc1690202007c0dc406b8a060c7402740438126117201ec043007a0132031c16100a50036006846a80a7014c0ed406189c6001c272404b84d202cc025405b8176016a02fc0c900b5014e062805a80a30acc02d404f87ca0a7a025c3e501c501261f6808a808f0fbc04540458316022a021c1b7011500f60da808a806b0714045402f86ae022a016c3ff011500ae1fb808a804b0e94045401d875a0fa200dc1f9011500561d9816705f9004e1d6802500b5003600884b2801705840164005800a013a003c05b001a007400981af04e2002c00a8095041203341ef802b046a0a6c114828d01b6006c05281d7000e03ec022402b835e004c13883bb00160f741c0837b019a0f7c00e8015012a082404f823906d2006c0eb828d011a024408f81c100fe071c136401d8016034c005801304e206bc1ef81db01b60da400e401b814a055c01e401580260eec017400b835e004c13880f50016016c03c806b09be025c26c40138026016c0d781f702c5004e00981af079601cc1ef4013801e01c415c400d801a00ac0d7804a801b0edc0d7800d00360184009820700ea08340218015041e00d418e84df09a60f9421a84d90082136a009c04700260ada021c01b001a0edc0d78042808f006c00683b7035e088c1388043852a014c08182d08037006c04180eb001e0cc40fd801b86860cfc0068013076e06bc145822304e20a54029806f015100360068223046200340f581af07bd003600983b7035e012400d820d047208d411f83890086003412b840d008e01bc1f6835106c20d6c168804d070202bc14781f100a20a2a023c3b707e20fcc1bd83610b05010e1d28062801b06bc1db801b047e08ec00683510102010a006c1af076e006c11f8389009208d4011820d0026137c15b84d305ea106400684da808707041b28060803706bc00983cb00360edc02181af07e20fcc1bd825d06be160a021c1af002601b4023805f00860a6a00dc29b003601ca021c04300b501b608284a480bf09c410382b680270edc0d783570672004c19c8357035e08ac098822b06720edc0d7822d04720b44026837f06f601b200ac1af0686081c1b780150b76017c05540318062138a04bc2330af1024e035805a811f003c03e408b88e612ec00884e6810f031c02d4085819a016a032c1190319016e02d847a80c30d3409a404f88f6050c0d0804f011e0282027c1430342062405f804f03520644032809702e201840c9838503020282032c143034206241e3808b014100160d08065033a0014062809b08b6021c04280930139026e062809b08b5027e13a829b04e609f203ac3990692081c2c1402580ea0092003c125000d026e04d8024800b001401240298052009204ec187004902660a68024812b04ac012408f832a009201cc0390049022e09180248113))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313460 : (runProg 5 (evenMask 217) (s2313460,get4 s2313460 0) p2313460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h26 h28 h44 h56 h58 h59 h60 h64 h74 h84 h94 h116
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u28 (R u26 Z1398 26) 28) 60)
  have u32 := (R u60 (R u28 (R u26 Z1407 26) 28) 60)
  have u12 := (R u60 (R u28 (R u26 Z1410 26) 28) 60)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2313460 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u116 Z1861 116),Z3300,(R u1 Z15 1)⟩,⟨Z541,(R u37 Z2285 37),(R Z3970 u14 14),Z541⟩,⟨(R u84 Z948 84),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4106,(R u84 Z948 84)⟩,⟨(R Z1390 u92 92),(R u121 Z2933 121),(R Z1390 u92 92),(R Z1390 u92 92)⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R u101 Z1938 101),Z3670,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u74 Z691 74),Z2359,Z4016,(R u74 Z691 74)⟩,⟨(R Z1072 u69 69),(R u37 Z2703 37),Z4138,(R Z1072 u69 69)⟩,⟨(R u26 Z1518 26),(R u121 Z3036 121),(R u26 Z1518 26),(R u26 Z1518 26)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 Z2067 57),Z3920,(R u7 (R Z317 u5 5) 7)⟩,⟨Z794,Z2388,Z4052,Z794⟩,⟨(R u71 Z1163 71),Z2791,Z4161,(R u71 Z1163 71)⟩,⟨Z1595,(R u121 Z3143 121),Z1595,Z1595⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3948 u12 12),(R u65 Z424 65)⟩,⟨(R u65 Z847 65),Z2472,(R Z4074 u32 32),(R u65 Z847 65)⟩,⟨(R u84 Z1226 84),Z2888,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z3209 u94 94),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u101 Z1891 101),Z3310,(R u65 Z22 65)⟩,⟨(R Z597 u92 92),(R u101 Z2313 101),(R (R Z3976 u14 14) u56 56),(R Z597 u92 92)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z2592,Z4117,(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1469 u157 157),(R u121 Z2937 121),(R Z1469 u157 157),(R Z1469 u157 157)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u37 (R u7 Z1971 7) 37),Z3824,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z739 71),Z2367,(R Z4037 u27 27),(R u71 Z739 71)⟩,⟨Z1105,(R u101 Z2736 101),(R Z4143 u56 56),Z1105⟩,⟨Z1581,(R u121 Z3041 121),Z1581,Z1581⟩⟩,⟨⟨(R u71 Z327 71),(R u121 Z2093 121),Z3928,(R u71 Z327 71)⟩,⟨Z798,Z2414,Z4059,Z798⟩,⟨(R u71 Z1175 71),Z2796,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1603,Z3155,Z1603,Z1603⟩⟩,⟨⟨(R u74 Z477 74),Z2220,(R Z3953 u12 12),(R u74 Z477 74)⟩,⟨(R u26 Z873 26),Z2479,Z4080,(R u26 Z873 26)⟩,⟨(R u121 Z1274 121),Z2901,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u101 Z1898 101),Z3324,(R u65 Z31 65)⟩,⟨Z632,Z2329,Z4001,Z632⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4123,(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1494 u94 94),(R u121 Z2941 121),(R Z1494 u94 94),(R Z1494 u94 94)⟩⟩,⟨⟨Z185,(R u101 (R u71 Z1999 71) 101),(R Z3906 u27 27),Z185⟩,⟨(R u71 Z748 71),Z2372,(R Z4043 u27 27),(R u71 Z748 71)⟩,⟨(R Z1123 u94 94),Z2753,(R Z4149 u56 56),(R Z1123 u94 94)⟩,⟨Z1585,(R u57 Z3111 57),Z1585,Z1585⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3936,(R u71 Z368 71)⟩,⟨Z802,Z2432,(R Z4066 u32 32),Z802⟩,⟨(R u84 Z1215 84),Z2806,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩⟩,⟨⟨(R (R u74 Z491 74) u90 90),Z2256,(R Z3958 u12 12),(R (R u74 Z491 74) u90 90)⟩,⟨(R u84 Z894 84),Z2486,Z4090,(R u84 Z894 84)⟩,⟨(R u121 Z1280 121),(R u57 Z2923 57),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1758,Z3260,Z1758,Z1758⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R u37 Z1913 37),Z3525,(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z651 u69 69),Z2343,Z4009,(R Z651 u69 69)⟩,⟨(R Z1046 u5 5),(R u116 (R u84 Z2686 84) 116),Z4131,(R Z1046 u5 5)⟩,⟨(R Z1498 u94 94),(R u121 Z2977 121),(R Z1498 u94 94),(R Z1498 u94 94)⟩⟩,⟨⟨Z290,Z2054,Z3913,Z290⟩,⟨Z785,Z2378,(R Z4048 u27 27),Z785⟩,⟨(R Z1127 u94 94),Z2781,Z4156,(R Z1127 u94 94)⟩,⟨Z1590,(R u121 Z3136 121),Z1590,Z1590⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R u74 Z2162 74),(R (R Z3943 u12 12) u27 27),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u1 Z817 1),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z4070 u32 32),(R u1 Z817 1)⟩,⟨(R u84 Z1221 84),Z2837,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z1657 u92 92),Z3205,(R Z1657 u92 92),(R Z1657 u92 92)⟩⟩,⟨⟨Z529,Z2267,(R Z3964 u14 14),Z529⟩,⟨(R u84 Z906 84),Z2537,Z4099,(R u84 Z906 84)⟩,⟨Z1384,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z1384,Z1384⟩,⟨Z1814,Z3293,Z1814,Z1814⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u37 (R Z1888 u5 5) 37),Z3304,(R (R u1 Z18 1) u5 5)⟩,⟨(R u74 Z573 74),(R u101 Z2304 101),(R Z3972 u14 14),(R u74 Z573 74)⟩,⟨(R u84 Z952 84),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4112,(R u84 Z952 84)⟩,⟨(R Z1391 u92 92),(R u121 Z2934 121),(R Z1391 u92 92),(R Z1391 u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u101 Z1939 101),Z3703,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u74 Z696 74),Z2361,(R Z4034 u27 27),(R u74 Z696 74)⟩,⟨(R Z1075 u69 69),(R u37 Z2710 37),Z4139,(R Z1075 u69 69)⟩,⟨Z1553,(R u121 Z3037 121),Z1553,Z1553⟩⟩,⟨⟨(R u71 Z319 71),(R u57 Z2070 57),Z3922,(R u71 Z319 71)⟩,⟨Z795,Z2409,Z4053,Z795⟩,⟨(R u71 Z1167 71),Z2793,(R Z4164 u56 56),(R u71 Z1167 71)⟩,⟨Z1597,(R u121 Z3144 121),Z1597,Z1597⟩⟩,⟨⟨(R u74 Z467 74),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3950 u12 12),(R u74 Z467 74)⟩,⟨(R u65 Z849 65),Z2474,(R (R Z4075 u32 32) u56 56),(R u65 Z849 65)⟩,⟨(R u84 Z1227 84),(R u116 Z2896 116),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z3210 u94 94),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u101 Z1892 101),(R Z3311 u124 124),(R u65 Z23 65)⟩,⟨Z628,(R u101 Z2316 101),(R Z3978 u14 14),Z628⟩,⟨(R u84 Z1002 84),Z2594,Z4119,(R u84 Z1002 84)⟩,⟨(R Z1470 u157 157),(R u121 Z2938 121),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨(R u84 Z179 84),(R u37 (R u7 Z1974 7) 37),(R Z3896 u12 12),(R u84 Z179 84)⟩,⟨(R u71 Z740 71),Z2369,(R Z4038 u27 27),(R u71 Z740 71)⟩,⟨Z1108,(R u101 Z2740 101),Z4145,Z1108⟩,⟨Z1582,Z3105,Z1582,Z1582⟩⟩,⟨⟨(R u71 Z328 71),(R u121 Z2102 121),Z3930,(R u71 Z328 71)⟩,⟨Z799,Z2418,Z4060,Z799⟩,⟨(R u84 Z1209 84),Z2799,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1604,Z3158,Z1604,Z1604⟩⟩,⟨⟨(R u74 Z479 74),Z2221,(R Z3954 u12 12),(R u74 Z479 74)⟩,⟨(R u26 Z882 26),Z2482,Z4085,(R u26 Z882 26)⟩,⟨(R u121 Z1276 121),(R u116 Z2902 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1712,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u101 Z1899 101),Z3328,(R u65 Z32 65)⟩,⟨Z635,Z2332,(R Z4002 u32 32),Z635⟩,⟨(R u116 (R u84 Z1012 84) 116),Z2646,(R Z4124 u56 56),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1495 u94 94),(R u121 Z2943 121),(R Z1495 u94 94),(R Z1495 u94 94)⟩⟩,⟨⟨(R u84 Z187 84),(R u101 (R u71 Z2000 71) 101),Z3908,(R u84 Z187 84)⟩,⟨(R u71 Z749 71),Z2374,(R Z4044 u27 27),(R u71 Z749 71)⟩,⟨(R Z1124 u94 94),Z2758,Z4151,(R Z1124 u94 94)⟩,⟨Z1586,(R u57 Z3112 57),Z1586,Z1586⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3938,(R u71 Z369 71)⟩,⟨Z803,Z2434,(R Z4067 u32 32),Z803⟩,⟨Z1217,Z2824,Z1217,Z1217⟩,⟨(R (R Z1654 u92 92) u94 94),(R (R Z3183 u58 58) u190 190),(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩⟩,⟨⟨Z493,Z2258,(R Z3959 u12 12),Z493⟩,⟨Z897,Z2487,Z4092,Z897⟩,⟨(R u28 (R u26 Z1289 26) 28),(R u57 Z2924 57),(R u28 (R u26 Z1289 26) 28),(R u28 (R u26 Z1289 26) 28)⟩,⟨Z1765,Z3261,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R u101 Z1932 101),Z3613,(R u74 (R u65 Z66 65) 74)⟩,⟨Z680,Z2346,Z4010,Z680⟩,⟨Z1051,(R u116 (R u84 Z2689 84) 116),Z4132,Z1051⟩,⟨(R u26 Z1505 26),(R u121 Z2978 121),(R u26 Z1505 26),(R u26 Z1505 26)⟩⟩,⟨⟨Z293,Z2057,Z3914,Z293⟩,⟨Z787,Z2380,(R Z4049 u27 27),Z787⟩,⟨(R Z1128 u94 94),Z2783,Z4157,(R Z1128 u94 94)⟩,⟨Z1591,(R u121 Z3137 121),Z1591,Z1591⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z2170,(R Z3944 u12 12),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u1 Z830 1),Z2462,(R Z4071 u32 32),(R u1 Z830 1)⟩,⟨Z1222,Z2841,Z1222,Z1222⟩,⟨(R (R Z1658 u92 92) u94 94),(R Z3206 u94 94),(R (R Z1658 u92 92) u94 94),(R (R Z1658 u92 92) u94 94)⟩⟩,⟨⟨Z535,(R Z2270 u124 124),(R (R Z3965 u14 14) u32 32),Z535⟩,⟨Z909,Z2541,Z4100,Z909⟩,⟨Z1385,(R u121 Z2930 121),Z1385,Z1385⟩,⟨Z1817,Z3294,Z1817,Z1817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u101 Z1889 101),Z3305,(R u65 Z19 65)⟩,⟨Z577,(R u101 Z2307 101),(R Z3973 u14 14),Z577⟩,⟨Z961,(R u116 Z2568 116),Z4113,Z961⟩,⟨(R Z1392 u92 92),(R u121 Z2935 121),(R Z1392 u92 92),(R Z1392 u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u101 Z1940 101),Z3745,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z702 u94 94),Z2362,(R (R Z4035 u27 27) u32 32),(R Z702 u94 94)⟩,⟨Z1076,(R u37 Z2712 37),Z4141,Z1076⟩,⟨Z1568,(R u121 Z3038 121),Z1568,Z1568⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z2074 57),Z3924,(R u71 Z320 71)⟩,⟨Z796,Z2411,Z4055,Z796⟩,⟨(R u71 Z1169 71),Z2794,Z4167,(R u71 Z1169 71)⟩,⟨Z1598,(R u121 Z3149 121),Z1598,Z1598⟩⟩,⟨⟨(R u74 Z470 74),Z2217,(R Z3951 u12 12),(R u74 Z470 74)⟩,⟨Z859,Z2477,(R Z4077 u32 32),Z859⟩,⟨Z1228,(R u116 Z2897 116),Z1228,Z1228⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3211,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u101 Z1895 101),Z3321,(R u65 Z25 65)⟩,⟨Z629,(R u101 Z2317 101),(R Z3979 u14 14),Z629⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4120,(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1472 u157 157),(R u121 Z2939 121),(R Z1472 u157 157),(R Z1472 u157 157)⟩⟩,⟨⟨(R u84 Z181 84),(R u101 (R u71 Z1988 71) 101),(R Z3898 u14 14),(R u84 Z181 84)⟩,⟨(R u71 Z742 71),Z2370,(R Z4040 u27 27),(R u71 Z742 71)⟩,⟨Z1112,(R u101 Z2742 101),Z4147,Z1112⟩,⟨Z1583,(R u57 Z3106 57),Z1583,Z1583⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u121 Z2106 121),(R Z3932 u56 56),(R u71 (R Z333 u69 69) 71)⟩,⟨Z800,Z2420,(R Z4061 u56 56),Z800⟩,⟨Z1210,Z2800,Z1210,Z1210⟩,⟨Z1605,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1605,Z1605⟩⟩,⟨⟨(R u74 Z484 74),Z2222,(R Z3955 u12 12),(R u74 Z484 74)⟩,⟨(R u26 Z884 26),Z2484,Z4086,(R u26 Z884 26)⟩,⟨(R u121 Z1277 121),(R u116 Z2904 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1726,Z3258,Z1726,Z1726⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u101 Z1901 101),Z3388,(R u65 Z33 65)⟩,⟨Z644,Z2335,Z4004,Z644⟩,⟨(R (R u84 Z1017 84) u92 92),(R u116 (R u84 Z2680 84) 116),(R Z4125 u56 56),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z1496 u94 94),(R u121 Z2944 121),(R Z1496 u94 94),(R Z1496 u94 94)⟩⟩,⟨⟨Z287,Z2011,(R Z3909 u32 32),Z287⟩,⟨(R u71 Z751 71),Z2375,(R Z4045 u27 27),(R u71 Z751 71)⟩,⟨Z1125,Z2771,Z4153,Z1125⟩,⟨Z1588,(R u57 Z3118 57),Z1588,Z1588⟩⟩,⟨⟨Z386,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R (R Z3939 u12 12) u14 14),Z386⟩,⟨Z804,Z2435,(R Z4068 u32 32),Z804⟩,⟨(R u84 Z1219 84),(R Z2830 u56 56),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z1655 u92 92) u94 94),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩⟩,⟨⟨Z522,Z2262,(R Z3961 u14 14),Z522⟩,⟨(R u84 Z902 84),(R u57 Z2490 57),Z4094,(R u84 Z902 84)⟩,⟨(R (R (R u26 (R Z1313 u10 10) 26) u58 58) u154 154),(R u57 Z2925 57),(R (R (R u26 (R Z1313 u10 10) 26) u58 58) u154 154),(R (R (R u26 (R Z1313 u10 10) 26) u58 58) u154 154)⟩,⟨Z1773,Z3262,Z1773,Z1773⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u101 Z1933 101),Z3666,(R u65 Z67 65)⟩,⟨(R u74 Z683 74),(R Z2353 u14 14),Z4012,(R u74 Z683 74)⟩,⟨Z1054,(R u116 (R u84 Z2692 84) 116),Z4135,Z1054⟩,⟨(R u26 Z1507 26),(R u121 Z2980 121),(R u26 Z1507 26),(R u26 Z1507 26)⟩⟩,⟨⟨(R Z296 u69 69),Z2058,Z3916,(R Z296 u69 69)⟩,⟨Z788,Z2381,(R Z4050 u32 32),Z788⟩,⟨(R u7 Z1145 7),Z2788,(R Z4158 u56 56),(R u7 Z1145 7)⟩,⟨Z1592,(R u121 Z3138 121),Z1592,Z1592⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3945 u12 12) u32 32),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u65 Z843 65),Z2463,(R Z4072 u32 32),(R u65 Z843 65)⟩,⟨Z1223,Z2855,Z1223,Z1223⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z3207 u94 94),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z538,(R Z2273 u124 124),(R Z3967 u14 14),Z538⟩,⟨Z917,Z2560,Z4102,Z917⟩,⟨(R Z1388 u92 92),(R u121 Z2931 121),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R (R Z1839 u44 44) u52 52) u164 164),Z3298,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z1839 u44 44) u52 52) u164 164)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u101 Z1890 101),Z3306,(R u65 Z21 65)⟩,⟨Z579,(R u101 Z2310 101),(R Z3975 u14 14),Z579⟩,⟨Z969,(R u116 Z2570 116),Z4115,Z969⟩,⟨Z1393,(R u121 Z2936 121),Z1393,Z1393⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u101 Z1941 101),Z3756,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z723 7),Z2365,(R Z4036 u27 27),(R u7 Z723 7)⟩,⟨Z1083,(R u37 Z2719 37),Z4142,Z1083⟩,⟨Z1580,(R u121 Z3040 121),Z1580,Z1580⟩⟩,⟨⟨(R u71 Z321 71),Z2086,Z3926,(R u71 Z321 71)⟩,⟨Z797,Z2412,Z4056,Z797⟩,⟨(R u71 Z1172 71),Z2795,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1600,(R u121 Z3150 121),Z1600,Z1600⟩⟩,⟨⟨(R u74 Z473 74),Z2218,(R Z3952 u12 12),(R u74 Z473 74)⟩,⟨Z864,Z2478,(R Z4078 u32 32),Z864⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2899,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u101 Z1896 101),Z3322,(R u65 Z26 65)⟩,⟨Z631,Z2325,(R Z4000 u27 27),Z631⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4121,(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1487,(R u121 Z2940 121),Z1487,Z1487⟩⟩,⟨⟨(R u84 Z184 84),(R u101 (R u71 Z1997 71) 101),Z3902,(R u84 Z184 84)⟩,⟨(R u71 Z745 71),Z2371,(R Z4041 u27 27),(R u71 Z745 71)⟩,⟨Z1121,Z2748,Z4148,Z1121⟩,⟨Z1584,(R u57 Z3110 57),Z1584,Z1584⟩⟩,⟨⟨(R u7 Z341 7),Z2117,Z3935,(R u7 Z341 7)⟩,⟨Z801,Z2430,(R Z4065 u32 32),Z801⟩,⟨(R u84 Z1213 84),Z2804,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1641,(R (R (R Z3180 u58 58) u64 64) u190 190),Z1641,Z1641⟩⟩,⟨⟨(R (R u74 Z490 74) u90 90),Z2253,(R (R Z3956 u12 12) u56 56),(R (R u74 Z490 74) u90 90)⟩,⟨(R u84 Z891 84),Z2485,Z4088,(R u84 Z891 84)⟩,⟨(R u121 Z1279 121),Z2909,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1755,Z3259,Z1755,Z1755⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u101 (R Z1904 u69 69) 101),Z3524,(R (R u65 Z34 65) u69 69)⟩,⟨(R Z647 u69 69),Z2341,Z4007,(R Z647 u69 69)⟩,⟨Z1023,(R u116 (R u84 Z2683 84) 116),Z4129,Z1023⟩,⟨(R Z1497 u94 94),(R u121 Z2945 121),(R Z1497 u94 94),(R Z1497 u94 94)⟩⟩,⟨⟨Z288,Z2051,(R Z3910 u32 32),Z288⟩,⟨Z758,Z2376,(R (R Z4046 u27 27) u56 56),Z758⟩,⟨(R Z1126 u94 94),Z2780,(R Z4154 u56 56),(R Z1126 u94 94)⟩,⟨Z1589,(R u121 Z3132 121),Z1589,Z1589⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R Z3941 u12 12),(R u1 Z405 1)⟩,⟨Z808,(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z4069 u32 32),Z808⟩,⟨(R u84 Z1220 84),Z2834,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z1656 u94 94),Z3187,(R Z1656 u94 94),(R Z1656 u94 94)⟩⟩,⟨⟨Z525,Z2264,(R (R Z3963 u14 14) u27 27),Z525⟩,⟨(R u84 Z903 84),(R u121 Z2532 121),(R Z4096 u56 56),(R u84 Z903 84)⟩,⟨Z1378,(R u57 Z2926 57),Z1378,Z1378⟩,⟨Z1813,Z3292,Z1813,Z1813⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R u101 Z1934 101),Z3668,(R u74 (R u65 Z69 65) 74)⟩,⟨Z687,Z2358,(R Z4013 u56 56),Z687⟩,⟨Z1058,(R (R u116 Z2694 116) u124 124),(R Z4136 u56 56),Z1058⟩,⟨Z1509,(R (R Z2998 u90 90) u124 124),Z1509,Z1509⟩⟩,⟨⟨(R Z298 u69 69),Z2064,Z3919,(R Z298 u69 69)⟩,⟨Z790,Z2382,Z4051,Z790⟩,⟨(R u7 Z1148 7),Z2790,Z4160,(R u7 Z1148 7)⟩,⟨Z1594,(R u121 Z3142 121),Z1594,Z1594⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3947 u12 12),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u65 Z845 65),Z2465,(R Z4073 u32 32),(R u65 Z845 65)⟩,⟨(R u84 Z1225 84),(R u116 Z2886 116),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z3208 u94 94),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨Z540,(R Z2275 u124 124),(R Z3968 u14 14),Z540⟩,⟨(R u84 Z945 84),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4105,(R u84 Z945 84)⟩,⟨(R Z1389 u92 92),(R u121 Z2932 121),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R (R Z1842 u44 44) u52 52) u164 164),Z3299,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z1842 u44 44) u52 52) u164 164)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2313460 ok2313460)
