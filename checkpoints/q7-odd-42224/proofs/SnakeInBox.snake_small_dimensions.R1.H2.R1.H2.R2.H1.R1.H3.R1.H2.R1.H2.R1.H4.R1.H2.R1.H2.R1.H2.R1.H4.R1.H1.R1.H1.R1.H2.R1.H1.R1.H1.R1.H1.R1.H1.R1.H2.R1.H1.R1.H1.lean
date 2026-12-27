import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2478469 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 100065759117336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517145063557) (lf 8043744303020015894674) (lf 2039929)) (node (node (lf 927837191354318982) (lf 126456320278586) (lf 927837191354318982) (lf 927837191354318982)) (lf 1351139265060569100) (lf 8389369947) (lf 3326211)) (node (node (lf 84023517438318590189256710) (lf 138555109113976) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1396146124410372118) (lf 8634112179769926238370) (lf 3359035)) (node (lf 10805829783) (lf 4765294601) (lf 8255299691) (lf 3309935))) (node (node (node (lf 4630814725) (lf 102265856147496) (lf 4630814725) (lf 4630814725)) (lf 88859811120685952352403462) (lf 990910679573217428) (lf 8389615675)) (node (node (lf 1812111379) (lf 1966275) (lf 1812111379) (lf 1812111379)) (lf 16040583343) (lf 139103053717709) (lf 3244303)) (node (lf 18143619768329) (lf 138001528627387) (lf 1892455) (lf 3457353)) (node (lf 6509830169) (lf 1925325) (lf 8389501005) (lf 3219847))) (node (node (node (lf 1237127) (lf 13087703092) (lf 1237127) (lf 1237127)) (lf 10920688686960707141640) (lf 999917878962077846) (lf 1711436586065690716)) (node (node (lf 46732801122323) (lf 1966287) (lf 46732801122323) (lf 46732801122323)) (lf 3959873587) (lf 1843297) (lf 3522841)) (node (lf 972865490711134356) (lf 21475229728) (lf 1071984270166999206) (lf 3408215)) (node (lf 2886000675) (lf 14832738501) (lf 132507192090855) (lf 10201653272))) (node (node (node (lf 756683911430455428) (lf 116560447045686) (lf 756683911430455428) (lf 756683911430455428)) (lf 1044931881915957384) (lf 6376087579) (lf 25636487262)) (node (node (lf 117108257235077) (lf 136353804124246) (lf 117108257235077) (lf 117108257235077)) (lf 169328347856932) (lf 9445746397716005191840) (lf 3391789)) (node (lf 6241394715) (lf 6778560517) (lf 136904835916005) (lf 3228003)) (node (lf 3557072931) (lf 6510223377) (lf 9445818464106941382832) (lf 14362001415)))) (node (node (node (node (lf 1597573) (lf 10201194520) (lf 1597573) (lf 1597573)) (lf 810740302977712260) (lf 1531274456545771540) (lf 25233924200)) (node (node (lf 5435957257) (lf 1695939) (lf 5435957257) (lf 5435957257)) (lf 7449485359) (lf 6510321741) (lf 3424517)) (node (lf 118207768879251) (lf 855784546461073558) (lf 13134550210374361710628) (lf 3350935)) (node (lf 12819095707) (lf 5436383241) (lf 15906726115) (lf 3391859))) (node (node (node (lf 13221568645) (lf 13892911144) (lf 13221568645) (lf 13221568645)) (lf 100617059377319) (lf 1761367) (lf 8255266875)) (node (node (lf 5570224147) (lf 16913031292) (lf 5570224147) (lf 5570224147)) (lf 401449) (lf 6510338139) (lf 3440913)) (node (lf 1261021641035644936) (lf 139100906021045) (lf 61029808136231) (lf 3244363)) (node (lf 2214797329) (lf 1925315) (lf 139104396091621) (lf 3441021))) (node (node (node (lf 1140924421) (lf 117659824472116) (lf 1140924421) (lf 1140924421)) (lf 10920940892388331929608) (lf 119311441764505) (lf 141304224653501)) (node (node (lf 29138736029701) (lf 16913129596) (lf 29138736029701) (lf 29138736029701)) (lf 3959840787) (lf 1585320401457348688) (lf 3522845)) (node (lf 1269787) (lf 680003) (lf 1908841) (lf 3539287)) (node (lf 11476967587) (lf 663631) (lf 1080995317645164718) (lf 12080701492))) (node (node (node (lf 630797) (lf 126456051843126) (lf 630797) (lf 630797)) (lf 3959775267) (lf 14832853147) (lf 141304224686305)) (node (node (lf 954846693886673028) (lf 16107962464) (lf 954846693886673028) (lf 954846693886673028)) (lf 169328347742228) (lf 6913040483) (lf 3375413)) (node (lf 6241296397) (lf 125908377247941) (lf 136904835915945) (lf 3457381)) (node (lf 2751766533) (lf 1008921229322190992) (lf 1007667) (lf 15301640199)))) (node (node (node (node (lf 1597587) (lf 123155503644696) (lf 1597587) (lf 1597587)) (lf 56627600613411) (lf 121510599237843) (lf 17181909224)) (node (node (lf 10805715085) (lf 14362894422) (lf 10805715085) (lf 10805715085)) (lf 11879702699) (lf 8389369941) (lf 3522821)) (node (lf 118209782145171) (lf 104465886920854) (lf 130307766132933) (lf 3473729)) (node (lf 14966841503) (lf 1477237857080344584) (lf 9224444023324234498218) (lf 3375481))) (node (node (node (lf 13221798021) (lf 125355600674856) (lf 13221798021) (lf 13221798021)) (lf 6715398561535624495238) (lf 1540282755446358038) (lf 16980598971)) (node (node (lf 14161207443) (lf 14362992726) (lf 14161207443) (lf 14161207443)) (lf 132503030800529) (lf 6376087639) (lf 3211543)) (node (lf 84122774184073) (lf 105015911309471) (lf 13208364209916567142438) (lf 3211601)) (node (lf 123705863905425) (lf 5436448837) (lf 1135039063399416036) (lf 3359103))) (node (node (node (lf 1677860873) (lf 16107601972) (lf 1677860873) (lf 1677860873)) (lf 128104447402149) (lf 136904298930389) (lf 1153060609606910140)) (node (node (lf 5704425477) (lf 126458065109076) (lf 5704425477) (lf 5704425477)) (lf 12148170899) (lf 1585320401323032608) (lf 3260711)) (node (lf 6107389979) (lf 1728707) (lf 8121032807) (lf 3342687)) (node (lf 15235080355) (lf 1712335) (lf 141303419363505) (lf 12483354682))) (node (node (node (lf 1302673) (lf 12482797626) (lf 1302673) (lf 1302673)) (lf 128655344124075) (lf 14698569883) (lf 141303889133792)) (node (node (lf 47830433718291) (lf 16107995236) (lf 47830433718291) (lf 47830433718291)) (lf 103366241173652) (lf 6913024035) (lf 3506485)) (node (lf 1302559) (lf 954875284410613892) (lf 136905372803241) (lf 3408231)) (node (lf 55528088969221) (lf 5704933395) (lf 1666398938913718322) (lf 1966087)))) (node (node (node (node (lf 2483101701) (lf 136349643374616) (lf 2483101701) (lf 2483101701)) (lf 56628540137507) (lf 121510599237781) (lf 2056315)) (node (node (lf 11879587985) (lf 15302418532) (lf 11879587985) (lf 11879587985)) (lf 11745452199) (lf 139103053766869) (lf 3211529)) (node (lf 7896026205551489900678) (lf 1414197357163462698) (lf 1062977070778040484) (lf 3342663)) (node (lf 53328528793625) (lf 12175328519692063703106) (lf 8389501035) (lf 3473785))) (node (node (node (lf 188423) (lf 138549740404776) (lf 188423) (lf 188423)) (lf 26940786663461) (lf 119311441649815) (lf 2072701)) (node (node (lf 29138736029715) (lf 15302516836) (lf 29138736029715) (lf 29138736029715)) (lf 3691421747) (lf 123710025195735) (lf 3408153)) (node (lf 119307817394325) (lf 2621488) (lf 128108608413863) (lf 3473749)) (node (lf 123156108083344) (lf 7315497029) (lf 1957999) (lf 3473791))) (node (node (node (lf 92918464454789) (lf 12214362166) (lf 92918464454789) (lf 92918464454789)) (lf 128104447385737) (lf 1117015867454570708) (lf 8255299679)) (node (node (lf 99516071190675) (lf 123159664394326) (lf 99516071190675) (lf 99516071190675)) (lf 12550824099) (lf 123709890896033) (lf 3408169)) (node (lf 102265185853586) (lf 6778626117) (lf 66527500738601) (lf 3490145)) (node (lf 1351717) (lf 1712209) (lf 9445818464107210014928) (lf 1105999))) (node (node (node (lf 1433735) (lf 116560715481146) (lf 1433735) (lf 1433735)) (lf 7315218469) (lf 68725987057755) (lf 3252619)) (node (node (lf 47830836371475) (lf 136354877866086) (lf 47830836371475) (lf 47830836371475)) (lf 1499191) (lf 15369789603) (lf 3424567)) (node (lf 2080595991) (lf 98531217821735768159698950) (lf 1925227) (lf 3539303)) (node (lf 55528894275589) (lf 14698586323) (lf 1859795) (lf 16912449543))))) (node (node (node (node (node (lf 1106053) (lf 102264782405656) (lf 1106053) (lf 1106053)) (lf 125906229469349) (lf 1744981) (lf 25233924200)) (node (node (lf 1187857) (lf 16107651130) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 53332555767885) (lf 3350935)) (node (lf 84023517546408279781031942) (lf 170427993604118) (lf 1876069) (lf 3391803)) (node (lf 12819112095) (lf 7047094343) (lf 7449960491) (lf 3342703))) (node (node (node (lf 78582687194285503361908741) (lf 11274838056) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 96218610196643) (lf 972894631594852500) (lf 1007723)) (node (node (lf 3422724115) (lf 16643981379) (lf 3422724115) (lf 3422724115)) (lf 1450033) (lf 1135030266232520908) (lf 3260687)) (node (lf 10330320810210796666888) (lf 9224227824150620029098) (lf 61029942616135) (lf 3490121)) (node (lf 270353) (lf 1794255) (lf 132507057873125) (lf 3375485))) (node (node (node (lf 1368199) (lf 12080242740) (lf 1368199) (lf 1368199)) (lf 10920940892388331929636) (lf 999917328870719638) (lf 208915598770268)) (node (node (lf 1677893637) (lf 16643981391) (lf 1677893637) (lf 1677893637)) (lf 3691405347) (lf 53332690051153) (lf 3277083)) (node (lf 972861642219094152) (lf 1597507) (lf 1044962122311188646) (lf 3424599)) (node (lf 6644097059) (lf 15906480325) (lf 132507192090799) (lf 11274616839))) (node (node (node (lf 139277) (lf 117659958689846) (lf 139277) (lf 139277)) (lf 1044931881915941000) (lf 8255135771) (lf 210014909087838)) (node (node (lf 117110136316053) (lf 138552827412566) (lf 117110136316053) (lf 117110136316053)) (lf 169328347856916) (lf 9445746397716005126304) (lf 3440941)) (node (lf 6241345557) (lf 55531042086981) (lf 128108608659625) (lf 3375461)) (node (lf 6778298403) (lf 12396644407632502292496) (lf 9445818463007429755056) (lf 14362402902)))) (node (node (node (node (lf 1204359) (lf 13892780056) (lf 1204359) (lf 1204359)) (lf 1026913085091496068) (lf 1531270608053633044) (lf 25233924200)) (node (node (lf 3288604689) (lf 14227767363) (lf 3288604689) (lf 3288604689)) (lf 3154468903) (lf 8389402717) (lf 3449251)) (node (lf 100615985504407) (lf 104465887019174) (lf 13134568224772871192612) (lf 3375425)) (node (lf 14966579355) (lf 7046995977) (lf 16846266603) (lf 3424627))) (node (node (node (lf 10000375941) (lf 116559507521576) (lf 10000375941) (lf 10000375941)) (lf 127005875314855) (lf 52232641470487) (lf 8255135803)) (node (node (lf 10134659219) (lf 14227767375) (lf 10134659219) (lf 10134659219)) (lf 401425) (lf 6510338135) (lf 3457297)) (node (lf 1261025489527685128) (lf 12685099188) (lf 13208364209916567371846) (lf 3260747)) (node (lf 6509830169) (lf 1925339) (lf 132507057823949) (lf 3473789))) (node (node (node (lf 22541666164741) (lf 123157382692916) (lf 22541666164741) (lf 22541666164741)) (lf 10920940892388331913224) (lf 136904298930391) (lf 141304224522429)) (node (node (lf 46730922074117) (lf 117661971955796) (lf 46730922074117) (lf 46730922074117)) (lf 12282405043) (lf 1585320401457348640) (lf 3522847)) (node (lf 2080595987) (lf 811075) (lf 66527500755045) (lf 3359067)) (node (lf 12013838499) (lf 647239) (lf 1076488969238724782) (lf 12214255623))) (node (node (node (lf 9664831620) (lf 16107618358) (lf 9664831620) (lf 9664831620)) (lf 7181131819) (lf 14967070931) (lf 141303956250849)) (node (node (lf 954862087049461892) (lf 136354475212896) (lf 954862087049461892) (lf 954862087049461892)) (lf 103915996995733) (lf 7181475939) (lf 3391797)) (node (lf 1279072873855795220) (lf 117111747289221) (lf 136905372803301) (lf 3506533)) (node (lf 6778331173) (lf 1728595) (lf 811091) (lf 15301927012)))) (node (node (node (node (lf 1597603) (lf 125354526933016) (lf 1597603) (lf 1597603)) (lf 30239724216359) (lf 119311307530437) (lf 17181909208)) (node (node (lf 10805715081) (lf 15033172035) (lf 10805715081) (lf 10805715081)) (lf 11879702695) (lf 8389369933) (lf 3547567)) (node (lf 118209782210711) (lf 855784546461073558) (lf 130307766132901) (lf 3506497)) (node (lf 1318945) (lf 1477237857751449608) (lf 1941613) (lf 3408249))) (node (node (node (lf 7231862348606289805445) (lf 126455112319016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8486285992611741450374) (lf 1540278906820018198) (lf 16846250171)) (node (node (lf 7748434236364146507923) (lf 15033172047) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318457376912) (lf 52232909938719) (lf 3227927)) (node (lf 119307280507029) (lf 105015844126878) (lf 13208364209366475784230) (lf 3375445)) (node (lf 88521290481808) (lf 6241787981) (lf 1080994218402152652) (lf 3383707))) (node (node (node (lf 2751602697) (lf 136351522422836) (lf 2751602697) (lf 2751602697)) (lf 128104984289447) (lf 123709622493337) (lf 1153060609606779068)) (node (node (lf 5704687637) (lf 16107864148) (lf 5704687637) (lf 5704687637)) (lf 12550856883) (lf 141302345490593) (lf 3309863)) (node (lf 10404369013426501148690) (lf 1859779) (lf 66527500754985) (lf 3375457)) (node (lf 12013887651) (lf 1695943) (lf 141303419347177) (lf 1597447))) (node (node (node (lf 1433745) (lf 13087752250) (lf 1433745) (lf 1433745)) (lf 3288686629) (lf 9224371956933029675162) (lf 3162371)) (node (node (lf 30238650343447) (lf 136354743648356) (lf 30238650343447) (lf 30238650343447)) (lf 99517749035156) (lf 106993846205060452603936802) (lf 3522869)) (node (lf 2214846491) (lf 1026932878448541828) (lf 1080992019110461608) (lf 3424615)) (node (lf 3557072901) (lf 6107619411) (lf 2056419) (lf 1966215)))) (node (node (node (node (lf 4630618117) (lf 138548666662936) (lf 4630618117) (lf 4630618117)) (lf 56628540203047) (lf 119311307415701) (lf 1024123)) (node (node (lf 14027071633) (lf 15435874371) (lf 14027071633) (lf 14027071633)) (lf 12819226795) (lf 123709890928845) (lf 3227913)) (node (lf 7896026205551422750854) (lf 1414197357163462682) (lf 1044961022799544484) (lf 3375433)) (node (lf 6509830175) (lf 1695949) (lf 68726792429645) (lf 3506553))) (node (node (node (lf 319495) (lf 100067638165556) (lf 319495) (lf 319495)) (lf 22542605918217) (lf 999917878962176198) (lf 1711436586065690716)) (node (node (lf 46730922074131) (lf 15435874383) (lf 46730922074131) (lf 46730922074131)) (lf 3959857203) (lf 123710025162911) (lf 3424537)) (node (lf 119307280490633) (lf 2621472) (lf 131407143526599) (lf 3490133)) (node (lf 1335331) (lf 7315628109) (lf 7449960551) (lf 3506559))) (node (node (node (lf 92919001325701) (lf 13087719478) (lf 92919001325701) (lf 92919001325701)) (lf 792726454291169416) (lf 1008925627905638552) (lf 210014909087838)) (node (node (lf 117108257235091) (lf 125358687682646) (lf 117108257235091) (lf 117108257235091)) (lf 12550824083) (lf 141302345474209) (lf 3424553)) (node (lf 119857371898002) (lf 5167947781) (lf 7047258153) (lf 3514795)) (node (lf 2751766563) (lf 6510223437) (lf 9445818464107210014896) (lf 1695879))) (node (node (node (lf 1433759) (lf 117660227125306) (lf 1433759) (lf 1433759)) (lf 7315267621) (lf 6510321755) (lf 3260675)) (node (node (lf 47832446984211) (lf 138553901154406) (lf 47832446984211) (lf 47832446984211)) (lf 30239992635415) (lf 15772475619) (lf 3473719)) (node (lf 6375596055) (lf 963883583311200390) (lf 7449976939) (lf 3211631)) (node (lf 99517145063587) (lf 14295916691) (lf 1859763) (lf 16912539772))))) (node (node (node (node (node (lf 1204357) (lf 10201096216) (lf 1204357) (lf 1204357)) (lf 125905424130181) (lf 46734814781461) (lf 25233924200)) (node (node (lf 2214731789) (lf 136351925076026) (lf 2214731789) (lf 2214731789)) (lf 3288719403) (lf 68725987057749) (lf 3391749)) (node (lf 87421443301523) (lf 105015642841255) (lf 13134568226422340206660) (lf 3440955)) (node (lf 14966595743) (lf 5436399625) (lf 7181459499) (lf 3482023))) (node (node (node (lf 10000343173) (lf 13087604776) (lf 10000343173) (lf 10000343173)) (lf 100616656707747) (lf 990909030104334484) (lf 1007707)) (node (node (lf 1812127763) (lf 16644595832) (lf 1812127763) (lf 1812127763)) (lf 401455) (lf 1826911) (lf 3293455)) (node (lf 10330320810210796666888) (lf 9224218816401005428890) (lf 61029942616103) (lf 3539273)) (node (lf 6509830161) (lf 1925327) (lf 139104396091627) (lf 3391869))) (node (node (node (lf 1630343) (lf 13893009460) (lf 1630343) (lf 1630343)) (lf 89464347790445215167578120) (lf 123709622509781) (lf 141304224768237)) (node (node (lf 3556974613) (lf 16644694136) (lf 3556974613) (lf 3556974613)) (lf 3691405331) (lf 53332690051105) (lf 3391773)) (node (lf 972865490711134344) (lf 565315) (lf 1071984270166769830) (lf 3473751)) (node (lf 6644129827) (lf 15906611405) (lf 132507192058031) (lf 11275395112))) (node (node (node (lf 5167521805) (lf 123157516910646) (lf 5167521805) (lf 5167521805)) (lf 1400875) (lf 104576584825608357357961242) (lf 141304224751857)) (node (node (lf 117110136283269) (lf 125359358771296) (lf 117110136283269) (lf 117110136283269)) (lf 1387137825643986964) (lf 9445746396616225063072) (lf 3457325)) (node (lf 2214764557) (lf 46734412128261) (lf 136905372803303) (lf 3391845)) (node (lf 55528894275619) (lf 132506252353741) (lf 1007715) (lf 15033171975)))) (node (node (node (node (lf 1335431) (lf 116558433779736) (lf 1335431) (lf 1335431)) (lf 1368103) (lf 12544200348022960848916) (lf 141303956185305)) (node (node (lf 5436219409) (lf 14228676692) (lf 5436219409) (lf 5436219409)) (lf 7449468971) (lf 68725718556749) (lf 3482023)) (node (lf 118208171548823) (lf 104465887019158) (lf 13134568226422339960868) (lf 3408193)) (node (lf 12819095703) (lf 7047094281) (lf 15906726059) (lf 3506547))) (node (node (node (lf 11074183301) (lf 117659019165736) (lf 11074183301) (lf 11074183301)) (lf 127005875298467) (lf 52232641372183) (lf 16980599019)) (node (node (lf 10403094675) (lf 14228774996) (lf 10403094675) (lf 10403094675)) (lf 3288670225) (lf 53332690001951) (lf 3490065)) (node (lf 1261025489527668744) (lf 16912982202) (lf 13208364209916567371814) (lf 3342667)) (node (lf 6509830161) (lf 1053962173398220994) (lf 139104396091597) (lf 3506557))) (node (node (node (lf 1677795333) (lf 125356405981236) (lf 1677795333) (lf 1677795333)) (lf 97318121824421) (lf 123709622509721) (lf 139104127525053)) (node (node (lf 46732801155093) (lf 123159530176596) (lf 46732801155093) (lf 46732801155093)) (lf 12550840499) (lf 12986944728738600452128) (lf 3211559)) (node (lf 3959676955) (lf 1614019) (lf 7047274597) (lf 3277151)) (node (lf 15235063971) (lf 778319) (lf 141303419363565) (lf 12214919222))) (node (node (node (lf 9961593105864873607174) (lf 136351656640566) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129205167022243) (lf 16846151899) (lf 141304157634784)) (node (node (lf 1237015) (lf 138553498501216) (lf 1237015) (lf 1237015)) (lf 103915996881045) (lf 6778806307) (lf 3424565)) (node (lf 1279072873453092876) (lf 125908377182341) (lf 132506789388457) (lf 3539301)) (node (lf 29139809902597) (lf 5839167571) (lf 811059) (lf 15435874311)))) (node (node (node (node (lf 873787397950718084) (lf 126454038577176) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628003282983) (lf 119311307530389) (lf 16712007896)) (node (node (lf 11879456905) (lf 15033983072) (lf 11879456905) (lf 11879456905)) (lf 12819243183) (lf 123709890978005) (lf 3383707)) (node (lf 6715326495144419672198) (lf 1531963) (lf 128108474179749) (lf 3522881)) (node (lf 270367) (lf 1477237857751433224) (lf 68726792478821) (lf 3424633))) (node (node (node (lf 1105927) (lf 16107503656) (lf 1105927) (lf 1105927)) (lf 8486322024707295297670) (lf 1540282755446259734) (lf 16846119099)) (node (node (lf 1220629) (lf 15034081376) (lf 1220629) (lf 1220629)) (lf 131953275027600) (lf 6376054815) (lf 3277079)) (node (lf 88520954929289) (lf 105015575691422) (lf 131407277777095) (lf 3391829)) (node (lf 123156108132504) (lf 5436448781) (lf 1135037413930598604) (lf 3408255))) (node (node (node (lf 2751668233) (lf 138550545711156) (lf 2751668233) (lf 2751668233)) (lf 128104447402121) (lf 136903762026649) (lf 1139548160517701820)) (node (node (lf 46732801122309) (lf 136353669906516) (lf 46732801122309) (lf 46732801122309)) (lf 12282388643) (lf 123709890961617) (lf 3326247)) (node (lf 102815008776339) (lf 1613893) (lf 7047274537) (lf 3408225)) (node (lf 15235113123) (lf 1827023) (lf 141303419347121) (lf 1105987))) (node (node (node (lf 1695889) (lf 12482895930) (lf 1695889) (lf 1695889)) (lf 3288686605) (lf 1810525) (lf 3195139)) (node (node (lf 47830836387863) (lf 138553766936676) (lf 47830836387863) (lf 47830836387863)) (lf 846776247694688404) (lf 15504023779) (lf 3359031)) (node (lf 2214846487) (lf 1630279) (lf 1117020816129425576) (lf 3457383)) (node (lf 6778429477) (lf 5839151123) (lf 2056403) (lf 16643981319)))) (node (node (node (node (lf 2483200005) (lf 98967321215016) (lf 2483200005) (lf 2483200005)) (lf 88858040197222780681601030) (lf 121510330671253) (lf 8389615723)) (node (node (lf 1204243) (lf 15436636262) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 139103322218709) (lf 3162383)) (node (lf 1253401) (lf 1414197357163397146) (lf 1062975421309026468) (lf 3408201)) (node (lf 2214797329) (lf 1679555) (lf 8389501029) (lf 3539321))) (node (node (node (lf 581639) (lf 102266661453876) (lf 581639) (lf 581639)) (lf 26940786663433) (lf 999917878962176150) (lf 208915598884972)) (node (node (lf 3556941843) (lf 15436734566) (lf 3556941843) (lf 3556941843)) (lf 3557187619) (lf 1008928926708908190) (lf 3473689)) (node (lf 720660063086346376) (lf 21475229728) (lf 127008828350631) (lf 3539285)) (node (lf 2617548835) (lf 14027432133) (lf 7449927727) (lf 3539327))) (node (node (node (lf 92919001391241) (lf 12214460470) (lf 92919001391241) (lf 92919001391241)) (lf 1044931881915957412) (lf 6376104027) (lf 25636585582)) (node (node (lf 117110136283283) (lf 126458199326806) (lf 117110136283283) (lf 117110136283283)) (lf 1482805) (lf 9445746397716005191888) (lf 3457321)) (node (lf 119859250970779) (lf 6778691653) (lf 8121032745) (lf 3539297)) (node (lf 29139809902627) (lf 5436448785) (lf 8892402629997261095088) (lf 14227767303))) (node (node (node (lf 1695903) (lf 123157785346106) (lf 1695903) (lf 1695903)) (lf 1351106279309082636) (lf 68725718605909) (lf 3285391)) (node (node (lf 47832447049751) (lf 16644964472) (lf 47832447049751) (lf 47832447049751)) (lf 170427993702438) (lf 15504007331) (lf 3506487)) (node (lf 10551960966121102983190) (lf 1035941177349128326) (lf 7315742763) (lf 3244399)) (node (lf 125905424130211) (lf 14698602707) (lf 1728691) (lf 92369177608216))))) (node (node (node (node (node (lf 1335429) (lf 13087473688) (lf 1335429) (lf 1335429)) (lf 125906229436549) (lf 1531274456545771588) (lf 3080313)) (node (node (lf 3288473613) (lf 138550948364346) (lf 3288473613) (lf 3288473613)) (lf 3288719399) (lf 6510321749) (lf 3416479)) (node (lf 100615582834835) (lf 105015642742935) (lf 13134568226422340206628) (lf 3522875)) (node (lf 10671579287) (lf 7047094341) (lf 16040960235) (lf 3359091))) (node (node (node (lf 11074084997) (lf 11274936360) (lf 11074084997) (lf 11074084997)) (lf 127004935774371) (lf 990910679573102740) (lf 1007675)) (node (node (lf 3422740499) (lf 16912449603) (lf 3422740499) (lf 3422740499)) (lf 3288719401) (lf 53332690034775) (lf 3326223)) (node (lf 1261025489527685140) (lf 9224227823600260169882) (lf 61029808365607) (lf 3195211)) (node (lf 794657) (lf 1794243) (lf 139104127639781) (lf 3416479))) (node (node (node (lf 1122313) (lf 116560312827956) (lf 1122313) (lf 1122313)) (lf 10920940888539839889416) (lf 136903762043093) (lf 139105067180221)) (node (node (lf 5704458261) (lf 16912449615) (lf 5704458261) (lf 5704458261)) (lf 3959840803) (lf 53332555735073) (lf 3440925)) (node (lf 972865490711117960) (lf 581699) (lf 1071983720075411622) (lf 3490135)) (node (lf 11208532131) (lf 8707854109071898083468) (lf 1080995317913600174) (lf 12080021511))) (node (node (node (lf 106501) (lf 125356540198966) (lf 106501) (lf 106501)) (lf 3959808043) (lf 14967087323) (lf 141304224751841)) (node (node (lf 810731505810817156) (lf 126458870415456) (lf 810731505810817156) (lf 810731505810817156)) (lf 1387137825643986964) (lf 1859683) (lf 3522861)) (node (lf 6241394709) (lf 55531042021381) (lf 132506789404841) (lf 3424613)) (node (lf 3557105701) (lf 132506252353681) (lf 1007699) (lf 15033491552)))) (node (node (node (node (lf 1335443) (lf 117657945423896) (lf 1335443) (lf 1335443)) (lf 30239321546787) (lf 1531274456545656852) (lf 140754200363224)) (node (node (lf 82209907429036952849055752) (lf 14362001475) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7449468967) (lf 6241820749) (lf 3514795)) (node (lf 118209782161559) (lf 100617260679318) (lf 130307497681093) (lf 3440961)) (node (lf 14966579351) (lf 1477237857751449668) (lf 16846282987) (lf 3252619))) (node (node (node (lf 13221666949) (lf 123156577386536) (lf 13221666949) (lf 13221666949)) (lf 127005875364007) (lf 1540282755446358086) (lf 16980599003)) (node (node (lf 10403111059) (lf 14362001487) (lf 10403111059) (lf 10403111059)) (lf 132503030849705) (lf 6510338079) (lf 3326229)) (node (lf 88520954929301) (lf 105015911309487) (lf 13208337187768711561254) (lf 3178833)) (node (lf 123705863954585) (lf 1679437) (lf 139104127590605) (lf 3539325))) (node (node (node (lf 2751537157) (lf 126455917625396) (lf 2751537157) (lf 2751537157)) (lf 92919941079177) (lf 136903762043033) (lf 1153060609606910172)) (node (node (lf 3556941829) (lf 125358553464916) (lf 3556941829) (lf 3556941829)) (lf 12148170915) (lf 1585320401457250336) (lf 3227943)) (node (lf 3959644179) (lf 1630403) (lf 57731273498665) (lf 3318163)) (node (lf 11476983971) (lf 909391) (lf 132507192107185) (lf 12482723847))) (node (node (node (lf 1187975) (lf 138550679928886) (lf 1187975) (lf 1187975)) (lf 128654538793122) (lf 14967070875) (lf 141304157569248)) (node (node (lf 30238247673875) (lf 126459138850916) (lf 30238247673875) (lf 30238247673875)) (lf 103366241173668) (lf 7181492323) (lf 3473717)) (node (lf 1279072873855746060) (lf 1026937276964839618) (lf 136904835899561) (lf 3359079)) (node (lf 55528894308389) (lf 6107603027) (lf 679987) (lf 15436144742)))) (node (node (node (node (lf 1089541) (lf 16107372568) (lf 1089541) (lf 1089541)) (lf 56628540153895) (lf 121510599237829) (lf 140754200363224)) (node (node (lf 14026940553) (lf 15301640259) (lf 14026940553) (lf 14026940553)) (lf 16040468655) (lf 139103322218715) (lf 3178761)) (node (lf 7895918115861830975622) (lf 1414162721943142426) (lf 1062977070778040516) (lf 3547567)) (node (lf 2214846489) (lf 876635) (lf 7315742821) (lf 3449251))) (node (node (node (lf 73735) (lf 136350717116456) (lf 73735) (lf 73735)) (lf 1384489) (lf 119311441748119) (lf 1135045110511911098)) (node (node (lf 1677893651) (lf 15301640271) (lf 1677893651) (lf 1677893651)) (lf 1466419) (lf 105784551419033653416149022) (lf 3375385)) (node (lf 119307280507017) (lf 21475229728) (lf 131407277777063) (lf 3424597)) (node (lf 123156108132496) (lf 6241755205) (lf 1135039063399366860) (lf 3441023))) (node (node (node (lf 79790579942186610048679940) (lf 102266795671606) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128104984289445) (lf 136904298930329) (lf 1153060608667254972)) (node (node (lf 83418980840614172431630340) (lf 138552693194836) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 12282388627) (lf 141302345474257) (lf 3375401)) (node (lf 120409073868947) (lf 5704884293) (lf 8121032805) (lf 3440993)) (node (lf 8338730055520019054755) (lf 1958095) (lf 132507057660081) (lf 1597575))) (node (node (node (lf 1302663) (lf 13893058618) (lf 1302663) (lf 1302663)) (lf 7315267627) (lf 53332555817045) (lf 3227907)) (node (node (lf 47832447000599) (lf 16108011622) (lf 47832447000599) (lf 47832447000599)) (lf 103366241058964) (lf 15772459235) (lf 3408183)) (node (lf 6375612447) (lf 6912925767) (lf 1117024664621465768) (lf 3506535)) (node (lf 6778298373) (lf 14430150867) (lf 2056371) (lf 16644104312)))) (node (node (node (node (lf 4630683653) (lf 100066832859176) (lf 4630683653) (lf 4630683653)) (lf 88859811084653856798556166) (lf 990910679573217476) (lf 8389615707)) (node (node (lf 1543675923) (lf 1966147) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 139103322218701) (lf 3211535)) (node (lf 13745439023113) (lf 105016045559979) (lf 1062977070777794724) (lf 3424585)) (node (lf 270361) (lf 1794253) (lf 7315693645) (lf 3187075))) (node (node (node (lf 1122439) (lf 12080144436) (lf 1122439) (lf 1122439)) (lf 57727649128487) (lf 972895731106496662) (lf 208915598884956)) (node (node (lf 5704425491) (lf 1966159) (lf 5704425491) (lf 5704425491)) (lf 3557187603) (lf 1004422578034032798) (lf 3490073)) (node (lf 7969714099905612644488) (lf 21475229728) (lf 1071984270166999238) (lf 3359063)) (node (lf 2885984291) (lf 15906513101) (lf 13503516619794991923246) (lf 10200743943))) (node (node (node (lf 684626317392527492) (lf 13893025846) (lf 684626317392527492) (lf 684626317392527492)) (lf 1044928033423917192) (lf 6241869851) (lf 25636585566)) (node (node (lf 99516071190661) (lf 16107880534) (lf 99516071190661) (lf 99516071190661)) (lf 1387137825643986964) (lf 8302034753247350751392) (lf 3522857)) (node (lf 2214813717) (lf 5704818693) (lf 132506789404901) (lf 3195235)) (node (lf 55528088969251) (lf 53331750395921) (lf 9445818464107209818288) (lf 14228185172))) (node (node (node (lf 1695919) (lf 125356808634426) (lf 1695919) (lf 1695919)) (lf 1351139265060618276) (lf 6241869909) (lf 3293443)) (node (node (lf 84022336846697872777953286) (lf 16913399932) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 170427993702422) (lf 15772442787) (lf 3522871)) (node (lf 10805829787) (lf 5436399685) (lf 7449960547) (lf 3285391)) (node (lf 125906229436579) (lf 14430134419) (lf 137454121795762) (lf 98966247473176))))))
set_option maxRecDepth 524288 in
private def p2478469 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bc33c4ac7841a0c3a4ecc35d13b12b162f78408946f28dc2044ac38896184a560c225137d2afe07b82fe93fb0ddc29747698c761b064fe87688d771e5c35d46938d261b0234fc69f00d92af64b5812c94d329a43044a098bea13941de841e8dbb282436e468d8d1a1b7255dc29104e12ae6115830a956f069c5024ab5838e26fa36dc7970db52ace2af85189563031c54b4aaf8cca24da556c24b15570cfc498c9310db52aa6088830e82bb06240ae47298e520e624b4c9690e691b664f686d893b313a4282478789d20fb420589d90e661ecc3c34aa7821e10fa552c20d04852a8e0d581269543034c54fc48715312a7628485eb08152a6e1ae89e495330d742074a9783422a5602a812c9527115c3094a91821e0c32547c5630a312a36066840a951715443044a7794ee181a544c22506151cae53b860a8cfb0e6433e872a950f182c093879b0d7f1d6c35f49238be613dc491864e950b0cdc541c9310d752a0627a856314b129f6531820514f929fe165830e94fb097c28c851b078600a41b8495f835e257a53dc10f061d29e610b82fc94ef244c1714a758ac60972539c63d12920ce2538c03900760c02537c5070bca18f2536c54f042e090a535c5e913a5289e15c893c837306e432883c1144d29a648982e094cb12645324a67893a1144213473f819a0ba2234c7b30e7d02b6056846902b529961fc842494c708141b6851a94c317042ec4a5f89720ff421d4a5d83260cea52dc3f9083d29660fe85188f631ec43d986e88b1f163c2ff4a57855e020252ac5250cb9294e2d184f70a2d29460708422949f0aec1704a4d89d2141a10dc2ff05fa03ec10d82190cf1292e3d086749493186c31e4a258f2e1ea20dcc6570ca616942d68a24836b06d403881b888df15ec2bf85048317062c23784bc948f0fb42184089872202241c74a45819a0b8c2f7840a9487189c18c4a418bd2197a51fc5e50bd2142449682e0947b15743054a3b91a619a44664a39853e0a5c1304a378f521cde3cb8736946b17a431f4a338be61952518c4f90a3128be3938398945b080c17946878d0e1cd4205495792ae181a515c4ab0cbd0c26114832f061128a62fc8420944f18b4512c62f0759288e4c887a2944309840e38262943f08a40404a1d92ca102a50dc1fd04bd286627a85168d8b1e9c3624a1793c20ba250ac5a90a31284e23a864e942313742728a0f830a06ca506c3c30782193a4d2c22b04bd1bae17489a50dd5282e3b4860514131a343cc4a078c36167431e4a058e2a0d02501c6210c7d28064a1850893ff179c31f46e585021b9431e49fd8f0a1eaa4fdc22505aa0c3a4fcc22504b527de274854b0a1127d6496850893e71da43c2873893e3089416a8308852b0a544f7c18301011b2634986c88dcb1eac3c286e48ecb24543b249ed8f4e1d924f5c1fb05dd27a616782ee93cf0fe4210468b8d161d5a4f2c3ed0815255e499833e8e2b1c544ab86048dc31e9c37049e385a2036417849a7934e1cd24a6c94d0ec90b7e19b82df13c3244438649df924a1e4a4eec5f70ca9276e3328616911b223400a49d987da17c24ebc7df115a02024eac3fb01651b8e37187678f2e1d9a439c8730fa200524d2c68713491b463bf86d093a7266419c49d18ac2183a4e7c9910ea527362fd851a939724e436b46f589f2146a34ac6f50d2a272638589a0938f111c30949c58dea1ecc35b49c38f7a249c39d49c180da0e6434f87a10e4d26fe185830f031a045a4c7c98f0de926f6493834093770d5421149b98bf2104c28d49b7867624ec17f49b58ad6183a4d9c49d084126c62b08610935f25241a0493d927a0ce23acc75b0eb118363068515084526b622a86149357132c4d4c7a5134f1e9c3aa49a58e1a0d024d1c3f7087d26860cf833a933f0b4406e82f0933b1c3c19d499b931e1ec24ccc96f0cb9265e19f896f92de1ec23b9c7970ee51bfe34986fe932b121c4c9c1a7099526463d987b0931f1a54385833a931b1dcc3cb87b693170b2c18649898c6217fa4c3c7970f29261627a85630a81260e3b787909303061c057811492ff12ac265497d855225ee0cf834092f31edc37cc7970df125de165822b0616150c2a284fb0542171a4bac7b712e71e5c3a1497187f217fa4b7c7b30e151bce34986f292db0fdc21d496b8dd625a63d386b892cf17c431f87870f661e8a4b2c68f0de1258e06d83fb08412586248863e92bf06c404047198f0e17c2353c7190d0701b434186a692bb122c265495b83ce0b824acc1f505c1255e349879c92ab0c6431e827706711cee0d5833a8d1f1a3c39d495385760b8a4a8c1ab1295253e4a4833a929b1e9c386494b867618fc4a4c70d128f1e9c3d2494588aa184a4a1c7630edf1ecc3b74941855224fe10b8337127b0bf449dc70b12731ecc37a49378ae2184249ac33b12671e54498c7970e1d24be0b7816b00ce053c0a68679800201b433a87a10d3d19de00086790ced24b6377892b8f0a1da2494c2b905c5249e3498714924b1e9c39a4923892e127c1d6492180020e6433b878f0e51247e24e864e923b1a2c376491b8c7a246630289178f4a24563d3879292271e4c488c7a70dd5243e2b3822b04c1243643f887906ba101a1d4c3a90029242e10b852d121317b417e490781fa12b421885ef05fd241623d84a70995240e478854b11ed) (ReplayFast.packedGroup 6 0x67c385870d0e1e1c0449286bb024e04b40268051062e09a4521431781de031c16086811592099c18b831908c6179c3148409091e1cb2450c8a51036228440c48a5818e067c19d870f0d762a52450c80305520b0419c870b127229e444ec8151133205c44ac665111b1594307485b90f2203441588d711aa218442d88ab111626840cf82a90e161c3c3898acd12721aec36d88cb1112112c4668055152e04ac061869d111a2b2234ec06307c21a72448c1eb0495216e415880d1342067c154870b0e1e1c4c49c86bb0db6222402a885b111b083c0ed824090b722ac4458055025a04ac42d80c315912226160821305f9216e031869d07b20f844668a3b09c9210641388230cf120962fa8420900f224c45987e50cf11fce106830101da05023f5c61b0f221e743c98991124e251c573833b067218fc0bb845d096e022c3f1c6830ea1041606d8107020a04f4184805d01011f7e15c87c505c6244437b41578c6a055c25c84728faf13dc2ff4155857a0afc33b410585b60fec082815501651f4e2fa84228f8b0ae417f47b385720bf23d3c0110f2d1e861a684248f3f0b044a040158fe600523c5c7e70f151e263fd87888f0b1f043c2477f8fee1dfa3bac7cd0ee91d863e487608f2f1f7c446475f8fc61d7a3adc7ef0eb51d3e3f5874e8e971f143a5478f8c5e2b5a1d6c7db07591c2601a8708869f01141a743438faa0d0a3c6c2a116910dee1e9837a86fb0f4c1be47478fb61d1a1bcc3cb068e0de21d6c7d70759004e00983ac801300241d6401180220eb200ac8a100291e2e44a80148f1322a400a4785900e00523bfc8a500291dd642d80148ec3210400a475f912200523adc89d00291d3e44c80148e97209400a474791120052384c7d300290e9e1d38014869f0d3c00a4343868600521a8c35100290e761ce8014869b0d3400a435386a60052340c7090d011b5638486d48d5f1c24357406d8e9e01b2000c74f000119ee3bf867a89e71e3c27946cf8f1e1b3a359c78f0d651a963d086a48e2f1e8451746758f4219d2348c79f0d2105f638b817c80471c5c01146df8e2e1b7a373c7170dcd1aae3cb86aa8d0b1e5c342471f8f2e1c7a354c7a70d5119fe3d3867e8e071e9c381469d8eb61a72391c75b0e8d1c863ad87228d431e1435046cb8f0a1dd2356c7850e4111963d984648be31e342f846ab8f1617c2354c7890be113ce3b084f28d4b1d7c27944658e9611920bec6cb02f9023e354808e8d431aac047469d8d5a023a036c6a500d91a4634e806c8d131a8403640238d22008a342c689004519fe3428022800319fc000467b8cf60002340c68100012d262c385cd0b8d2b2601c8ac894fb002453e4399879e0e62278c34b09e106e61a681b89413126c504492386a6248a56bc3f915ad29362a58a4c86130b4c1844b4785820bfa110c03b0441087601d821c81ff00e407f421f8076087a279c34b09e516fe1e785be896f0f3425b4057806e015a1bcc03d06f10f8e1e483e2820700e40814101807204021b8c34d06e1018601f806080bf00fc02f43e987a20fa208bc041022d046e020811a822b010408a411980820462119c043046508c60218230846b010c11a44bd87aa12f2200c35108010dbe1a6836e86e70d341b945c787ae171a2e4c3d70b9114061a98500897f0f5425f437b869e0dea2e5c3d70b950df61a7837c83170f540c54981808226025a2c55111011a8e351806c96870404525c00114961ac257ec49115f92d0615f82bd03da19da33ac67500011c1e38b87068e031ecc380429581320a5259fc4f903ad1dee30d87a50c751c9e088830c8e331ecc38c4399873216fc39387a10ef52cf621e85f90a8128964c887908f2b1e5430d8a249677044c1864ac5958a0b8a075c00b0082000c01f80eb027928de51b863e9673043c2204af590ee2bd259bc7fd03de204a59ac5570c112cce25a84b113812cc62028406965f08341304b2d89920dfc2174afd81a62bf2595c10d09761102594c61b0c7d1a8e3bf86a2964f10b42974b25857229e2591c87d095621ea590c2b90ab207bc534474387da1d0c3034b1f808e050a202c5eb080a142258ec10908792c6e087843c963300a428d4b1787ae0f4c2a24a1f861a0c2c0858a1e8ddb186c3764b1581da04f2589c5b90cb92c460fa81e710612c3e02180450a892c362ae855110652c2e234879096130f5c1e885e08e6b1e543c987970f4e1ea439a8b078c7e179c2034b0587da10ca581c59d11e12c06013813c95ff13d429f4afd8dda0b8a574c607122e2ba257dc61b15f31e9431f4af781da10f257ac7d101011bb63768a25944a18fa579c0ed15e3129421e4aef840a1462576c30704c12bae15d82e695d328d453b44a787e6129c2174ae78c36197a339c79f0ce600024efc0ed08651a6e3c7869a8e87277c203468b89961a2c3a14ae5887e11041fe84bc95c70b8c570c9650811276e2b889da95bf181c3c987a70e6a034c5628a768e5b1cb41cc4add819a25aa542ca8502552b6e274854f14da1b64283496b825a25ac1714ad985720c0256bc49908e527be1f08392922b0c3c186829d13dd1e963d289150c0d2b5649a860695a70bcc2fe84228c8317a42f686410d82141a568c3ed06ba102c4f9850489e313bc2788920959f12142044acd85820cdc49d8abe95970ae41704ac981e6)) (q (ReplayFast.packedGroup 6 0x2f16165812b025a03b405a830f187e08340ec8240976b103c5da835713811016242863f0f521d9c39b87a306ba156c54c8c471886101c2cd85950bde0fc4202872d178a07c43404c4d8b3a2e3214fc5430a7e0a7c1184c4b8896183a624c40b12d204a2623c35d0ab6311628285eb080d310e1f7847d186b30d431f4c418e461bf261fc2cb05e530f616882cf0efd30ee2bf871892a312144a84c39928e18fa232c15108c930de2dc85d8944b28943034c358f521cdc2034c1191663042619c3f1081530c62758b8c985f289432f417382e60cea616c2c907e21aa2615c28f0512090a0b9c173063530a61448398984f16ec2954c258bd614ba611c72909da19da610c49115f5307e2488878983b0a9c19c4c1b8f2630664a38960982f0b0453c4c158b3218f2609c7f1113e2702608c7e5112627021e4c3c9079a1322607c2d10ee930361a48345080d2f6e53887ca97472e8c5ed89c0981722dc44b87e9138130264998338980f06a43444c0589f20d4a601c4f90a3930064648013001200443c44bff835624d233fc8ad0cfd0c5e18b8bfd8aba2fa2454c62f0c5a202c00488a897f72c8c2174bf98b52193a5f8c2a917e12d7e5af8bf78b5216bc46080130012004400a4b5f91e222e42d6801300122d7a5adc62d0c5e2d6a5fac1ab14092fce0aa8728950f067c5434bf1833e2812454c80b0c5a18bc4544bef834a13425f6c1d904852fae0d3833a97d318145f3cb830f390066121801904912f9601c803702552f8e1d983b1081d2f861a883530bfd2f7e1e483cd099d2f76025802104950ede20483b708152f6e1a4834508152f660cb833a97af181c5eac79d17a7249c4d04bd1855a06a419f4bcf832e05ec093447787de1174204446587de11dc25484649497292c0814bcd8c4e05ec32f417782ee197a5e5c3cf079a196a5e4c34906961c625e3c627095e197a5e2c1df09da101438c4bbf86ce19d2519ca330a390c5e18b8839177e20da5dbc829176d2f0e2dc8540977f20ac3fe80c7106a199430886130a9215ac2b2883110660d74274819f177e2f06205840f07da20b42258487105d2efe39e8739124e24ac19e8505177b09ec2844bbb894a197a5dbc009002600443a54b939322120e313865e862f0c5c241886f11ae206c443890111fe2edc42a80551776184430985490ad6159447a88fb06ba13a455888ed0896238c1bb83910e361c9438e876f172627b429782390a112eee3358b8111d92ee64cd8b78976f03344a986f10d7e067c54a4bb389f21e22241c48317652ed61f7847708112ece40c88a511a92ec646286570ca616942d6862f12812ebe0a484a508e522860cf88a0975b011c0964bab8c5a169c32a448389062eaa33fc0090cfd2eae4068ba90c221524469856b16e2233a4bdc1eb0552092c346871112f52ea633288d2974f14243b6876b0de61a3c17285ef15192e965d08952974700e401b81289743278419d4113822610fa5cfc3750b7214fa5cec1e70dd52e6e1a08b998e1626445bc4b9589d2153c2834b7180aa0aa40f58b709563031c2438b9515612e5e39c892b0a11120e4528482972b1ae44928a9897271b7c3498b8a8a27184416587d10cae2dcc28982f097232de44244b5b908a2d6a5c7c3390e1e1aec36d805517152e360f5850697170b2c125824903b20834179830f016a03b40944b8986160c3c0c68b878156045a5c2c85f0026002400887749707249c42d4b8183560cec38786bb15612dfe14e81c70465044e08984bd08752df6243840896f70a741194b798c4e28aa5bbc4f50ac214625bac0c7081525be4b7885a96e70b2c1774b7184961a34388885a96df14fc2a1829f0b8d2db632d8975085d2dae1ae8508956b0aec5a9448390062dac2418b6c8a2700b4289820b001e2ad25b6c80f07da18442a48b6d1022205c2b2856b102a204c1bb835d09d207ac28487630ed611a4390842f071e12941ec84e296db184c260845a890718442a486130896204440b85650ad62054409835d09d207ac28487630ed6264439087590a9220243df88050c4e197c32e85bd0b76120c5b4c3e107b62d82241c35d072a014c5b0848316d12dae332881696d3069c2684b67842e2d96274852e96c7156c1ae8a9c8f4f00243d34941801225025b0c4a9095e27025afc0110e9d2d761f8840896b7004c00880090ec12d664bc865c96af2444386833896ab2444386885a96a7216c3868b519222256a5a7c0cd05c52d362c18b4b80da1e042df4b498cca2b5e2b2861090b70aa419c431785f2216c18b88a50f8128be1608b470d4e0bf2454c01300221e123d3c013002221ca33fc0130f4d0c5e42d83170cfe208440f88370ffa031c160819f13421c2c386870f0e2624e449286bb0eb22afc096882d089620bc24384d10712103a33fc85b11520c5c42d8a2f1006206416082a906721c2c49c8a79102a1c0444487130eb2264456b88110896203c1bd83ed05fa08345a441e981a2019c1af804f03d219fa5a4c9910c4e19742dc854709ce1c6256bc805090e069c26884cb07b60b043138a430cba12a41358398945f229442d46a784261a9a4a0c01300221dfa353c20f15910de61e586a706f10c5e42d8317103e22a645288009143031c54a46298ac213d4231c51b0a320f0c1b843179142208441387c310461ff416089a1018e) (ReplayFast.packedGroup 6 0x10140768879025625b435b8d01894a33fe4c88ae699fb1aec387873a998716545244c7b98f61d5200fc01f18ab19ac441498d931a14c200fc513110e007c22a8879089e2cb25eec09f01fd2cb643d83ed10fa1214591861b0c7e1e8c3d487ad08d21cdc35ec759165a101a00fc8770fa2185400f810f19660df4572401f8c2a32d4441887b0c2a152443e8513110e15c42b58b23104221fc1bb84e90d7a14bc24583770c3618fc3d187ad08d21d6421a801f09911af630d87730f6e28aa263c29d03220cca256c5650c2908463608642814f33f4573401f842e215c1088215041a15541f083770f9e21c443a80ed014e06ac02a8c55003e0e443928693025a032453f883c814f03b410b8857042a08341f083db06ee029c4428a7f107a079c26340a7842e08542aa83e107b60ddc3e7887110ea28f43c884691322129c05384ad0153330c21740a78ede1a8c4e086b509de03fc29580a9014e160438c44c78f9e21c443a8513110e29fc187883d056e0b84374891d08d21c3c3d484a70676066c26389c10c3a18fa00fc211042a0e242aa83e10f9e21c443a81ab18aa007c09686bd0d1a0aa45ee4cfd92ea10d267dc48b16511bd62b586f499f3253c5244cf78ca6174c32a4c91992210d267ac4f90a3614642d783708a27144c332888299e710fc21d818f01560452678c99116253296652873a998b1bf437c87230f6e331259dcb5712b52b96220843f15ca17f40c88b3a99df2ddc65cccb90a2d33b62f3865e99d7264451549a7934e101a674c2b7158d338e3118ce299cf0fb42174ce587ee107a671c625138133860238cdf8546096a66ec4fb0bfd336e07084230052050a66cc49908412fee55f85ef0861144e4418bfb1006144c66bc87d035624dc30888210a9215ac02a82a910fe07ac5564cd581ee3322669c5eb0a1533461548aac999f15ac28b83bd199b178c2ec82970b95332e1548340972b07bc5ca4cc98e761c2c663c469132233162188cc38bce28aa5fdc88317f6330656b8880997f150c0e3829e97f72fec4a2887897f7220c5fd887f197b15ac3084cbb941a32e6018837097f70d7428988830c2624dc227882110f60ddc1f68bfb04771534274823a994f15a43084ca593c20b8a64fc0e3065531ee4928408989306ac19f423b8e821d144f686ad0d9614241c8823b0a5d310e492890c8eef14ac3bb87730e461edc21785e718852e9e31686508a27144c64f4b758d1e1bf25b5c0cd0fbd2b461548ada8a272dd42c986670a922b0c43d8cb710f22dac63d887f0a26220427483ed15a20d7423a850513e727cc20345138cce31ec43f8ac310f60fb42a485690c26208422b835d1006329c5d380550ca620f42fb851305e2215c05a80f718912dae3338cb710f2329444085610ad2184c43f882108ae0d7440181eb16d532965ba864d196e21e43338ac310f615242c98ad1194a21fa568c37707da13a41ae8ad10a0a1d8c3b584690e4210cc217838f072212941ec811f09ba115c4014cb78cce326a652c5a91105328e379895896eb199c5ba8c9b10f12dd66518b75194932d64408cb38aca220a5d3c0cd174d32c626e8caf830a12fa652cc9f0cce21fc43b8ac310f60fb4309845710060d74653864f0bee18bc31687a7075e32942058a8d016a0bcc41e4ca586ba199c561887b07da15243e7887110ea1cf43498caf194a2202657c73912561ab4399876f08d213a41bb8505085e14ac044857b0b7a2cca653c667158621ec23a8ca70e7a1a4c4508cad904232ae2b8888299531c643744b758cce328c30881d910fe199c309845710060d745b5cac310f60fb45b58b74994f0fb4201890c96d7152439e87390d2624ac6528b6b110132962b486131042115c450880296d713a45b54ca3910632862b58c9f8cce184264eca0d06e1326e22886129933199c6254c97859e2b02640c8770932320264ac51f08361852649c5a90ca206e42f9851699231c8c3bb4c8f94fe2dec4c54c7b90ee323c317862d18f61e9c24f8656991f194c328849718f5323624e86670ca5322e10083a899130b2c178864b0c2531ee43b85a70b5e1e9a569c2f315a60b441678c7a990f13d42a14c8586ee310263fc87d088e31fa641c5fd0841320625087a698ff2c8c2654c7d8ada285263dc36d069931e635587a898ef066c19d4c7592ca0b8a639c0b50326051a56ec1ab15b90a66223896c839f0a640e742e583f20b92638c0d30fbd073e0e7826e94af0ac452b4c6f8cd6183c2b2837c98db013433c4a4592222494522496992d223fa635c69311412e9e0f78ba70bda17ac50e82e4956312940c984e092d32ac433585710ad620e447a835d018e2b0c47188a112d227925d3c1ef174d2ac655888390ae223fa558cc6b11ea2ac44764c6b8ad623fa634c18102291bee36586fa98cf107c632c42118c700bc1b94c6189360f9427240c38fa60f04412404b8096030c0964c5f818a0b8a62ec5e90cb930c62cb8c3098b70fcc1fa892084db09b40eb4c5985aa0b5c1a64c578e5212cc3444c5581ea03c433c40f993821ca4256867701f2291a629c2c3058a19d256dc1eb15b531062aa8c530bda17ac53c8c41085d314e10b852f0ef21ddc37f872314f231462f7842e989f17e42114c47935e190a3d5cc4d0b3a24ac3d5863c988712ac32d4b9f88d226442178b9f0cb5))) (q (q (ReplayFast.packedGroup 6 0x21e4218c4470c2906660d583410e1a251c2428b28817702ec43d81990d6e21f20ccc431165a066441e801f10ae0ae456e48738b3a21fa0ccc0bb10f610c415186a71042066405a86b710fa27fc4e5887f0406098c17985fb163221ca4e5c4030a06272a4ffc6a7195906665968431017621ec353882113fe1ae409681ab033127fe35388210a26221c065819990fa112c68f40cb928e249424289ff159d02ee4418431165a007c42b80f703321a9c41087cf10e221d4591866b194e22044e98749124e1a4c37f833b02520bfc18181a90176032c16182870cf110c643c843110f221f422886a7104232ac62a86168fbf03dc06287de8fa301cc02f4431898210c443d84470fa110c659681ab003e215c07b8a82833334a443e8d2b086221ec2238879003e215c59680f3033204ac35d87570a26221c2578d149a571a9c68f88208fa31a9c4108b2d023a007c3e886150ad20df46214d298862349e43d86b798aa2b0a218c01f10ae349c2f78b2d01e634a409586b708d212d42184d29832e2cb2693c01f10ae2cb455f86f90f6e144c44384b515cd3496109820f0cf1346e0c781148df70b8c68d863e860303dc1bb8d25086617bc2f583010df614ba692c7490e8a1bfc36583010bda14ba439c2cf05a221ca691c9270e91345624284ca9647144c443861b003e215c59680f7085221f45918bfb94561ef43dd86ff0e462fea353c2a90d4d32d60d58a2b02561a4c3de4c4d8bde10ca4e7c65f139e132a621c3f7088e0a644d18cf3031e10845e8c4670979272e289888710f2121459681ab12a20cec2f38c430e191a9e596805517a2007c42b8513110e21c443a89cb0aaa156c441888110fe32d4625887d0356313443c848518921c2c386870f0e2624e449286bb0eb204ac09684d101960e1c1f084070d4e17bc17e4c4d97a2272c44185551102156c43f8c4d196b13d4596801f10ae144c44387d110f60dec07b85430a7e08342dc861b183f19744bc830293a703dc1bb8b0493972cb402a8bd1003e215c28988870fa2307c43d837b01ee272c1068217110215142dc861b13a5307e4418b2d00aa2f4400f88570a26221c4388875189a21e4625887d03561214624870d0e1e1c4c49286bb0db61c7c3ac8c1f0256092426883e10d4d312e3358c4a989b2cb402a8bd10a26221c1fb84470c1e19ac43e81ab18921c2c38789910d762b9c579812a939709244e58302983f2cb4065835f02520e442058d1513ca03b41ba83eb087e21ea5e8ccb50a922cb400f88570f9e21c443a8217110615ac43f8055183e249c37f86df17a20bf4181824704920b0c16280f303e20a9c33c4c1f8a92220c2b5887f09d2144c443876d1899048e05a812296a3085c15c87b316a21bda11cc2b9124e1bcc37f823906712d662a1853f041a16e45ac87b2965b200c60f8b2d10411ce630f84a70e7218fa596cb2d1a3d34862b78614965b144c59688869a3f32ac30a4b2d889e2cb2687c61f0c7d11e631f863d077611e4394423985fa08e41704cc1924a101a596c45708aa2cb443c4cb38ab607bc1ae8a3f0809307e4018cb310fa307c43d844f003e215c28988870fa21f3c43888750c2a122c660887f11061594440837d042e186c202863f10f21e8c4d1893901da0c0a660cc1f10f6113c68786149967315460f887b1883113c3094c1f983e22046208cb30c293106214845708aa330443c4c398ac2185260fcc1f06ee155400f8857042e144c443861b1882115c68f887f09d214bc61c87709a3f220c66bc66b1369307e2898887183e144c44384550aaa007c42b861b1882220c33586170ad621fc635c4e90f5531061bb84291646310239cc9470e8103e63658738803f007c441861301f221e44a2845119ae200a07cc513110e007c30980f91006113c22b8b2c81f3007c07c883d110632f443f861106ba159444084e90a92184c635873d0eda345428480b503b230fa635c01f110624dc635882081f3007c07c89a9904224dc44140f99106007c07c8879128a200c28988871a3e21f40d58d21091626a2690c01f01f221e44a288031a3e21f40d580550c1e15ac43f81ef018a2af268fc01f01f221e44a2880300aa1144307856b10fe07bc68ec0c5033e2af655e82e89a3702d423a84209a330ba417080c902a9344e34f86890cea055405c82e29a1b15bc3084cc18a262cb4443490d890a2b8207cc8831a1a100c00f8513110e1f3c43888751a26200c227845710f621f41f68485197a21fc48687330e7211a43b786ad125633041ae854d09d20ddc4ec8509094e0224295852f0b3616540fc81e5051e03e2689c513110e344c570c0cd15c21ebc3d486f30e6e2b12570c0cd146a18fc5a785e715c1345e2ca87289a2b144c44389e5081e21ec242844b10f9344e2898491110d344623a8b289a1f15ac4414d0d803e184a685c6f303ea1cfa681ca1d05d1007e00f8c7f98aa21f200fc513110e122c00f4b4185d22d04171401f8982340c214801f1006144c4438b230356186c4d5c9ab0c7d2a0e19d8a83025526a628988870c3631fc4d4863e9a130094016825e9a0f15a42a24d0585420cca681c513110e220c30d801f100619ac43e887b1a06111c4a888789a07144c44388830c36007c401866b10fa06ac43d88770fa21f3c43888750c2a32cc2b8856b06fa208443f8ae500aa) (ReplayFast.packedGroup 6 0x15541804d8591aa0fdc4704d8389d215342834d8185ae1dfa6bfc8f91afb08ac643c563190d26fe6aa89be99df13d429f8b6f0742161c6774125824a017c12f4d7b85a608a4197830a9af317f421d478d8f1a14fa012c007004a342401782630a360a4c27a82349aef139c1068542939b13f4113854086f715c4101837b1ada27342b8805f00e6049411a84f90dea14642d5837096cb15345b24ac1801e2b026bac189066535ce05a8c7a9ae30ffc088844297df080461f802504c50f861f08bee9adf0f8426749fd8a9a13a44fe437b8ae218541018b7709ea17542e685ab0a36098c29f802906f6111c1b84d6d84c6097c15785d5146208d24e6c025005227341794d6b8bce273a6b4c35906c224826afc4e90a9a0d744e98d5f0a1102a625580a89acf0c3c0c6830a9acb062c22143e98c36196a04dc5db0bc20efc04d83e89ac71d9c39b835d018e347a6b0c4330e4617c26afc7230ed5337e0ec8cde9abb0fec6ad85fd05e5356e0fd820106a135661838442960f24944a38b068423108c210835508ea08442824d57884610841e083729aab0104021830e9aa7097409282b49aa31534274835d0e6e1d9c54c85091a9f02d40ec82f29a9b0974013826095830b545604a8985aa2a2208bc22b061d02be05781169a97070410e4d498b7a19726a3c20504c531ee0d3848718f527ae16789ea9a83031c6a04d4586522e6c00f4a15840628526a1c8ed0cca23a26a0c491146d2ea65d488d69a7f108420f80dd069931ee63d84ca9a7b1e8c31f4d3b8c4e273a69cc487139d0a161a483450819021e1e6867706320cf414280870d11061e0d68319037e0a1433c4117830e045a69bc0c9009a04b24d9c445136534d616a822d061d34ce0a08025028934be29c837c9a0b26442588ae699fb122c4a5c61b034e252a5d0cba105d12c3e16a834e8643003c0028208824b097404a825e80b308ac2b48059024a0c8418583110bf601041bd85429553034c062880c864315a4190822b054214ec2a185d1808a0dea29dcca7045615a429d8d351a5e17441304321845615a46838b0f06f5049602c822b001604941bd8d06824b08ac16b830b061e041c0c680ed001601641908569194e2c5c058866b0cca295c4878047024a2044425825d03b23472092c125109228e442a4125824a203c40d8a398956163e0d381a18c36122c4d541258342031467e812481630b5c18582a1061e02c469a858f0b8d0166115805908730b5c55440598ad218546998ca7045601641308a390ba208ac69a854308720c3c18882d31a0a01c415a4d3589f6171a699c22b0ad2341c2a084390bf60c3a698c4f5040a07f41a7854280b315a430a8ca7045634bc21c830f062217ec16a8541069e0a84013805904ba174415a4d2f807e08ac2b48b171a0e150c2f985fb09fa0c3c1858be1031a0a8402c8080864315a430a822b162e0b2c187830b008206341908d2f0872341c2a182a10be613f44bb808117c2295c02c890e9a5f08ac165830f008215a430a89bf026e0dec4d28543040207ec2f98be0864308ac165830b061e0634020811106f6341c682856904560b2c1878041162e329c0838111061602ac61f82f1040607640588321065217fc273837b1a0e25dc2dc866b05960c3c0768d2f103623b447a88e3034212ac33087b50f7627b43918759086a133c1c1837f0a1134be30d865d0f6a1eec4a38759140e204c47288db034212ac4ae4b6d8ad218523bbc37709561ddc2f285eb16d930be617860698cf0fdc222849d18cd34b646285a70b5e2502695c8c50b5a16944a04d298c6218d460049e983fe27a2693c2b914d1347e20585eb0a09345e2f687658eca182268ac47b0952132a611c4eb1845343e0878449134532b62408d0e99570ba417080bd019e17a415e8a350cee18f424084931a2d1b7612186dd0c11328e48b8a4898ff28d417047658eca141a62ac48715bd30960858144982b051c0c08142965b08ac13081470286060452b4add8842107c05a835513ea0ba2353c1f5003e22142ab8add0d4e1e743c986f313da0b841748509016a034c062835510f2200c3538793128e1e744938b2d17d621f2596c453084e11d424e8a35110d2c8e367868896330a24143852c95bb007c44285570bda007c442860519461e724d4c0bd05c521d617085ed0a1121ce2af8a188d6f07bc28646a7803e181c442467d8b8213ec2a045138aa61812090cc25085d047e2f48abe81e7288c32e40bb8e161cea00fc6a7104232ac4d48b2d003e1c2c39d8c7e803f007c42b81210a26221c30d80bb008e1a9c410887110ea24e44c88ae70cba15ec56e82a306721c344888925128e18fc1dd845d0cfa1d34079820d04be076408f8acb1079047e35388210a2621cc44340f3803e215c05d8b2d0a26221c18182fd01ee03cc08f85ef10f612dc56786b695bb007c42b80bb008e1a9c4108513110e098c130820d0f6620f4439c20310e5048600f88570a26221c30d80bb008e1a9c4108b2d0c7a1e8c49c8add054609841068cf902420c0a56ec513110e29ce30d8a7293531a9c4d449ff87ee111c21049cb8c3a30520ccc729037a19da05dc1991a4e007c42b8b2d01ee02ec0cf8a84833302ec596801f10ae21f40d583410e1e1aec0cc887b01ee04aa0ccc6a7104232ac2898887165a02ec43e81990d6f)) (q (ReplayFast.packedGroup 6 0xe942e988c916be191432486070f2224e410683350456378413288bc866b0e8c03f807d074a0e6c42f833505fa0adc16083230f4d174e2c98ca30ba51d1e15589c08ba7181c46241d5918209bc02f88c50b260e8c1d281d511722d7c6ed8cea83ab164c1d2839b0a0616d40ea884503ea083413288bd0ace08ac584885f0546289a0eac5d3041a164c1e983d50a92159c12888bd03aa2b4442f82cb044a0bcc05a87db0e8e03746b888ad01f222c23edc0e501be22b44058d630e1e26822e9cb09054609342e983d300fe0f5c2fd82cb059e14fc11a45d3841a01fc03e82ef05e60ca405a88770666174c42f822b044a0c3445e80ed0156152c3a380df150e202a2e9c2c112790dee0cf895680bf09bc460805f155e232202fc3a5073618e42da857115fe1f6c03f85d3108a080c02f8235059e1bd417982031a1a34846b4841b02760dea57fc3d307ae2bfa02fc2030ae2343411285d50cd6098c5f788b500be1d1a2e9c3a5073618e42da8571041a164c6ed8a490baa19ac3d187af116a24e449385d304c62d643d9885f044a1d1c02d873b10152d6630d857107a601fc007805f10be08d427a8b5880bf00141e9807507aa35c469088b10b6e22b422a805e8ba7164c52487af0de61e8c4c883d307aa07640e3820515961d1c42f8d711bcd09be2c988c1074a0e6c13788c90b6a377c0ec81fd040608143a388450ba623146ed866b116a29243d187af13221bcc565885f0872379e6de88b09bbf23241d2839b0b6a15b42c98ddb0baa09726edc56d1bbd174e6f788bd0b263792137c8c11bde22f41d183a516be0754137885f0b262abc56888c484df376c43b8def117a164c13785d3108909be16582f113d60bbc187802d04dd37860ec81f516e621126edc8771bde22f42c986490ba6211449b88c515a2217c165807f00fa36be199830a95a3152c43b82c10c4e18143c8879d0f261c0449389ed06320ce41398a4c925b067c56645d389d207d42a6892d0a0d09be055874683ab164c13781d4815b02b417841d583aa37aa137c5930c920ca442281f5126e2314132c54b1bd90756274854b03aa211416682ef03b21d920eac1f50ec9074e46083a300fe0e941328ddb16be09c413781cf03a607240ea85931bce20a40f585d3162e22f456889ed0f2620a403f807507a20f5c15985e10cca144c4624ad180fe01d452688c50cca1b8e1598b088ba720a43188593074a174c6f888bd0dc6194c6f08b9513b221144568b7315a236ba6f0c76d0dce07ac154827e8dc70ca44228b950dc637826f8c3d307ae151a6f3cde7117a37be2b38b169bdb282c5264de79bce37ae55788c49bd30ca44f54de78b26152c302879313da29340fa88451bc70ca41774ddb8b2623041d2839b1192376c2da8de3118a379652487a9130e2a2a6f1c3a500fe09bc0e781c90b2601d41e883d70ad6378c41482b305521784623c66b116a069c2458c469bc715ac12e85d51a19378615481e704fd377e58482a314e537764c386029bb723041d2839b117a16d41d2855f039e2c5a496c92d149d16ce0fe85b29bb3083449e4dd79ace35ec0404dd5889617424a4c3391292281a6e9c9e11251374649c83029b9f1bbc48e892b0f5229ba5abcb5705d1373614782890489372e3da865c9b931ea42f687670a0d371e22b84de9b8b24e44c887c51b872bcc32f4dc1852e171a34bcc0d018219d2339c6730d2d36fe651860496a32d444354dbd8c3628aa6ddc5d10a8d029e417882d1072207c41987fd09560ddc07b80a69b7320d4478854f11ed36de2ad88f09b6b113c2e84db38ca20f1432949dd93ba0bd24f7c05313dd36c64888947146a0b8a6d7c49909422e126d6c0cf02a90efe2f083bf0bb536ae48b8a069b5307cc0aa46e58b3a07ac3724da78542177a6d2c7930c0d368e2028866981f0b3c6074da18a3a0f041b84d9f8b46146258ec3ff1639367635186b5020533fe39d8cff0e1526664cc833a9b37122c0d384ab139d35b624883ed146d0a6e6b3830b03ae0a6c199463797c20ea41d3863699e707b40ee867699d716ac2d18c008ee713a410b854f0a5e1de43b986ff0f6e27165208a789123156c448496d8256271418142499556092208ac3f712da33cc0c78d57000a04525e1c20d1785333e0c884bc992f115c30b4bb58b56333a082c00b020926ce0068c9689ff0fdc4d9426d89fe09b22dbc4850c3618fc67587a28b6316c41d085b6850b0a145da4d698ada35b2596c567165933262558cc89a630d146b44b69879a2da2692c03b1a49315e1e68c5696670f345994b61879a2d8267ac00719e9325e0078c9698b70d2462d4c13917e304a18bc237062d1a760d2869c90831f0c42049159aaa2452637c5631a612b060068ac098bf0114637462b8576317a232c62b08c927662a689d8956713d4559426d85b209b21bcc03d06f1055e1ff815690e716a44394d998b4e2fda3d3c8770f4d25064628940968b2d144424d2f808634ba694c6331a510df6022837c910b007c44240f989d20fb41bb835d0a5e03e42054d9786ee0fb4274854d06ba14243b1876b08d21c8434784330722102c07680471b2b02d40a144c38986101a6c9c0df1b2308041794d8f99b6363660a811a9b17024c03049bb816a26ea4c7c98f0f65185e2b8866b0c2d361e10b8d869b130d840fc85089b0f) (ReplayFast.packedGroup 6 0x79c3754e338b522aca375c1a701a61baa0c5c3ff022202cc0c58d709c6307ec100877e9c5f0bcc1008d569c5b185430985650cdd38ae11582cb09fa07ec14d4e1d93d60bc470e82ee99bb18b466e4e0f89fa383a714c6650c21389e06e80e517c1381e1c8808900ad37862fd822b1c0e3782712c0d318f5061e05081869c47128470c402f805e146a70cc00900263862710c22b1c12321c587830e9c3f08ac1884a5186da294270ec02d0efd386e667877f045a0c2a70cc0110f09385e004801100261d3a70aca57121d384e3fb830f062238146674e1189362502707c22d0a85286e1128a1a9c1b01cc0db4e0b8fae36aa0c3c19b030d382602d822b06220c3c6f78d09052a04f2703c56314f9381602d8d3302860a54016825a89a7115c5b6810f0c2a184c1be8aa7088217f42698a7b04aa0512701c10f15ca380630a8dff8ad20df229dc5430a8a17ec187830b020e0a8429d4dfd8af630a20b0c33b02c20c6a6fdc947165137e653d8539154d336e0878cdb08612236335888c9bef2b9429c8a7b062224342fe8b0f087a06441998073036e34ca66dc3f71a1e336c29c8b0f14f537d6087837d15c937ce6d58a188e4f333c393877e9be3169c28e4def8bf608ac2a18d4d161d37b62b184f514c637842ff4deb894236ba6f3c55711e137861158b0f190d377e11480809bb736ac28d4b0f85ae2c3a6ebc4451b5633926e7c0090022004c3af4daf80220024009878a9b5b00241044dab86da0da41d6801100260d326c0c011002600243ad4d6989f217fa6b1cdcf05c1346e05580e699ef127c24b8940999f0b546c04cc58082011421f4ca38082010c1884c93838e08c21c5c38b0a0d318e1fc8bb6822b0fdc08a843e8a2314443274c4b9a3610ea624c5f90b26146202fc05f1bad2b9602f8ae4965b017c5964c4780be324a52bc05f14ad002602f80088023017c008410580be0412009c05f00250a5602f8294943f017c50f491580be24520dcc05f0371248e02f892292bf017c4af497780be25da040c05f01012fbe2858355084d29d66378a74971b03345514b6b89ea0da42ff86330c6a250256dc56315b52d6620f802f08412cee16986310bfe13d427d84fd162e107c210802f0efe0dcc088839f087a333c1894b17893212844a04b09883e10845068c6295ff249c19d4adb89ea31bc53e812495a311b42ff46ed8dda0b82552c37513452a1e0ec8b7694d715ac62546d98db21422513c90111da112c471493d8cd6184a1d9c4cb0766133a486c2d3061d23261ae8a8c918b23e42b888f6918315a44d648bd8956331245cc357080d22d622b88b18cce184a456c2d3152121de069895290bf0804065484581ee2daa414c20d00f9202e098825a8fb70ccc18847a786ee10ba33cc1bd0cf11b8e24986428c93038c1d2460d9b5a0ba21ebc0e308aa26b4569860d03fe081c1e9c3fb06a10f4605a8c3e83a70fb42558c7a8197037c17b407594d62cea02fc0cb1172074c02f88c107a20f5c03a85710bba176415186651292232203ac07507a62322323c35d07da12ac1bb823b085d0f5602a8d1c80ff13a42a787aa80eb074c02f88c100fe01d41e883d707aa159432343d5819622e441488bd0a9e0e6e274839a87a7074c02f88c100fe01d41e883d70cca0acc2ef439b8c361eaa065c07500be23041e883d703a615ac2ee807f056623040e983d707a2017c2b585d90cd622d433288c90bba0a8c1cd83d3108a080c3248519101617ec62482f30e1a02d464a80cb11590f4e46081d307ae0f4402f856b0bb21994464866b116a1b8c45683d307aa0a6445884ab0c2a115467f880a8ed3278456546e3921a16dc40588b1089e1852324c2030a32147c2fd89ad0c920bca323c2b30bb9074e0e988c507ae0f4402f88c10bba0a8c323464981be0dc2323cc090c0d1916083830e8ba7079c17443a585960bc20e9c8c503a623241d283d100be0f5c46086690bbe0a8c2a485b5981218121d2c8c50a92180c1d2879c886f0aa455b43a5916a0e8e4938bea866b0ca417841d3918a074c30d88c10a920cd4414856d11720dee2ce891a866b186c2a486050f26251c31f8335092222b219ac5490c0a186c3c989470c7e11d445a82a90c0a1e7449383d107aa0d040c984df08a60dec40541d3898218e402f88c107a20f5c33681d30bbd09be10b830283a723142a4807f00ea074c45c856d0565074e6d58602815b122c57d407d85820bf202fc3a30b2601f446280ad0a92017c6cc8dbf1191017e056807d00be22e40f588c5117215242c983d307ae0aa430282650f3a1e4c45e86df13da090c5c6820d09ce151a056c07d118a017c05688b90ab2164c0f582a904ca181445e879d162e1b7c55240ad80be164c1d18d9903a6232203ec05f0b2623041d183a500fa22e45af80ad19d5074e1548a72815b15ac11b807f00ea0acc1548c47161101f602f823703a6164c46083a300fe01f41d2839b0a0616d4332826f0aca0cd42e982cb0c2602b432286470666262c1858233001e07440e385ff05e610dc20a84008c8b0b2c281823700fe01f45b982f1005a082c0e38dae815b18c41948cf7015a0c922e9c8bd108a2e545c1876c866b159445e82a915b6217a137c503074a0e6c2da8665046e01fc03a86e283ab12143b489d880bf20a4137805f118a07540e985930746)))) (q (q (q (ReplayFast.packedGroup 6 0x212c4758455119a1ce44768b7b892238e239cc8eb08aa233422788d907da20bc4738739110a189c15d88e90cca32f447281ef09d22c1e6548a4e8e7320bc4738555089e23641bb8455119a1ce441746979cda101434b8853109e207422784551092211c25583ed06ee21442178b07197a19942db8854960f211c426823b86ba08ea34bce6d080a3a5c34b49ab85a624345bd830c8e730aa40f38e9910b51a5e34b8e9d089e11545838e948337186c2558b2913561ce43d6819b035a1d644e083db09913a7646a890108922b3e51c88e08d2f100c34b844f1ce22b3c34b4e9b8b6e23ea567c44f1c7e07763f088af111e238c0ee88dc8d2f230c45187f511f220dc48081dd8c36121459487a30f5e1ea43d68991124e1cdc3ac8d4918ee0f84051869f0d1207740f68cf30d2e0fc45674e998e161c3c23486db160a090c076820d12193a5e73684051d2e20dc419844f08aa20b441a882b09560fb41bb8665085e32f43088741106215244f684e906ba2c442844e979cda1bac74b844f1c7e3a5274bc8d5089238fc4704ac5922224945624e9591c211544654e93868e0d2444784ab085d3a463cd875907c21e444c884cb0992197c330819b07b616f46714e8f8caa194c2d486709cdb24cc7364e8d905a20845128b789d1712ac3c8899108d2398451580a90cc2188c31281a71d113a1e01c803d08690f2e1e5834707da12ac3c989250f22264451586610c4618942de8e871d131e6c3ac879d124e0cfc1d982a706ee0e62743c19b035a338c35183b70d6a2f72645cb0d086d21de3b08c550f2d101643b82cb1aaa10141158a7f0616359c0878107026604dc70a8e871b760a842e38e8903f6322a744c22b14fe04cc61f4e8789fa36441a94e85845629fc083810f0596359c1858d55074a0bcc19481fb04020ccc741c3531cb70a846dd4405880a396c740cbfd105d39fe65689cb19961cb40ca81a30d0539f651c882c9bf712446fd4e7b85960c3473a8e77066539e652e813c9cef2c041794e75859635541948631074a39ce06c80df17c139c672288389cdf1974330861b0956238a43bce6f0456101472d884b0fce181c3ce86f310ee174470488e890ef043c224890d119a21dc43e4d6f8f22180a353c6a710fd06960d28d6e9cdf101472d8e6d909622cc44987e5105e39ae303879d124e1bcc60e8e631cca39a619d8e67832a068c3444e6599e61832731c2bf017a29da673c4ab19cd39864c88469068e02a44474e5f807200f458287e09cbb0afc07f4e5b880a24ce49986068c1b1834170493392662faa72cc55d086d077e2438925153e2cc405f80d103be19da72bc3c10a7539564718b79110d061e41588ab11161f7443c82bb0c4e0cec527895306360ce40f681869ca7189c727ca4f063209cc19c4b3186ba27b44928b311531372e43985a70ce21942543c19b099514ee43985a906e200c45594405950e0b2c202822b0a7629fc0838133135f38c41794405950e101447581a7106e0b2c4d788d50892038c17888e109562e6c0d0890097370ca444282a9173526be47581a7106e0b2c201848708b2043c53f830d045e08b44de82f105e62c0419983291202186c31f82a9135d2c060388183027a009c03049bd81b2037c3bf4405960215943088b4908aa36d4227840511b2233447683ed0c36124431f87a90e6e101c1aa835d11ca13d450c85cd0a7d10166da8b4908aa113c4de8dc1089e10144d3c4ab07da16dc47a81a7090e0d744d384ca937b15943088b4909ea14fc2dc85cd14320d544de8dc191962c1e51c88d6937b26f447184870c362c1c6e549bd895616dc33088390f7a069c15489bc960323a422a88d31b6a1154659844f1c9e2c046e084058fc222bc447882d11c6236c30d840496030b2c1788329003e2c0407688df1ca312ac5bc8975148d2c0616582f1065230fc53f898b045e08b4199820b03062c02727c44f0596355406c80df026629fc1168be10ebe1864720c48709561af451546c18d82143271ac4ab16f21ed43dd89470e46291c46b8a07119d37062db88fe950f2a1c29d87f71b8211242e888fd1c1308ac2b385430bf60c3c6b381371c29370629d87f704561164087830f199e38242b388fc99df150c2a284fb1b8114ee1158db50ad214ea543ce351c821154543884b1092211c25581a7090e132c3a989911b7a33ba543c4551b6a2a1c46c882f119a0fb40698d0311ca26c4659866511da392630d8d6c9a0707bc1ae8d02950f11546da8e471c9228e45434e4988aa39345a48e489c9b238c71d88d69c9311547248e469c9738ec46d4e499c7e237a723c82d105638ee2558e3a9c8b20b42db882a98570e6460e89311855390e4f08a4e99df21545a4885099830d7466046bd87da1ed43dd89250e461af2659c56119dd256e4ad885a950f186c3f088af111e232c2428cb30c7e236c3d787ad09ea15844d88cef124e1d6429f8c1d07c2173454380a29c8323ac71a88e110a638fc41b4b9997322faa71fc4ab034e0aa41a0895b8e161c344c889111482256a71ec85311aa38ee1f68e248f57079c2ad87ab0b3a17b46b14b9d85522e7271cc0d30c362bf42f78a368147186c242863f0f5e1bcc3d1899105c20ba405182bd01aa19d434f84af15cd38d62278e35106d38de3858bea9c6b113c429844f11d6112446a86eb8552) (ReplayFast.packedGroup 6 0x19841e78ae7114e1fe42a88533890e3a4430144a788d233b421740eb880a03ac49988531186228c3fa88f911aa112474a84a701da052e1bb84ab086a25cc3db814a894f23542248e95095635cc46a84491d2a101447c87f51146230c14282f9023a11ec0be888488f7069c25583770c4e2de415d89cf0f7a1eec3dc848908f6249c38387230eb21b2c19e831b086a10bc0d2814d014a17ac57f417d834e12ac1bb82d306122b1c3de87bb0f72249c39187590d9610d4253842f034a133c1d985eb07ea0f6419e88fd06ee1fdc3fa88a311860be408e82a315fe05c4040805d0a6616e40be453386ee1ddc2998549165d2bfe07f86b10d6a1c5c35185bb050e14ca563c2d3034e23f425583770cbe198405485e50b721d243a28469124e1b2c3a9833d099e0a8c1ec817d82fa15242a685dd0b5223ca0becac70a5d052e0d384ab06ee10d43a484690ea634540d284cb07661bcc32f8a410cc2188c2de89c10e5205f40a5816305ce07840f986769337069c4cd83770152069c57f8748995315446544c0d90922dfe1bb855116fb32a4301879108d202a24c9c52308ea264a43bc65f0c4e14c443d47a199522de2298c3770151148e1a887a083170b5c0c544ef9946377c18843838ea61d5c2348991130e10bc33085230c0503ae2018459021e10141be8383016a03ac2fe8443094a13bc384885281d7100c2028285070604e4075813b016a1164087837d061e083411284ef10a6228c3fa88f9034e121c38484a5088635c41f58351081200b4399873d0e6e1dbc4c889270d921d5c19e816f09a20f8415183b5129a098c2a4887689df0df429885510c061e443c98991124a2df41e4c3eb0bce2eec2214383880a0a142018459021e0df41c185fd05ae0b541698443094a121c1e44383880a0a142018459021e0df4187818b041a0894277885311461fd447c877f00b6069c24380d3027a24540418709094a110c1f584090e661cf439b876f13221b243ab816f09a20ed44a685e50cb221dc1c18532929b19746a485bb16c121de2f286590a591c2624381a7139e179c71244ef850a100c22c810f061e0894106840506fa062c43b805b027a064c48a8083012213bc298cc55109d13be2a886030f221e4c3cd876f124a1d6424384cb09a2129425484af07b6110c1f5840706aa0dfc1ae80330a5e14c410284ef0b7a302a34bc2770a0d0f2638483c911021a5c3ad43c987922a2a384c77f110a1a5e02d8627027a064c4e743c98f261e6c4928759181a132c1e48193027a016c3848e90850b1a5c1428e41089e115446c88cd129a23b430d8b7f187e323e05a8d6c96ff0a144a688ed0c361a5c7208405089e236422a88cd092207641f688e706ee20bc2aa863f13e61e8c472846903fe2c140768c8e929b0a1441786971c820aa43008739110a18e420288e7089e23642aa8455119a39b423f848f129a30fc05a80d901be04cc3c58a7f041a03e44728cf50ad623a24a6c8e706ee20bc2aa81d9129a1eec3918b0501da262c5bf8a7e929b189c3f288931166352432f865d11d2350c25a85bb197a270447281a309d20d7419e894d0a1139b672086970c720a1422788d908aa23341f6882f080a239c2aa8e6d016a04cc53f820d01f223944748d43197939b64178555187e07644f988e5040e07fc3c58107131629fc14e8e7a93e713a41ae89f30a113906142882f080a239c4758ddd8aa62fa2262c49116510a1634b8405050a20cc2628837089e1154416882b09560fb41bb842f12e61edc5bc88850e7239c2262c405050a1a5c262882b0892038c4168b0d074a12ac6548b7910420ca42c78838995337743db44c5850a131441c8485080a2c343cac7950c0513161428697034e121c262882d09560fb42658c7b0ea602d44c883a516f20ca441044c5850a1a5c0d387c31046209c20288330596043c39c8a7f061a2c34410829d0c06189c11983330f221e743cd81bb1cee26443648759016a32a2142c697080a0a14300844f08aa131474a8e6d095639042c788d69c83069c69cc2a91a8913162628d39095616dc47d868b86ee069c243868b19cd34e6262844f11c61f8444788dd0c36121459487a30f5a26443ac8d49034e25742688b690b7639ba262c6010e7222143138e410989322e0d38d38898b180439c88850c4e113c3f0888f11ba069c24389cf05520cf4385871313221d646a4865d09a216ec5b442858d2e10141428c8b098a12ac72c8d738b1e2402262c2851ae6101434b82851916181c3c8879d1322249c2628e39815a238a262c44911ae2bec57384c50675322e71c8c8b11aa038c0d38b9b074939b616582f105de036406f80e302661e5c0e38a7e9c73322c6b9c8e1089223521e5c553086d0a162028d73050a0f2c2db8900879712ac21482f9023a181c3c8846919ce397c5238791132236f41e588fa850b35cc34b82cb080a24cc46187f511f22404470861b090a043c53f830d053a2ca411987a30f521eb40e389910e6e1d646a48ae70cba0f8417984af0b7602d41424d738d2e0b2c2028e59034e121c71c84ab07da2e6c6b982f09c73069c47c87f51146230c16588e1021e1ce453f830d110a0a743138333046639dc0dd80b505520cf4385870d0e2626443628759195335241f0892e8e730b2c19482f105de04cc53f81c71ce91a5e73684050d2e)) (q (ReplayFast.packedGroup 6 0x23444d38739034e121c69d801e82bb0b2c6aa845501b2037c09989fb0f2e2f8430c8c8a810f12ac22a8c3f0406021c1bb81a711a6066c49b875312ba2ea2043c2cb134e1ce4557801f11e22de43db84871aa100ce22788dd0066036406f813313f61d7a019c44f0c023a5461f81d9040621c446d810709d215341ae898b14fe14241278767027a1ea40488a070e72238a002c0d7050a10140028455089e021c22a844f006612ac173809b1c76163c0ae88d2806702d422a844f0c023a5442487e1111e06840198e4d1c52237a019c487034e186c2c78b29146e1e8c3d487ad0bd61dbc4c887370eb2352420784d116d20e1c1bf8c26800b001406b8455089e0a14202808701da115422782e7006638ec45587dd1116052a0aece291c99026e2b882b4806704dc08581070082113c3008e950342026c544875f02ba00cc13141a18ae206820aec1d9040a236c46f84e90a9a0d7428487670f52281c71488e28137010418382610067295c46f400581ae11542278285080a00cc04382d7061a0c3c0058455089e0b9c002815d027a064c04d415d84520be408e805d010238ec19888ab0fba222c23d801e800b113c22a82e705ae0c3400581a7000a04f404dc915052a020c0ae40058c02113c16b830d061e08a4005800508aa011c02e824f04aa02041988189003e02cc31382bb0bf20fac231809a85cf212442384ab0d15057622a815d04c615c40d082b59c76234a0d0c44f11bd057622a844f0c0207640ae84ab1c7606844698ba9126d057674a87e1111e1c24069848702ba103c20483570bde179c17387b112990576399873d0e6e264437986c90eae0b9c0b784d10bd20ed44a6409b9d2a236c274854d06ba1aa438c871d0f6a1ccc1ca84c30cbd00ce14280d713f61154227840506de016c0198087909e234471d88dc80670a1406b89fb08aa113c17c813d00660244188830d045217ec15b836f003e189c0c98455089e047400b809b056a062c274808709562de43da87bb0d521c8c3ac834907da3a1c5ef847b108d021e2278455031613a400f86270c023a5442487e1111e14cc25780d3090e057455081e50e661cf43808719124e1b241f8808702dd0ad6686856f0a32098c04c85d50569026e126809a8123060c706833280670a1409e80d713f61154227840505a624346aa830d122a0a54048803306df1d843af8e3b0f2d00ce22a844f013600cc131856f0ae20dbc1cf83a1080214042ff863111be269c469409b88aa113c0ec820504a205740c5809b108e15341f6848713e5026e25581931c76234c2a68777034216e45d4809a8317213472588ce82bb113c3008e951092236c2a6835d154213a45cb40eb96f20ddc3dd872319cd035e14280d701d60b2c0ae81070266062c179415d81d6035c202815d0509062e0fd82010f15057616588eb11ce0df42a8818b11b211641bb80e305e20bcc0ec81fb0402080c3c588e513aa180c3c887930ede27b44a38b6513ee281c106835511da0c441948a6502b9062e4fd818b15ff03644d7c0df0f15062e165818b1b221e2a075c0d7080a239c142884b01d603b4087810b026e2364475884b0c0e1e443b784690fce15441bb84330bde17ac29788e9041a295c12d81d914d103ae47588e701d626bc09d88d911d6181c3ce89270fca224c11b82f908b215441bb80e101b61e2c253822519be0ce24d7c8d911d6181c3cd87210f3a249c3c8876f0fca224c459823705f215441bb8e63033612c425a84a706760ce40c981a3027a011c1c9839107620084278852f163222b60de8806894f398c303879d0de61e444c8876f05d229a406785e90bda0af46a4852f079319d4366821c8337264425340eb8c0e1e4c492879d0de6249c3c889910ede1f9c3f288b311ce1124466837d0aa203ac05a895310fa0c2445683310102020c1e4840908160edc1af8e6308fe0cec19c872b09e2065458c82bd100d03ae4fd818b0f16016c73c40d781d60b2c142840501ae010408781070266066c4d74ac790e20bca4c9c1fb04021e5a438c1fb04021d7a0cdc2cb08b20bcc0fd820104061d7c43884ab0c06264c3ac879a81af03ac142840501ae23e43fa88a311860b2c1be8ac711c21164255837701c60bc417982031c6223cc4ea854d02921ddc2dd85bd03362404194888516f2189c3de87bb0e0e1c8c628831a8337122c0cd4ac7859627ec4de818b135d25ce19483a513d6036406f875e8a6714cc43d8b930ea521de47a8c7b04061abe05a82f28a67265446540d781d614cc16582dd050a101408e84590806038c17882f303b207ec100820310e225cc43b83cd095212ac447875f11b602741fd89d5034e0524301879d0f261b244f689f71b060d541ac83610b2e109439684750d5e035c0b5497391ba23bc30187910f2626444a38b79140e220419488fa90ef101414280eb0a66116416580e305e6080c438860301d614cc3c88469132221dc07585330f22116416580e305e20ca4298c99108d22b9c29888e290e315442ab88ee8a670b2c1428405089227ec6aa837d0a6612942218d711ab60d443e7c0df05e514ce29988d10aa2180c44587dd11561e4474889910916197c46b86270e7221e2299c533034e121c4e7861b0c4e23ec39c88808a6714cc3dd8759132914ce32f86610c4e0f3c4b98739168a1f3c438853292e7) (ReplayFast.packedGroup 6 0x1f9c0cc822b126a0ec4253810b1c2a23a2278c1f505d1129e5008144876308ac3f3805b00ba0ec4083810b0f1602044d48a88876334d418782d70f1506660be884b11ce23ac3f288931166003c11b80051bea2364303879b0e421e443b78e6305f215441bb8187094e12c452e804707220e4c1d8802109e214ac29785bb033129761bb85510c0e1e74493879108d2297407684330bde1cac639833a94bb1e744938a5d028905f60be800f000a24cc3fb89010c36299449a8d9b11c129964808df5159d28de2dc8dba830f15441bb818682fb0014007817d03ba24d449988e10956069c71e88e1095608ac709810701da285c3a984cb08ea28dc1858e1b0bfa2d6251bc4cb08ea08ac709810b146e017409880811452396a51bce1511f9285e2558cc6934b08ac2b18c6f134926a627e8e5a932f1d4c4ca49358456043c4ae84391c3e27ec702834e8dd724d4302464783fa096a2c7c03f028511ee2a5837716f9061e0c3860282fb003c002837d12ba163c0be8853181a213a0bec2f9023a05f449988c311461fd447c847b110905f649988c311461fd447c814b01da05f22c7c93311c10776020804300ee01e4651890d0665061e0cd879081d723540758884801f00140c3800f105e0774476861b0c2a38b42a486eb11ce15ac63588e488e3124435587af1651100615d8b0683bb003c0c380050c72062e6a18612801f061c00286150c26003c716866f0ad60df44ae86150a92062c255858f095620e447d8377034e0aa40ee89970cbd0e6e165898b061603b415ac20d115d07762f3842f1a460cf20c5c8e30c36238c41688dd18d6236a048cd510ead003e0c380050316003c1658d5501c6322419a82f3084e108401883fb06a2071c6b3830b066602440398061028d003e0c380050316003c00f86270c26199431c82b5050a077215ac62706fa25740eec8df095628ac3dd8759132a2ea2007c2cb08e239d419486311bea003c5b981cd039210020c5c187031625144d681dd0cde15942b5837d1a1e0ad473e8838856b26b42a482b5109e21541cd884c856b0ad4255864711ea22dc3f48897120922be4fe837719210ad61be8d0f115d07760c3818b128a199441a8187031607744a2866510a107760c3818b000a077471f82b48c8f07bc0d384ad86761c2c38689911222290417042b5928a199446f41dd99b60ad20c5c18b03ba39c40c5864703ba062c4d441dd800a061c0ee818b188212b433741dd831600146fa8e71000a061c0ee8614935326a442a85b7109126a645785b71c9922be47188af0fc2223c4824647908e1f7444588ab120a235a0eec005030e062c6fa86eb0ad607744278847109a191c42441dd8ad6077446788d70c361eaa0eec1dd1d3616dc47a81ef1b2d1bae33786128317061c00286130cca20d400281870dd6185450b86130cca214461c86130c72062c4d488cb09861cf45504a17800a043c6fb4a018622243404846eb9bea184c33288510c721bac4d4ce3b17511bae37588ca92bb043c57244c38de6249c2614187830e19b64178bfd11d50fa661088ec850b0b2c087853315ca34d4130c0d901be0d3a0c3c187000a24cc47c8837050a0b2c29e88e10ec2038c17882610cda14f447082cb01c60bc413089010956069c24582a9067a1c2c38687131322251c3ac83e90c86281c26685b90b2623cc1ec88fd0abe17623b0c53d11c212ac46a81a7090e132c3a9899116f222142388dbd120114f6165810f0a6634d44de4471859639d4194863105de003c00384fd03921d84200c5ff064a11c42004285830e24cc47c88370fea228c461800510a60a1420181a7120a240429e88850c4e0cec385899116f2197c4708d85094a2c6a482c90519f514f6169840312ba23846c2810f1346262429e8b3a92bb12ac4ad8852920b1aac3d7428592660a1441b47b183ce285c42d4285850a23523b0c10f15ca34d41a747458b72198239cc79d0c091c265c8883c898722bc3f0888f0985061e0c388eb1bba20ba355c9270de6130e1e584059cca0afc4d443cb983a39a21cac3b3120a27020c3c18707960e5400285210806130a1cac3cb030e148400282b507290f2e0c383cb01c624cc20288368d1718d42ff43cb800a0b4c29983ca83a7253c67d4187830e02d429080051bea24cc47081d311a9061e002868b030e24cc42988d512020b2c29985b711c11a2e0028187126620dc42982cb0a660bc44708261834e2e6a0c3c68b030e098446a418798aa20ac0c385128d170b7400282d30a6624cc47084ab1c7914ce08781430a03050404989148987221446a8beb0e1626445bc82b511c110160d38853016a2e721e5c933133623821dac1ef149d0e561e58e8c830f1e7437989270f221c040c342b5821e0df44d142858dd6214a130c6eb106d093e069848706762b1438641a18d561c120aec5fd161e2a9a06bce430675021e48c863e800b0a1420280d7089e115400288e711b2233404389fb02ba29fc10681a115fe30fa0d0c1d904062394274854d06ba28044fe415d800a212c06b8455000a2334142844f11b2034c0198e4911da38a44744087889e23641bb8455119a1f9c0768107021604dc58287450d9600cc0438a5711d1021e510826104c61e2c106820513fa2392019c57111d1001606b8285080a001401984ab08aa057461f80870406))) (q (q (ReplayFast.packedGroup 6 0x219446680d31252340c37488e5127218a459288e68eaf0dfc33644c9855a068c19f43d38e661cdc3ab89911272197c1b78a410cc21324311862505fa0f6c1e9437f86fe20ac24381a7132a113c723882d103a12ac1f685b7139e20e4538c62718f6007c05a89a4932b069c4a5cad5106d0dfe00281e9089e0dfc4a5494f90de28e4431494b929e37040d38487049e229c47184ab07da265464289cf0ea61d743aa86230c4a264449389250cc20cfc4a5840686ff36d4227894f034e29c444588ab119612ac64288d10c52233c2ad8beb0e161c34389893908d226444f68759120e28ac0548a41034a133c35685e506fe07c42844a71834e04745f5870b0e1e1c4c49c8e610db61d6452e899509562f7c46f8b4911ba155400c4a6581a624a24a7c1a710b22184431848709560fb426589cf0ea61d743aa86230c4a11a44c88927124a339c330833f080e0ddc4a5c357185107a60f4893311aa24041c3c4871295093e4a78b2883d3288449988c31146235424381a703d2238425583ed132a273c3a9875d0bd224e4234892718f6241c19f80d1055a1ab20f4c933049e288447e8429034e2354243811d17d61c2c386870f0e261b6c3ac899509a20f84257892511aa121c15481e9070e23cc2ad81eb16610e1e46a88a3118616a453288af070e0e34559840703b20fc4692824094cb16a43fb87f51146230c00c88f9156614ec0ec81ff040e0e74121809d1a49297601c803b0605093e49988d510a6069c1274a21800a285e72c886c92bb20dc416883909562572253c4ab0c0e1e4449c8469132239843b08907145602a452086610c46189417e8213094e06b47444a019d1e2eac2fa89e58c5e36ac21249c58776117461146298ac218a24d7c039117a29c24d4cb4919652696166833492bb186c6174935835a129a485c6610c460e62457cb0d0aaa23e21b1c3630e860eec28647998582189c03e8d770d511d863b78939042e154c1b7826f12122c9a3a5c1d90a111abe166898880331dbc49c821714f20dbc137890b05860b140bd85bd02021ac435a80190ce918a627a829f0a86001c0e386288d5b0bf417f80fb1a4908f62dc820d0a89013e027823d18a60bf2253cc2f148219843118bdb079e2d2a23dc3670a110f4e109839887071c2c1b7c9391322271204dc55301350d1e10381ff0e950a161ae89f681371e7436f879113221dbc49c821714f209bc48589090a5e0b145208039079e16f41a384af02021ac435a8c5300331a8c156801881230ffc6b280b28067085c19f893f0e1e0adc36d8bed05e9003e6ab803108450016002800f006603ac04d8d2116da18541be86130ae2257433788f10c72350c2b8860111be23145d484ab0596121c048899481d70b2c12a81d50561026e01982cb001e001404d803f00b6017412a80eb050a08ac50f8a7f1ace017c08380811c563a0a12ac05b007e038c17981fb04060f4c6ab40eb801e026c02e80330596001407580d9020e24540a040eb800a003c04d837d12ba011c019825501d623ac47388cd11b223942a5837706ba180c1c882b58d5a1e62075c05d00b600fc16582b506de23e4075877f044a017a1b7c4ab06de061c468436f85960dbc3ad822513f6017c0768e5111010dbe1f684ab0706265215ac05b05961d7c4fd8131158d095602d803f0596080c17982ef0262066453f835304aa118a04dc0330596003c00281d50562026c0ee82cb0456359c70a82b511d10c7e05a8a9a856b0b2c1158d671c2a0a142e889770a9229fc076830b03aa26941588761056a285c6b742b5919621c446d825b0c060a543c98147124a02d454f42b181c6050c1798d93008207ec6ad834d08450966255899482fb080c2b682f301be118a04dc37d000a003c01981d512ba026c47588e7119a23642a883770c061e442348b0501da050c4fd89ae81370014007837d12ba077401981d501360964478817d11ee12ac0c388fc82fb238446e854b09d205f212cc2cb04060bcc17780df002a06661128a8909f20a6c18f81d681370754165809b0332098c5108201040621c4718875b08f61d3a0eac0d9020e050a0ccca570562042c48a8c24813715242b6809b11f223bc46e88d109560d7430187910f2611a44928a4713ca03b46ca409b8ada152404d84e902fa12ac0cc8259016a036415a80ed021622bc52b81d4856b29fc4fd820d01f21e5a12ccc150286295c0768107115e0756106825b03b2365c4c9419981be080460a814314ae03b415a825a82fb0b2c47088cb06ba180c3c9892513da14240ec86af153d026e4798b7f11b500ce002800f02fa2db404d884b033200cc4d64199919a2db470188d91a422394473814b83ea365a04dc17d001e026c0a589ad0ae221420a5c09b001e05f40028e0305ce213a04dc00f02fa07740028d210296016c02e809b135a15c412a82590332041c08581310102355c6bd85f90bfa0a6c1a8419993f60c3c16b8014813700140be800f02960df44ae805d03ba0754076810b0102066404d41d580b627ec1b782d7061e095430a414b801e05f4002860103aa26b46fa8571094e03b446f88c50fe2227c45f814a894f050c4fd83b181b6038400a41d5801e05f40028e0303aa026e30a809b11bd07562b88614833335ec00f86271a42276c71a88dd11b6232c471859d03a905f6007800502fa) (ReplayFast.packedGroup 6 0x19b431c80290152062a391c6b3020119b6014866c8d970dfc43241218f761ee439186cb024113364ff837d053210fc0c78bd0824315541bb81208137083451b40458ba21512014c0450052265a022c029013601140548005099a210442d870b19fa238c58d84ab06dd210600284cd07ee216c38583fd19fa2c6a266ccfd10dd0e16453861b179100a60028385103e011404d80a9005220b4266881d12862e6400f44cd8956207c3e18823104e069c5f5898f0e161c343898939132224443ac87c51456198407d80fd0c4618941478acb125206f400e867710821ca424483df099900a6483802910390e161c2809b008a02a40028935129e007c4ae89af1732237444a88de935f0b0453c8939039925765cc8862929f250c424883b09562fac385836f160d250e07189a4926b0dfc1c280051c7e218a1c2c09b008a02a41c2890787ee3314071861313fe108c32582f7133e0bc4018879f859e0d321c2c0450152026c1fb8005070a20ec5f5870b07fa2c1a357c6271b862d1a1fec93906de2bcc1374385800a02a4022809b06fe0e12014c3f7034e0cec385870d127224443e2892901da02d421e89ff0846119c25e8071030a04fc0148060870b2d14290895b094a0df414c438385b2262204dc0050d5e0e0c4ae809b159e240204dc94f023a026c1c28cfd11c50e162558607185e1e442f4861b127211a44c88e6105fa26bc4638907042624d411c43838d5e1e7c1c18384847312ac11c43838f3e1abc1fe804501523964470885309562e64442885b0706069c5cd80e309561fd445188c30c62216c385871312721d644a1899108ea2c5c5158661148213342bc862505fe0bf407e82131441250e21086530caa0fe44a14a218b7e0e643c183df0d051e7e0028a21103d1abe357879f132f33f441c479f8d5e1e7a4cac93913220bfc5798ae68f3f39643bcccfd12011abe4ca804501520ff40028bfd07ee21b442980e308422c5c3cf88f3132e23e427d8cdd0d5e22143138beb0e1624e44c88bbb0ef1265e0d380e310da00ce2a780328f3f0fdc0718421162e18b45288c3d0fad00ce154879f00661d861948884870b20dc41687c31046209c1c2409b8136144c3b08790927711d457d43fd932a00141bf886d0f96216442e8e6a8647158427a8cbf16de169c5bb42a78dee1ed43e287b30cba03b410685b9167907a645e87c4808b07a40548005008a207c41581a7090e2a2440e82a71072391467d87a30f52184c30a8e2d132219bc2b5883306fa2b9c41884a51af23542153cb2f106907c624381a7139e179c53841d383260cf20c4c3ed07e204020adc0c116b901160f480a9034e0624022815b03a6235a0adc1a7023a121c12788a70ff22c6c290815b094a12bc25588e316320df447a843b06ba07c41f58b75080d056e1b78996808b011459788d2808b0c8c25584af079a12940d3848715122cbc0228b070c2a152444f87f111be23dc61c88f1009e1c2c3868939124a2cc43bc8d4f1531013e0d3833f09920a9c344869f06f2013a022c4ab094a085c42888df163a0ff4220804502b6007c49d8bea87fb03b413789391c6d0c8e1918beb0e160dbc46883d3912a234a191c1a7090e2cbc191889f11ee30e4478832586ba0f4c6b5840686470dbc0e6c70b10b506260f480a9000a1f2c42c885d10c22cec437861b0c261854337856b1b45056e31882cd06522b1c17781cd039217fc191832507fa06240ad4b4590d222544354b3b90d62cbe3328612936b19944da4b27858a040258dce2d11f525e6313807d12f2197a58cc8ff0ad61852583c84f112a2142314c5d10c512a864d787e09297199455041e9834e07a44a541df850e0a2462e82fc809f156c0ef835d0dee1c74027839095ff23544298a8981a6285e6e9833a940333f446b49439a5619c223dc2ab067d07c6274854f042e10a453c826f058a03b408084410d620dd4629852f128607c423d490b83fe081c3bf4779856e17f457b82fe8eaf07fc103875a894f0a3c17e409b8136144a1bfc2b916a502a61bf8455015219b2217c4991bd5105e10b89fc81530dfc22a8449000a02a441388230f86207c41b882d070b12ac0d38239985e181c2f487910f3a1e6c49c8469124e1d6417e8907067e06941d9828719c502a6002837f0892115450b80a90472129c51c8900847338e447040a9800a0dfc22a8449142e08e40718239034e1d5c2558c850ef210bc0d384ab1186228c3fa8b9b082e23cc2ad885b0e161c3c389893908d2264436d8759120e02a45158a410cc2069426783b30d5a0e1467181f11b99105e5008417162e18b46e5442f895628f461787910bce188c3128469132239842174779915e23e4745860a84731d5c25581a70472214c41f8a3d185e1e442f386230c4a11a44c8842f885e3a243304239895632140d38239131e1d243ae87bd04263a4c68a83b3121628aa3abce5911c10dfe002837f0eae113c46c882f10ca23343f2889311661de44768491049e2ca472481a3032a1e8c3d780d1017e24e449386ad07960b0c33b477990ca36d4466844f11b20fb4544884b105e1de44738b4911d12b960b18406958f0b343188e7306691de622788d9042e15545728ac711ca03e44fe80b50ef20bc437f82b714f12b96194887d10b624ee49d807c958f18e44748d43154315ac6234a89905e)) (q (ReplayFast.packedGroup 6 0x1d5443e478785a2036417947558582189c46683ed0fca224c459875511ca0d744748b4911ce0ddc2a684e90f0e1aa46b080d10dee1c7407e808904351de6385870d12721e623b0c20100b6098c12f82a31bb11d5631c8d431a191c8e57783708e23001409d88650572233422c844f11b20fb43f288931166034c6388a8915c60b8c07d80fd0346123c37486f1123a24e4347870f0f66102c19c828706be201c67181c30e311b1e27b8df088b304ec47586c708521162363c13b00520014336884b0d4221f435ec329059a27ac4f18d930f151a8643286070f3a249c3c889910e0224e43f288b3023a189c160807d168e19745e6828f06760c6c733814f0e4519b609d88cd000a219429cc2b901a629da25ec3f919b1128e2ab846e84b3158c28d423989f2296209dc13b005208e412c8441928a11044d643df84062b4a1c3c0e308920fdc211842107820e1c2518467163a10ec330438787ee108c17b899f13d60804662834c856310c422089c6847304ec0148387047211544ed885101c6096c2fe89451a421084007864b05ed096e071825505620fec084423987be04ec0718029134a08e401f893311c206de5cc8884807f038c1fb84230842126401f84bd163a19841678d79087a33141a68135040206dc12d837d0a72098a330c255056112f60c284bc82130bcc1018e2e807f038c0a38141007e016c12a81090f3d0f7e1c3890684730e1c09d840300520014224866107be069c33681a717320cec38589391322398452e884104721d844a1466d90a61f1c41f884304710f7e74a8849034e0cec38789870c1615242ab855111b6237c1ef88dc8cc321b441d8863066a215c5bc87b71952261c434886b0c462cd443346238ace0f7a1c3c13b005200141c3845513b6063c43581a717d6263c385870d0e2600ec49c899112221d643e28661095628ac07d86230c4a12b449481bd019e26444208e6107662482330c9db11bd063e70083f70532268c690818f097a0e7c24c85b798ca33921c3c5b7070e0ae409d866112662a8446188a305ce2382330c11d08520fdc49988a30fea069c4c78beb0e1624e43e287130eb21c344888acb125206f400e80b5017a19d421086b108ea253c08045b7870e0ae409d840308922a8449988c311460b9c74a4387800a24cc436426b83e6078433a413b84d604ec500426b84d604ec2db83870cc200a442a88e3095619b472a84870d7919b61f684ab059a269c28188768cc317c401445b7827609ac3638029000a21bc2db88630be3113c3098615088315c433741b7828e305404c81b688770b3419642e58f521d9c39b8cd3080d09ae09d825992661de20d2c2b915f904ee09d825900520b9421d84411156222c3ee844f119612ac0d288470652007c0d3862705822de46a287bd0f760aac15287070eb2290c18d826b029a0e520d2c4ab1156222c3ee81a4887704ec12c82e5005210ec220c9db11a510ee06588471156222c3ee844f11960b9e25581a583d203f40d38beb131e1c2c38989910eb228ac33081a50c460a3c1ca425985ce04ec01482e5034e2a2412c89db16da10ec42881f10956237a21dc9db034e2a2433688511a420df40f88329094a007c21d8d7908820fac0208d5b05e602d4160862711ee23c427485f1153d09660d38a89089e09640f884ab155e237a173c2e500520b9c4f589e310be0d3c0f884a509561d7c2278d79088210ec17780411ab50b9e09d82e50052069c544825913b6214212cc487089e36d41738849109e0fb412c89a90eaa3304426446580b6050a172c2e5126623521efc4f514290b9609d82e5005204744ae83291266230c45187f5110a069c31382c117322fac385871112721c044c88465168e0c6c5218bc7029e099c134826b02021ac435a87170cea1a8c03483df00920aac350495d9266250a172c2e5120f24cc42942e58276315448340d581aa0d9c50e82e4929f12bc543408d835a0cfc04684d085cb035417240cb93d6278c3cb8993019517c634785f0928727ac4de82f705e20b44718493584060bba497c0c11865241e0d38afe90830f3c1e686608d8f299448e870f17d504ee014800510c204ec363883b1082113c0f884ab10c51b1e09d8029000a1b1c420c9db10d51b1e430844f1c76218a0c5c205031519b61ff81090c2a37fc21f413b800a2184014886d027619b441d8335034e121c42b8627139e12ac43184a51082219c363833d0e1e1ee64c38b348d8f2c743dc8487034e217442c87cb05460a941558907181e1dd417981bb016a24bc36387371531241e02d8d9304c6096c6978d7890830cd40d388570c4e273c2558863094a080c4358c7d0bf613e458e8d930ee919b6002866c8277001443688590f9600a4336883b034e121c19a88570c4e273c09d88670aae0d7430187910f3a1e4c3cd8991124e27b43ac865d067a11bc26882a516d104ee0d3820302760cf438789870c0615444358e3310d104ee10182a310d615b463e82630bf604ec179433586520b344f583351b2603643ba47b983f608043ba466d98aa21b20c5c1fd0ee902a60aa81e105c100a600280a90052219441787b90cda212c0c588ed1d0223ac71688e7042e038c3f382a910b6252438788e50db62b4c0ec855504851ee6014882f119a062c47686cb90b637ec386466d805220bc00286ca8317) (ReplayFast.packedGroup 6 0x206c32688010582005c0da82a903d6069c18b893f1026192c4d88814802f0b0440287bf0c4e0bbc16882cf0f0a005c5f58b990e1624e4380899105fa2d1c18d8bc7041e02945a1464d804633f440d8485006607642018b73036a07ac18b88130c9632f440b448599fa00cc0ec8023090e121231dc75917bd121e1668de28067100c0198cfd00461216027881a81470b2c6aa82f3040e07fc31b811108720ffc051898a87c300e46ce4325850e0a2460f42558c3617842f185b90b261974511863a80c701542ae824a806700cc0318255064a0f6e55788e8864b2294417425580c623ac5eb803283e31f8c25b40b385960bcc10081fb1c621c9c08883ff0872028e059829d1ae9018e019804f890e031c0d5833b0e1a1c3c38989250d761d640514033804602343ff881704aa00cc55787fc8067204424381a70f7e201401980b5009e0ca442d801f169207c4385870d0c4e20544c886c50cba35240b785bb00d2018c5b0404f890e252c409855b16621c345f540338cca20443df88050c7200cc194885b036a007c18b870b0e26069c313864d13221d644e7865d09a216e41ec85d907c20f6c2b2894d102900ce40883a5129620044098033102a225440881a70f7e2014404845b0ab62cc419284290e1a12bc0274033834e252c40983a5100218040194255804620640118254870f07ec100878484ab24cc40840a3881e13441c4812c811b008c12a808d101a233405188d684d7272c3a340a38c3622ac44587dd0e7633fc385870d0952264448889470cba2924594857b07761cb43948d1903c207cc340815501723292046c255011a028c0e188ec849f251c4e583868387067c0adc491049d028e12a81c3011b008c408881b090a2ca43d687590f521cdc3d789270f46264430d87bf100a2024573865d095e0ce40ad808d0512028c135869e870f24446d882e308fa2fca12ac387004618e412a880d17521a8446946a583ea293a350c8cd035603145ce8937105507a607b81e884ab0e1c01182550c7220446a188e9033e03345ce8937105d19e65fc8e5710e519b65a78da90e7d095633681c3804606ac066833b194a1c2c386870f0bd217bc15c82bd057e264448889250d7628ac32f8a8d0e7e09540e18aa3095e0084525466d870e008c55487b10be31ff4227caaf102d0e1e1c388eb11aa121c22744c58e16264452044598bde2322227c023070e206447588d5019a2b14386873a870f008c1c3844197ae20421f4c12d19c20cfa1c3c0230c0e1e744938c550e7620321b2c57b0e5109561a4834511162a3440241c380721f745c687be807f00743e2809f007d06b606f820705ed03060608c75125d057e4fa8aca8277078433a869f035a0aac4ab403f86720cec3d9808b050e19e2011c005005204ec3f3802311da070c01f884b01c60e1c6ae825511d611540af810884ab236430d8a2515ce197425a84b10c0e2bec3ce8793124e251c19c833b1492022c14483bb0af6304201fc1c30276008c476800510ca00a401f844111d5026e30d8939132209543e2842b15cd00fe227803f11ce026c172c6e90e161e8c565833904f6292204dc2b90c3624e44c887c515ce0b9446c842b0e32139c04d42e587ee265201fc7e5116600fc13ac791151500fe30d8939132200fc12a87c515ce3524302842b0fd5070e09d802311da186c0028865005223340e188eb04ea212c2f888d9098a1e8c3d787a912722644493873715ce197425884b505ca38b44738d490b760fb43f2889311660ce419d808b09221a7c4e0821b06c70d94068840c8437314c10d42e590ca0b94466435b8bf60bca172cdb50c360d8c4c8835b0cba239c2dc85691a0e14fc11385fb09ea364c472878b06ba03641798a070b3a12440ec82e486c71e8c262435b86ee186c3f28893116624e42348991160a352407e80fb092235b412780d10346086c161880684eb04ec0028865004623b40d288cc813724e44c887b3013619720d2c61b0349095615c893913221c643d985270cb9070e1f488cc807f24e44c88a550f65008e09d8029000a070c1b1884b004623ac22a818f02be096a011c00502762194014836310961af443e82c10386038c011803f02be09540a38143032603b44db415f8fce038c6ae82d1059e1e2c02d8d8e80471af4071887d089223642e8802311ce23a431385670c0e1e4449c899100fa08f432e40238582189c3f288931166154430587910f3a24e43808991124e01f45a38a43063605cc6a4865d06720cec10c80ed01f6160c13a827302a2057c1558193027a201c4e0804706b6008a1b1c1c3027600a422c845506c5116609d88eb000a219401484590aa2155c47388e511d213d463e81d9159624446d244598572181469387910f3a24e449386f30f8a1ecc19c833b05c6027c0de8287032a022c0678806889f0ae4224860711b21e443ce8939124e1bcc3e287b301f603f453b833906762b2c00e8287011622b20e1c13b0052113c0e1836393b623a20e1c13b119a001401488eb08b2212c43286bd10fa0b0431387e5112622cc11b86070f221e4c49c8991124a27b4350807d168e30bc32e842907da03ec10684b10b720a3c2e886a90a4e070c2bf88e7043e151436685490e2e19d435283b7003a0d8a22cc13b0cda23aa227c13b000a21940148459089e2364388884b0d7a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1304513893c806719ac019499787b624fc45649938f461ebc2348991124e1d1c6a4865d067616ec0d48b32927f19ac549478d896a1a22392cdc50dd11b2e30d86ed0c7e17b43d487670a110c9645686cb07b6186c392893e858703dc30d8949140e0c9415587a30d1224e43678abf06060b0c10f47258cd6260c56188310f1a20b2216c7250f7a0e442168ae692d325a4387498388ae335a3c6c35d0f1925de4bb87ff08ae0a6a4bbc66b1526262c40a80ed047525ce0cb8c0692d31aec36d8b8a92bb034c174494f863225360e0821e928700840aa493f83861ff2483c175007d0066385870f12721dbc1b786db04de2d9c2168018917336e463588f0915b20d436588fe90fb115c40b45e1845209342f085e30b4a172a0b5c2cb04060bcc05a82ef0ada047443b822b06fa067c4b084911ada35043d787a911c20fac364873702d6103c0a483550a3e146c2d585a30be6073c1968941064e12e46ac48779a120492439c2030e4d09e61ae84e90e0627b413c83189087127c3274807889a174470447e78456159c3fb8d09199e0c3c6b381311c29009e117822d12be082c01381468fc7193c271862f097d1f6e5d8849f092e25046958ba68fa3141468f85ed0bd62b9418d47278cd21c9a13cc9d904f214223c6c3ed0dad1b46503859d0f521d9c4ec435789d20ddc1f682f90ede264438c835716ca352415e86b50da2087209cc5e50ede04e40cd476b91f215242a688f311fa19a42d4871d12462bbc1b883a107ca333238ec6690ada16a449185168d0f1dbc2748b6519d21c621ffc7f7021e2a9c70989fb07fe0d44114895f1a6515ce25a84b107da1c5c59986b101122f74343871c86af0fb417c846903361c6458284b51cb90a6e30a86130cd615ca05fc457187102561ed809504c2174405f8d7f027b115c69040bf84c20b2c05f88f911e608ac1ae830f020e38c409e89011d0a121c71589bc827b23841f6861b0dad02fe22b861516da231204ac2cb07b6025405f813d11f2240414d89a505e6242c0838a7f06ae0c3214dc4f5059603644de890b045a121c14d413d88ae22c461c88fa817f02541ed876b11f220dc47989010fa207ac154855b06ba230c3fa88a311c217441f6813d0a1230c428684e70bda17942cf878d134a221405f87330e7a1c044c889271486197432f84c9051a2cca05fc55b06ba14245b1840701a202fc23f8c228f1b02d44de8a9b045a1ccc67885468ed7115c4588a930cd623fa1abcb01045e0cca09ec76d0ed6249c347833d0816059c203409587b60d5c3ed88f90fa213d43fb861b05960f6c47085d107da323c179890b020e29fc1868b01045e257c040813d012e025424886d711fa0d542af85170f1a09523aac4a50eaa2b9a3edc3db0d83115c66b8c3911ed0d5e1ab883711e60d742ad86c08fa3113429e46c1940e16740f586c086af0b2c1ed845703ba2a4c30a866b0ae61f4453d85331bf208b41ab47d187b62a4c335861b0e9f237c1f688f106ba1b5e2488c348cb30ca424389e3068d11ee0fd878884c30b2c226810f0a6611ec4fd8260898f19a430c8627110a0ca45d88651092e34aa23dc2cb089a043c2998aa703ba27ec1abc0df01b20d4204ec5510c061e443b7846905960be472f8357030e0ddc04e85e502731964295409d896a12c41bb83ed0aa2180c3c8846908662644420879b0e421e4c4f689250f3a249c32e8d490b760ddc6c9809d08f60bca04ec55103b207ec14288970e9e027409c80fe88f70fb405a8a9b076e302c1eec1a308f50d5e2a886030f2211a472f899110821e4c4f6879d124e238c4b988db111e21ec274835d13ee27643138c2d03ee078c13d8d490cee399c19e424591e60d742a684e91186228c1f68377048a0bcc0ec850913e61d8c247847f0ede309c38b4245816a26f454d80f903761ccc10e89911a9104e635886b50e2e1a8c1ab8088811f0f6c47e85a90cd2248c20188e1011e037c06c8139121614746d08371073e0f9426e84e5035e12fa047c2cb106e0aa446187f511461eb44d282f3110a07644858207013a041c047862700c9023e36b870b067a064c09e804700c209140398071041a1f6a032c37707da0be42348991033610cc32e8d49096212d407f85bb0d621ad435987170d46399c03283dd06ae014c044871f011d04e62d4866912460b2c06f80d9026604e448584870a3a36841b883e514fe0c3426384e28f63080c17988fd137a13e40be47ad8aa2155441b479f892213243254799889a2ce23aacc190f691d1e1f687a68e230b2c1158d67061e0c2c0ee85671c2a1c4452b8b871a9a26943e883328e4f16a44918c7c8e230b2c6b3843914ae0e1c12e46bd8c36154460d8602816308ac2b48b6d089637546838cef016237bc4df46a18ad22db46ea897687a30c3c14e820d046603e40e383d08c9b19ac56b464b87da22e4599423b8cd62b0c65e880f10260ddc11d8b0481f3153407c45f18c06260c4fe434784060d1a242cca3143e01740d8814687b7005c242882f004620442f888ed07b62f5c47545f1802e008c0e18810890b005c01188a510210c5e0d4869e836b24e44c8807d17861972027c1ff1461005e0118403011a005c02787fe802f013c01180171266206200bccfd0046005c02785f1103500ce4b48610802f013c242801f19fa00cc0ec80230806) (ReplayFast.packedGroup 6 0x230c45187f51032100c0ad849112c206540d187a30f5224e44c887370cba197c6a485bb1cce1acc04780950f3e20da04aca79164e09ba047c69f07da086c1b18b3280cb007c40c885307b60b2c3f58885012a1b5c032810f152229fc14e873f0665019600f88f90c4e0b2c17c88fd07b6100c4708065046e21cc3b5808f0cbe25d43a3408f803e23cc1ae837707da189c46188a30fea206425a808f0e161c343808469132224944f687d1160a352420383bb0b2e15ca047c01f11861fd419c833b07ba0a94733869f0d9e0912032c01f106e216c386870b0552238431388191186228c3fa808f0f5a23cc03282c904f11b5e00f890110321b5c3aa88e08daf007c48087eb110a189c36b88528f3f1b443d846d7803e23e440c82cb11461fd44b086d70f461ebc3d488371322249c39b865d0cbe35242dd879e908b166c28247eb803e214c47e83db0fd6240419487408fd7007c40c88530fd6025629080948fd7007c429801f10321d54470861b0fd51d5630d83db06fa1d543cc47eb8596258436b87af170620da36bc3ed08061b5c1ae87b18f6223ca0bcc179014a0f823f1c853173a20da3edc9391322317455f47798012004c5f0402f805e118a225c44b116102fe4d880bf0cdd1cfe1be873e8bc305d40bb85e905fd0f361608627129e01f219ac335107504ee0f9813a84d70a94135425184a217820ccc1fd03310b0e1e682c280bf0b4c02f439597be0e5213cc54d04f1086e52e821a8d430d1435045e1845617821e7c3cf1441066616a8198831b063473b42c386962712058c2c301610f4633483d08db319a436c418f888e063a3a7c34b18451d2e0018e048e93158c710405f9aaa017a03ac2a900e9009610280248e8319a43ed40c1857e030212cc4f504b11cfe2268b2a8e4b08dc457442f893a10ba35bc5a919d51ab66ea8c5e8d4318344a182e28d0f314c17f466d833e031c09344778f221e7449c89270de61f1419d8929120e2b2a238c31f11fd0d6e30d8791132219743c989470f3a249c1ed84c106b60ce414487ea863f186c18f896086b72ca423e848d0c36181c3c8879d1322249c573865d067212d4144826a863f007c3d288fc862f2f3c23b8ba2847706a44ab40f991461fd4461847080672b84246847d132608ea00fc3db0066007c07c866b1a1903e6019801f07b603e43338d0c827b15bc101812510ee0d6c53e40f981f2070c47f40f98066007c1ed813d102d007e01983db01f2199c00f893711e10a9e685873c82bf034c49489651535007e1ed80f90066007c3338936829707d40af401f81f20a9c29083db01f2007c1ae837d029629143a0831710d6274c46f844b06ba291437b80cd12521f1437880ed0d1e10fc1f588c8862f007c1ed80f9029603342a686671586237c1bb86871535052e1ed8667102e115c561814b11bd007e07c8033003e2abc153c3db0cce00cc65388f6803f03e4336801f155e00ca00fc3db0cce2b0c15388df10a221ac07b89d31abe1d240ec86ff090e2d1c00f42a787b6199c308854911be21441bb82a70c4e04e400f8733063e2692153c3ed06ba13a41538317016a1d8c3a58c3e8cdb0f6c07c80330cce24dc456423b8c36272c38b87290cda1ba448e89910e1e352411d833a8d0f0a9c09c87328ad31c9449442a787da2a6c18b873281f30a9c07c431786ee11a44ef8686858719ac65342a787b600cc0d2c66b126d03e601983db01f223fc47888510c36069408e80cd0da223dc2b480b110d6211449488df0dd224442258d01054d069630d803307b6205c0d2886b09a61d3a11dc197062d03e607c88ff11e222fc3f88033046e0f6c58186d111ee1a845b6886b089633e446f8197058503e601983db10fa2db447f88f10da223da019c3db006603e465086ac81f308ec1ed803310621adc07c881d019a1cfc37886ef0d1e24ac1ae8a9b105a32642a48b1115391cfe588873e81f30f6c01988b104760f6c01986ad0d6e20c4225882d06ba067c0638bc10e7a1a4c09380ed01ee207c1658b49061e20cc10680f88d6f08ec1ed8033116a1ff2356c8350477229411d420b971200b40e3820a81d318c419482cd0ca619446d984970b4a00440048013041603a417a423b87b600cc3338a930475084e109835d055222442cf833700a605d44e080d3135118a61ae84e909ab14243b686f312b908ee20183db0066265c11d82dd09aa199c2b585a914d6248c2e885190a2e00c41b883a1176a18a4707820889ab202440287bf07b600cc2018813166e156c1ae8a3f09aa1ba437886ef0d1e24ac35b850909ce17b42f584e9102a22542b2844b0182101c06a880f138a2e7a26acaa905d108ee11d89a700650f4632886531b66169424b8e168477265c1ed80330cce32f41ed80330cce265c3ff86d910060aa440488051026156c1ae823b100207ac1e88815112a15946ea844b101e0fb41608779066e064c0d1819509aa164c28687630eda24e437386ad00ce0a0226ac7e3093e125c26a8a611c311f8e32785f3115214fc1f285c50fc6178c03882b28db318c419486510ca636cc2d284971c310f4627482a903d61b64536423b90261ffc326897705962054561823b101e03b41e849a988fe10324d3c8b507b5265e1ed80330cce22b65498816864b01540f38d1c80670f6c4568325132e00cc40d493d8c02)) (q (ReplayFast.packedGroup 6 0x1efc0138905102101161fb8112804f009c014ccd7102d009e30d87ab102500663ff801f101a114422388111c7e203a002c2dd00ca009c00c88d501c6008c229800504362402002c02705ba019400c88d50046114c07187f7000a20dc1ef802308a6038c3fb88371aba108423a861b11e602fc0a3863f0326136c26c87a30f5e2644493865d067a16e415188fd04aa177c2a48567118a164c2748210800b009c16e806500322354071861b000a21b401184530fee05c44798ad312160fec4b1885b084611d4385870d0a2a24e44c889470cba28d42dc8a7905fa265447c820d0089006601380190052008c22a80e3041e20d4690894504b617f421080bf09b6051a05fc05b1aad00a60138019046e02fc0148121841e074205fc237004e00a401380190c72083c0908245017e23da122c20f11e205c615489488243009c00c80e308aa00144358217055226bc19c88830e161c3c16689390db60bcc13781d901da2c7c120401985ba0194013800500460064178882a8033008c00c88b511ad006601184570032234404bc88d11a5006630d88610046222c45587dd11a6260c33588cf1586153c00c88cb082e0ddc3b887730992251c60e8cc30c7e124c5994027800a0b74032880d1032009c3fe80970242206c4ed88168243025c01387fd102e15c430b82c4812f009c3fe8451088e204440780851036025c5cc8802812f121c4d280dd070d009e013881b02e2009c40d8801102e19943098451012e2042013c639004e204409088151c5a111c407896f1b79048601388111002205c04b8801042e148430a856b06fa04544078dbd0956048204bc447101e12ac6424027841e205a002c2dd00ca009c122809711aa20dc07584530009025e16e8065048a009c1b1845501d6025c41a43639056008c178cc9711a5091601382dd00ca203440c87fd048a09fe227881a848b1ff404281d58c2a15c440b408588a2111c1228810804f0b740328027010a075446a890101c6008c229821b893a12f441288fd0cd234ac32741d5810a08dc0ea88b5005107560138085046e025c47f41d1916a23fa042c2dd00ca009c4068819103602140b8c8151692205a079c0e501ba1e12042ccb7102220143df82cb102e19947148cbd0c26271c2a48813101e069c25583770eee0e6c0cd85bb0b7a1c6c3a989ef072a05c40428d3905e1021616580e501ba10545c4878503a20a741c18332804f08dc16e806504360d8c013809711aa00a416580e305e623e4229853d11c2075415481d911861fd430d88f30b3a281c37287a30f5e264449386e70cba2b9c19e827f051a160c25a80851695025e49f8028804f0d8c11b802906c6086c31c82cb05ba0194013809711aa038c22981d505e5025e1658d55152602fc1eb88d0804f0d8c16e806511fa234c165845701c614cc17982f11aaa186c31c823706ce003c2e885f907f2009c196830b1ace151c1978081097e16e44af8147012e371c23a80f30c7d0d9e22b823705350d8e10d82dd00ca203440c8815102e19342b282c5902210c4122ca39101d086e30d82dd00ca086c0118245127e235416580e305e6114c03f88f303ab242c083850103a9091610d85210c7208dc16582dd00ca355412282c505e20bcc0ff8207065a26ac083890b17c20d343cb84550fa50b16290861b046e22e2122c0e311a5086e16e8065101a206430d88170aaa083c40881a7091609142b5821a848b10c440783770956132c0cd8752843731ac409420f8cd6326a0d0c80704562cb402e805e83131f0c13087e081bf037c10382f282df15645f440959842206a047c065011e377423882cb0806025461088390406364c17980d9176605f204acc21012a20e20b6c20108f502561ed8261013900f601e803b0a5d023e03286bd1035019e2a5837a80930b04521826904ce1c2c3878939079a1b34369867500da034403381f706ce0124342406983121c62032c01f10a60194436808f1202025400f83db11fa1d0419488850582131c46188a30fea1304034815b82a21c2c1ee833b06720654152868300da1d443c186d302a61ef437f87070799054e32e865f0b7e0e5c2c1857f096e290c1f681a082a30b0449c8701132201f4521865d051e160c1e685bf02031b543c140698582216c385870d12721c044c886c5168e01f44448a430636197432f817b041e160c0a781510b7e0e643be8783091e01a433b868301a2068c0b74095803e0f6c47e87410652221416084c711861fd44d7883710e623cc27482790a9a0d7438686f70f6a0cec19c8b471a9205dc73386b303121c643b18bbd13b1023e0808885003e019443688c30fea023c160861b02b625840ca81a30f461ebc49c87011322249c03e8a430cba0ce41438b4c811f0404442801f00ca21b4429861b003e230c45187f51032056c4b08095011e064c3d182cf187a20dc49c89bd00b62c545a34101803e0194429801f02a621b2047c61b02b612444b0819503461e8c3d787a9127226441b789270e6e29e4137865d1a920f2c16285bb0d66023c0804153862a007c46188a30fea086c290801b8c360f6c260815b092225840ca81a30f461ebc3d48991124e1b2439b865d0cbe0ce414486a300da1a7c3a686c30f0216fc1cb857f096e0fb44b382c518a6054c068840d003605b210dc2cd003e23e404ac61b003e) (ReplayFast.packedGroup 6 0x24044ae86e9127200a433485a9124620dc022886d164a23e42af853b15660f942ec8cbf00ca030622685d0808b006400288531032008c46a88fd013624044ae86e9132211a43808669005216a428188c311460be402285ed0bca030423a864f0bea18b4317863101f2250444288e1075e0c6c18c845f0b0a071439486b309e61d1c1bb84b5160a053c07f40c18bd61bc434780c111a9011600c800510a6206401188d511fa026c480895d0dd2264433480290b52035423a864f0bea186431880f9110a23841f6804481ab006400288531032008c46a88fd013624044ae86e9132219a401480d511c211340808aa701f20df430c867882030064002885311aa2574378868f07d6030207cc44d021e19a42d48aa7087a0df4252855f0a76198c1f28c3681ab0064002885311aa2574378868f07da0306069840881370064002885316f62352029c1f3139609ec394833902aa1aa438640298032001442988f303ea006440c800510a6008c46a88fd00a600a441b80bf10da026c33488f90ace1fdc4ae86e9127226443d9820d0182035427385e50cfa15042dc85c500ca198c4af83e5094a250424b84e081ab0304002801910a6206401188d511fa026c4ae86e91272014c0148837017e21b43e280ed0f660834377892b0de21a3c4c882b911e60d7433488f90ace142c2c980d511c219f407c87190c32034c509840c81f31fdc1f585e7087a129425c84bb0cc6250452b85b9077d035600c8819000a214c01188d511fa014c0148837017e21b40af88f28183001400c885311aa206401188fd00a600a441b80bf10da23cc226815f11c102fe47c85670fee1f9c403822b165a384c02d810f020e1744707877e8137006446a88fd00a600a441b88f3000a214c40c80231146240404d886d03ea02fa04dc8f90fee201c04d40bf8c360ae456586ed0dd2247423e848d1272264438787a90f66197419c8cc3050e0e6204dc8f90fee1f9c115809b165a04d4709409b91f2159c3fb87e7100e0684596814100b6043c0838ccf0ba2383c31b40978326332a032c6690fee17042e2895f19ee1392014c019000a214c46a88f303de257448e870f0dde24ac34686f10d1e1ba449c88c30fea228c2ad835d0a1a13542f584eb005221b43d982130f8900a600c88f3000a214c40c802311aa23f42ad8029120207bc1ae84d509da13ac2f5895d0dde28fc48e870f0d1a1bc434786e9132219a402987f705f2019404b810f06ba156c15488910486011c19b8193027e02d4206847509ca13841f384a50976020433182830b7e0404110409791c2034c54d40659032156c0f7835d09aa13b42f585ed12ba1bbc495850d123a1c3c378868f0dd211a43fa88a3089a0304205840701aa238433d82c30d6a291c5ee82a902ea0cda029c01911e60194480809710da006400288531032235429084e900a6008c3b5835d0295025e00c8065120223cc04d80191032014c11b8521000a235442980230fea228c1be876b06ba0ffc4708d9706ee025c0fc81e50e361ccc703892f0ce5026e00c881900a608dc2748521000a235442980230fea228c22688e10ed60d741bb80970e361ccc3b18391011224bc6c4850900ae0794339409786ee04e41ab40658032235400c86d111e5014e00c800510a6235441b81ef0a9e18a2022c627080100a6002801910a603e446a4019803200a40228d21008a006402986c10045014e00c80650046025c00c80450052014c011808399ae23fa029c019008a00a4029802319ae20d2029c0050032019402280830052014c0118cd716a1014e0418521004600a466b89ad06fa1524687805311bd02162fa86330c6a01d66d5841e80a70aa442d81e712b601d4386870f096212d42dd85bd128e1b6c524824b0b42014c6094083804600a466b885080ff263432e4045808a006403281210045011600c802300fe325c478800500320194042802300fe325c46088f70046325c014808310d6011404d88de8107008c64b82370fe2227c17c84d30c2a237c2a48083110a186c05f8a0682cb1c043b78991063227f46a48d4a817f0aec27487a30f521c043b789910e321d9c18c89fd1a920fd46c481c10791020e503837709d2186c3d187a90ede26443b389fd0a563524573820d0b7612d4258805f0106304c1ac884480ff0064032802300fe251433588f080ff001400c8065004601fc05f8835010a22fc44f87f11b6e07bc30d86ab0f5e1ef45248cad0cba166c6618c2a80ff0064032802300fe02fe33589448137026c172407f8c3601fc41a4085909a008c04288550046025e3338944810b021464b8850810b05c440e4065803200a400f802300ca233c66b88d280cb007c0118097003e008c178801f11a2008c45a88d70c3601fc415402988ae008a00cc0050031009e15c861b0dd21e8c56586fb149207646244019804e006401440458c360fdc0228dc508ea34f2022c61b07ee27fc05a8568805307543fe402780321ff413f801f010a203200cc7ff0032009c40d802906fe2002014c029136a205a014c8990052204400f880d102a019424c837d1336011440740659026153c00f880d102e199403240298cce183c2a48029003e2034333849d113a01964098237166e13a456e85f50c9e164c5ca876d124e1bcc37382e905520a040b28336804f00643ff8809100a))) (q (q (ReplayFast.packedGroup 6 0x15ec6a48b6882e3212c02a82a91789048e014813502e2048a107c19f041d048e09a80290246114466b8005106a22fc44f87f1022b015408a424987ee297c3eb8dd6824704d40148171024508f607b823c82e311446904123826a00a40028123110a09240b8881f106a0b04535882d042f1a5455f41718c36085c2b084f502e221ac137c1b50399085e137821711ed09be2288cd6842f0df443582171b0e25e413788de849304d4228802919ae214441a86150a9200141548b8e824704d401480050246114466b8248847b24e4234823c8493092441a84510ac213d430d886b05520ce4385893913222b9c32e84a50b7214fc2a085d1041a0fdc57b8302849320d422888f710d6155410b830111be0fdc1fe89c8824704d4014845119ae2144002845119ae18542a488350492083448680ed00aa067c42d82a9155a1c3c0ec86bb024630fa137c4a5053109260028055033e0aa412442558e1e098c35d8bac826b095400281c3026909560148255000907b668c8cf301722d0208ac19f018a34744b5812d03da045212ac2550cd632f212ac1c311a5083e0628ba482ab1da439d4029841e00a40aa88f48497067c0628a16848f07d4058415583ea0552122c61b179622cc3dd81ab0c7505560588004829729246e48d62823f186c19d84ad13322ab438684b50b7a0ab44888d190d11045635d81550e1e0f2a058c19f018a2e82014c029000a047410780b1088e052c08a837d023e2db441c411f800a047401480b1041e052c08a8375088e0fdc47a855b023e23b40d5899d0487015435d871f152e26ec1c8411f8852047a110c99112721aba0a5c4290296047e49e88fe8163083c014800511c6047c41c80b110de03dc1108cc911d90886228861711fd02c6107811f1072238c05888ed0956016447d8377033638da058c11f0052001408e80b0823f083c00288e300520154121886f01ee088447680d581aa22f408f422191c6361c11088fa8487083c47a8855048623b447180050356156c02a8cc901da07ac0b14243841e00a411b8451053608860b888fe841f00a41088221048620c410782b0848700a411083f7088e001408e80550486045412288e503cb06ac0f242458d5a23c2121c20f029508861108028847b313455f4221800a236c107813f11c9083e10788f084372d6469f4213905e04fc41641a59cfa20ba058c1a5016205c441a4211800a281c5e987ae834b084442881a51039084622882cb03ba0a6c1078ac103f2357408441f981ca037400a41e599fe2bcc54141d5911e28e444941d18ab62dc20e2c1eb19a1052e223814b034338b41be417188a222320b1c2cb061e083419d8931048d045622381148297111c1fb829902260e7c23385b6827f12ac67f413983de0f52014c029003e235c09accfd1199035607b8cb4805300a40d2809b803e234a014c01f11ae233c0b8882a803303dc49c87db047a0c0a002c005003220640118029013623f409c8135093a035209cc019120223f404d81d91032008c01484530fee04fc09c856d02be053c0a584f90a32164c52487a31272058c12e85d50bae295c0d784e482c7001400c8853041a08943d9886c82bf13dc6cf414f892a38420a5c0ff12c61dfa09fc019000a214c41b81e7013504e604d8019000a04d642981f511e50356080863101a903e639388fc818318c4195409b803220640028023013603e400c88190052008c04d849d018218c447e81018cd22fe207fc36d01fd030600c80051032008c04d80c101f323f406ac32b0e81030604d80190052206401184530c6223f405fc49d0cd22c2448f83f91a55026e00c89010c36001442988c30fea228c04d886d05722b2c37686e9123a1204249893913221c3c3d487b30f8a2b9c32e833b14920a3c0bd857b0181026e01480bf01360064480861b000a214c40c802308a6230c3fa88a3020223842e88d7d11f204d431f847512c603e409c8885149e035437441398046114c3fb8331065e257c040805d028a051c18380b501c22d5c3bf82a30c8d03e6011845312c603e405a80e116ae1dfc151822503fa202c4f841358f461ebc4c889270de6352419d860d1ccd0486198832f14ae257c040805d15da051207ccc8301f1035650184930576186c380899106360c64573865d1a92058c2c18b3315d627841ee40bf8032240430d800510a6230c3fa88a311e602fc43682b915961bb4374891d0902124c49c89910e1e1ea43d987c515ce197419d8cc3051e05ec060c1a3138102fe00c88f30136240400288531032008c014845311861fd4451810111c2030405f88fc8183186c2a683770182120424980d5198632ac374891d13221c3c5738d4906720cec0458b328203343c087837d0456384a07fc0e1084d03e6229848481ab153427487a30f5e1ea43b786f30ece14ac30683651b05030659486cb0dda1e8c1ac83610c8205542ca8d050e51026e00c8901000a214c46187f5114620dc30d86ab0f5e1ef4524863f195a19741dd857b0e522d54202406596d60df2022c4f50abe2acc28b8e0f006300c41a64029800a00644298819004623f4014809b120201140ec872703ce20da022c0190136240401488fd1032008c33485a9124601142b687270e3a2bbc1b883a107ca178c2ec8ccd049a01940608c86808b006400288531032008c46a88fd0136) (ReplayFast.packedGroup 6 0x20d4228849d123e2c242d685a518c500ce1ea882a804f207442680258ab601540e24019814600642148025006621b4002890100fe230c3fa88a3010a23546c2811310a60ae447e856d004e111447581ab19fe12a4652815519f202e406481e10d02029a013c2b9132a009a089c0250066240403f8005003210a4051808511aa3614057870b13222b9c252870d128e080c08e8a49165223f42c984750ada1464559851f02be17cc1be8dab0886260423940af93420012042c90103860012029ca4916520eec22e8dfc80330094019886d00fe23842e88053000a23f42b689c9047a00641bb88f880a7001443680f7106e01540cf8a8280670094480805310a600cc214808511aa0094480805310a6001403f8033041e33f444288eb05a6011a042c00511861fd4451808515c211f424681130e1a1ed419d833915ce065c0d482a503e1014e012890100fe028c002820305960bbc17981990386235407280dd0efd00ce01288e1000a240446187f5114600cc429861b033e0314058833b0e161c3438789911222251c6d886bb15ce0b8c5248cad0926049c21585ed00a500ce03f8025014623842e88d7d11f200cc46a8005023a080c16582f301ca03743bf822510ee15b447e4033800a240430d88c30fea228c1ed831f015e00cc4294113819a29141af824e815f05ac48040a3804a20dc002819f004a240442d870f0db61aec38689470dc20aa402a88c30fea228c0258a83025a027c05140a78b421664396404787ee011c0a780658c661f5a023c44507ee339403280468147292459489cb195a16840b4872d0d02076c12081c104f9021630d89510009020e4cf8e1c80ff0094480821111e500a6348872f07c500960028029004a01fc0428083003e0ac446b408391da0474471808310de07a407b8855117a04f41068302810723b447184ab0ba235f404188fa810b009403f8029000a20e404280a7110a028c437801f11ae111c1fb82210399028e313805511da06ac19d8a830e161c3c07689910d762a5c05a80a310aa023432f844707ee2bc2053c839023a029c00f88d7088e0852053c8ed05a6029c2b084f51702235c22383f70c1e17fc33786330c6a1adc6f940a7803e235c22381d4810b0014012807f11da00a404289c31ca9021600f88d711da238c2e880550356021447d856109ea150c10680a710de03dc4b640a789ea15840d282d311fe029c50c81710d6d029e1b484131a5217fa042c8e30956020e29880ba80ff009400f88d708a2020c0144047810a0922012c029000a04d4091807f004a221402382b1023a0914053873b19fe047c38584ab022a24e443188290279029e46c88650582085a023c025023a0ac40ee8ac1015e011c39d870b041e26443844047841e212a012c2b1014e15bc08e8245022606ac08f81151a1a04f410180250cde010c56980b5192a164c2ea8263008e04b435c89470916190a08fc1ab0c3604fc39d8863111e1f84385870d0572055467c898f1322251c652801d037a197405c86770af611e208ac61b1076212407b84ab17f500962b78d0d027a080c166866f00860bcc20d802501ba146c37a83528227047446c886501ee1f7c425813d134208346e8870a814f343433782b119fa029a057c56f0c2a080c61f841b01ca03741a9851a814f04742b78ac103ba0b4c053884b022617cc27b80af0662295c0cf80c501620cec0ec8254815f0b4c186830b015e073c193411394c61e2c1fd85ff0c6618d46d58daf022316ac28b40a7840630fc07280dd0f1501fe09181350c3600a4002811d023e029c442807f02220fdc621837d0ac213d4089873b0e1606d440f805503c9044e432826f105d04462e8821303da058a03fc07f03420fdc66289a30532044c088846708da33945ac834d18b235a2053c11d022a029c10ac1a11885029e08a85d1014e07b62b084f513a214fc65f866f0b9a2dda053c11d014e07b409f811d042a029a08ac1151c5a07561fb8cc505a60df426689a30532044c05584670c6a33945ac85ff09f20d3208ac5d1022a0696169856109ea274429f866f0b9a170450c8dab02e318d44b84115822a05c208fc123026a00a400284470ba2047c442807f04260a0c0b1c1ed0e7633fc38584ab1272218c60b88dc80ff06942e8828300fe07540d5873b19fe1c3c25586bb11ba212454b855500aa02d45418c3f01da07640b141d580fe212c46c88e711d215541658055033e2684541892701da10b44c58163061e0d5414e81d90dea08ca08fc4470ba2047c0ea811d04fe029a0eac56109ea14fc65f829f0a32146c4dc82d903a909fe08f844703da04fc223811f042b07b43f081ab0e761c2c3868713128e1d6413f41ed91b221946c388e683ab161c2ff86351b55047e0ea828080ff091430d807f027e1cec46e888f0fc21c2c38689911222251c32e81ed0b7611e203fc2450c361f9444988d911ce0ddc2aa811f053616f410a807e853706a40cb805512e61a4439781ed0de2247439087a907220e4c52483b907c5047e2aa805503ce047a0eac447022b09140ea8115147233ec41684c30f5d04563f28115105d0a0622385d105020a0e2b084f50a7e16e430d819f13310a062238171833e0cec385870d0e1e1c4c4a386bb0db61d645f2827f02e220ba13fc61b13221974573848b1cc236f432184d111ba)) (q (ReplayFast.packedGroup 6 0x2fac385870f1272264435d804b106e0134436807d168e197c32e820d01da12942dc898506fa110a025cbeb0e161c044c880850e1e1aec49c87130c4e06ac02a82a9152a012c34e8a85016e28bc02c40858c4e05342578a41063501661f0810304ce1ac418c82c70ce9009e00f803307b62352012c01f00320ca44428005006623ac0d5801711861fd445188f3004e2fac012870b0e1e1c4c41b86bb0e3e1d6468a804d009221b2026c0b3016a039406e81270efe03b44fd40498c4e264432e865f1272054403e8b470a9a352429485bb043203bc042402780320ca401388848067006400f8033003e006400b84290fee012402688d51b0a127422284ff043601d41758d68809b012400f8019000a229402c4049803e00641948885002e001408e89a10e162644013849d07ee1114633841f077a0f0c47e866918c2284426e8099094a1d142ef4027800a268438786bb0e1a249438589910e02007c479819f0c4e005c21488c30fea228c46a835d018e2294336812d081601442f783f106320c6c13c8bcd0092099c0bc4017803e006400288e1004e221408f88eb0066005c013832a802f009c442801f11c2005c5cc88ea802f007c00c8017009a016641b887311f9013600f8005033e0cec38786bb0032005c02a88a1025a235405a849d11fa04042fa862d13c9009e00b801f000a238400c8631004e23ac0d584ab009a3a3c23a84cb07461d72026c01f004e23ac00281ab002e23842e888c30fea228c00c832910a60b9c062886d0fc635f44cd88f8804f016400f8853000a03140cf801700321f8c05881d901f1005e00f88f3000a238400b8853004e23ac0d588c30fea0132013c01f003200cc00b832b003e23cc470801710a6009c46a80190c62001400f81f5033e031468e82e90de21bbc35f892b024e03dc43682d311fa19a448f85931a560fe44c484e70716142a013c00507da0a9c4644017804e007c4708019013623ac00b88d501420ca40db40a1895600140518cd510d9026e00c8027003e001447088c30fea228c08e8059110a189c04d80bb033e032443682c101ee2b3455f82a505561be437e87050d7e290c18d812b024e09a40a680a118d90326334849d0fee0b2c0648d5d05e6109410083730b5a0f94128830b1ace295c6d383328193039406e89b30efd02ee00f88fc81470b2c041409b803e23cc00288e111aa031c54d8bd30e79016600c801f065200ce3a088fc804f007c002883703a223ca00fc019003e009c019844b031d00ce019801f0032001404d8aaf0146016446f88e910a207a443540a391be23a447b84ab06ee066c05d409b804e32dc00c4033804e007c00c8cb7031e006400f8aaf006502165b48d31071d01fe19489a50832194a019c019003e009c65b803302462212019cde903f22692013c01f00322abc04d401f8032009c019807f003e20ac22389b5106901fe01980270032001408e807f088e0fdc04280c90146221431389b500aa23a40d5833b15061c2c0768991177610f2064c4470191021622386671932127467280750a2101fe0198019010a01fc002403380660064013801f105620d433289c6806700640748665004e271c0198005003e015446788cd03560352074c005004e00cc6db807f088e067c1fb805511d22fac541870f01da2a94121407f914a234a019c02708960062013c019000a009c019807f110901d62fa862d0c5e01d203fc07f010b15ac714407f8246328465b809a806718c4019882d003e20ac03f881d010a20bc0f4881f05a620d43328bf9136a128424c84110fae2eda042c01f105618c4333849d17f220d203fc329129620d2019c033010a03a4318805500fe19945fc8475033e0cec38787130d761d6409680c5109225fc42540e98c62199c24e8bf900ff0c9442840338c620ca4166894b0ba2047404d80e9064621ac46f8d8711ed009e00c8005004e221400f8135006620b441581390cca1304228849d00fe18b43178115176d00ce0198113033e04f419d870b0e1a264448883b511b62de4472413d90922e64425411587ca32c4504411380aa04d4019801f0226083c4234033806604d408a882d027320bc08fc1ab1771045602a819f023e04545cc8a8301ee219208fc19f0cca18442a482a9023d04d6019812391d22e6446f411f92d20cfa08ac0d511b500ce65b80328227067c313833b093a1144333870b0e1e264435d865f025a129405a84dd14ce12f441283e506e6247c2d2800881ab0aa455588908067007c41588cf00aa156c415897b119d009e01980d5022619940cf8631004e0c94416807f095603145f584c51949044e06a883510a204e447840d5806618c408e8329059a3234074811301aa19946d986510ca6067c2d28499176e373c02a80f705522a1206ac631065200cc646811d059a03a408988e9106a237c02a80f701a9044e433881f10ca156c02a81ab038903a65b983a503ba2e240e38e26806703a400f882b0066211a074c11d0226007c41588cb10c2361c46880e908b60f4a074c11d0cce03a44694113859a0ca45b9820b0749032661c837d1885028e1fb84470c620b4c4c484f506fa075424e8248810b007c423808d1942234a026c1f50956031455e82e9009a1bc437786bf0eb224ac09383b31a2a133c078874f071a0e242844033919e07bc019407f905e) (ReplayFast.packedGroup 6 0xcc012883880cb0014238801b0ada005c01988c70ff20194303879d0f26249c379892506720cec1528e6700d20cb442a8935040602342fd82b710de1d84231406580661fec3fc88a7118e0014238801700360194437860708ee215410182cd05e605f46c980d91809019601987f9118e001400b80270c0e1e743c989270de6249419c833b054a399c034806510a901a606986a1008d005e002801717fa1ff2024c62f092e040200bc0170036205c01386690b52248c439871d0ada2bbc0dc832b0c62327200fc0a90ced006e00d880d004e0094467800511161f74455801f108e07d402480558f3a2cd2024c9270de60ce419d860d054a399a00fc8cf003e20ac065832910f2012443082c10c4e00142ab86050f221e743c9870102a2249c4f68a430672012e13982771b05012643c8627105600143ee88ab05f20b2c1308d931196012c468854b0c0a1e443ce80491322249c0c38d4907ba1b3c3c6404b8596045c71581070f2d01264c8876f1a9205944fe82c70439007e467801f0009006e00d804910ce001402585391099012e00d8027000a01244338025006623d447888b70fd21304025887f00aa2a2c026c2c10c4e1e443ce89391322249c19c833b054a065473386b3168e01f432e852700d1012e318832907a1006e00d804d004e130402540558c4e0b040ad404b800a155c3028c090f221e743c9879b12722644493892513da1c8452e8841011e0cea00dc049009a006c013881f000a00cc4378055066a215c313804b0cba1ee43db404b800a155c019886f00aa0cd442b862710b21f2c42e8005098218143c8879d0f26264449389ed07ba0ce419d8289032a1a8c036869f0e9a1e0404285bf02a611bc16482c7177d006e400804d004e001459a879d0036012c3ff401b800a205c00d8b350f2627b43ce89270f221c0436c88030c4e0b040a88a4309d2152c19c82730d2d006e40488050f7e206c30d800512c20d6c3d186050a96054400d404d82de0012024c005009a181c3ce86f3124e1e444c888b7112e1fa4024884d01a625741718339067617a432e82891b52399a024c005004e0124041804d11e2009441886070f3a249c31c826106720a8c048809d11dd02461658e85022e04c4487404d8106001401386070f3a1bcc0268be70f361c843ce89270f2226443c980950f361c843c989ed124a1e7449387911322302419d80050f8e2104260808f811e024204ac3390676001442089ed124a13040478189012306540d1835d0aae02141528e6706f21a6c1c78e07005203445f1408f86ba2a6c0b3874281070124002881301061ffc59a879d00972aa40254083902e001404186050f3a1e4c49389ed0672216c3fe8711102a02164ec827b0509020e2a58559102a1c443fe4049802e00140138049184223d2024c005010a01240028083011b00141658025011e308447d8839022e38ac0838d930f1102160028049000a0194041cc2110a90196169800508e200940478c210ff620e447d8567100e048455c40598016000c3c24055800a0126069804880a31814025879c809b034c278404b8de613c2024c55706ba18143c98925008f102c2f78a7680673084002402780460f6c406402597fa001200fc8d70033186c2ce85571235005e04a8005800a007c45187f5118600944298017110a189c15d801911d606ac39d870b0e1a1c3c38987011322244435d87590636290c32e865f1a6e00cc2c1828d09522da42688027037e293a013c67709121ca200cc01f008d005e00f8005023a006400b8025004e012402588eb035618c4429804d1d1e126458b8d2d09ee031432887e30ce231f40ec80b0809b007c0128853000a091c479404b8c620fdc24e844509fe195420f8b590786319c696815701cd012600f802510a60234023c01911fa009c3a04033817202940934027804a0cac00c8027000a007c0128853002e1fdc318819f018a00cc024804711d61cec058870f03b21aec09380ed11fa15b42d48c7d0a3e2acc2fd84f906da0df45f089a308360242023c049000a007c00c8017004e0fdc012811d093a111427f8b5901ce0b6c0234049803e00944298005003203143188027002e23cc0fa82e911fa247438780490e7623aa024c445017d00ce00f802510a60014062819f0fc5009e012832b003e009c41b8019004a214c04688d511fa19a446188a3000a18c401988f30e3a32ec3934033833e03340fa835d1a3a0ba452280510de21bbc35c87b50d1e24ac464840f08b22a742f385eb07de123c2a6850b0b2e0b7c1528c29062e198a013c01f004a214c1928004804b005c00f87f511460064002803311d606ac012804b004e0fdc051886d009223cc101804d110a189c16089a10e161c4c49c8701132208843ac807d06320c6c32f865d05160524252858316d21e3c2688d2d08ea277420d8a32809b18c41668e8f05ea2c5c20e86c6809301344428627003e012c0128027014621b411b803311d6230c3fa88a3000a02bc385870f13221c7c32f84a90091013600f804b004a009c16680828097007c012803311d6001400b842911861fd44518019106e009c02680550096221202ac3f70c620b347478065162d013600f8005106e015401988eb035603544794025800a007c01988eb0356006400b842911861fd44518329110a189c012802707ee)))) (q (q (q (ReplayFast.packedGroup 6 0x20b1c5211999058650c800082b72cb400041578cfa00020aacab30001054e2908b0c829f2a04000414d845e000209fc227000104f611680008273171400041358a6e0002095c5c10001049e27e8000824b08ac00041238a6a0002090c5670001047e2b18000822b14842ba41118a4208d2081c547000104062a2800081df150400040d78a860002054c521120501f629085c880f313ec000407789ea0002037c5210b950166290837c8083157c00040358a4215da001c0050082000c3e486070faa1f6401a8476801b05d419d400380de01e403b800d13ae000c5eb87c108a602a2006c40300f9002e20181128007008c56a800d00b2000c00581ab0f15034613280210a0902a607180a88087189c3c8879d0de6249c38082bb1c9d010606883150f9a01e403b804300820ccc18982b705961f2400286070f221e7438089270de6394a068c7cd00f201dc0378af50082010c486407d801a000c005807582261e5a000c005000223ec44d805580a6181a000c07511ce034408a88f7000201d44738631123e127402a845300fa04042d28d8100670fe4584400181de00cc02a811d00ea239c06b832b0002127432b40d791ee00cc427888100aa047403a88e70b4a16a42d68d8111de125c35281f50dd22644000862701ae197c2298ab080ab032402a88f881f307f44fc40f780b6351a042c2250109023e1fb8449084101565eb88148067045402a803311f60ca404780b301df01d447380d18cd223da047c03311f6127403a88e6806700cc41982a914e600cc41988bb11361fb42d080d10f3a1e4c4938947011d034606488f9006620cc3928604811f024473f4033811e18e446880470065023e03a88e700aa0b34047879d124e03dc229825a811f032430388f880eb032447c8075011e205203ac4c100450156002888100aa01d447380d110d20b0444d87ed0046189c61788150c0e12a425781ab0f221e6c49c89910eb20bf432e828f0af60e641e783bb09a1030e38a8bea80eb23dc02380d110d2220407c88fb0cd201542c98815022a247c22980e3018603ba02ac8811266239c08a80d110d203e447d860100aa23bc03a881517aa182c586887311ed01d624e845301c6258c07f8421084e01d425e875b0bfa04046d586610aee169c027405581a221a407c88fb093a0b0408180e3102a181c3c88939157e237422280548207034443480f911f60b0427f88dd0206205455f89390f22181a081c49d08a6258c21084270bfa0d5433088330ab218143c989ed03d61432017c2f705de17ec01740ef8c5e18b46c040d18206034206ccbd50c09034608880b911ce032447c881501a2006c22980eb12c620cc24e80ee81a3044440a810701b202e447382cb017e000422980d0800300044684111822204564688113808e0002088c0c911f2044405a80e501c61d6c40a819f022607ec1128815024a1524305879d124e1a4c1f44113819223e408880e3102a20cc4be870f130e2c343024111819223e405c88e70596040c40a845305e603ac3ab883302de23ba081c0c917ae23e2077c0ef11f503e645d889b0fda03e4051c6210582028a07cc6210582181407c87af0c7e040c37b89390e061c2c0b041038c42181407c87af0c7a18fc1dd82c105fa040c385870106360c6422f828b038215f438b86cd0aba087a081c2c105fe188431e863f07760ce419d8175195a09aa07cc2c1124e1bfc383833906760bf418c8173050e022c11f8b23129901561fb87ef04360b3c02a88ef09f201d42ff405580aa249c27f80e301ef268440a40ef91de1564077859d03d6282c53740ef91de156448c40ed89ea2a3a055c12f015631a2074c3ad00260024008834d06a2107a073c4bd0091035600e8d1281a717f41f589df061d034617981410286081c0d88060819b0ba417080b50bda2fba029c61b0f221e743c98991124e251c573865d00a60ce200bc0171019032e24c8e228193180400240c78e1e261c05d40bf859628b205dc607000902e64998004816f244c17440b38c62194a043c48b010d02c65858608815f36340a140a98082163a052c2a91069028e3c8879d0f261c04493894712a902860e381cb061502760d8802281370ddc2a8852e812b0b0455f4091854a0ce2047cbff0c0d02366d58110810b07f412e408383ea360a03ec5ad108501a66cc8b5f0b4a23c2032cd1714d101360fb850680930eb40088778808f2f5c0024001800a181c5f38000804f32e428c4001803600cc00b8005004e012444f87f1117e20d430387910f3a1e4c4c88927124a000442882030cb2220c31383390cbe19741ee82a3054a1e1c023856311ee01342dd886b04c20b2c46f82f307da2ccc05a83b6808f33d4131805b0029000600286070f2624943ce86f30f2226443b78835117e1fc444f80d315be398c532895d00d2011c53b848f08fe0764394835506be17a42f682bd04b2000447b86d30aa235242dd821d0a5901260198017000a006c01385a90cd20124032807d104e1f0c41188210c4e181c3c8879d0f26264449389250cbe197419c833b094a16e414482a30116177c2ed83e50abe2edc1be88330af218b40268101103e11d43cc864b105901f633485a910e61c7419581b880cb19a42d486310202194423a849f0652019456f881c80cb16a433489230e3a15b4391403380ca) (ReplayFast.packedGroup 6 0x5a60d880d3835e0202051c1fd04da05a444185510145032e065822506ee034a096c8f11bce04b213ec3fb0381097e493885b1069078607d88de81d3079c07441bf808e006a07dc6070f3a0ae444f87f1124e1bcc37f87c501f60b8c17083390676033c0f082a5036b19dc13e418f897e08ea0bec2130422258a0b2c077023e298c0da81c2829701dc28c40e5823e010441a40dd81ba03940df412d8b3a07d40a540ed8bfa0b4407640cb824a05f4065811f025a063c6b383fb052e07340b28d5280f3048403c4111924a27b462240878aae003c0438212800f080c003805b01ee037c12f82af022106b60f9801e834307d443a419b8422193a0b5cb130195018e03188d282c327a44f181ad0f2d018e0b08063105637740024063800a05842a8806302d6080c2b6851f02be14640b185fb077a0dc46c980d9101905ae002816100c6164c2d48de511ad0586002816b101a018c03b80411116066c28c8161004e080c1e0882b0536014c14e419b80ee01042c985a911ae36fc2ae882b005f080c017846282d7018c0d0819b11ae05ac46a820300020ab62c9828b8f4a29220d0c82b055200140d0855d17e9018e064806311aa06ae00c88ce80c7006c46b88d300c606ac156828b0c5a0a6414d42ad91a60ab446b882b0242032446a88cf065221e414d81510532218403cc0790256049407741ab8356032456a88d480c7233c06488d50ab2018a156c0c911aa233c2a580d900350a9e0fb83610a110a7e09c8332853b28f4002429b800a235c14a8bd700350a560168bf8851b09fc39c428b91a628ec32886531b66169414540a3814618120d0c55d051a047400d82950342235a146c55d002e0a34031c8cf0c0a1e7436f81eb0552018a14cc22f042a094214ac88b0527014c302428d9116068451e805311ad0686016820f03410a2e117867e851309fc3ce428580ee04ac0af8a530b4618cc2c883210392000a141c15f1bb500be10387cf087600ba12dc67704c1082e0838a7e816f01cc03785de805b02dc016820b004a09641018113105509660898846841718b43178251075e02dc01686310c32096c0ec82590576293c08986e9123a222c38089910e1e0c6418d865f0cba0ce4230858318510036105800c8253082c09440d584160352053c20b014d0a0610589208053082c014413b841604ea135c20b04d509fe10586aa84fb082c73342798416316a139c20b138109be105871684d3082c396426784161a0a132c20b0d3d01b6105806c84c7082c394426184161a2212dc005016e0764016863104b2293c488879315150966089887884ab086411941978346049421c85d0819704940cb40b7800a02dc2f9802d019620ac63e88d2819700b408940b780ea17cc2d782590a3101d6317862d04a100b6317862d0be636ac12a80cb0a9202dc316862f1b5618c42fa81d9005a01d4250842504c2001412d8821103a0aec534426183fe03740df425b819609662a48be880eb18b43178dab005a00440098074819718b43178dab0be6140c5af8516805b18bc31685f5005a00242508424816f18b43178dab0be602dc28b851b14c616bc2d485b3019502de316862f1b5617cc05b825597ee1472128c0110026002403a40b78ada15bc316862f040a07f410180b704a21284065c01100e902de2a4862d0c6202dc2508c81162e032c5ad82bb018a1caa05bc62d0c5e36ac2fa8425000a214405a81d9016e181a128c62d0c5e36ac2fa842501b60052127c0131b5909262f682fb0135091e2358ad0848b080c3c342438432085c11a42418c161e444c8865a847f00ec1e4408d873e023211ec54d0be1008e26f80228477138c011423589ba008a119c4e5004506c60d88022835f06bc01142318972008a117c497004508b624a8022845711140114227889a008a110c4d70045086e25d802284330f9401142178936008a10ac49f0045084e229802284231274011420f8cd2008a105c0c91186181c3c889911081080615a860883f31e9c5858a8a801b0ae43028d270e561e443ce8939124e003417f41f185ae1912033c61b00cd07be2f2876483db0a4c649419d89f207120b8c61b15ce19744e58b29149211741dd839881bf0b2c06f41518c4e2684385870f02a2261c2a58604825b04940be83fb02e104a60968129033a2b22093c12705aa17fa011c0c911d6008c22040518a960142066c6f313da03320f4c195067500fe0858080801b003401f41e581c6023a0eec3f70bfd076e16c82db002900c60fa82648007000c0184045800601120eac0031ab9074600185228313000c0c44173800605ca0e7c0031a7d056e001815a839b000c52b41cb80060d320e2c00306a5070e00183a68383000c1a841bf80060e720dcc003052902060018080836f0a4c11841b5827e040206ac0d5055608ea074c55d14d1035615d86070f3a1bcc17081e1124e29dc5ec809101a901d600180470f0a0e741d383a9004603a403a40b3865202ca074c4c108a610bc07440d78242049406b40ed989610fa000c0ed000106a64878000808b011400041a5939a000208bc1170001068e6be8000834319e4000419b8c4600020cbc9850001063e6f080008313385400041879c3e00020becded000105e6707800082e71d24000417194ea00020b7cadb000105ae653800082d3321c000416598de)) (q (ReplayFast.packedGroup 6 0x14c2a8808901631e4c4a3879d124e1e444c8861b1b7e2b9c19c8b29067605dc2d0845d04d5014e044883f00a50226064860710a5016e1608a4280af065c092816e807b18ac353402989d2155c0148a0b026500a6274855700b600a43b7827480530ddc2ab802904020222014c9fd06ee155c274852b051e078c061860906ee13a42ab87910f261e6c234876f13da1c8401e852b0a0a0e3c251859f04f204c40144037818613a42ab82a9054a03d40fb81e304f618143c989ed0a0a13a42ab86050f221dbc01e89fd0f361c84234893906ee0d141ac806d006e0e4c01480b107c605ec3438730806f155c27486050f2211a43b7834513fa01b41bb852b127200dc02b80b101e203ec124843281e317bc21582fe81630ddc3d3843507ea19dc07e826080af00dc1ac834506ee155c13c805718ae1e9c23487911669015e01b869b0cee015c07880b1086503d60b0815b06c20d641a282a505520ddc2748557166a1e443c9879b08d21dbc4f68721007a29341c98597026e015c59983770f4e10d41f980f504e504de2cb8359068a1a6434d813718ae0fcc3d3416189d2155c02dc05b0a11056e061835907c61cc41a282a509d2155c59a87910f261dbc4c889ed007a293401481370966189432f407580ea066a0a4c5570dd5051641687fd1a1e20aa0a1c80d0456203a09bc5970b3e09ba099c557054d030e2ab80c281a70144687882c80db0ddc295828f007a034c11f86d307ea01b4098c43302f61e9a093c1411b16050a08dc2c10c4e0c6c5d78482822f0fec1fb811a82170fdc115842081f7160461d40f98b9e097206bc61d0c3e098a06ac1810101034e295852f051e0872066ca39042500ce24c862f0065031624c8a5a817f2d6468d84208127001408582cb061a0cc4165809301c602fc177811300c620ac089855d065a0aa455b8a3a817f0474071801b05da044c0b040938596063202dc9ed0f262cd2028c0051266016c028810f044e024c0ae8a7b0452049405f80810322016459c40bf80ba06c40a2409380a2089c02d810f1a661d2c0d883051229016e028810f152217f402d822702ba10f4699821b036213ba02dc00500a2043c0c3855101850146002811d00a22124165805b0036236c07180eb05e6084c0ec8871034e041c4ea8557019a045c0a4860310f61e443ce87930c4e1c0449389ed063a0cf413b8a4c80b702fc07180fa80a3001407d805111b617440d18551012618141098043156e21ec15180cd020e04dc07c808f0ebe15b407b405181f60014028893304250146002808f01f60014062805b016a014443d82bb174a1cac0c9854b184a0622062c00500b6056c2a5809280b7001402d85d10aae024c092812101ae07c40bc81c480a3033408580b501c603140998131109200140288189011d0146002809300a2152450d88da819b0c2406680c513e20cc4040805d013a051405c8212819b0c2405c82130286050402e80d281271814021887b01f6035408380db020a050c04980cc81ab1814021887b0f3a1bcc49380fb01aa042c093875f018a016c0a3809d1af60202093c605008621ec3ce86f3124e1e444c8888f0fc20cec0dd8193024e02d417182e90bd20afc0f98d490369049e0a38d7b00ba020206ac12713e20cec0c981450282017405a895301aa21ea093c75f018a119207dc1131195035618483310101033616b830901020cc4186408585aa08940fe8b3f010a0a440e6810b06220cc40af827081971e8410940c581b603843af40a391ae03843c4408f8016234c05188ff1266084406282bb019a21ac06a8817042605f404788df0c0e29dc07487910f3a02d441a84690de61084412895911e203fc0658014811f24cc00588d301aa205c10980cd10d6031415d80a311fe08441fb8ce5011e343c0878b59016a2c3c21e872b1bce08c40168e0a81ab031444f87f101a90336062889f0fe2033406a8816819b002c46980a311fe24cc10880cd011e0782066c0c505762d4c41a87f1113e00342a4800b11a602d41d8895303761ba448e89390e1e0bf40f4833907ba0834143806d05461b4c12e821f03fa02a2062c00b11a6028c47f89330422227c3f888830446033406282b901f6092c5a9800d11be205c41a85491bce023c11c83b0818b24cc05188ff1106002c469822310d6031446f81db04220fdc21086311a1e0ec402c8126818b220c43580a311fe24cc318800b11a6088c06682110caa09fc05a80c50842109c40b83fb06aa181c3ce87930de6097c4f681a101fe066400a41a191e2379c0d0427f9106088c066889f0fe2181c7318a770f221e742f485ed057a1dbc4c886f304be09fc27882e911e207640f980011a9208fc04d42239266002c469821303b72f5c40b40cd814623fc318800b11a624cc10880cd11e201a41fc841f16b2143c0ed85fe819b164c05188ff0016234c49982110a0607d4111879d019a1e4a111cde70c09028e05680a3102e03140cf86070f3a1e4c49386f3128e0d0417482e30bd209ec31e40a3814604b641a855d0c0a097c3ce40a38016234c0968213127603fc4b180a3002a02d40dd889f0fe2181c5748e630f3a1e4c2498481035f1bcc4a382e9139607cc14040a38016234c096821301fe258c21388250842279c04781d11b56237c2e886070f2224e423480cb10d60ae405182230fe6) (ReplayFast.packedGroup 6 0x44c02980050356001403280d900a60014445855100ab01540024065802e019400280530c36030c012882b0fba222c2a48067004221840348927010a0ce415180f70f2e041c2a8817280d300143de855102d5008600e87af0f7a008430d865d05721ecc253852502e1007649386f30dfe0ce419d892915961f143d9808b013e00740ba8287037a096a033c84700fe080c033800701ee17540aa4067908e080c122879709f2118a032c00500a6222c3ee803280c716d4002405391ae02e400d80c2809b0bf4484804d18a500f663c863c806702c4302403187f2084c1168420805701a435b88fe804f0b4c345401b841e006c1178295037e009c1098029808e005a013c20f003608bc14a8033041e006c1178295037d006e107802900ca00c41088075033608642f985f50c62009c01e809900a6018c03780670132195c1d0801b036601ec0bf802b084a27541b581cb06562aec15981fb027e075a015c41b078e00ac0354067941e08d2031c065041e00c40cd86310422195c1098c9f1049014e013803d013206e403280310422083c00d802906160c340a680d4807b009c032820f0062066c30c821100ea08640148233047608ac25284bf00f601c401e85d902420aca01ec0050b72289432d4027841e01940188211033618c430c85f500ea086400d8027005200142f185df0a9204842dc8135024604e4029801700c6019c30487910f3a24e4379803d04761294120403d819201b4185803d107603ec04a883c80df0604055810b023101b60c1829e80c7083c03280310422195c01480750432178c090800b000a177c09c8053002e15245f8405384260222018c1bf004f00a410782950b5201dc02082150422009a014c005041e00c414a82110532014c08982590fba222c04d80291055014e018820f052a084408980628063083c0188251053216b432b81bf0336014c06040678456042c4d18255025e02fa029c03104a216b410780c9037e066c31885f50be608640b181150532006c03685df00de01cc03d806703ca08ac0294067841e019c10981b3031d01b612b825315760bcc0eb80dc80a708642d68299041e095411a8185039a02dc0d94031841e0e842d28075037d00a62d283a109ee01b200dc5f70c9d003e0298854801700140058821065220e43e188230061002e005882b0172006c108808f103e0294027820f052a20c42ab86090f3a249c014809d023a038c049800f010100a6005882b0172006c047881f014a013c108820f052a20c402c80c501c6034c213835500510316005882b0172006c0278211041e0a5441887fd033e0522052c04f0172002c415801b0422083c14a88310aae18243ce8927042602764d087fc811f02e4005882b00360844047822b042620b43fe8095125a24e40528791041e0a5459a8830811f013c005882b0172006c04780e30ffa0844107829502a220c2047c21119062094213804f041e066c506808e810308444128c83041e0954047819a80370c54196400f859614cc2e8809d00360204179814d001e0c2c2fc82a1020502a61a382f280431bdc49c89470e16008201fc169028e050402e803e811f1694073406180c201c408b408781c6011c0794067883e2d641b9839f0432090c6578232809f005441a402f8ada057a00ac101011e214402788ff02360b3406488fd002a234c07182f3018a07540ec88f11bce021c58181ee802b023c428804f11fe005406488fd046e100c248806711e201dc072802e80cf155c1ae80d6809f013c08d40158262205c08d801511fe023c428804f865203f200ac0c911fa03c409888170c72046c03380a9002a013c2d880c501c6030a054c11b059a04c46c9881680cf04c440b80c911fa091403388f0809f032447e804f019223f409b8dbe809f152402780a8826f04c440b80c911fa046c2c9808f10a20b345818245040603146c980e3002a234c0278c03092215241aa80d78e6a1812047c0c9011e23f200fc5a1003e035a098c19f026104ce15e81ae8263032447e85510dd5046e05c80c911fa023c428811b020203f642f80fc8237030c08d81018202205a08dc0c911fa023c428821301c607542108211065904064d0870f130e032430388fc81fb27ac4f18014818b080c16682f2816711241fb8ce512c62d640e5409b8512144a048c1cb084502260b4825480ff018c423406d8ada009a00bc0051266005a032c5a50b5a094200bc005002e206c3df88050063181c3ce8793124e251c010c091067606540444017804222a400b85ad102d005e0108005005a204c00b85570c0618643c889910cba16e432f84a50f3a249c4548211102e083c10c85df04760a8c0e94021802e08440108813102e083c5fc4021802e084400285030042205c107819b0b2616942d6825107f200c43ff80b31006189c5fe87fd024200cc2ab822b0c0617443c887011322046c32e88010b7204940804031800a07d42ab80648043205c002854b0c061e4c4f6879d124e1e444c8876f08d21c0427480170422100c402820f0336164c2d285ad149a1414128802103c60d5401881eb07f203143ff814300fe200c04d811b07ba01b207dc8db109223844318b21105903d6108865481e3023c42840c38226234a053c013001200441a7408986720aac4e58267195a029c371826880a71f1c0648853107e))) (q (q (ReplayFast.packedGroup 6 0xa405c80f10062084c00a802703b201e403a800f04fa10842118475010600bc2a8803710de00fc15785c3002500de302879d0f261bcc4a38c7e805f000417c82b915961ba449c80390dda229c2a8800c805700a400080b90062084c213842101060fac2bc81f90f2a12c424980670015000e01480b90426258c0858002804f03c400a8029017200c4109802f0136020c6274007800200a40278099000e013400a80a9014a012c03d401f9cc62be45748643019e007a00ec04f003620e2008c85500362142005c6071cc629dc3ce81330f25000602980c900020012004c02d005500060048933003600742e880010259000e0448421015e01840934001805208441098089003605f403b808f00160044000808d0006018a005c08f0756070c04e813f00f2002a00ec029001205f41098211005a01dc1fb81dd03ca02cc16c832b01ea00441188473087a04340ac401180da01fc128400b8b8e0a5c12e400980ee0044002800905ba015c0058839156a221c01380f100ee0104032801c8017002416e80f100ae0b7401b800b008201dc03280570052343c08783f7087a02140ae82470136029c104813d007500de02b82dd00521124005c28b0ba2164c01b400985f200a408e8403001200f402880e3001602441548c3f0aba076403883430dba0834105403d907e002201bc08b06420112008c0111146216401b8bfd104500de453861b06960d240148051107e0ae41c2803d0dd2164c56581d9000100ae036807f00910076039824f0135005602e80148023002416e8077000a00a400e886f0ff200342a480f100ca00ac2ae8839010200440ec801915961e2437480db127200c43d980371801004610980770806025404d80110062258c051813f01f20692015c7f900120ae405d8a770f221e7449c89270de61ecc3e28c7706722b2c143809f027500760148009000a33f400e802b03b2015406d8087103e15740214055800a0b7401880f1042601dc0208065170a024c0ab812b00d2071c03587750026258a015c00505ba03c4156808a803b00740ec8acb0dd224e401c8020803b00ac04a859314921e8c3d7893900720072015c0050a920a4a004c0c900120154480805717fa20e200cc02b003102a60ce801880cb019400c403b80760062017c02f00310296054801880af015c00c406f80de0062016c02d0031001e0038018813b059400c409b8506006204cc245003102560a5801880e701cc00c409394a60062048c0df0031023e08f80188003000400c407780ee0062046c14f0031010602080188117055400c4045808a0062044c0ff0031021e0c58018810b294400c40839b560062040ca63003101fe2d3801880f7146c00c407983fa006203ac205003101c60ff801880db16bc00c406986da0062031c5170031017e28c801880bb15b400c404d84060062013c3f9004d0026026805510aa240440d88ff00a220e42ae84370032038c018821300a201dc0208283040e07fc036800902ae04ac0db801280a300640718077023e298c10182450a36012c179404d80aa2f5c4804037841a055a012c605122e3442005c82b0ffa002c324881e8033001401b80190049012e16781ca8013085c0044025809a23d4012884d112e1fa400280bb15f6398c3ce87930926120437989471396098c0d6860c80870aa43028a050f3a1e4c37989470ba6059c63f4021800a00840064025800a06fc01b8043004a2f5c40980e303ca236c0ea80cd0841009601288308087010c108893b11e9010e05680378096018c47a8855008e206c00287f9114e01a4006886f00be20e402886050f3a249c02188870672017401b800480bf0a34002405d8f3a249c19c82a3024a017c02e81a901e101a62ab80048087215400280431669018e02580b9000a016e00d80f08097012c026c025018e2fac00d804e80970014026804b17d220e2025c04d00c6001402686050f2627b43c889910e0224e411b88f50ff206fc0348193011601d4071807910de077c2f082610d9e012c44382cd00e2069c109404b80b6012c1e6407981c630fc075805102da032c082888680eb0134034819f103501a63758004809b00142ab88f4802f229c3fc80168057229c3fc81fd1072005e2ae828c802700442ed82210bb9004600d83c500ea01ec600858d0b12162c01588f5000a164c23a801300fe006c2ab88a70ff218143c8879d0f2624e44c8892713da0204106801710de01e40418a4d00d221540f18010802f013419c833b07ba0a942f082648023155c302879313da1e7434987910ede229c274823d16ca14b428288e3070216f41aa822b07ee108c00880b501c621bc09480168103006c2ab86050f2627b4040805909d2293428281d906aa021c04188e3010a2152043c5570c0a1e7449380370671021611583f708460044071808701da075a040c12102ad01fe00d800500ea01ec41c8be7003600ac59a88f480f700142c984750ef5004e47a88d70aae0d7408887930c11004616585fe801308b410980e30012004c00881c1012101d6116805280d313a4068405780d2015a01bc2ab006d01ce020828480e3075408440078ada001a037c56d010901b613e81ce8057140c015406b849a07b2034c051034610a42e84067819e02f414040658742023201dc04109ee04ac0774039807200ec56c87ca80a7) (ReplayFast.packedGroup 3 0x28a4001803503a2020c004805f0392164403e82a10141004600980190022005c00080130aa60092008c0010172004c2a980250021006601480010172004c2a980310426258c044842703a2020c01081e70552008c07486dd0576083400c826d110d008e00081e70aa6010a010c001005202e4109842107d6109c1aa810b0026154c424860503f20ddc3ce879b094a249c390838f07b2025c01140138026007e05c805a80270004023840300b2004c40e88390f86208c0a986050f3a1e4c37989470042207c0a2802708ea007a013c0290172084c04480290172084c4b1802b03760742010c8230f86008440e40138002)) (q (ReplayFast.packedGroup 2 0x243e1882302a620e43028793128e36c4656849300150026014800101e2000c06d840300121fe445380a300de1544006886e801300a400080150006036c07080a9016a1544302872b0f3a17a4379891b05d2164c0ec805e8007000401480b9042603240188013046e0044016801b02fa084404484271906) (ReplayFast.packedGroup 1 0x2980050002377400080290006038c05c8007003a1f0c41181530065000e0008ddd003e000400180b5001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478469 : (runProg 6 (evenMask 217) (s2478469,get4 s2478469 0) p2478469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h22 h28 h31 h32 h36 h44 h56 h58 h59 h63 h64 h92 h100 h122 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478469 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3943,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z904,Z2112,Z3052⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4060,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R u22 Z1102 22) u30 30),(R u14 Z2339 14),Z3327⟩,⟨⟨Z515,Z4165,Z515,Z515⟩,(R (R Z1365 u28 28) u59 59),Z2537,Z3589⟩,⟨(R u71 Z736 71),(R u36 Z1822 36),(R u37 Z2714 37),Z3824⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3983,(R u1 Z45 1),(R u1 Z45 1)⟩,Z943,(R Z2166 u122 122),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z392 1),(R Z4096 u56 56),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1175 71),Z2372,Z3385⟩,⟨Z551,Z1477,Z2594,Z3656⟩,⟨(R u14 Z771 14),(R u101 Z1892 101),(R u22 Z2773 22),Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4021,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z991 u28 28),(R Z2221 u123 123),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z450,(R Z4125 u56 56),Z450,Z450⟩,(R u57 Z1248 57),Z2435,Z3439⟩,⟨(R Z595 u92 92),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R Z2642 u123 123),Z3718⟩,⟨(R u1 Z823 1),(R u101 Z1936 101),Z2833,Z3896⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4041,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1021 u92 92),(R u37 Z2291 37),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z481,Z4144,Z481,Z481⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2484,Z3528⟩,⟨(R u14 Z656 14),(R u36 Z1728 36),Z2675,Z3769⟩,⟨(R u22 Z869 22),(R u36 Z2029 36),Z2910,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3949,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z911 u86 86),(R (R Z2140 u44 44) u58 58),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u7 Z341 7),Z4084,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1139 7),(R u14 Z2344 14),Z3332⟩,⟨Z523,(R Z1388 u92 92),(R Z2565 u58 58),Z3613⟩,⟨(R u71 Z745 71),(R u36 Z1831 36),(R u101 Z2732 101),Z3835⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3989,(R u65 Z65 65),(R u65 Z65 65)⟩,Z948,Z2170,(R u57 Z3123 57)⟩,⟨⟨(R u1 Z402 1),Z4100,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u32 (R u22 Z1193 22) 32),(R u63 Z2385 63),Z3394⟩,⟨(R (R Z570 u28 28) u44 44),Z1533,Z2613,Z3665⟩,⟨(R u32 Z775 32),(R u101 Z1899 101),Z2790,Z3876⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4026,(R u36 Z154 36),(R u36 Z154 36)⟩,(R Z995 u28 28),Z2253,Z3199⟩,⟨⟨Z454,Z4129,Z454,Z454⟩,(R u57 Z1254 57),(R (R Z2456 u44 44) u64 64),Z3458⟩,⟨Z599,(R u37 (R u1 Z1677 1) 37),Z2647,Z3724⟩,⟨(R u65 Z843 65),(R u37 (R u7 Z1962 7) 37),(R Z2857 u127 127),Z3904⟩⟩,⟨⟨⟨(R u22 (R u14 Z267 14) 22),Z4045,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,(R u22 Z1028 22),(R u101 Z2311 101),Z3304⟩,⟨⟨(R Z488 u78 78),(R Z4149 u56 56),(R Z488 u78 78),(R Z488 u78 78)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u57 Z2490 57),Z3563⟩,⟨(R u14 Z670 14),Z1755,Z2682,Z3780⟩,⟨(R u22 Z876 22),(R Z2059 u100 100),(R u57 Z2925 57),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3953,(R u65 Z32 65),(R u65 Z32 65)⟩,Z921,Z2144,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z362 71),Z4088,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1158 71),(R u14 Z2348 14),Z3338⟩,⟨Z535,(R (R Z1392 u92 92) u123 123),Z2579,Z3617⟩,⟨(R u71 Z751 71),(R (R u36 Z1842 36) u44 44),Z2748,Z3858⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3993,(R u65 Z71 65),(R u65 Z71 65)⟩,Z964,(R (R Z2193 u44 44) u59 59),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z428 65),Z4117,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1227,(R u63 Z2394 63),Z3424⟩,⟨Z574,Z1591,(R Z2619 u59 59),Z3690⟩,⟨Z802,(R u37 Z1906 37),(R Z2801 u86 86),Z3880⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4030 u56 56),(R u36 Z159 36),(R u36 Z159 36)⟩,Z1000,Z2261,(R Z3206 u122 122)⟩,⟨⟨(R u14 Z458 14),Z4135,(R u14 Z458 14),(R u14 Z458 14)⟩,(R u121 Z1271 121),(R (R Z2461 u44 44) u64 64),Z3503⟩,⟨(R u14 Z609 14),(R u101 (R u65 Z1703 65) 101),(R u36 Z2655 36),Z3757⟩,⟨(R u65 Z853 65),(R u101 (R u71 Z1988 71) 101),Z2894,Z3908⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4051,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1073 u69 69) u86 86),(R u101 Z2320 101),(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z497,(R Z4154 u56 56),Z497,Z497⟩,(R (R Z1337 u92 92) u122 122),(R u57 Z2503 57),Z3569⟩,⟨Z705,(R Z1760 u100 100),Z2691,Z3786⟩,⟨Z880,(R u57 Z2074 57),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3931 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3957,(R u1 Z38 1),(R u1 Z38 1)⟩,Z932,Z2156,Z3105⟩,⟨⟨(R u71 Z368 71),Z4092,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1167 71),Z2361,Z3352⟩,⟨Z544,(R (R Z1469 u30 30) u31 31),(R Z2589 u122 122),Z3651⟩,⟨Z765,(R u37 (R Z1888 u5 5) 37),(R u22 Z2762 22),Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3997,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z971,Z2205,Z3158⟩,⟨⟨Z443,Z4121,Z443,Z443⟩,(R u57 Z1239 57),Z2409,Z3433⟩,⟨Z585,(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),Z2630,Z3712⟩,⟨(R (R Z810 u78 78) u96 96),(R u37 Z1911 37),Z2806,Z3884⟩⟩,⟨⟨⟨Z179,Z4036,Z179,Z179⟩,Z1012,(R Z2270 u100 100),(R u63 Z3225 63)⟩,⟨⟨Z469,Z4140,Z469,Z469⟩,(R u121 Z1279 121),Z2476,Z3509⟩,⟨(R (R Z646 u69 69) u78 78),(R u36 Z1724 36),Z2662,Z3762⟩,⟨Z864,Z2011,Z2906,Z3919⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4056,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u22 Z1083 22),Z2332,Z3322⟩,⟨⟨Z506,Z4159,Z506,Z506⟩,Z1341,(R u121 Z2523 121),Z3575⟩,⟨(R u7 Z716 7),Z1791,Z2700,Z3792⟩,⟨Z884,(R u121 Z2096 121),(R u121 Z2942 121),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3944,(R u65 Z19 65),(R u65 Z19 65)⟩,Z905,Z2117,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z334,(R Z4061 u56 56),Z334,Z334⟩,Z1129,Z2340,Z3328⟩,⟨Z519,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2541,Z3591⟩,⟨(R u71 Z739 71),(R u36 Z1824 36),(R u37 Z2716 37),Z3825⟩⟩,⟨⟨⟨Z61,Z3985,Z61,Z61⟩,Z944,(R Z2167 u122 122),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u1 Z395 1),Z4097,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1182,(R Z2379 u78 78),Z3386⟩,⟨(R Z567 u28 28),Z1495,Z2600,Z3658⟩,⟨(R u32 (R u14 Z772 14) 32),(R u101 Z1895 101),Z2780,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4023,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z992 u28 28),(R Z2222 u123 123),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u14 Z451 14),Z4126,(R u14 Z451 14),(R u14 Z451 14)⟩,(R u57 Z1250 57),Z2437,Z3446⟩,⟨(R Z596 u92 92),Z1659,(R Z2644 u123 123),Z3719⟩,⟨(R u1 Z827 1),(R u101 Z1937 101),Z2836,Z3899⟩⟩,⟨⟨⟨(R u22 (R u14 Z261 14) 22),Z4042,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,(R Z1022 u92 92),(R u37 Z2296 37),(R u63 (R (R Z3237 u31 31) u59 59) 63)⟩,⟨⟨Z482,Z4145,Z482,Z482⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2485,Z3530⟩,⟨(R u14 Z659 14),Z1729,Z2677,Z3775⟩,⟨(R u22 Z871 22),(R Z2035 u56 56),Z2911,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3950,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z913 u86 86),(R (R Z2141 u44 44) u58 58),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 Z342 7),Z4085,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1141 7),(R u14 Z2345 14),Z3333⟩,⟨Z525,(R (R Z1389 u92 92) u123 123),(R Z2566 u58 58),Z3614⟩,⟨(R u71 Z746 71),(R u36 Z1834 36),(R u101 Z2734 101),Z3837⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3990,(R u65 Z66 65),(R u65 Z66 65)⟩,Z952,Z2183,(R u57 Z3124 57)⟩,⟨⟨(R u65 Z415 65),Z4114,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u32 (R u22 Z1196 22) 32),(R u63 Z2388 63),Z3395⟩,⟨(R (R Z571 u28 28) u44 44),(R (R (R Z1547 u78 78) u86 86) u96 96),(R Z2615 u59 59),Z3666⟩,⟨(R u32 Z777 32),(R u101 Z1901 101),Z2791,Z3877⟩⟩,⟨⟨⟨Z155,Z4027,Z155,Z155⟩,(R Z996 u28 28),Z2255,Z3200⟩,⟨⟨Z455,Z4132,Z455,Z455⟩,(R u121 Z1265 121),(R (R Z2458 u44 44) u64 64),Z3467⟩,⟨(R u14 Z600 14),(R u37 (R u1 Z1678 1) 37),Z2649,Z3733⟩,⟨(R u65 Z845 65),(R u37 (R u7 Z1971 7) 37),(R Z2858 u127 127),Z3905⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),(R Z4046 u56 56),(R (R (R Z294 u69 69) u78 78) u86 86),(R (R (R Z294 u69 69) u78 78) u86 86)⟩,(R u22 Z1032 22),(R u101 Z2313 101),Z3307⟩,⟨⟨(R Z491 u78 78),Z4150,(R Z491 u78 78),(R Z491 u78 78)⟩,Z1320,(R u57 Z2493 57),Z3564⟩,⟨(R (R u14 Z675 14) u30 30),Z1756,Z2684,Z3782⟩,⟨(R u22 Z877 22),Z2064,(R u57 Z2926 57),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3954,(R u65 Z33 65),(R u65 Z33 65)⟩,Z922,Z2145,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z365 71),Z4089,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1161 71),(R u14 Z2349 14),Z3339⟩,⟨Z538,(R Z1393 u123 123),Z2580,Z3618⟩,⟨Z758,(R (R u36 Z1843 36) u44 44),Z2753,Z3859⟩⟩,⟨⟨⟨Z87,Z3994,Z87,Z87⟩,Z966,(R (R Z2194 u44 44) u59 59),(R u121 Z3149 121)⟩,⟨⟨Z436,Z4118,Z436,Z436⟩,(R (R Z1229 u86 86) u96 96),Z2395,Z3425⟩,⟨Z576,(R (R Z1603 u96 96) u127 127),(R Z2620 u59 59),Z3707⟩,⟨(R (R Z805 u78 78) u96 96),(R u37 Z1907 37),(R Z2802 u86 86),Z3881⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4031,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1003,Z2262,(R Z3207 u122 122)⟩,⟨⟨(R u14 Z459 14),(R Z4136 u56 56),(R u14 Z459 14),(R u14 Z459 14)⟩,(R u121 Z1274 121),Z2471,Z3505⟩,⟨(R Z625 u5 5),(R u101 (R u65 Z1704 65) 101),Z2656,Z3758⟩,⟨(R u65 Z854 65),(R u101 (R u71 Z1997 71) 101),Z2896,Z3912⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4052,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u22 Z1077 22),Z2325,Z3317⟩,⟨⟨Z499,Z4155,Z499,Z499⟩,(R (R Z1338 u92 92) u122 122),Z2511,Z3570⟩,⟨(R u7 Z707 7),(R Z1761 u100 100),(R Z2696 u100 100),Z3787⟩,⟨(R u22 Z881 22),(R u57 Z2076 57),(R u121 Z2939 121),(R Z3932 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3958,(R u1 Z42 1),(R u1 Z42 1)⟩,Z935,Z2158,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u71 Z369 71),Z4093,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1169 71),Z2366,Z3353⟩,⟨Z545,(R (R Z1470 u30 30) u31 31),(R Z2591 u122 122),Z3652⟩,⟨(R u32 Z768 32),(R u101 Z1889 101),Z2770,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4017,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z973,(R Z2217 u123 123),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z444,Z4122,Z444,Z444⟩,(R u57 Z1242 57),Z2415,Z3434⟩,⟨Z587,(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),Z2632,Z3713⟩,⟨Z811,(R u37 Z1913 37),(R u63 Z2817 63),Z3885⟩⟩,⟨⟨⟨Z181,Z4037,Z181,Z181⟩,(R Z1017 u92 92),(R Z2271 u100 100),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z470,Z4141,Z470,Z470⟩,(R u121 Z1280 121),Z2477,Z3510⟩,⟨(R (R Z647 u69 69) u78 78),(R u36 Z1725 36),(R u36 Z2663 36),Z3763⟩,⟨(R u22 Z865 22),(R u36 Z2022 36),Z2907,Z3920⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4057,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u22 Z1089 22),(R u14 Z2333 14),Z3323⟩,⟨⟨Z509,Z4160,Z509,Z509⟩,Z1355,(R u121 Z2525 121),Z3577⟩,⟨(R u7 Z723 7),(R Z1813 u100 100),(R u37 Z2703 37),Z3820⟩,⟨Z892,(R u121 Z2100 121),(R u121 Z2943 121),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3946,(R u65 Z21 65),(R u65 Z21 65)⟩,Z906,Z2126,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z336 7),Z4062,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1132 7),Z2341,Z3330⟩,⟨Z520,Z1378,(R Z2562 u58 58),Z3593⟩,⟨(R u71 Z740 71),(R u36 Z1825 36),(R u37 Z2719 37),Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3986,(R u65 Z63 65),(R u65 Z63 65)⟩,Z945,(R Z2168 u122 122),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u1 Z398 1),Z4098,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u32 (R u22 Z1184 22) 32),Z2382,Z3388⟩,⟨(R Z568 u44 44),Z1498,Z2601,Z3660⟩,⟨(R u14 Z773 14),(R u101 Z1896 101),Z2781,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4024,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z993,Z2250,Z3186⟩,⟨⟨(R u14 Z452 14),Z4127,(R u14 Z452 14),(R u14 Z452 14)⟩,(R u57 Z1251 57),Z2439,Z3452⟩,⟨(R Z597 u92 92),(R u37 (R u1 Z1666 1) 37),(R Z2645 u123 123),Z3721⟩,⟨(R u1 Z830 1),(R u101 Z1939 101),Z2839,Z3900⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4043,(R u14 Z262 14),(R u14 Z262 14)⟩,Z1023,Z2299,Z3301⟩,⟨⟨Z486,Z4147,Z486,Z486⟩,(R (R Z1312 u28 28) u58 58),Z2487,Z3531⟩,⟨(R u14 Z663 14),Z1730,Z2678,Z3776⟩,⟨Z873,Z2051,(R u57 Z2923 57),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3951,(R u65 Z26 65),(R u65 Z26 65)⟩,Z917,(R Z2142 u58 58),Z3095⟩,⟨⟨(R u7 Z344 7),Z4086,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1145 7),Z2346,Z3335⟩,⟨Z526,(R (R Z1390 u92 92) u123 123),(R Z2567 u58 58),Z3615⟩,⟨(R u71 Z748 71),(R u36 Z1837 36),(R u101 Z2736 101),Z3840⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3991,(R u65 Z69 65),(R u65 Z69 65)⟩,Z958,Z2188,(R u121 Z3136 121)⟩,⟨⟨(R u65 Z418 65),Z4115,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u32 Z1199 32),Z2389,Z3397⟩,⟨(R (R Z572 u28 28) u44 44),(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z2616 u59 59),Z3670⟩,⟨(R u32 Z778 32),(R u101 (R Z1904 u69 69) 101),Z2793,Z3878⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4028,(R u36 Z156 36),(R u36 Z156 36)⟩,Z997,Z2256,Z3204⟩,⟨⟨Z456,Z4133,Z456,Z456⟩,(R u121 Z1268 121),(R Z2459 u64 64),Z3500⟩,⟨(R u14 Z602 14),(R u101 (R u65 Z1692 65) 101),(R u36 Z2650 36),Z3754⟩,⟨(R u65 Z847 65),(R u37 (R u7 Z1973 7) 37),Z2887,Z3906⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4047,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1067,(R u101 Z2316 101),(R (R Z3313 u96 96) u127 127)⟩,⟨⟨Z493,Z4151,Z493,Z493⟩,Z1331,(R u57 Z2497 57),Z3566⟩,⟨(R (R u14 Z677 14) u30 30),Z1758,Z2686,Z3783⟩,⟨Z878,(R u57 Z2067 57),(R u57 Z2927 57),Z3929⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3955,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z924,Z2147,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z366 71),Z4090,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1163 71),Z2356,Z3341⟩,⟨Z540,Z1447,Z2583,Z3619⟩,⟨(R u32 (R u14 Z761 14) 32),(R (R u36 Z1844 36) u44 44),Z2758,Z3860⟩⟩,⟨⟨⟨Z88,(R Z3995 u56 56),Z88,Z88⟩,Z969,(R (R Z2195 u44 44) u59 59),(R u121 Z3150 121)⟩,⟨⟨Z440,Z4119,Z440,Z440⟩,(R (R Z1232 u86 86) u96 96),(R u63 Z2401 63),Z3427⟩,⟨Z577,(R (R Z1604 u96 96) u127 127),Z2626,Z3708⟩,⟨(R (R Z807 u78 78) u96 96),(R u37 Z1909 37),(R Z2804 u86 86),Z3882⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4032,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1006,Z2265,(R Z3209 u122 122)⟩,⟨⟨Z460,Z4137,Z460,Z460⟩,(R u121 Z1276 121),Z2472,Z3506⟩,⟨Z637,Z1712,(R u36 Z2657 36),Z3759⟩,⟨(R u65 Z856 65),(R u101 (R u71 Z1999 71) 101),Z2900,Z3913⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4054,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u22 Z1079 22),Z2329,Z3319⟩,⟨⟨Z500,Z4156,Z500,Z500⟩,(R Z1339 u122 122),(R u121 Z2516 121),Z3572⟩,⟨(R u7 Z710 7),Z1765,(R Z2697 u100 100),Z3789⟩,⟨(R u22 Z882 22),(R u57 Z2080 57),(R u121 Z2940 121),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3981,(R u1 Z43 1),(R u1 Z43 1)⟩,Z938,Z2161,(R u57 Z3110 57)⟩,⟨⟨Z387,Z4094,Z387,Z387⟩,(R u71 Z1172 71),Z2367,Z3382⟩,⟨Z546,(R (R Z1471 u30 30) u31 31),(R Z2592 u122 122),Z3653⟩,⟨(R u14 Z769 14),(R u101 Z1890 101),(R u22 Z2771 22),Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4018,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z976,(R Z2219 u123 123),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u14 Z446 14),Z4123,(R u14 Z446 14),(R u14 Z446 14)⟩,(R u57 Z1244 57),(R Z2432 u127 127),Z3436⟩,⟨(R Z593 u92 92),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z2636,Z3715⟩,⟨(R u1 Z814 1),(R u101 Z1932 101),(R u63 Z2824 63),Z3886⟩⟩,⟨⟨⟨Z184,Z4039,Z184,Z184⟩,(R Z1018 u92 92),(R u37 Z2278 37),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z476,Z4142,Z476,Z476⟩,Z1288,Z2482,Z3512⟩,⟨(R (R Z649 u69 69) u78 78),(R u36 Z1726 36),(R u36 Z2667 36),Z3764⟩,⟨Z866,(R u36 Z2024 36),Z2908,Z3921⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4058,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R u22 Z1097 22) u30 30),Z2335,Z3324⟩,⟨⟨Z512,(R Z4162 u56 56),Z512,Z512⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u121 Z2529 121),Z3578⟩,⟨(R Z728 u31 31),(R Z1814 u100 100),(R u37 Z2710 37),Z3821⟩,⟨Z894,(R u121 Z2102 121),(R u121 Z2944 121),Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3947,(R u65 Z22 65),(R u65 Z22 65)⟩,Z910,(R (R Z2138 u44 44) u58 58),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z337 7),Z4063,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u7 Z1135 7),(R u14 Z2342 14),Z3331⟩,⟨Z522,Z1384,(R Z2563 u58 58),Z3596⟩,⟨(R u71 Z742 71),(R u36 Z1830 36),(R u101 Z2729 101),Z3833⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3988,(R u65 Z64 65),(R u65 Z64 65)⟩,Z947,(R Z2169 u122 122),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u1 Z401 1),Z4099,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u32 Z1187 32),Z2383,Z3390⟩,⟨(R (R Z569 u28 28) u44 44),Z1499,Z2607,Z3663⟩,⟨(R u32 (R u14 Z774 14) 32),(R u101 Z1898 101),Z2784,Z3875⟩⟩,⟨⟨⟨Z141,Z4025,Z141,Z141⟩,(R Z994 u28 28),Z2252,Z3193⟩,⟨⟨(R u14 Z453 14),Z4128,(R u14 Z453 14),(R u14 Z453 14)⟩,(R u57 Z1253 57),Z2450,Z3454⟩,⟨(R Z598 u92 92),(R u37 (R u1 Z1672 1) 37),(R Z2646 u123 123),Z3722⟩,⟨(R u65 Z840 65),Z1957,(R Z2856 u127 127),Z3903⟩⟩,⟨⟨⟨(R u22 (R u14 Z264 14) 22),Z4044,(R u22 (R u14 Z264 14) 22),(R u22 (R u14 Z264 14) 22)⟩,(R u22 Z1025 22),(R u101 Z2304 101),Z3302⟩,⟨⟨(R Z487 u78 78),Z4148,(R Z487 u78 78),(R Z487 u78 78)⟩,(R (R Z1313 u30 30) u58 58),Z2488,Z3534⟩,⟨(R u14 Z665 14),Z1732,Z2680,Z3778⟩,⟨(R u22 Z875 22),Z2057,(R u57 Z2924 57),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3952,(R u65 Z31 65),(R u65 Z31 65)⟩,Z919,(R (R Z2143 u44 44) u58 58),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z360,Z4087,Z360,Z360⟩,(R u7 Z1148 7),(R u14 Z2347 14),Z3337⟩,⟨Z529,(R (R Z1391 u92 92) u123 123),Z2573,Z3616⟩,⟨(R u71 Z749 71),(R (R u36 Z1839 36) u44 44),(R u101 Z2740 101),Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3992,(R u65 Z70 65),(R u65 Z70 65)⟩,Z961,(R (R Z2191 u44 44) u59 59),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z424 65),Z4116,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1215,(R u63 Z2392 63),Z3420⟩,⟨Z573,Z1590,(R Z2618 u59 59),Z3689⟩,⟨Z791,Z1905,Z2796,Z3879⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4029,(R u36 Z157 36),(R u36 Z157 36)⟩,Z999,Z2259,(R Z3205 u122 122)⟩,⟨⟨(R u14 Z457 14),Z4134,(R u14 Z457 14),(R u14 Z457 14)⟩,(R u121 Z1270 121),(R (R Z2460 u44 44) u64 64),Z3501⟩,⟨(R u14 Z605 14),(R u101 (R u65 Z1698 65) 101),Z2651,Z3756⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1974 7) 37),Z2889,Z3907⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4048,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1072 u69 69) u86 86),(R u101 Z2317 101),(R (R Z3314 u96 96) u127 127)⟩,⟨⟨Z496,Z4153,Z496,Z496⟩,(R (R Z1336 u92 92) u122 122),(R u57 Z2499 57),Z3568⟩,⟨(R (R u14 Z678 14) u30 30),(R Z1759 u100 100),Z2688,Z3784⟩,⟨Z879,(R u57 Z2070 57),(R u57 Z2928 57),Z3930⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3956 u56 56),Z35,Z35⟩,Z926,Z2154,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u71 Z367 71),Z4091,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1165 71),Z2358,Z3351⟩,⟨Z541,(R (R Z1468 u30 30) u31 31),(R Z2588 u122 122),Z3620⟩,⟨(R u32 Z764 32),(R u37 Z1885 37),(R u22 Z2760 22),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3996,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z970,Z2200,(R Z3155 u127 127)⟩,⟨⟨(R u14 Z441 14),Z4120,(R u14 Z441 14),(R u14 Z441 14)⟩,Z1235,Z2404,Z3432⟩,⟨Z581,(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),Z2627,Z3710⟩,⟨(R (R Z808 u78 78) u96 96),(R u37 Z1910 37),(R Z2805 u86 86),Z3883⟩⟩,⟨⟨⟨Z162,Z4034,Z162,Z162⟩,Z1009,Z2268,(R Z3210 u122 122)⟩,⟨⟨Z464,Z4138,Z464,Z464⟩,(R u121 Z1277 121),Z2475,Z3508⟩,⟨Z644,(R u36 Z1723 36),(R u36 Z2661 36),Z3760⟩,⟨Z859,(R u101 (R u71 Z2000 71) 101),Z2901,Z3914⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4055,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u22 Z1080 22),Z2330,Z3321⟩,⟨⟨Z503,(R Z4158 u56 56),Z503,Z503⟩,(R (R Z1340 u92 92) u122 122),(R u121 Z2519 121),Z3574⟩,⟨(R u7 Z714 7),(R u36 Z1773 36),(R Z2698 u100 100),Z3791⟩,⟨(R u22 Z883 22),(R u121 Z2093 121),(R u121 Z2941 121),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3982,(R u1 Z44 1),(R u1 Z44 1)⟩,Z940,(R Z2164 u122 122),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z389 1),(R Z4095 u56 56),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1174 71),Z2369,Z3384⟩,⟨Z548,Z1475,(R Z2593 u122 122),Z3654⟩,⟨(R u32 (R u14 Z770 14) 32),(R u101 Z1891 101),(R u22 Z2772 22),Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4020,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z977,(R Z2220 u123 123),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u14 Z447 14),(R Z4124 u56 56),(R u14 Z447 14),(R u14 Z447 14)⟩,(R u57 Z1245 57),(R Z2434 u127 127),Z3437⟩,⟨Z594,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R Z2641 u123 123),Z3716⟩,⟨(R u1 Z817 1),(R u101 Z1934 101),(R Z2829 u56 56),Z3895⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4040,(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z1020 u92 92),(R u37 Z2285 37),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z480,(R Z4143 u56 56),Z480,Z480⟩,(R (R Z1309 u28 28) u30 30),Z2483,Z3515⟩,⟨(R u14 Z653 14),(R u36 Z1727 36),Z2674,Z3767⟩,⟨Z868,Z2026,Z2909,Z3922⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4059,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R u22 Z1098 22) u30 30),(R u14 Z2336 14),Z3325⟩,⟨⟨Z514,(R Z4163 u56 56),Z514,Z514⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u121 Z2532 121),Z3579⟩,⟨(R u71 Z733 71),(R u36 Z1819 36),(R u37 Z2712 37),Z3823⟩,⟨Z899,(R u121 Z2106 121),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3942⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478469 ok2478469)
