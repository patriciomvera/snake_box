import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2369142 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 3557187603) (lf 9445746397716005126304) (lf 141839281831940)) (node (lf 99516071190675) (lf 140200686117047) (lf 2056403) (lf 99516071190675)) (node (lf 414348759850450956) (lf 6510223377) (lf 3195139) (lf 414348759850450956)) (node (lf 1315075282931302404) (lf 14698569883) (lf 1474612) (lf 1315075282931302404))) (node (node (lf 1188963496839159812) (lf 3557064724) (lf 8255299691) (lf 1188963496839159812)) (node (lf 30238247673875) (lf 141300197695665) (lf 16577650871) (lf 30238247673875)) (node (lf 3468267126628559306774) (lf 51132995510293) (lf 3195163) (lf 3468267126628559306774)) (node (lf 3020251171) (lf 68725718556701) (lf 138550679928886) (lf 3020251171))) (node (node (lf 2214731785) (lf 9076626847213796245654) (lf 16980484331) (lf 2214731785)) (node (lf 963870386419859607) (lf 116561924366468) (lf 2072701) (lf 963870386419859607)) (node (lf 35736342700049) (lf 1761367) (lf 3195211) (lf 35736342700049)) (node (lf 1062946280693907620) (lf 139103053717709) (lf 1062946280693907620) (lf 1062946280693907620))) (node (node (lf 14161207443) (lf 4362592303) (lf 7382859856) (lf 14161207443)) (node (lf 7969822190145161576584) (lf 5436448837) (lf 141304358985951) (lf 7969822190145161576584)) (node (lf 123705863905425) (lf 123159866687700) (lf 3219847) (lf 123705863905425)) (node (lf 16040452267) (lf 140202833862875) (lf 16040452267) (lf 16040452267)))) (node (node (node (lf 1089541) (lf 417827) (lf 1941701) (lf 1089541)) (node (lf 117110136283283) (lf 140200551833759) (lf 2023543) (lf 117110136283283)) (node (lf 990879889489084556) (lf 1728595) (lf 3293443) (lf 990879889489084556)) (node (lf 99517413499013) (lf 53332555817045) (lf 1753174) (lf 99517413499013))) (node (node (lf 24740957888517) (lf 101167217918100) (lf 15906726059) (lf 24740957888517)) (node (lf 47832447000599) (lf 1153027620231119024) (lf 8389615707) (lf 47832447000599)) (node (lf 14966579355) (lf 50583239688212) (lf 3178785) (lf 14966579355)) (node (lf 129204361732267) (lf 123709890978005) (lf 138551351017536) (lf 129204361732267))) (node (node (lf 14026940557) (lf 101717107974297) (lf 16980484269) (lf 14026940557)) (node (lf 17593863946260) (lf 5436399685) (lf 8389492828) (lf 17593863946260)) (node (lf 87045020344130017658339344) (lf 122610110881991) (lf 3342667) (lf 87045020344130017658339344)) (node (lf 3288719399) (lf 9298167940976811344076) (lf 3288719399) (lf 3288719399))) (node (node (lf 1220629) (lf 35738356211743) (lf 7248412720) (lf 1220629)) (node (lf 1946378259) (lf 14027432133) (lf 9445881521099733975230) (lf 1946378259)) (node (lf 2617548835) (lf 6241869907) (lf 105563317338136) (lf 2617548835)) (node (lf 35737416605713) (lf 140202699579551) (lf 35737416605713) (lf 35737416605713)))) (node (node (node (lf 10000343173) (lf 12148170899) (lf 1958087) (lf 10000343173)) (node (lf 99516071190661) (lf 4362584112) (lf 8523800663) (lf 99516071190661)) (node (lf 2214846487) (lf 14430150867) (lf 3227913) (lf 2214846487)) (node (lf 1368103) (lf 68725718605853) (lf 100067638165556) (lf 1368103))) (node (node (lf 918828891648401540) (lf 34638307680279) (lf 1941613) (lf 918828891648401540)) (node (lf 118207768879251) (lf 1153027619828400288) (lf 1040507) (lf 118207768879251)) (node (lf 35736342749209) (lf 121510599237829) (lf 3227943) (lf 35736342749209)) (node (lf 128654538793122) (lf 121510733455517) (lf 128654538793122) (lf 128654538793122))) (node (node (lf 7674638256168252833928) (lf 101717040857240) (lf 8523735147) (lf 7674638256168252833928)) (node (lf 119309428007063) (lf 5369266184) (lf 140754468946140) (lf 119309428007063)) (node (lf 106113677910169) (lf 9076798002144061571222) (lf 3277151) (lf 106113677910169)) (node (lf 7449468967) (lf 69825498701915) (lf 7449468967) (lf 7449468967))) (node (node (lf 29139004497941) (lf 4228309039) (lf 974899) (lf 29139004497941)) (node (lf 120407194837147) (lf 14832738501) (lf 141304359002337) (lf 120407194837147)) (node (lf 6644097059) (lf 4501428942933745877018) (lf 139648178307096) (lf 6644097059)) (node (lf 106114751783085) (lf 53332622934096) (lf 106114751783085) (lf 106114751783085)))) (node (node (node (lf 13221666949) (lf 3557179428) (lf 135255903748262) (lf 13221666949)) (node (lf 117110136348821) (lf 106115691389105) (lf 17114783959) (lf 117110136348821)) (node (lf 6375596059) (lf 14430134419) (lf 3244303) (lf 6375596059)) (node (lf 12282355879) (lf 68725987057741) (lf 138550545711156) (lf 12282355879))) (node (node (lf 1433745) (lf 531458844581478422) (lf 8389501005) (lf 1433745)) (node (lf 100615985488019) (lf 1459212463857246212) (lf 16980599019) (lf 100615985488019)) (node (lf 53328528777241) (lf 990910679573217428) (lf 3227973) (lf 53328528777241)) (node (lf 216197523944275980) (lf 123709890928797) (lf 216197523944275980) (lf 216197523944275980))) (node (node (lf 10134659219) (lf 67073565081626) (lf 17114718383) (lf 10134659219)) (node (lf 119309428007049) (lf 1925325) (lf 572024230805094462) (lf 119309428007049)) (node (lf 123705863938201) (lf 123709622509781) (lf 3211631) (lf 123705863938201)) (node (lf 12819243183) (lf 12913153249393756520478) (lf 12819243183) (lf 12819243183))) (node (node (lf 46732801155093) (lf 8523341855) (lf 549504032302579762) (lf 46732801155093)) (node (lf 1286173) (lf 15906480269) (lf 141304291885280) (lf 1286173)) (node (lf 801734203301724323) (lf 14832853147) (lf 116558702215196) (lf 801734203301724323)) (node (lf 1466419) (lf 141302345490649) (lf 1466419) (lf 1466419))))) (node (node (node (node (lf 1204357) (lf 450611) (lf 9445746396616225063072) (lf 1204357)) (node (lf 117108257235091) (lf 140200686117039) (lf 2056371) (lf 117108257235091)) (node (lf 720662262378037388) (lf 663569) (lf 3227907) (lf 720662262378037388)) (node (lf 99517413499043) (lf 16846119067) (lf 1490998) (lf 99517413499043))) (node (node (lf 84122371432581) (lf 101716973740197) (lf 7449960491) (lf 84122371432581)) (node (lf 47830433718291) (lf 141300197695649) (lf 2056315) (lf 47830433718291)) (node (lf 10805829783) (lf 50583239802948) (lf 3244315) (lf 10805829783)) (node (lf 7181017131) (lf 68725718491165) (lf 139650191573046) (lf 7181017131))) (node (node (lf 3288473609) (lf 9076653869361651826838) (lf 15906726061) (lf 3288473609)) (node (lf 1253401) (lf 1630279) (lf 68727664902236) (lf 1253401)) (node (lf 53328528744465) (lf 531476438915366982) (lf 3244363) (lf 53328528744465)) (node (lf 1062944631225090188) (lf 121510330736797) (lf 1062944631225090188) (lf 1062944631225090188))) (node (node (lf 12013756563) (lf 4362592287) (lf 7382859824) (lf 12013756563)) (node (lf 7969822190145161560200) (lf 6241787981) (lf 140204578693311) (lf 7969822190145161560200)) (node (lf 123708011454617) (lf 123159866687640) (lf 85772107743256) (lf 123708011454617)) (node (lf 8781505959783715651750) (lf 140202833862871) (lf 8781505959783715651750) (lf 8781505959783715651750)))) (node (node (node (lf 2483101701) (lf 417811) (lf 1941669) (lf 2483101701)) (node (lf 86321931657349) (lf 1144019320927797406) (lf 1040503) (lf 86321931657349)) (node (lf 990878240020267148) (lf 5839167571) (lf 3326211) (lf 990878240020267148)) (node (lf 12148121765) (lf 68725987057755) (lf 1835104) (lf 12148121765))) (node (node (lf 95118293082253) (lf 828761849185206420) (lf 16040943787) (lf 95118293082253)) (node (lf 47832447049751) (lf 1153027620231119008) (lf 1024123) (lf 47832447049751)) (node (lf 14966579351) (lf 121510599237843) (lf 3277089) (lf 14966579351)) (node (lf 129204227498147) (lf 139103322218715) (lf 139650862661696) (lf 129204227498147))) (node (node (lf 10805715081) (lf 106115288719513) (lf 15906480301) (lf 10805715081)) (node (lf 17593863929864) (lf 5436383241) (lf 139105067180253) (lf 17593863929864)) (node (lf 87046200935750735069642768) (lf 119311441649815) (lf 3178845) (lf 87046200935750735069642768)) (node (lf 4228259887) (lf 8265136760400524181660) (lf 4228259887) (lf 4228259887))) (node (node (lf 29138736029715) (lf 69823350956087) (lf 1007735) (lf 29138736029715)) (node (lf 6107144219) (lf 14832771277) (lf 9445881521099197104318) (lf 6107144219)) (node (lf 2885984291) (lf 6241869851) (lf 116558433779736) (lf 2885984291)) (node (lf 4362477613) (lf 1144037465621479582) (lf 4362477613) (lf 4362477613)))) (node (node (node (lf 13221568645) (lf 12282388643) (lf 1958055) (lf 13221568645)) (node (lf 117108257235077) (lf 4362584096) (lf 8523800631) (lf 117108257235077)) (node (lf 4228128799) (lf 14698586323) (lf 3326217) (lf 4228128799)) (node (lf 161631296610338) (lf 53332555767885) (lf 105565196386356) (lf 161631296610338))) (node (node (lf 385041) (lf 531458844581576742) (lf 8389501035) (lf 385041)) (node (lf 100615985504407) (lf 1613893) (lf 1007723) (lf 100615985504407)) (node (lf 53328528793625) (lf 119311307415701) (lf 3309863) (lf 53328528793625)) (node (lf 1417261) (lf 139103053766813) (lf 1417261) (lf 1417261))) (node (node (lf 1543675923) (lf 105565532897432) (lf 8523735087) (lf 1543675923)) (node (lf 101715631349909) (lf 876635) (lf 139105000063196) (lf 101715631349909)) (node (lf 123708011454623) (lf 9076770979996205891734) (lf 3318163) (lf 123708011454623)) (node (lf 7449600047) (lf 69825498701911) (lf 7449600047) (lf 7449600047))) (node (node (lf 46731190542357) (lf 4228309023) (lf 1007699) (lf 46731190542357)) (node (lf 120407060603027) (lf 15906480325) (lf 141304359002305) (lf 120407060603027)) (node (lf 11476967587) (lf 14967087323) (lf 1277980) (lf 11476967587)) (node (lf 106114751766673) (lf 53332622934048) (lf 106114751766673) (lf 106114751766673)))) (node (node (node (lf 7231862348606289805445) (lf 3557179412) (lf 7315742819) (lf 7231862348606289805445)) (node (lf 117110136283269) (lf 141300197744825) (lf 17114783927) (lf 117110136283269)) (node (lf 4228112407) (lf 14698569875) (lf 3260687) (lf 4228112407)) (node (lf 100067236438178) (lf 68725987057693) (lf 105565330604086) (lf 100067236438178))) (node (node (lf 1433759) (lf 7010591510958326464662) (lf 8389500973) (lf 1433759)) (node (lf 118209782145171) (lf 14295867589) (lf 16980599003) (lf 118209782145171)) (node (lf 35736342732817) (lf 972894631594852500) (lf 3227975) (lf 35736342732817)) (node (lf 95119232770189) (lf 139103322218701) (lf 95119232770189) (lf 95119232770189))) (node (node (lf 10403094675) (lf 549473242755448858) (lf 139654017663150) (lf 10403094675)) (node (lf 6789122479188201341064) (lf 1925339) (lf 572024230804963390) (lf 6789122479188201341064)) (node (lf 106113677893777) (lf 119311441764505) (lf 3285391) (lf 106113677893777)) (node (lf 16040468655) (lf 12913288357932669026334) (lf 16040468655) (lf 16040468655))) (node (node (lf 46732801187861) (lf 69823216672799) (lf 2056439) (lf 46732801187861)) (node (lf 18143888236565) (lf 1712209) (lf 141304291655872) (lf 18143888236565)) (node (lf 1351717) (lf 14967070931) (lf 123155772080156) (lf 1351717)) (node (lf 3691421747) (lf 141302345441441) (lf 3691421747) (lf 3691421747))))) (node (node (node (node (lf 1335429) (lf 3691405347) (lf 7181459491) (lf 1335429)) (node (lf 99516339626131) (lf 140200686117023) (lf 1728691) (lf 99516339626131)) (node (lf 8117288054694580748428) (lf 6510223377) (lf 3252619) (lf 8117288054694580748428)) (node (lf 11611185315) (lf 9224371956933029675162) (lf 1572928) (lf 11611185315))) (node (node (lf 9664798852) (lf 101716973625493) (lf 7181459499) (lf 9664798852)) (node (lf 30238650343447) (lf 141300197630113) (lf 8523849851) (lf 30238650343447)) (node (lf 12819112095) (lf 50583239802900) (lf 3277083) (lf 12819112095)) (node (lf 10994736874783114616866) (lf 105180088500219139439820828) (lf 117660629778496) (lf 10994736874783114616866))) (node (node (lf 3288604689) (lf 9076653868811560468630) (lf 139104127639725) (lf 3288604689)) (node (lf 18143619768329) (lf 21878194247) (lf 8389607532) (lf 18143619768329)) (node (lf 53330676293657) (lf 531476438915366934) (lf 3260747) (lf 53330676293657)) (node (lf 1062946280693858444) (lf 139103053717661) (lf 1062946280693858444) (lf 1062946280693858444))) (node (node (lf 14161240211) (lf 8523358271) (lf 60480387940400) (lf 14161240211)) (node (lf 1269787) (lf 6241755205) (lf 9445881521099734106334) (lf 1269787)) (node (lf 123708011454609) (lf 123159866671256) (lf 1245208) (lf 123708011454609)) (node (lf 35737416622125) (lf 140202833862815) (lf 35737416622125) (lf 35737416622125)))) (node (node (node (lf 2483200005) (lf 12282405043) (lf 15906414757) (lf 2483200005)) (node (lf 99516339658901) (lf 1581121) (lf 974935) (lf 99516339658901)) (node (lf 990879889489035404) (lf 6107603027) (lf 3350935) (lf 990879889489035404)) (node (lf 11611185285) (lf 68725718605909) (lf 2064508) (lf 11611185285))) (node (node (lf 95118293049477) (lf 99517749035156) (lf 16846250155) (lf 95118293049477)) (node (lf 10256777031044749778962) (lf 1153027620231053472) (lf 8523833451) (lf 10256777031044749778962)) (node (lf 1318945) (lf 121510330785989) (lf 3178789) (lf 1318945)) (node (lf 95669055742114) (lf 123709890977949) (lf 117661971955796) (lf 95669055742114))) (node (node (lf 11879456905) (lf 106115288703129) (lf 139104127393965) (lf 11879456905)) (node (lf 88520954929301) (lf 5369282628) (lf 1153060609606910172) (lf 88520954929301)) (node (lf 87046201075363972919787536) (lf 9076798002144061571270) (lf 3277149) (lf 87046201075363972919787536)) (node (lf 7449485359) (lf 1826911) (lf 7449485359) (lf 7449485359))) (node (node (lf 46730922074131) (lf 69823350956079) (lf 974947) (lf 46730922074131)) (node (lf 10404368998033204142098) (lf 15906513101) (lf 9445881518900173848766) (lf 10404368998033204142098)) (node (lf 6644080675) (lf 8255168603) (lf 123155503644696) (lf 6644080675)) (node (lf 3288702993) (lf 1843297) (lf 3288702993) (lf 3288702993)))) (node (node (node (lf 13221601413) (lf 12282388627) (lf 1630375) (lf 13221601413)) (node (lf 117110136316053) (lf 35738289045536) (lf 7986667575) (lf 117110136316053)) (node (lf 6375612447) (lf 14295916691) (lf 3162383) (lf 6375612447)) (node (lf 100617059360931) (lf 68725987057749) (lf 116560312827956) (lf 100617059360931))) (node (node (lf 148437157003280) (lf 531458844581576726) (lf 7315742765) (lf 148437157003280)) (node (lf 118208171548823) (lf 5704884293) (lf 1007707) (lf 118208171548823)) (node (lf 53330676293663) (lf 121510330671253) (lf 3309867) (lf 53330676293663)) (node (lf 26941055131685) (lf 123709890928845) (lf 26941055131685) (lf 26941055131685))) (node (node (lf 1812111379) (lf 67074370453546) (lf 1648386740300103726) (lf 1812111379)) (node (lf 119309428007061) (lf 181426532859980) (lf 140754468831452) (lf 119309428007061)) (node (lf 88521223381137) (lf 9076798002144061472918) (lf 3342687) (lf 88521223381137)) (node (lf 11879702699) (lf 53332690001951) (lf 11879702699) (lf 11879702699))) (node (node (lf 29138736029701) (lf 8523341879) (lf 1007667) (lf 29138736029701)) (node (lf 86871888846994) (lf 13758931085) (lf 141304358772929) (lf 86871888846994)) (node (lf 11476983971) (lf 14832853203) (lf 100066027552796) (lf 11476983971)) (node (lf 97318457409680) (lf 53332622835744) (lf 97318457409680) (lf 97318457409680)))) (node (node (node (lf 1677795333) (lf 29140413874196) (lf 8255283307) (lf 1677795333)) (node (lf 7822230218758660702340) (lf 141300197744817) (lf 2023639) (lf 7822230218758660702340)) (node (lf 6375596055) (lf 1744981) (lf 3326223) (lf 6375596055)) (node (lf 1400875) (lf 68725718556749) (lf 117659958689846) (lf 1400875))) (node (node (lf 11678236816) (lf 9076653869361651925158) (lf 7315497005) (lf 11678236816)) (node (lf 819742003801809042) (lf 13758931077) (lf 17114816747) (lf 819742003801809042)) (node (lf 53328528777233) (lf 990909030104334484) (lf 3342663) (lf 53328528777233)) (node (lf 130303739076749) (lf 123709890863261) (lf 130303739076749) (lf 130303739076749))) (node (node (lf 14161191059) (lf 1564735) (lf 7449976881) (lf 14161191059)) (node (lf 7969822190145161576596) (lf 15705260236) (lf 572024230268092478) (lf 7969822190145161576596)) (node (lf 123708011454621) (lf 123709622509721) (lf 3252619) (lf 123708011454621)) (node (lf 11745452199) (lf 12913288357382577635358) (lf 11745452199) (lf 11745452199))) (node (node (lf 46732801122309) (lf 106115691372719) (lf 2023635) (lf 46732801122309)) (node (lf 51129505521691) (lf 6510223437) (lf 3162371) (lf 51129505521691)) (node (lf 29140078338083) (lf 16846151899) (lf 139648446742556) (lf 29140078338083)) (node (lf 434227) (lf 8302034753247350751392) (lf 434227) (lf 434227))))) (node (node (node (node (lf 10872832132) (lf 3691405331) (lf 194620672466978) (lf 10872832132)) (node (lf 117108525670547) (lf 140200551833775) (lf 137455463973042) (lf 117108525670547)) (node (lf 990879889489084564) (lf 14027423888) (lf 3285391) (lf 990879889489084564)) (node (lf 12148056227) (lf 1810525) (lf 1736788) (lf 12148056227))) (node (node (lf 1155085) (lf 101167217918116) (lf 16040960235) (lf 1155085)) (node (lf 47830836387863) (lf 869299194036617376) (lf 8389615723) (lf 47830836387863)) (node (lf 10671579287) (lf 46734747664404) (lf 3326235) (lf 10671579287)) (node (lf 96218878664867) (lf 105181121531399715726917660) (lf 123158187999296) (lf 96218878664867))) (node (node (lf 10805715085) (lf 106115288719541) (lf 16980484301) (lf 10805715085)) (node (lf 18143619751945) (lf 1753287) (lf 8389607516) (lf 18143619751945)) (node (lf 53330676293649) (lf 119311441748167) (lf 3293515) (lf 53330676293649)) (node (lf 3288719403) (lf 139103053652125) (lf 3288719403) (lf 3288719403))) (node (node (lf 7748434236364146507923) (lf 35738356211759) (lf 7382630448) (lf 7748434236364146507923)) (node (lf 2080612379) (lf 7315628109) (lf 9445881521099734106302) (lf 2080612379)) (node (lf 1335331) (lf 6376104027) (lf 100065759117336) (lf 1335331)) (node (lf 4362477615) (lf 140202699612375) (lf 4362477615) (lf 4362477615)))) (node (node (node (lf 4630814725) (lf 12148170915) (lf 15839297700) (lf 4630814725)) (node (lf 117108525703317) (lf 35738356162593) (lf 974903) (lf 117108525703317)) (node (lf 2214846491) (lf 5704933395) (lf 3211529) (lf 2214846491)) (node (lf 12148056197) (lf 51133398294557) (lf 2080894) (lf 12148056197))) (node (node (lf 112711552966797) (lf 101167217803412) (lf 1126030764565946538) (lf 112711552966797)) (node (lf 100615582834835) (lf 9445602264933327044768) (lf 8523833435) (lf 100615582834835)) (node (lf 35736342749213) (lf 121510330785941) (lf 3211559) (lf 35736342749213)) (node (lf 128654538801323) (lf 139103053766869) (lf 138552693194836) (lf 128654538801323))) (node (node (lf 11879587985) (lf 105565532897460) (lf 1957999) (lf 11879587985)) (node (lf 101715094462601) (lf 5369282568) (lf 140754468946156) (lf 101715094462601)) (node (lf 106113677910173) (lf 8191327264458147414166) (lf 3211615) (lf 106113677910173)) (node (lf 7449468971) (lf 53332690034775) (lf 7449468971) (lf 7449468971))) (node (node (lf 46732801122323) (lf 69823350956063) (lf 974931) (lf 46732801122323)) (node (lf 87421711769747) (lf 14027432077) (lf 9408965512754617893054) (lf 87421711769747)) (node (lf 2886000675) (lf 6376087579) (lf 138548666662936) (lf 2886000675)) (node (lf 4362477585) (lf 53332555735073) (lf 4362477585) (lf 4362477585)))) (node (node (node (lf 11074183301) (lf 1482805) (lf 16040648871) (lf 11074183301)) (node (lf 99516339626117) (lf 4362469408) (lf 2089207) (lf 99516339626117)) (node (lf 2080595991) (lf 14698602707) (lf 3211535) (lf 2080595991)) (node (lf 12282290339) (lf 53332555767837) (lf 117659824472116) (lf 12282290339))) (node (node (lf 1302673) (lf 531454995955236886) (lf 68726792478765) (lf 1302673)) (node (lf 118209782161559) (lf 5704818693) (lf 17114833147) (lf 118209782161559)) (node (lf 35736342732825) (lf 990910679573217476) (lf 3350935) (lf 35736342732825)) (node (lf 59926403964965) (lf 139103322218709) (lf 59926403964965) (lf 59926403964965))) (node (node (lf 1812127763) (lf 67074370453530) (lf 17114718443) (lf 1812127763)) (node (lf 119309428072601) (lf 1794253) (lf 2089087) (lf 119309428072601)) (node (lf 106113677893785) (lf 9076798001593970114710) (lf 3342691) (lf 106113677893785)) (node (lf 11879702695) (lf 69825498701855) (lf 11879702695) (lf 11879702695))) (node (node (lf 46730922074117) (lf 8523341871) (lf 679987) (lf 46730922074117)) (node (lf 119857371898002) (lf 15906611405) (lf 141304224555201) (lf 119857371898002)) (node (lf 12013887651) (lf 16846135515) (lf 105563585773596) (lf 12013887651)) (node (lf 105564995960976) (lf 53332488618016) (lf 105564995960976) (lf 105564995960976)))) (node (node (node (lf 1677860873) (lf 29140413874196) (lf 7315742763) (lf 1677860873)) (node (lf 1237015) (lf 141300197744801) (lf 2023607) (lf 1237015)) (node (lf 6375858207) (lf 51132995624981) (lf 3211543) (lf 6375858207)) (node (lf 3154485291) (lf 51132995575837) (lf 123157516910646) (lf 3154485291))) (node (node (lf 1187857) (lf 9076653869361651925142) (lf 68726792233005) (lf 1187857)) (node (lf 963857191877664914) (lf 14295801989) (lf 17114816731) (lf 963857191877664914)) (node (lf 53330676293661) (lf 990910679573102740) (lf 3162443) (lf 53330676293661)) (node (lf 792728653582860428) (lf 139103322218653) (lf 792728653582860428) (lf 792728653582860428))) (node (node (lf 10403111059) (lf 4362592311) (lf 7315529777) (lf 10403111059)) (node (lf 7969822186296669536392) (lf 1679437) (lf 572022031244836926) (lf 7969822186296669536392)) (node (lf 106113677861009) (lf 123709622493337) (lf 3187075) (lf 106113677861009)) (node (lf 12819226795) (lf 123710025195735) (lf 12819226795) (lf 12819226795))) (node (node (lf 86321931657363) (lf 106115691372703) (lf 2023603) (lf 86321931657363)) (node (lf 414348759850500116) (lf 794705) (lf 3187075) (lf 414348759850500116)) (node (lf 29140078338053) (lf 14967070875) (lf 1409068) (lf 29140078338053)) (node (lf 3557187619) (lf 9445746397716005191840) (lf 3557187619) (lf 3557187619))))))
set_option maxRecDepth 65536 in
private def p2369142 : Prog := (q (q (q (q (q (q (q (q (q (w 0x97c2d8c1eb0521 0xd1423b82348b67 0x2ae05583d504d2 0x150a2dac4ab0989) (w 0x416a85030aba 0xebc1e082dc8b6f 0x16ee0fd821a8b73 0x140a2dec1fd0431)) (q (w 0x16fe00085058a0a 0xd428085610a2d 0x3a407385c18002 0xa608080ff0052) (w 0x86a073c1450525 0x59401e40ff83fa 0x143428e410182a6 0x59629e8153806a))) (q (q (w 0x130a286c02b0389 0x264116451d870e 0x17161d084c68b87 0x171e04183150671) (w 0x134a2e4c4310989 0x85400345cb878a 0x173e0c780068b9b 0x17c05e45d1830e)) (q (w 0x127424345d3824e 0x175e07282568bab 0x17661cb813f07e5 0x176e10880890451) (w 0x15022eec3c509a1 0xd416a85170ac2 0x178613a84da8bbf 0x133a2f1c48309a5)))) (q (q (q (w 0x20411445e58892 0x14822f4c2110bcf 0x12641a845218ac2 0x17b618583268bd7) (w 0x89a2f7c3130671 0x49401e45f1841e 0x11fc12145f383b2 0xa0424d84e68487)) (q (w 0x17de0fd821c8beb 0x131a20bc41709dd 0x12ac26345f988e6 0x17f625b84cc8bf7) (w 0x8b22ffc183044d 0xa1401e46018306 0x12ec16e46038506 0xf4c26d46058972))) (q (q (w 0xf1418883388c0f 0x84c2e64609811e 0xf8c24c84e88b9b 0xb52306c4f10c17) (w 0xe1c19e45418a82 0x184623a84c68c1f 0x8d2309c1fb0b05 0x169a30ac49304ea)) (q (w 0x136a30bc15702b2 0x95230cc47108ea 0x11ac26e461b8962 0x11dc19344dd89be) (w 0xc2c1a244df8436 0x4a41bf83ea8c3b 0x10c02082948c3f 0x87e0fe821e8083))))) (q (q (q (q (w 0x11a2310c4a50989 0x18960f78623860a 0xb52313c5610a01 0xcea27fc4ff0a7e) (w 0xc4c19b453f8126 0x18ae059803c8c53 0x1a316c3130679 0x18b2317c18d030a)) (q (w 0x10ec2da462d875e 0x18ce05b82408c63 0x6c231ac12701ed 0x71231bc1dd02ea) (w 0x141c2a24639805e 0x15162a6850785aa 0x86a31dc2bb081d 0x18fe0fe863d80d2))) (q (q (w 0x872320c2f5081d 0x1ec07f421d80f2 0x191625b858e8c87 0x18d2323c0b7047d) (w 0x514064463580be 0x192e05b83528c93 0xb52326c1370525 0xbfc1fb45438a86)) (q (w 0x19460c5822c8c9f 0x1352329c30b0649 0x3da175c2ed05d6 0xba419b41298252) (w 0x8a2176c4810806 0x145c01a4403812a 0x19560f582968a2f 0xf232bc13907ed)))) (q (q (q (w 0x8d232cc1f303e2 0xc9232dc0a9092a 0x10c4207465d88ee 0x198617f82d08cbf) (w 0xc92331c1fb0431 0xe54192466588e6 0x19a6242833a8ccf 0x134a335c3af0709)) (q (w 0x152416a466d8862 0x19c61cd84c68cdf 0xc441b146738956 0x86a33ac33d067e) (w 0x144232ec07b0cba 0x157429c45118aba 0xac0aa810c8a73 0x1846308821a82ab))) (q (q (w 0x131a33bc09f06a1 0x11c410d4679894a 0x131c23983228cf7 0x13b423d84ea8cfb) (w 0xa1c144803c89d7 0xa26309821a850f 0x13b613f827d0079 0x184e1ba83730699)) (q (w 0x130a33fc30b0645 0x156c28d46818862 0xd3c23e83548a37 0xe401b828a869f) (w 0x14542af85288517 0x52601a814906ab 0x1062294c3870bf5 0xb241a1455b893a)))))) (q (q (q (q (q (w 0xd5401a42c987e2 0x13bc22784608687 0x1a0e24e835086ab 0x86a342c07b0b75) (w 0x1a260fe868780f2 0xdce1bb837309d1 0x3b400085050a45 0x15c08b807d06ef)) (q (w 0x95c07f821902d6 0x12ac0fd823504aa 0x112c22182dc8a0b 0x1a361ca85fa8d17) (w 0x155a347c1ab02f1 0x4203850b0a6e 0x155e0c88236880f 0x9cc21280ed04b1))) (q (q (w 0xe341ce850505aa 0x142c29b85490956 0x4281855d0a46 0x1f40fd821902da) (w 0xc7c23c80ff00de 0x7ec247821b0bf6 0x3e42cd85038956 0x141434285768a0b)) (q (w 0xe8432e45058b36 0x1a42eb81048a93 0x97401581fd0436 0x5ac2128406820b) (w 0xc7c30d84790432 0x7f410d807d00de 0xa1c2d5848b0956 0x12ac2828529020a)))) (q (q (q (w 0x16da082c5fb04ba 0x131410c816d0836 0x101e25581fd08f2 0x120420bc4170489) (w 0xf8c2f5834f090a 0x16ac2d280b706ba 0x106e244848b091a 0x1f4037831f080d)) (q (w 0xe741c681fd0436 0x41420d85fb063f 0x41634685a70a0a 0x414203c5490aed) (w 0x13f42af852c820b 0x101a20dc0010302 0x416082868d0c2e 0x41608286890ad1))) (q (q (w 0xc7e245831f0cf1 0x8ca203c04f0be5 0x140c2cf442583f6 0x41a27ec0f90d1a) (w 0x12ac07f80690bae 0x1416294825d03fa 0x16d22d3c3950985 0x3cc00345d78862)) (q (w 0x6a60d481a705ba 0x1c31781ab0381 0x17ce07880ef05ba 0x6a62f981a90079) (w 0x168a2f9c0f90a05 0x13f427a85f3063e 0x13f60828505055a 0x1734282c49f090d))))) (q (q (q (q (w 0x22c07b83830702 0xac0aa810900fe 0x92c153827f09da 0x1fe082852909fa) (w 0x20aac1b1037d 0x197c2d345018a02 0x199c19484730566 0x1e42b645a3872a)) (q (w 0x1fc2fd80ff072a 0x5c16d81548adb 0x16c04e80f7000a 0x13b40158109021a) (w 0x15c204ec27d04fe 0xb40d441558d12 0x41c31c81c10056 0x1a4218817b021a))) (q (q (w 0x7f407f84c50432 0xab427a8155094a 0x14a403f809d0ada 0x13f40828217063a) (w 0x4313851e80ff 0x146c01a409d815a 0xc2c0548344815b 0x1e4125856282ab)) (q (w 0xa0407f84f5055e 0xe542ba857d0af6 0x15242fd8503063e 0x17fa03fc10500fe) (w 0x80c30a4105841e 0x9f610786008353 0xbb218fc3130cd5 0x125405542ed876a)))) (q (q (q (w 0x13f628580008157 0xd2000c5090001 0x145401a45038a32 0xb562a382d4806b) (w 0x140201ac55f0069 0x15842a045018ac2 0x142e2ae853a8a13 0x228ac55d0a61)) (q (w 0x154c16a40018aa6 0x144e29b851285ab 0x13f228cc5370a4d 0x12ec18f44fd8a6e) (w 0x55624a8154863f 0xcf228dc1fb0469 0xbcc19e451f890a 0x8042df452785ee))) (q (q (w 0x10cc2ef453183fe 0x120419c453783ce 0x150624982328a77 0xdda0b2c1650589) (w 0x95c26d81a106de 0x80c24984b10c36 0x429a81a48a8f 0x8a20d2c4230003)) (q (w 0xc9229ac211010a 0xf5c2ef430f861e 0x1244303454987a2 0xb0e16182cc8923) (w 0x19ba2a9c4510a11 0x12422aec3890726 0xe5c192455f8962 0x994248456180e6))))))) (q (q (q (q (q (q (w 0x110416e456d8962 0x9fc32c457b888e 0x9622bec2b10556 0x99432645f381d2) (w 0x12e422084d28bff 0xec01b81f68c03 0x181e13c84da8077 0xa6e120829b0489)) (q (w 0x185618683890649 0x136a30bc145052d 0x12e4269462784ca 0x3cc11682dd037a) (w 0xbc01680070422 0xbe083810d04fa 0x13620dec3ed06c9 0xd96258827708a6))) (q (q (w 0x11a423182fd0aa5 0x12c41eb86068aa7 0x44c08a84da8c73 0x12c408e86068cd7) (w 0x1a461f684fa8c0f 0x1a4e18683670649 0x1a56098811d0191 0x12c433586070191)) (q (w 0x1a5e22484d28c0f 0x1a6609882630525 0x3ac1c7869306e1 0x14042974371861a) (w 0xc9417283a6871f 0x15441ec830b0bda 0x1a4c01a80ad0a96 0x141c2a683a6806b)))) (q (q (q (w 0xc941728326874f 0xc96130829485cb 0x95a297c3dd07e9 0x504065454b822e) (w 0x8bc10682528a9b 0x91c11445ed845a 0xe241f94693841a 0xe9e17283a68d37)) (q (w 0x145a34ec13f0525 0xc162348553060a 0x154e1068247044d 0x187234fc64509a1) (w 0x1c410d461d891a 0x1a8e13982348d43 0x95a192c1450649 0xa52352c4b10406))) (q (q (w 0x181a353c2630262 0xb9433746078916 0xb9623984b3096a 0x322259c1410a05) (w 0x79c19246a9814e 0xb2c2a8852e864b 0xbfc1fa42cb815a 0x189416586950a5f)) (q (w 0x123419384d30862 0x32c30a864508de 0x1892165c325028a 0x101423c43278cda) (w 0xc2c05185c10412 0xfd41c983dd0a12 0xb9400e82ff0c9e 0x145c05681530aa2))))) (q (q (q (q (w 0x51406586490c2a 0xc5c24340a3864a 0x134c226844505ba 0x160c2bf8499041a) (w 0x1aa405281eb0b12 0xb2c19380a30d4e 0x13c42c581450c92 0x1a242c0858f0c8a)) (q (w 0xd4020854c8147 0x17fc27d84db07da 0x12c41b282650c0e 0x163405184d70916) (w 0x6842e04041851a 0xa5c0dc8141033e 0x9c0bd81eb0d4e 0xbc08685ed0afe))) (q (q (w 0x1cc03680770ae6 0x1a242c0804100d2 0x9e2b2858d051a 0x21404b8187000d) (w 0x91c1068693044e 0x136413a85828083 0x15242b984510082 0x193c1fa8393072e)) (q (w 0x122c1b282ff0962 0x3140b282ce8147 0x1042c181a90152 0xd9405181390ae6) (w 0x10617f848b0c72 0x1040a1801f0195 0x1063448580803f 0x151a00fc585003e)))) (q (q (q (w 0x1a4c2bf858304ea 0x1dc2c08573005e 0x1a403c807300da 0x162c2458639003e) (w 0x161427984f70b1e 0x161c2b2858d004e 0x11342d8857e803f 0x12ec32282dd04ca)) (q (w 0x9e26a84d10972 0x9d415582470b05 0x7b4182402f84ba 0x162c1e885490c72) (w 0x13641e684510802 0x11342bf802f09b6 0x10c416e82df05d6 0x134426a84b90976))) (q (q (w 0x122c02083650962 0x163401385850d3e 0x7e2c38565003e 0x130a013c211000d) (w 0xe92017c39d0872 0x5b423c40418a8a 0x3160a082968147 0x96a0a1c30d0645)) (q (w 0x9d426c416d84ea 0x12ac21984c4833f 0x96e101816c8373 0x19e2165c18f045d) (w 0x29435142df872a 0x115423342e58406 0x43e087825685d7 0x1712182c0150581)))))) (q (q (q (q (q (w 0x43c149430d8956 0x7cc286410f84c6 0xc961ca84c6862f 0x121a193c3a10cf1) (w 0x157a18dc31b0422 0x21411643a584ea 0x84410785ce87bb 0x131a202c229045e)) (q (w 0x14643374445871a 0x95412b841f01da 0x113612b8057083f 0xca430a82b50bbd) (w 0x8e60548238856b 0x81610282070a01 0x8f411f81990c55 0x2f211ec24b09da))) (q (q (w 0x4d414940bd8246 0x1a261c2690933 0x1034269450d857e 0x12e42434519867a) (w 0x27c1e686828a8b 0xbfc09f83f68a8f 0x15361d783388a93 0x24c19d801301bd)) (q (w 0x171625785de8aa3 0x17122e7c311066d 0x65c12245c5895a 0x19ea303c213093e) (w 0x11442ef461580f2 0x129c262462588a6 0x14de0f385370bbe 0x18ae136826f0bbd)))) (q (q (q (w 0x1404298806b0435 0x14c2336c5170a06 0x19ee110821900ea 0x1a8e03483870671) (w 0xf3e1ea83cf0bbd 0x1314173838b0a85 0x12a426343d5898e 0x1402354c38b0d4f)) (q (w 0x131a036c06d00ee 0xf6a351c21b0d46 0x17e433346ab8a9e 0x10dc2624395872a) (w 0x53c01e44a7894e 0xe5c32e45f982b6 0x8f624f823c8cbb 0x1842353c3910d4d))) (q (q (w 0xfc21cdc39b00e2 0x9342f3461185fe 0x61c2f845e78422 0x190617c86408be3) (w 0x1ab6245826b09b5 0x19c211dc2430475 0x1c42b54243894a 0x84c00346af80f6)) (q (w 0x37400880e08d63 0x38601280e08023 0x1ace10981970481 0x1ad61f084bf09d1) (w 0x170205fc127017d 0xa3c12a816b038e 0x2e411f4127828e 0x2e610a84ed007a))))) (q (q (q (q (w 0xce435bc089000d 0x119622784648d73 0x188202fc05f017d 0x5f42df40bf8876) (w 0x187e30f83568d77 0xfd200cc0190581 0x2ec1ab43018602 0xf1c26a46bd8632)) (q (w 0x1b0622084ce8d7f 0x92361c4490389 0x12e06e80df0096 0xa5c13081470a05) (w 0x128435e40df8522 0xf7610883dc8d7b 0x1a82325c4a10c95 0x12a422246a183fa))) (q (q (w 0xdc625a8370888b 0x14da11cc4950471 0xd0c0a544b583de 0xd0e289853c8297) (w 0x9a289c3990991 0x61c1164027841e 0x14f60c585c28a6f 0x1a7a362c2bf0a3d)) (q (w 0x12ec269469f877e 0x9d42a046c78892 0x42c02380308a83 0x178c1164031820e) (w 0x133c17b84d08bc7 0x1b260c185c285ef 0x18ea365c4a50921 0x116a31dc1850896)))) (q (q (q (w 0xbfc23046cd83b6 0x150610185408d9f 0x81e10380a1046d 0x54a368c1e90bbd) (w 0x97c34e46d3828e 0x191e25086468dab 0x1b5e10682490451 0x66a120c0af0481)) (q (w 0xf4c2ec417582ea 0x17661c386788337 0x179236cc06f0435 0x5ac00046db89f6) (w 0xe8c264400180ea 0x132236fc4390dbb 0x10e428946e18872 0x1b8e0b485c08a27))) (q (q (w 0x13f6035807509f9 0x51c372c1ef052d 0x1b9e1328292828f 0xf0e1e183b105b9) (w 0xfd61f982e307e9 0x199a374c4fb09a9 0xb02237c07908de 0x8fa00ac0150c82)) (q (w 0x121a333c2a3053e 0xde407b437d86fa 0x103a375c103021a 0x11c435146ed865a) (w 0x7ac30b46a388d6 0x1bbe0e5866c8c2f 0xcf2378c48b0b1d 0xe1c379c21b00d2)))))))) (q (q (q (q (q (q (q (w 0x85400382bf0c9e 0x11c424484870426 0x1624188848f0b06 0x16142c58145091a) (w 0x103a37ac6f1096e 0xe2c25a46f782f6 0xa5c08784c70732 0x16140a2846b08e2)) (q (w 0x1bd637a858d0b16 0x1bd430ac6150b0d 0x12dc1db84d08deb 0xc4435146f989e2) (w 0x16241ac86f90b1a 0x185437a86f1091a 0x1a8e22b85f48c2b 0x1bd61e084470bf9))) (q (q (w 0x183a37cc2bb05b9 0x120407f85fb00d2 0xd64176460f8df2 0x1a8e25e86a285db) (w 0x13a41f382f705b9 0x16242448281096e 0x163427986a3091a 0x122c2c7848f0b06)) (q (w 0xb1416646fb8c2a 0x150c33a850b0566 0x6e41c383990716 0xbfc10d80690bf6) (w 0x162c24680c308e2 0x11bc37d450b8df6 0x142c2c3446f8b16 0x1e42c3446f88de)))) (q (q (q (w 0x116408082ed0436 0x182c35184eb05ba 0x11bc27a83e30d6a 0x123c2c485830502) (w 0x122430a858f091a 0x121a080c48b08e2 0x12f424342ed8632 0x142e220840e88df)) (q (w 0x49a305c4570831 0x8c0714127826a 0xbee17d84648047 0xa42192c46b0649) (w 0xf2232c26703ce 0x1a0a8c15f02a2 0x63420746158106 0xbc41e44675857e))) (q (q (w 0x1a8e209823a8793 0xcec19c83730df1 0xdce15f853e8677 0x181c30a453f8b9a) (w 0x12f427084e30676 0x2dc1a885cd090e 0x1a5a19dc31106e6 0x18f406d44e1870e)) (q (w 0x185605b86a289c7 0x8219dc35b0675 0xb3416882c50686 0x15602a8126858b) (w 0xa4414981270431 0x11c410d807d00de 0x4042b2412788d6 0xd0e2468588859b))))) (q (q (q (q (w 0xfc421883cd06a9 0x5ec1598321081e 0x1f40a38219058a 0xcec2c382ff0436) (w 0x123408084710912 0x16142c586f1096e 0x161a162c2cd0686 0x1bc4244833b024e)) (q (w 0xd0c16685850b16 0x1a093c2c504ba 0xb1605b835b0aa2 0x17d412586150b11) (w 0xb3409384f30502 0x160c37884b7091a 0xc942c34127891e 0x4042b284890676))) (q (q (w 0x49c2c6858b0de2 0x49e24785830686 0x9542de816b0b81 0x1bc14881e7021e) (w 0x161401f821b00fa 0x161c12e8281050e 0x12142408311082e 0xf8c1ae834f0bd6)) (q (w 0x12242b28589016e 0x1234080846b08e2 0x123c2c181270de2 0x4062a5844c807f) (w 0x12c40fe826504ad 0xa1e1958486824f 0x16242c3819b0ae5 0x110427d84ce8337)))) (q (q (q (w 0xc8616f858c859b 0x1c192c49f0d65 0xcee1f583568657 0x13421a1c56d0b11) (w 0xd561c3834f89f6 0x140a137c26f0931 0xc0220bc12f0276 0x154148413d827a)) (q (w 0x99425882570dce 0x52a02ac00d03fa 0xa4c148804503ca 0x11361e8869a8603) (w 0x11ae1e2853b069d 0x16f2238c3d30689 0x160402ac0ff00aa 0xc2c164867e8913))) (q (q (w 0x1b5c24442c986aa 0x66c05b832a86ab 0x2040468091012a 0x2061aa84890492) (w 0x5e20cdc08f08d5 0x2042c2432b833a 0x19a040c58f0b16 0x8b21aac3190c3e)) (q (w 0xd54003446b8ba2 0x111c3744355893a 0x151425d82dd078e 0x12741aa8347090e) (w 0x6c1bc83c8868f 0x1b6c016810d0206 0xd061a083608037 0x8b40c78187068d)))))) (q (q (q (q (q (w 0x34406a82df0b1a 0x16242c38081049e 0x16cc00d857e81a3 0x3442418223004e) (w 0x160c06c80d701aa 0x16141a08081049e 0x34620584ce8037 0x1ab200dc01b0b15)) (q (w 0xb3416e40d7894a 0x88e1a783c70766 0x88a166c4890b09 0xb3404682290906) (w 0x162c2c383210036 0x12ec37c833c8037 0xd3c111c6010902 0xb3600d808f078a))) (q (q (w 0x35a1a0c56d0b39 0x160c2c4858d07a6 0xd6c04082cd01af 0x9d436543478036) (w 0x166c2d282cd0b52 0x6c1ad8081068e 0x4d4369401b8b16 0x160c135869c826b)) (q (w 0x2041a3c573059b 0x6e2c585850036 0x4f41fa81c90b89 0x11d411980ab052a) (w 0xf4c135813f0d5a 0x4f604085828157 0x7e424286770469 0xb8409a866e827f)))) (q (q (q (w 0xe1c1f883f30646 0x12bc119834f03a2 0x13742518473095a 0xb8613584db0c32) (w 0x2c403380e50d49 0x23413582110632 0x8b423f813e869f 0xb841e6834f0ba2)) (q (w 0xc84046826b0036 0x4fe244813d0b0e 0x35c35684a30591 0x4fc2c3858907a6) (w 0xb342b9813d0102 0x1a42d1413d8102 0x4f609e8584827f 0x136a135c06f061d))) (q (q (w 0x18241a342c98a8e 0xb3609e80810036 0x16ea170c5d90671 0x160c2c682e100d2) (w 0x4f400d8311059a 0x2ac2b9430f8102 0xc3e18783428157 0x16342c0809505c1)) (q (w 0x4f400d8311059a 0x2041a042cd861e 0x66c05542e1859a 0x4f400d82e10b12) (w 0x20416680d7059a 0xf4c308401b8b0a 0x6e00d858a8103 0x163a055c3130a99))))) (q (q (q (q (w 0x724371401b8036 0xa441498425008a 0x4f604882ca81af 0x3428d805301ad) (w 0x66e10086d881af 0xb2e1c982fd07ed 0x134a166c4a70da1 0x6c2b242e1888e)) (q (w 0xbf62c5826501ce 0x8b2187c3a70cc9 0xf1c1704321831e 0x91624f824485c3) (w 0xd0618c80bb06a1 0xbf626b828d05f9 0x15fc0c48183000d 0x64a1a1c5e90307))) (q (q (w 0x12ca1a3c25502de 0x4540a5434f8262 0x52e2508632822b 0x12d21aac45d0c41) (w 0xe3414882930cd6 0x9942528679005e 0xc3e239830e86f3 0x136426d84530069)) (q (w 0x12b4257830e8727 0xde61bc858c861f 0x7be0a081ef0529 0x1ce09b80730191) (w 0xe4e26d86950725 0x194a09dc13b052d 0x80410d43a789c2 0xf262bd84d28403)))) (q (q (q (w 0x17a404885f1000d 0x5d2048c2490dae 0x83c364417583ba 0xfce24b860a83bb) (w 0x10921a0c4a10681 0xfc28d43f5807e 0x10961d986c687ef 0xc3a162c3110589)) (q (w 0x794166430f894a 0xa440228114859b 0xd0c11340458526 0x160208ac249041a) (w 0x7ac08a83438c86 0x4562b282650522 0x79c02284b109b5 0xfb413284538522))) (q (q (w 0x8d208ac11505fa 0x45e08c81170c32 0x150208ac1150b05 0x145410184b1068e) (w 0x119408a8265082e 0x45608a82650526 0x44433584750469 0xfb408a8452868f)) (q (w 0x8ba08ac26505fa 0x122c08a41838306 0xde62458378822b 0x45220bc2c70831) (w 0x1a432844538bfe 0x11ce05481a888bb 0xde4260830f0725 0x122c0f782fd07da))))))) (q (q (q (q (q (q (w 0x62c2bf41ef822a 0xa542f681eb0317 0x7c0f7812d00d2 0xa342b983bf04ca) (w 0xde426080c3063a 0x114c245811505fa 0x1a2408a41ef8b02 0xb9c20f411583de)) (q (w 0xa5604d86b683df 0x8a17ec01301c5 0x24c19f40238126 0xb240d4430f857e) (w 0x10dc33742c98962 0x83429e4379887e 0x107e1c583788727 0x16c221bc2030cb5))) (q (q (w 0x174c341445384ca 0x50e1c681428913 0x16fc298817d0431 0x12b60bf8220871b) (w 0x12ce1c684af80fa 0x186a17ac2f50609 0x1b820d0c2090342 0x5c411b4209873a)) (q (w 0x10fc264417188da 0xc821cec39d060b 0x94c1144321812e 0x12d406285de887f) (w 0x98c10484450372 0x5c423c40c584c2 0x1872036c06d040a 0x16320b8c11b023e)))) (q (q (q (w 0x1a5c2bf4205818a 0x454322865508db 0x11e41c3864e88f3 0x454322860d0b16) (w 0x5142c5447984ba 0x454322860d08f2 0x1a7a23cc20504ba 0x11e42c444dd89e2)) (q (w 0x5060a086e488f3 0x13a41e681550b05 0x125c08a864504ba 0x2a4039857289c3) (w 0x167c2b0857480e7 0x1b2039c30b00e6 0xd41ed807706da 0xd6054848d0616))) (q (q (w 0x1b420e84210d9d 0xb2c32483cf00ee 0x54c2aa8035028a 0x99c05481550a2e) (w 0x5c418580c5022a 0x3e42c1848d0282 0xd627084f100e6 0xe9a036c42705b9)) (q (w 0x162c30b857f08ba 0x137410681150c8a 0x133a039c035022a 0x1ad427382f700da) (w 0x45424d864509e2 0x162c2b0857280db 0x97401a807300da 0x11e410285810616))))) (q (q (q (q (w 0x4542c740358d12 0x111425a4035806a 0xd4149406d8412 0xa4434c806c80e7) (w 0x15ca036c58d006a 0x45403684f10d3e 0xd4073858a80db 0x4dc039403580da)) (q (w 0xd608a858f006a 0xe32036c68b081d 0x102039c21b00d6 0x14c4039407785c6) (w 0x31618982dc80e7 0x55613381e50521 0x6e0b081510035 0x476139811d07ed))) (q (q (w 0x11aa0b0c4bf090d 0x83424d8487062a 0x12f41e141718132 0xc84003417182e2) (w 0x1be2102c20d062a 0x58619e846f02c2 0x126c1068099040a 0x7840d7420582e2)) (q (w 0xb1c0bc83f30832 0x584188849b032e 0x2641c98205030e 0x5860b8849b041a) (w 0x13620b8c4a707a9 0x73e13b8255039e 0x129c26483990a85 0x95c08c84da840b)))) (q (q (q (w 0x644195411984f2 0x99e101823304aa 0xa42139c1150ad5 0x129424584d906aa) (w 0x67a13cc26504ef 0x9d4164419f8962 0x33402c80bc85c7 0x177c25a813a80b3)) (q (w 0x2f60dc86a70dbe 0x136402981690349 0x9d40d485410c36 0x382066c1cf001a) (w 0xdfc09440118022 0xe74222854281c3 0x1ac1004129894e 0x5a625585a68277))) (q (q (w 0x696263841f0989 0x11a425483ef00ed 0x10ec0dc84c50992 0x806047810c80ef) (w 0xafc185c62d05b9 0x3f40f743218c02 0x1314263805706d6 0x8d412b810f0526)) (q (w 0x12ac12f8203091e 0x7be1cb865681fb 0x272195c4b10bc1 0x2c377405380a6) (w 0xa4c14b811b0086 0x8840a280c90196 0x12b204ec21b03fe 0x1ce0b8807300ea)))))) (q (q (q (q (q (w 0xce2064c1fd04b1 0x882065c31106b6 0x46e03e84df001e 0x14bc1c5811f0bbd) (w 0x47e0f3828f0c9e 0x64a066c4b10199 0x16c070417184e2 0x9c6177830680b7)) (q (w 0x119a147c1110525 0x94415542ef8606 0x1ce2528072860f 0x192c05b835d0675) (w 0x1bdc110433b8942 0xd7625285c886ab 0x35a1b6c3110ba9 0x2cc11d40d7851e))) (q (q (w 0xa3e22085fc8477 0xdfe24f8213090d 0x6a40c980a1071d 0x111c207438f8a82) (w 0x11042dc439385ba 0x421cbc4d1099e 0x6dc12c40118166 0xc161d183048167)) (q (w 0x8ae10682470455 0x8d2120c2150481 0xfc331821b01ae 0x6740f140d783f6) (w 0x80c11982550322 0x103c1c38680833b 0xb320f1c2bf0a3e 0x19e41c5839904de)))) (q (q (q (w 0xa5c08f80e68467 0x39e0a38399028a 0x162a08fc4f70b15 0x13d42c5415d82ba) (w 0xe2e278858a84df 0x162a1cec3b70b15 0xfe42c5435f86be 0xede1df858a874f)) (q (w 0x162a0acc1590b15 0xeec2c543b98772 0xef61de858a8777 0x162a1dac3b50b15) (w 0xf842c543bf87c6 0xf3e1f2858a8787 0x162a1eac3fb0b15 0x58c2c5435986b2))) (q (q (w 0xea61d4858a82c7 0x162a1d5c3ab0b15 0xf7c2c543ad875a 0xf7e1ff858a87b7) (w 0x162a1f0c4010b15 0xfb41f543e387fa 0xd8e1f6836287cb 0xd821e5c3ed0795)) (q (w 0xfb427c436187da 0x6e01c801a87d7 0x67a195c4930655 0x55c100419f8926) (w 0x45e24981168403 0x4621a3c113068d 0x12c40e741198962 0xb2624982c8839f))))) (q (q (q (q (w 0x13521f6c4930199 0x58c06e43ef8776 0xd4046856481bb 0xe041c1848687e7) (w 0xdee1bd837c8703 0x16f21bec3f30b09 0x132c207438382f6 0x864034817b067a)) (q (w 0x12ec37c848101fe 0xcf21f9c1fd0972 0x120400b82dd0782 0x1ada00bc4bb0972) (w 0xfcc2c043f7830e 0x18141e0833d07ee 0x12ec37c8481002e 0x12e437c83930972))) (q (q (w 0x120c11340178976 0xf3434883e28727 0x354069826509b6 0x34e245803504e6) (w 0x16121f1c0170b0d 0x5c25b84a301a6 0xbc426a83e305d2 0xe4c3028447081e)) (q (w 0xa8c00f40d38c8a 0x1354069824d07e7 0xbc400b84c10726 0x34e3028447081e) (w 0x111c20782f10bc5 0x161a069c0d30c0a 0x5c3228115822a 0x138a1fbc5850727)))) (q (q (q (w 0x106416381fd016a 0x1b3431b8025003e 0x19640f982a50542 0x130426a81c50386) (w 0x5c25b84b908f6 0xaf4178864107ee 0x10621fcc447081e 0x36c0eb83610696)) (q (w 0x9601281f501c6 0x191c2ad85570b05 0x36c1b0809f0696 0x7c012804d01c6) (w 0xa94150829d0d9a 0x52c20a833a804b 0x97414584910b12 0x1502026c037054e))) (q (q (w 0xd4416384190322 0x92c06c80cf0b06 0xf9400f8051009a 0x1a1c2b1404d806e) (w 0x17e435780518af2 0xe422d804d0036 0x1064227819e8037 0x160c16385410322)) (q (w 0x18d41f2823f06a2 0x1abc028810b029e 0x67201cc069037a 0x160c13a819f089e) (w 0xa7c01c8151047a 0x14a01cc48b0546 0x6a413a81a10abe 0x8f42c1811907da))))))))) (q (q (q (q (q (q (q (q (w 0x6c01c801f0186 0x47c10c800d004a 0x120424184c109aa 0x12ec25c84a308f6) (w 0x5c322848b096e 0xbc4174864107ee 0xfe4223840f057a 0xb7407f81fd00d2)) (q (w 0x34c2c084bb0972 0xfba00fc40b0037 0xfcc35f4025823e 0x7bc2b98535078e) (w 0x179c2b2802505fe 0x13041f182dd0ba2 0x6c00b84bb0972 0xe0c00d401f803e))) (q (q (w 0xe4c2c2801f0b02 0x7e08a85848037 0x2f2012c2ff0585 0x10ec231807703a6) (w 0x150a01cc2970226 0x18c42c6404d8a72 0x14e106850480a3 0xf2008c0370021)) (q (w 0x6c267403783be 0x11c092803680ef 0x103a01bc1c50382 0x98c24c4015802a) (w 0x3a407585b6808f 0x34e1dd84cc819f 0x17c42f4813d000d 0xb741d584d081b3)))) (q (q (q (w 0x3a600d80770882 0x3a2075c01b09a1 0x34a074c0eb0776 0x93406c40d3888e) (w 0xe601c829081b3 0x16fa085c25f01ad 0x71c0b5834f001a 0xa4c2de80ff0276)) (q (w 0x4560fe82550522 0x12ca092c39d0999 0x844176414b8336 0x11dc118834482a3) (w 0x26e04d83208323 0x37c0f481e50a05 0x16f4023817d0b7e 0x4a20cec4af0336))) (q (q (w 0xc5400341298296 0x71e13f823a8297 0x1b9c09380fb01fd 0x136c0e7804481f7) (w 0x994258848b00aa 0x1424355405583fa 0x75e1c584d0824f 0x3720f2c3810709)) (q (w 0xebc31440dd86be 0x7d6124840283df 0x17f2118c3590b9d 0xe5a11dc38b076e) (w 0x854243423f823e 0x9562ed85d08493 0x121a12fc2470aa6 0x47c07542638036))))) (q (q (q (q (w 0xa2e1f685bc84ff 0xa761da83a905b9 0x103a14fc38b0de9 0x10ac20c42c38ba2) (w 0x75e1db81d685db 0x29408b83d70241 0x3ae1d580ea814b 0x45e18883590671)) (q (w 0x8da090c25d086d 0x10120c8c2390322 0x193a11bc24d012a 0x47c07442398272) (w 0x40608081a88643 0x296099827b0149 0x9fa099c31106c5 0xf54086427b878a))) (q (q (w 0x9fe17982f9067e 0x2ac28c835f0bd9 0x26413f82dd0626 0x2ae2ee85cb078a) (w 0x19b413fc30308d1 0x324006817d036a 0x4641b282190436 0xe1407284b103fa)) (q (w 0x122c1af83a70ad2 0x102419b40e58626 0x15fc16e831301ca 0x164c2e58431078a) (w 0x17740eb85ab0156 0x180400d82e10036 0x4ca055c3c504f6 0xbe4293833f0402)))) (q (q (q (w 0xc2a072c3c505e6 0x1024099c3c50c02 0x6c2e540e581ca 0x1614055863f01ca) (w 0x170c10780068157 0xc437c840d01e6 0xb8404c809b0266 0x6c2e583c50c02)) (q (w 0xdda018c0ab0b02 0x86402b836f02fe 0x95c0d084db0c72 0x12c40fd803f0352) (w 0x26e25c86c080af 0x188a018c0310b0d 0xbb40bc40ab83da 0xafc00382c7032e))) (q (q (w 0xc4c2e8840f0df2 0x83423e8311062a 0x11d40bf821881cb 0x3ce10284c5071a) (w 0xae2099c35905c5 0xc44099404d809a 0x6d62be857e8267 0x1a9c1bc86dd0cdd)) (q (w 0x7a4253830102a6 0x66401e41d78522 0x80600d85e483d3 0x15fa0c2c1850afd) (w 0x1aa40804205884a 0x9d410184ab0b6a 0x4041cc86788203 0x2b4295814c8203)))))) (q (q (q (q (q (w 0x11a40e68460815b 0x7361ce84d2829b 0x15fa12bc1b90bbd 0x114c2bf4105820a) (w 0x9ce13981cd0892 0x9ca02ac0fb00a9 0x4bc05e42738036 0x2f637382730ade)) (q (w 0x136a136c26d04ed 0x2f4132848b008a 0x9cc2b784a504da 0x69409a8296808b) (w 0x2f613684a50466 0x10c421d818b081d 0x13aa0d2c2b3026b 0x4b412e83e105f6))) (q (q (w 0x4b60f586550b62 0x9fa119c4490afd 0x1142b441ed83da 0x1161c5811f0ae2) (w 0x3a212ec4ed0551 0x79c2814045808a 0x11e0a3804701be 0xf2206fc14b0491)) (q (w 0x83c29b40e98036 0x1b6036857e8493 0x6dc21e80cf04b1 0x6de1e88610819f) (w 0xfd20dfc1bf0afd 0x15fa0e8c1d103a6 0x9d402b41d38402 0x13f41bc80f280af)))) (q (q (q (w 0x1aa410d817d00d6 0x15fa035c1fb0432 0x6342bf40f383e6 0x6260c4857e831b) (w 0x15fa0e2c1c50afd 0x112c2bf41c18382 0x70e0e1857e83e7 0x6b20d7c1b3035d)) (q (w 0xb42bf41ad8366 0x806221857e805b 0x15fa0d5c1ab0afd 0x69c2bf41f183e2) (w 0x6ee0dd857e834f 0x15fa015c02b0afd 0x1fc2bf426d84fa 0x9ce32c857e80ff))) (q (q (w 0x15fa13dc3170afd 0x18ec2bf427d8c5e 0x7760ee857e84ff 0x15fa15cc68b0afd) (w 0x1a3c2bf42e38ca2 0xde01b857e85db 0x15fa179c6750afd 0x6cc01842f98d86)) (q (w 0xc341be85768063 0x77c0ec81be8367 0x76c0f081be83b3 0x52a0ecc1d909ce) (w 0xcf4136822d0312 0x8cc20741898a3e 0x6ac21741db8316 0x15bc01a85ae8357))))) (q (q (q (q (w 0x84404482e283bf 0x1b60c2806c8113 0x1742096c3c30259 0x154c349805300ba) (w 0x122c1b241e18036 0x12c4132811485f7 0x7ac01c405580aa 0x45610784868073)) (q (w 0xfd20f5c11f0249 0x74423181c90396 0x5760ae85728393 0x10fc12981050529) (w 0x72e330811e820b 0x15ca0e8c1370ca9 0x69c0bc42658ce6 0xf142364195832a))) (q (q (w 0xee42b941a78036 0xc0e00d846c8603 0x15ca047c08f0ae5 0xd1c297415982b2) (w 0x162208ec03f023a 0x4bc0eb4317874a 0x4be0aa82930c9a 0x163a0aac0af0095)) (q (w 0xc1416641d7892e 0x4bc13482970d4e 0x34600d80d0825f 0x94c2c381610ae5) (w 0x159414680350ce6 0xb8c0f1800682c3 0x2640ee818b0112 0x77633985730956)))) (q (q (q (w 0xb427482a10389 0x9b417180070906 0x4fc13d860307ba 0x10c40c583dd01c2) (w 0x7742c384ab0b4e 0x5842c286730ae6 0xa8c0ec85f881c3 0x120c003802d0206)) (q (w 0x4fe1ee82e30492 0x2640ecc5a30b0d 0x3840c5813f00d2 0x161402886730ae6) (w 0x762070c58d02c2 0x4fe0348099044a 0x1612070c49701c1 0xe942c186930c4e))) (q (q (w 0x586252848b07a6 0x8940b0849d0b11 0x8b409f826482c3 0xd420b0c47f02c2) (w 0xcac04f83cd037a 0x7661d285890352 0x7642f6822b0b05 0x1214108800703c6)) (q (w 0x15cc09f822d0492 0x4fe0b084a50ce6 0x160c05e86930b09 0x8940c582430202) (w 0x1634070858f027e 0x3b4211816c817b 0xf642a785210a12 0x2642b940e18406))))))) (q (q (q (q (q (q (w 0x4fe220842e8133 0x58601f84930b21 0x161a0b6c48506e5 0x78e2c281d9806a) (w 0x48c02c81170181 0x30602a858080b3 0x45a091c1df0b51 0x77e03480710602)) (q (w 0x121a101c2750591 0x12241c242258b9a 0xa2c07f422b87b6 0x4c334424383f6) (w 0x92c01180e3047a 0x5b411e40238126 0x492011c02302be 0xec42b940e38af6))) (q (q (w 0xc4c25d8052824b 0x5b61d9857282bf 0x10ba132c0b10095 0xccc1a0417582ea) (w 0xc441c0837b00ce 0x4342b9427b8176 0xb6c37583ca821b 0x7dc0d8804f05b2)) (q (w 0x13e0e2803b03aa 0xc4c1af83a90671 0x68c10585f283ab 0x68e28185df0b7e) (w 0x15ca0dbc389036d 0xc603880790062 0x1062da82e70081 0x3fa03cc3bf0b1d)))) (q (q (q (w 0x77e14681e303be 0x7f407f800104b1 0xd1405385030cf6 0xb4c13081df0b12) (w 0xd9c1b4836b0282 0x131421d813b098e 0x635484a9007e 0x4148845f05a1)) (q (w 0x7fc20d800b001e 0x10ec09d821b0442 0x28a005c4a9098a 0xd3c336867b0a62) (w 0xa4414981e70262 0x2c03a83690282 0x4254803f098e 0x2e34685868003))) (q (q (w 0xb7428582b30cc1 0x1444010820505c2 0x19742b9817d008e 0x51c2de817b0236) (w 0x1632007c0350036 0x6742c3400b8016 0x3c08d85be80eb 0x161c1c3826b008e)) (q (w 0x6c23685810016 0x2e005858100ea 0x12bc0cd86bb0431 0x11e1c5858e801f) (w 0x8cc2e586a10ae5 0xf0c2c740758aca 0x6e402085fa8147 0x635080350002))))) (q (q (q (q (w 0x40dc80e70bf5 0x15cc0d3858c8003 0x401a858700e2 0x1d2020c09d0c2e) (w 0xd42c380c3002e 0x432a80178b1a 0x5e000801680eb 0x4b2000c0010b19)) (q (w 0x8ec14782dd0862 0x161c1dc838b053e 0x163a020c041006a 0x5c00080410182) (w 0x85c03a81370ae6 0x161c15c82f28003 0x20c0aa4017806a 0x1d605481908083))) (q (q (w 0x9c204ec0fd0b19 0x92c0e340498092 0x2a625c813e814f 0xda060c14b0d71) (w 0x6140ca4037880e 0x4b6246847081cf 0x1462071c01b01c5 0xc02041318446)) (q (w 0x4ee10a827a8083 0x4ca03ac49500e9 0x10d406741338926 0x4fe24d858e819f) (w 0x163a0a0c4bd0b1d 0x13cc2c74155897e 0x656140858e8323 0x163a0cec4590b1d)))) (q (q (q (w 0xf9c2c741a787d2 0x77e141858e838f 0x163a0f3c2850b1d 0x9bc2c741f788ae) (w 0x82e1e7858e840b 0x163a111c4e70b1d 0x13942c7423b89d2 0x986277858e84b3)) (q (w 0xf92135c4d708b5 0x135c1f5426f89ae 0x3be077857284e3 0x15ca078c0f10ae5) (w 0x2342b9427b878e 0x2160428572811b 0x15ca043c0870ae5 0x55c2b94281878a))) (q (q (w 0x56e0ad857282af 0x15ca04bc0970ae5 0xb42b9408b8116 0xae0158572805b) (w 0x15ca0a7c14f0ae5 0xef42b94283875a 0xa2e1db8572850b 0x15ca083c1070ae5)) (q (w 0x40c2b941098212 0x3d607c80f48207 0x43207cc0f90795 0x5b416e428f8092) (w 0x25c04280068523 0x106403c82c68527 0x16da14bc1f704b2 0x88410c807d03fe)))))) (q (q (q (q (q (w 0xd4c095826e80fb 0x113c1e682588257 0xe1c11c828083ff 0x96621481c48443) (w 0x17ba137c1250bdd 0x23c065429f8752 0xa8e30086f88197 0xd7c04783010671)) (q (w 0xb260158108811f 0xc441ac80790d05 0x6660cc81ac859b 0x6b609f81950475) (w 0xf60f381df0079 0x15920efc1370601 0xcd400c41d983b2 0xb4614084d08477))) (q (q (w 0x22e016808b0219 0xabe0ca8205055d 0x1062169c1410df1 0x75c0fb814102ea) (w 0x1694000859685b3 0xb9e000858085c3 0xd42c382950d89 0xb9c1078211000e)) (q (w 0x161c0a281de860b 0x9640df4145806a 0x19cc36a85a0837f 0x5c0ed81250752) (w 0x1c182820d057e 0x161c173820f0422 0x51432a4017806a 0x8ba00bc017060a)))) (q (q (q (w 0x37c13e4035811a 0x89206fc18505e6 0x88a0a2c32d057e 0x97209fc195027e) (w 0x6d40a7815b04e6 0x77e05181ac836b 0x9ca112c35b0405 0x79e15882ab03ce)) (q (w 0xa5a12cc51d0219 0xb6212ec1d70282 0xa2c2684297858e 0x6d612581b485cf) (w 0x1e4166805907bd 0xa7429d405986b2 0x1e604a835f0282 0x58c12581950555))) (q (q (w 0x9340f3429d840a 0x88a0f3c20502c6 0x88e0eb814103ee 0x8f410584830359) (w 0xab60ae82ac835b 0xac164805b0219 0x44c088823480b7 0x4460fd81c90292)) (q (w 0xbfc29781ff08c1 0x5260c882aa8227 0xaa4158815b0079 0xf40a782aa82b7) (w 0x5260ca8148829f 0x9ca0ffc64505a1 0x53e0ad80f3029e 0x56e04c85db0305))))) (q (q (q (q (w 0x60e23981330b49 0x140428a8193040d 0xb3a0c9c5170a06 0x2940b28193003a) (w 0x762b2848b074a 0x4ae309812b0699 0x3720c1c1830b35 0x7a2057c083015e)) (q (w 0x38206ec24501de 0x6a4195819f0142 0x286245847305ca 0xcac050836f04b5) (w 0x12c42a0838f02de 0x10419282c481c3 0x106125835b016e 0x56e2c080bd02b5))) (q (q (w 0x264124850d0311 0xc042c0816f8112 0x56a080c1010c62 0x165a0adc0c30c62) (w 0x81406183070242 0x1640ae858302de 0x18c410280c30602 0x4062c1810102b6)) (q (w 0x160c09984730b11 0x5c403a41218ce6 0x14cc0b3820f04ce 0xb5400381270b12) (w 0x10cc172805905e6 0xe1c1d183910862 0x123c25584c7098a 0x30c0c580890b06)))) (q (q (q (w 0x19cc2c08631040a 0x1b202cc1010242 0x6740d740758476 0x164c07e85908203) (w 0x62c04c85ec8243 0x412093c6310186 0x4160618585002e 0x16142c18137025d)) (q (w 0x48409381050ce6 0xc4c0f2405980b2 0x28e0aa80a30752 0x89202cc0590b19) (w 0x4161d285970622 0xb72090c5290671 0x972093c1550282 0x3f42c9412f882a))) (q (q (w 0x4de11b85648267 0x4da0adc35b04c9 0x15a209bc58100b2 0x59e2b380fd81fa) (w 0x166a0b7c2790b09 0x2742c2417184f2 0x5c609b8171013b 0x30201cc0390b35)) (q (w 0x7dc2fd81ab070e 0xae4179840f0df2 0x1e41af81d50316 0x4dc0b3809503ba) (w 0x1660b8858100b2 0x16418e809d0071 0xb6437c4039826e 0xe42c64059881e)))))))) (q (q (q (q (q (q (q (w 0x1c10a80dc8073 0xb401584ed0c0e 0x574083810d00be 0x5540ef402b822e) (w 0x19c40da405f840a 0x106203cc4ab04e2 0x65c07382ed04d6 0xe412f858081bb)) (q (w 0x2f412a8226821b 0x7cc20740bd841a 0xcf208bc6f905ba 0x8b209bc05305a6) (w 0xed416e4167841a 0x52c02981370282 0x2f40518167031e 0x5bc14a820d093e))) (q (q (w 0x55418980528147 0x45e1768116826f 0xed41188101082d 0x4dc24f82dd0df2) (w 0x8340cb818702f2 0x7dc1b684168203 0x127c05e81010282 0x4dc0c38197022e)) (q (w 0x7d40b780a3041a 0x26411640a3841a 0x434051858c8133 0x160a01cc0390b02) (w 0x163405f80390486 0x3fc06685bc8147 0x3360008584817b 0x1c13981770381)))) (q (q (q (w 0x1b14204806301e2 0x71c1b6833d070a 0x3c61888155024a 0x9840318037020d) (w 0x121c0d58349000e 0x10240a081f705b2 0x75c19e82bf0df2 0x197c26440378622)) (q (w 0x3c401b83870662 0xc4414b403786c6 0xcfc19c86f90812 0xdc13780f18a52) (w 0xdc1cd8564806f 0x159201bc1fb0c7a 0xe4051803700d6 0x95a01bc0390706))) (q (q (w 0x130c0a386a90a26 0x160c01b858508ca 0x814128814e806f 0x16ec038856480d7) (w 0x3f2035c21700d6 0x28c01b806b019a 0x13042c186310072 0x1c19a826c806f)) (q (w 0x8cc00d808909a6 0xc0c110856480d7 0x1c6119801b039a 0x160c00080310b75) (w 0x28c03885810113 0x684004838e819b 0x7e40038275039e 0xc441b68151022a))))) (q (q (q (q (w 0xe9400d8589093a 0x1c406685830916 0x8aa004c5650146 0xb82066c31306b2) (w 0xa8a07ec01b047e 0xe7400d8231019a 0x160c23980fc819b 0x262066c045019a)) (q (w 0x8fa00bc01703a2 0x5c0c140998036 0x33404c8071008a 0x4c2022c0a30012) (w 0x61c0c7814b0d6e 0x241ce80cd008a 0xdc2c640098146 0xbcc03581da806f))) (q (q (w 0x6440e940458466 0x1c6110830280d7 0x7fc21881390225 0x26600d8191099e) (w 0x95200bc0170b0a 0x160404c801704a6 0x1c4044807103ae 0x11c1cb40178aca)) (q (w 0x2401b801b002e 0x10b413981c08013 0x4ec03382dd01de 0xaec18880870176) (w 0x942ad4017881e 0x39c0cb82ed04d6 0x103c1598017000e 0x17341b6839b093e)))) (q (q (q (w 0x2401c838305e6 0x127c06e8006802f 0x19e2e680378706 0x19c18a80870241) (w 0xbcc00b8363058e 0x175c01c839b0012 0x1cc2c640178b1a 0x42c28039002e)) (q (w 0xaa00bc5650072 0x161435083010c7e 0xe400080170012 0xae05f858c802f) (w 0x98a00bc565002e 0x127c0a58007042a 0xdfa033c23305e6 0x65c0c282ed018a))) (q (q (w 0x6c033827f0426 0x6c072805280cf 0x1c6004858100a7 0x111c2c0815f05b9) (w 0x5c038c0710882 0xc407f40738012 0x159403380730002 0xb7200bc009002e)) (q (w 0x9fc0cb818505da 0x183a018c3130296 0xc4243814102aa 0x16342eb82f30b9a) (w 0x2400b8067893e 0x1c4028c0510072 0x6c1cb40098012 0x2400085850322)))))) (q (q (q (q (q (w 0x600b80510aca 0x173403c80af006d 0xb1c17980390496 0xd7405180010082) (w 0x9da004c58d017e 0x10cc0a386a90c56 0x242c286210872 0xc407d808e802f)) (q (w 0x188421882f30b9a 0xe400480170b0a 0xe200bc0010146 0x2400b85a900aa) (w 0x10c17540098056 0x156433080210066 0x34284804d0a1e 0x16ec35481b90a26))) (q (q (w 0x4061831d0cc6 0xe4004858305fe 0x1a40ea80f0801b 0x341af81fd0436) (w 0x163401c80090002 0x240338038801b 0x262c68631001a 0x7ac00081050b21)) (q (w 0x11403582330036 0x7f405e8582801b 0x34022806b02c2 0x42c2c2400d8012) (w 0x11400bc5810b06 0x103a006c009001a 0x6c181814501be 0x24119800d093e)))) (q (q (q (w 0x8618b8582801b 0xd6c18882030b05 0x7ba015c0210002 0x47c0f580e30812) (w 0x6c000802b06be 0x1dc00440318012 0xebc20486f28067 0x111c22082dd0626)) (q (w 0x6442c081fd0066 0x8ba019c0090062 0xcc04a824d01a2 0x2401881910002) (w 0xd4405a80f48063 0x1a414485808067 0xac000835f053e 0xe62bd81cc806f))) (q (q (w 0x24015801b006e 0x25412480c0806f 0xe741af830f006e 0xae00480010056) (w 0x32c2e38033063d 0xc441ad83af038e 0xde15185ce8067 0x93c003808302b5)) (q (w 0x11040fb842f02ee 0xc401b83c105ba 0xc441b9801b06da 0xac0eb803306b6) (w 0x1a019c0010012 0xdcc0198151022a 0x6c000835b0622 0xce01581d70012))))) (q (q (q (q (w 0x5a01bc0930d89 0x110416c40178062 0x45436280068063 0xc4c1d7831b04c6) (w 0x10e00080950036 0xc542e8844700b1 0x1be404a833d0616 0x401881d70086)) (q (w 0x5c16380310b72 0x5e01580090066 0x98c10a8037000d 0x418983af06fe) (w 0x165a015c49f0036 0xac0744033825a 0xca01bc009002e 0x5ec025809f0b7a))) (q (q (w 0x8c18486ed065e 0xdc14382630af6 0x2400d802b093e 0x400b80410496) (w 0x86404085968047 0x7e416e850b02f6 0xe1c00080410046 0x127c01b81450782)) (q (w 0x5c004801b0056 0xe1c2a485848047 0x2401b80230502 0xc4429f836c8047) (w 0x662000c00106b6 0x7dc217841902e6 0x98c2bd82dd0dda 0x6c015849f001a)))) (q (q (q (w 0x1062019c0090782 0x11040fb842f0332 0xf04019821305ba 0x340118037058e) (w 0x5c000802b093e 0x14a000c0090036 0x36004802b0af6 0xac00680010071)) (q (w 0x6004801b002e 0x70c00281f10361 0xb5c17a82c1038a 0x16000840f05b6) (w 0x163400082df0b0d 0x3600085868013 0x4aa00bc0b501b5 0xe1c1918309004a))) (q (q (w 0x5ec10e85648047 0x134c01182b3081e 0x12740de858103f6 0x24000800d0036) (w 0x9ca011c5830042 0x4c15082a5002e 0xbc4160823b05f2 0x134c000840f05ea)) (q (w 0x2a2009c01b099e 0x104408180178376 0xf34131835700c6 0xb7430883190162) (w 0x6340c2849d000e 0x1ec0ab816d04f6 0xe1c0bd85f700d2 0x15a012c3030026))))))) (q (q (q (q (q (q (w 0x342c080250cba 0x2401185830042 0xbfc0be801c8047 0x7240fd8565043a) (w 0x10c400685810156 0x7600480230466 0x742b386890b21 0x1894230401d801a)) (q (w 0x113416582ff023a 0x122c14680ab0222 0x1604119865d0862 0x742c180c3001a) (w 0x72a00ec0090046 0xb0a011c329018e 0x133c32780230566 0x54400d84d3070e))) (q (q (w 0xad2011c01b093a 0x1574167864f018e 0x534228815302ca 0x8cc05582ff08c2) (w 0x159405280230862 0x160c010800d074a 0x4f2004c009003a 0x3640044021849a)) (q (w 0x26000801f003a 0x762c6868d0019 0x1342011c68d0b41 0xbdc00d809b0522) (w 0x19742c340258036 0xac0c880248057 0x2400e80010b02 0xaf411182dc804b)))) (q (q (q (w 0x1400382a10532 0x10c409a8015038a 0x5a2002c18b0002 0x8e42b240338876) (w 0xdd408a80070042 0xe1c14880f90636 0x644268809b05ee 0x4012801d0036)) (q (w 0x1612004c00903ae 0x24000800b8016 0x8c004809c803b 0x13a010c0010b0e) (w 0xb040e1826d0006 0xc0c00a82f10476 0x4119818b03b6 0x16cc0048584802b))) (q (q (w 0x24010801d002a 0x115417740098b06 0x9a42ac84b50bbe 0x560dc80d70a12) (w 0x762c182430b01 0x862c381290b19 0x760008581003a 0x7dc011c17504b9)) (q (w 0xa1415c812705ba 0xf415640258506 0x814105805b04e6 0x354147403782ba) (w 0x9401b83df07c2 0x574102814f04a2 0x4cc31880258012 0xe600e85910b32))))) (q (q (q (q (w 0x7dc0a082010045 0x401080248047 0x52010c039003a 0x160c2328209088a) (w 0x163400085870b0a 0x5600e80390042 0x1664000830d0b29 0x32010c015003b)) (q (w 0x5401085830d0a 0x62c1268034802b 0x50c15b80e08043 0x842b280a105f6) (w 0x12940178631094a 0x17c41494021801a 0xbe12985ed004b 0x540048021003d))) (q (q (w 0x32010c5830002 0x16340108035861a 0x84404282e28043 0x25c01682588073) (w 0x1401c80070956 0xe4102814f02ba 0x1b417482dc800b 0xf8402481090702)) (q (w 0xde0ae8205006e 0xdc141828500e9 0x8c002820f04da 0xd4318820503ae) (w 0x18c40c5802e800b 0x2400a8021000a 0x13240d2867c800b 0x1400085870742)))) (q (q (q (w 0x18c40f34005802a 0xb7401d81be8047 0x40c141828501ee 0x9c0ac802d0116) (w 0x2340c5803905c6 0x8400280230c62 0x163401a80150012 0x5608f81d2800b)) (q (w 0x8608f801b05cd 0x7a011c01b01a5 0x14190801f8002 0x4bc01840278012) (w 0x11c075402d808e 0x11c011802d05ba 0x160048005004e 0x160400686890ac9))) (q (q (w 0x36193800c8013 0x1ac2013c1e30ac9 0x7c4079823d0172 0x92c146849f00fe) (w 0x161c29481570116 0x16042c680bf0002 0x982016c009000a 0x120c1b081a70826)) (q (w 0x9cc11e80a70022 0x127c00082a701e6 0x140ca81570496 0xbe01985868023) (w 0xb400080110b1a 0x81415540118012 0x55c01681950022 0x4600280090496)))))) (q (q (q (q (q (w 0x42ca83270b31 0x3432185ae805b 0x360088001005a 0xabc07981ad04e5) (w 0x1ec1ca820502c6 0xb612580010b0e 0x4016802f0539 0x44006858d003a)) (q (w 0x322006c009000a 0x5ac255810f01da 0x149408d81810a62 0x141c2a1807d0a5a) (w 0x824094819b09fe 0x16142c681b9088a 0x400685870b02 0x34321801c801b))) (q (q (w 0x8a2006c0010b0e 0x461068247004a 0x161c0c581b30bd9 0x4409186310002) (w 0x34002800103b2 0xd4002800d0122 0x104c00b400d8b1a 0x17414d86670206)) (q (w 0x98c285806100ca 0xc10a82dd0582 0x5b40e9849f0002 0x1602001c30304f6) (w 0x6417e401181fe 0x4c20783610582 0x8cc002824b0002 0xc0c001827b04fa)))) (q (q (q (w 0x2400681570042 0x2cc0554003800a 0x864291850301da 0xd9431c806f001e) (w 0x440db81fd0962 0xc2c385810916 0x401081570292 0x3400280090496)) (q (w 0x1af420a82408007 0xc940c683cd000e 0x165c05b801307e2 0x92c24f82ff0102) (w 0xe1c0358233002a 0x5ec00940078606 0x2040fe85ad0432 0x5403582330002))) (q (q (w 0xd52007c303070e 0x3c03d83290566 0x8cc1818387000e 0x3e0158580800f) (w 0x4fc0fb805f05b9 0x68c1cf80288023 0x5fc06781ed015a 0xd9410f837102fa)) (q (w 0x7f403d803f0232 0xa3406185870962 0x47c01185810022 0x6c0018007001e) (w 0x140048001001a 0x1e000800b0007 0xa2c00f804709a1 0xc006801b000e))))) (w 0xe00085870686 0x40f08091004d 0x2800d0006 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2369142 : (runProg 5 (evenMask 217) (s2369142,get4 s2369142 0) p2369142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  intro h20 h28 h29 h30 h44 h58 h64 h84 h93 h94 h100 h116 h120 h122 h124 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R (R (R u116 (R (R Z2698 u84 84) u100 100) 116) u120 120) u124 124)
  have u114 := (R (R (R u116 (R (R Z2699 u84 84) u100 100) 116) u120 120) u124 124)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3899 u20 20) u84 84)
  have u67 := (R (R Z3900 u20 20) u84 84)
  have u33 := (R (R Z3985 u20 20) u84 84)
  have u97 := (R (R Z3986 u20 20) u84 84)
  have u36 := (R (R (R Z3987 u20 20) u84 84) u100 100)
  have u39 := (R (R Z3988 u20 20) u84 84)
  have u103 := (R (R Z3989 u20 20) u84 84)
  have u56 := (R (R (R Z3995 u20 20) u84 84) u120 120)
  have u60 := (R (R (R Z3996 u20 20) u84 84) u124 124)
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2369142 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u57 Z1245 57),Z2485,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z469,Z1586,(R u121 Z2940 121),Z469⟩,⟨(R (R Z678 u30 30) u142 142),(R u36 Z2029 36),Z3319,(R (R Z678 u30 30) u142 142)⟩,⟨(R (R Z887 u20 20) u50 50),(R u101 Z2320 101),(R (R Z3981 u20 20) u84 84),(R (R Z887 u20 20) u50 50)⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u37 Z2714 37),(R (R Z162 u3 3) u20 20)⟩,⟨Z496,Z1650,(R u121 Z3041 121),Z496⟩,⟨(R Z728 u143 143),Z2135,Z3443,(R Z728 u143 143)⟩,⟨(R u29 Z1028 29),Z2348,Z4048,(R u29 Z1028 29)⟩⟩,⟨⟨(R u7 Z339 7),Z1391,(R u114 Z2784 114),(R u7 Z339 7)⟩,⟨(R Z544 u67 67),(R (R Z1760 u97 97) u100 100),Z3158,(R Z544 u67 67)⟩,⟨Z775,Z2170,Z3663,Z775⟩,⟨(R Z1124 u94 94),Z2372,(R Z1124 u94 94),(R Z1124 u94 94)⟩⟩,⟨⟨(R u65 Z428 65),(R u29 Z1555 29),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),(R u65 Z428 65)⟩,⟨Z597,(R u37 Z1906 37),Z3240,Z597⟩,⟨Z802,(R (R Z2270 u100 100) u124 124),Z3868,Z802⟩,⟨(R u71 Z1171 71),Z2411,(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨Z35,(R u57 (R u29 Z1253 29) 57),(R u116 (R u114 Z2579 114) 116),Z35⟩,⟨Z476,Z1598,Z2999,Z476⟩,⟨(R Z702 u94 94),Z2064,Z3325,(R Z702 u94 94)⟩,⟨Z907,Z2330,(R (R Z3991 u20 20) u84 84),Z907⟩⟩,⟨⟨Z264,(R (R Z1337 u94 94) u122 122),(R u101 Z2736 101),Z264⟩,⟨Z503,(R Z1654 u94 94),(R u57 Z3111 57),Z503⟩,⟨(R u71 Z746 71),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3469,(R u71 Z746 71)⟩,⟨Z1053,Z2356,Z4077,Z1053⟩⟩,⟨⟨(R u71 Z364 71),Z1423,(R u114 Z2797 114),(R u71 Z364 71)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u36 Z1819 36),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z779,Z2201,Z3670,Z779⟩,⟨(R u7 Z1135 7),Z2376,(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩,⟨⟨Z440,Z1559,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z440⟩,⟨(R u29 Z605 29),(R u101 Z1932 101),Z3260,(R u29 Z605 29)⟩,⟨(R u1 Z814 1),(R u37 Z2281 37),Z3945,(R u1 Z814 1)⟩,⟨Z1196,Z2427,Z1196,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1271 121),(R u116 (R u115 Z2626 115) 116),(R u65 Z63 65)⟩,⟨Z480,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z3011 57),Z480⟩,⟨(R u7 Z710 7),(R u121 Z2093 121),Z3353,(R u7 Z710 7)⟩,⟨Z917,Z2339,Z4017,Z917⟩⟩,⟨⟨(R Z296 u69 69),Z1353,Z2753,(R Z296 u69 69)⟩,⟨Z523,(R Z1658 u94 94),(R u57 (R u29 Z3118 29) 57),Z523⟩,⟨Z764,Z2154,Z3501,Z764⟩,⟨(R (R Z1075 u69 69) u93 93),Z2362,(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩⟩,⟨⟨Z386,(R (R Z1444 u84 84) u124 124),(R u56 Z2808 56),Z386⟩,⟨Z582,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R (R Z3207 u94 94) u122 122),Z582⟩,⟨Z790,Z2219,Z3754,Z790⟩,⟨(R u7 Z1148 7),Z2385,(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩,⟨⟨Z452,(R u29 Z1564 29),(R u57 Z2922 57),Z452⟩,⟨Z629,(R u101 Z1936 101),Z3293,Z629⟩,⟨(R u1 Z827 1),(R Z2299 u173 173),Z3959,(R u1 Z827 1)⟩,⟨Z1210,(R (R (R Z2456 u44 44) u64 64) u176 176),Z1210,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u115 (R Z2646 u113 113) 115),(R u65 Z70 65)⟩,⟨Z485,Z1637,(R u121 Z3037 121),Z485⟩,⟨(R u7 Z720 7),(R u121 Z2106 121),Z3385,(R u7 Z720 7)⟩,⟨(R u115 Z961 115),Z2343,Z4032,(R u115 Z961 115)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1366 u28 28) u155 155),(R u56 Z2767 56),(R u71 Z321 71)⟩,⟨Z531,(R (R Z1737 u33 33) u50 50),(R u121 Z3136 121),Z531⟩,⟨Z771,(R Z2166 u122 122),Z3635,Z771⟩,⟨(R (R Z1097 u30 30) u150 150),Z2368,(R (R Z1097 u30 30) u150 150),(R (R Z1097 u30 30) u150 150)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R u29 Z1472 29) u30 30) u157 157),(R u115 Z2850 115),(R u65 Z415 65)⟩,⟨Z592,(R u101 Z1892 101),(R (R Z3233 u64 64) u191 191),Z592⟩,⟨Z797,Z2250,Z3820,Z797⟩,⟨(R u71 Z1163 71),(R Z2404 u39 39),(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨Z456,(R u29 Z1569 29),(R (R (R u57 Z2929 57) u58 58) u185 185),Z456⟩,⟨Z652,(R u101 Z1941 101),(R (R Z3311 u120 120) u124 124),Z652⟩,⟨(R Z859 u113 113),(R u101 Z2311 101),Z3971,(R Z859 u113 113)⟩,⟨Z1235,Z2467,Z1235,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 (R u29 Z1248 29) 57),Z2487,(R u65 Z21 65)⟩,⟨Z470,Z1588,(R u121 Z2941 121),Z470⟩,⟨(R Z699 u94 94),(R u56 (R u36 Z2030 36) 56),Z3321,(R Z699 u94 94)⟩,⟨Z895,(R u101 Z2322 101),(R (R Z3982 u20 20) u84 84),Z895⟩⟩,⟨⟨Z178,Z1316,(R u37 Z2716 37),Z178⟩,⟨Z497,Z1651,Z3105,Z497⟩,⟨(R u71 Z736 71),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3445,(R u71 Z736 71)⟩,⟨(R u29 Z1032 29),Z2349,Z4049,(R u29 Z1032 29)⟩⟩,⟨⟨(R u7 Z340 7),Z1392,(R u114 Z2786 114),(R u7 Z340 7)⟩,⟨Z546,Z1765,(R (R (R Z3179 u58 58) u64 64) u190 190),Z546⟩,⟨Z776,(R (R Z2191 u44 44) u171 171),Z3665,Z776⟩,⟨(R Z1127 u94 94),Z2373,(R Z1127 u94 94),(R Z1127 u94 94)⟩⟩,⟨⟨(R u65 Z430 65),(R u29 Z1556 29),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),(R u65 Z430 65)⟩,⟨Z598,(R u37 Z1907 37),Z3253,Z598⟩,⟨Z803,(R (R Z2274 u100 100) u124 124),Z3939,Z803⟩,⟨Z1177,Z2414,Z1177,Z1177⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 (R u29 Z1254 29) 57),(R u116 (R u114 Z2580 114) 116),(R u1 Z38 1)⟩,⟨Z477,(R Z1605 u93 93),(R u60 (R u57 Z3000 57) 60),Z477⟩,⟨(R Z703 u94 94),(R u57 Z2067 57),Z3327,(R Z703 u94 94)⟩,⟨(R u114 Z908 114),Z2332,(R (R Z3992 u20 20) u84 84),(R u114 Z908 114)⟩⟩,⟨⟨Z287,(R Z1338 u122 122),(R u101 Z2742 101),Z287⟩,⟨Z512,(R Z1655 u94 94),(R u57 (R u29 Z3112 29) 57),Z512⟩,⟨(R u71 Z749 71),Z2144,Z3472,(R u71 Z749 71)⟩,⟨Z1056,Z2358,Z4078,Z1056⟩⟩,⟨⟨(R u71 Z365 71),Z1426,(R u114 Z2798 114),(R u71 Z365 71)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u36 Z1831 36),Z3192,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z780,Z2205,Z3742,Z780⟩,⟨(R u7 Z1137 7),Z2377,(R u7 Z1137 7),(R u7 Z1137 7)⟩⟩,⟨⟨Z443,Z1560,(R u57 Z2919 57),Z443⟩,⟨(R u29 Z609 29),(R u101 Z1933 101),Z3261,(R u29 Z609 29)⟩,⟨(R u1 Z817 1),(R u37 Z2285 37),Z3951,(R u1 Z817 1)⟩,⟨(R u56 Z1197 56),(R Z2432 u103 103),(R u56 Z1197 56),(R u56 Z1197 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z1276 121),(R u116 (R u115 Z2627 115) 116),(R u65 Z65 65)⟩,⟨Z481,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z3012 57),Z481⟩,⟨(R u7 Z713 7),(R u121 Z2096 121),Z3359,(R u7 Z713 7)⟩,⟨(R (R (R Z940 u3 3) u20 20) u51 51),Z2340,Z4019,(R (R (R Z940 u3 3) u20 20) u51 51)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1363 u28 28) u155 155),(R u56 Z2755 56),(R u7 Z305 7)⟩,⟨Z525,Z1712,(R u57 (R u29 Z3123 29) 57),Z525⟩,⟨Z765,Z2158,Z3505,Z765⟩,⟨Z1076,Z2365,Z1076,Z1076⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z1445 u84 84) u124 124),(R u56 Z2815 56),(R u1 Z389 1)⟩,⟨Z584,(R u37 Z1885 37),(R (R Z3209 u94 94) u122 122),Z584⟩,⟨Z794,Z2220,Z3756,Z794⟩,⟨(R u7 Z1149 7),Z2388,(R u7 Z1149 7),(R u7 Z1149 7)⟩⟩,⟨⟨Z453,(R u29 Z1565 29),(R u57 Z2924 57),Z453⟩,⟨Z632,(R u101 Z1937 101),Z3294,Z632⟩,⟨(R u65 Z843 65),(R u101 Z2304 101),(R (R Z3960 u20 20) u84 84),(R u65 Z843 65)⟩,⟨Z1222,(R (R (R Z2458 u44 44) u64 64) u176 176),Z1222,Z1222⟩⟩⟩,⟨⟨⟨Z87,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u37 Z2706 37),Z87⟩,⟨Z486,Z1639,(R u121 Z3038 121),Z486⟩,⟨(R u7 Z722 7),(R u121 Z2109 121),Z3386,(R u7 Z722 7)⟩,⟨(R (R Z964 u67 67) u84 84),Z2345,Z4035,(R (R Z964 u67 67) u84 84)⟩⟩,⟨⟨(R u71 Z330 71),Z1388,(R u56 Z2768 56),(R u71 Z330 71)⟩,⟨Z535,(R u114 Z1755 114),(R u121 Z3137 121),Z535⟩,⟨Z772,(R Z2167 u122 122),Z3645,Z772⟩,⟨Z1108,Z2369,Z1108,Z1108⟩⟩,⟨⟨(R u65 Z418 65),(R (R u29 Z1473 29) u157 157),(R (R Z2856 u103 103) u120 120),(R u65 Z418 65)⟩,⟨Z593,(R u101 Z1901 101),(R (R Z3234 u64 64) u191 191),Z593⟩,⟨Z798,Z2253,Z3823,Z798⟩,⟨(R u71 Z1165 71),(R Z2406 u39 39),(R u71 Z1165 71),(R u71 Z1165 71)⟩⟩,⟨⟨Z459,Z1572,(R u121 Z2935 121),Z459⟩,⟨Z653,Z2011,(R (R Z3315 u120 120) u124 124),Z653⟩,⟨Z864,(R u101 Z2313 101),Z3973,Z864⟩,⟨(R u57 Z1239 57),Z2480,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z1250 57),(R u57 Z2506 57),(R u65 Z22 65)⟩,⟨Z472,Z1589,(R u121 Z2944 121),Z472⟩,⟨Z700,(R u56 Z2031 56),Z3322,Z700⟩,⟨(R u114 Z897 114),Z2325,(R (R Z3984 u20 20) u84 84),(R u114 Z897 114)⟩⟩,⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),Z1328,(R u37 Z2719 37),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨Z499,Z1652,(R u57 Z3106 57),Z499⟩,⟨(R u71 Z739 71),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3446,(R u71 Z739 71)⟩,⟨(R Z1046 u5 5),Z2351,Z4071,(R Z1046 u5 5)⟩⟩,⟨⟨(R u7 Z342 7),Z1393,Z2788,(R u7 Z342 7)⟩,⟨Z551,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u51 51),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z551⟩,⟨Z777,(R (R Z2193 u44 44) u171 171),Z3666,Z777⟩,⟨(R Z1128 u94 94),Z2374,(R Z1128 u94 94),(R Z1128 u94 94)⟩⟩,⟨⟨(R u65 Z431 65),(R u29 Z1557 29),(R (R (R u56 Z2883 56) u64 64) u184 184),(R u65 Z431 65)⟩,⟨Z599,(R u37 Z1910 37),Z3258,Z599⟩,⟨Z804,(R (R Z2275 u100 100) u124 124),(R (R Z3940 u20 20) u84 84),Z804⟩,⟨Z1184,Z2418,Z1184,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1265 121),(R u114 Z2586 114),(R u1 Z43 1)⟩,⟨Z478,Z1606,(R u60 (R u57 Z3002 57) 60),Z478⟩,⟨(R Z704 u94 94),(R u57 Z2070 57),Z3328,(R Z704 u94 94)⟩,⟨(R u114 Z909 114),Z2335,(R (R Z3997 u20 20) u84 84),(R u114 Z909 114)⟩⟩,⟨⟨Z290,(R (R Z1339 u94 94) u122 122),(R u101 Z2746 101),Z290⟩,⟨(R Z515 u3 3),(R Z1656 u94 94),(R u57 Z3116 57),(R Z515 u3 3)⟩,⟨Z758,Z2148,Z3488,Z758⟩,⟨(R (R Z1070 u69 69) u93 93),Z2359,Z4132,(R (R Z1070 u69 69) u93 93)⟩⟩,⟨⟨(R u71 Z366 71),Z1432,Z2799,(R u71 Z366 71)⟩,⟨Z573,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R Z3205 u122 122),Z573⟩,⟨Z783,Z2217,Z3746,Z783⟩,⟨(R u7 Z1139 7),Z2382,(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩,⟨⟨Z444,Z1562,(R u57 Z2920 57),Z444⟩,⟨(R Z621 u5 5),(R u101 Z1934 101),Z3262,(R Z621 u5 5)⟩,⟨(R u1 Z821 1),(R u37 Z2290 37),Z3953,(R u1 Z821 1)⟩,⟨(R u56 Z1198 56),Z2435,(R u56 Z1198 56),(R u56 Z1198 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u121 Z1277 121),(R u116 (R u115 Z2630 115) 116),(R u65 Z68 65)⟩,⟨Z482,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z3015 57),Z482⟩,⟨(R u7 Z714 7),(R u121 Z2100 121),Z3382,(R u7 Z714 7)⟩,⟨Z954,Z2341,Z4025,Z954⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z1364 u28 28) u155 155),(R u56 Z2757 56),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z526,(R u36 Z1723 36),(R u57 (R u29 Z3124 29) 57),Z526⟩,⟨Z768,Z2161,Z3524,Z768⟩,⟨Z1077,Z2366,Z1077,Z1077⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R u29 Z1469 29) u30 30) u157 157),(R (R Z2832 u39 39) u51 51),(R u1 Z392 1)⟩,⟨Z588,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z3210 u94 94) u122 122),Z588⟩,⟨Z795,Z2221,Z3757,Z795⟩,⟨(R u71 Z1158 71),Z2389,(R u71 Z1158 71),(R u71 Z1158 71)⟩⟩,⟨⟨Z454,(R u29 Z1566 29),(R u57 Z2925 57),Z454⟩,⟨(R (R Z646 u69 69) u93 93),(R u101 Z1938 101),Z3300,(R (R Z646 u69 69) u93 93)⟩,⟨(R u65 Z849 65),(R u101 Z2307 101),Z3963,(R u65 Z849 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2708 37),(R u36 Z156 36)⟩,⟨Z490,Z1641,(R u121 (R u115 Z3039 115) 121),Z490⟩,⟨(R u7 Z723 7),Z2117,Z3390,(R u7 Z723 7)⟩,⟨Z1023,Z2346,Z4042,Z1023⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1389,(R u56 Z2769 56),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z540 u67 67),(R u114 Z1757 114),(R u121 Z3142 121),(R Z540 u67 67)⟩,⟨Z773,(R Z2168 u122 122),Z3651,Z773⟩,⟨Z1121,Z2370,Z1121,Z1121⟩⟩,⟨⟨(R u65 Z422 65),Z1553,(R u56 Z2863 56),(R u65 Z422 65)⟩,⟨Z595,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z3235 u64 64) u191 191),Z595⟩,⟨Z800,Z2256,Z3854,Z800⟩,⟨(R u71 Z1167 71),(R Z2408 u39 39),(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨Z460,Z1584,(R u121 Z2937 121),Z460⟩,⟨Z656,(R u56 Z2025 56),Z3317,Z656⟩,⟨Z869,(R u101 Z2316 101),Z3979,Z869⟩,⟨(R u57 (R u29 Z1242 29) 57),Z2483,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u57 Z1251 57),(R (R (R Z2511 u33 33) u50 50) u51 51),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z473,Z1597,(R (R u121 (R Z2945 u113 113) 121) u122 122),Z473⟩,⟨(R Z701 u94 94),(R (R (R Z2060 u100 100) u103 103) u120 120),Z3324,(R Z701 u94 94)⟩,⟨(R u114 Z899 114),Z2329,(R (R Z3990 u20 20) u84 84),(R u114 Z899 114)⟩⟩,⟨⟨Z247,(R (R Z1336 u94 94) u122 122),(R u101 Z2729 101),Z247⟩,⟨Z500,(R Z1653 u94 94),(R u57 Z3110 57),Z500⟩,⟨(R u71 Z742 71),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3449,(R u71 Z742 71)⟩,⟨Z1050,Z2353,Z4072,Z1050⟩⟩,⟨⟨(R u71 Z362 71),Z1421,(R u114 Z2796 114),(R u71 Z362 71)⟩,⟨Z557,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z557⟩,⟨Z778,Z2198,Z3668,Z778⟩,⟨(R u7 Z1132 7),Z2375,(R u7 Z1132 7),(R u7 Z1132 7)⟩⟩,⟨⟨Z436,Z1558,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z436⟩,⟨(R u29 Z602 29),(R u37 Z1913 37),Z3259,(R u29 Z602 29)⟩,⟨Z811,(R u37 Z2278 37),Z3943,Z811⟩,⟨(R u56 Z1191 56),Z2420,(R u56 Z1191 56),(R u56 Z1191 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z1270 121),(R (R u114 (R Z2592 u113 113) 114) u122 122),(R u1 Z45 1)⟩,⟨Z479,Z1614,(R u60 (R u57 Z3003 57) 60),Z479⟩,⟨(R u7 Z707 7),(R u57 Z2074 57),Z3352,(R u7 Z707 7)⟩,⟨(R u114 Z910 114),Z2336,(R (R Z3998 u20 20) u84 84),(R u114 Z910 114)⟩⟩,⟨⟨Z293,(R (R Z1340 u94 94) u122 122),(R Z2748 u113 113),Z293⟩,⟨Z522,Z1657,(R u57 Z3117 57),Z522⟩,⟨Z761,Z2150,Z3500,Z761⟩,⟨(R (R Z1073 u69 69) u93 93),Z2361,Z4138,(R (R Z1073 u69 69) u93 93)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1442 u84 84) u124 124),Z2806,(R u71 Z368 71)⟩,⟨Z580,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R (R Z3206 u94 94) u122 122),Z580⟩,⟨Z787,Z2218,Z3752,Z787⟩,⟨(R u7 Z1145 7),Z2383,(R u7 Z1145 7),(R u7 Z1145 7)⟩⟩,⟨⟨Z450,Z1563,(R u57 Z2921 57),Z450⟩,⟨Z626,(R u101 Z1935 101),Z3263,Z626⟩,⟨(R u1 Z823 1),(R u37 Z2291 37),Z3958,(R u1 Z823 1)⟩,⟨(R u56 Z1202 56),Z2450,(R u56 Z1202 56),(R u56 Z1202 56)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1288,(R u115 Z2639 115),(R u65 Z69 65)⟩,⟨Z483,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 (R u115 Z3036 115) 121),Z483⟩,⟨(R u7 Z716 7),(R u121 Z2102 121),Z3384,(R u7 Z716 7)⟩,⟨(R u115 Z958 115),Z2342,Z4026,(R u115 Z958 115)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1365 u28 28) u155 155),Z2762,(R u71 Z320 71)⟩,⟨Z529,(R u36 Z1727 36),(R u121 Z3132 121),Z529⟩,⟨Z770,(R Z2164 u122 122),Z3613,Z770⟩,⟨Z1083,Z2367,Z1083,Z1083⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R u29 Z1470 29) u30 30) u157 157),(R u115 Z2843 115),(R u1 Z398 1)⟩,⟨Z591,(R u101 Z1891 101),Z3211,Z591⟩,⟨Z796,Z2222,Z3774,Z796⟩,⟨(R u71 Z1161 71),Z2392,(R u71 Z1161 71),(R u71 Z1161 71)⟩⟩,⟨⟨Z455,(R u29 Z1568 29),(R u57 Z2928 57),Z455⟩,⟨(R (R Z651 u69 69) u93 93),(R u101 Z1939 101),Z3306,(R (R Z651 u69 69) u93 93)⟩,⟨(R u65 Z854 65),(R u101 Z2310 101),Z3965,(R u65 Z854 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R (R Z1313 u30 30) u58 58) u154 154),(R u37 Z2710 37),(R u36 Z159 36)⟩,⟨Z493,Z1642,(R u121 (R u115 Z3040 115) 121),Z493⟩,⟨(R u7 Z725 7),Z2124,Z3424,(R u7 Z725 7)⟩,⟨(R u29 Z1025 29),Z2347,Z4043,(R u29 Z1025 29)⟩⟩,⟨⟨Z334,Z1390,Z2773,Z334⟩,⟨(R Z541 u67 67),(R u114 Z1758 114),(R u121 Z3143 121),(R Z541 u67 67)⟩,⟨Z774,(R Z2169 u122 122),Z3661,Z774⟩,⟨(R Z1123 u94 94),Z2371,(R Z1123 u94 94),(R Z1123 u94 94)⟩⟩,⟨⟨(R u65 Z424 65),(R u29 Z1554 29),(R u56 Z2875 56),(R u65 Z424 65)⟩,⟨Z596,Z1905,(R (R Z3236 u64 64) u191 191),Z596⟩,⟨Z801,Z2262,Z3866,Z801⟩,⟨(R u71 Z1169 71),Z2409,(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨Z467,Z1585,(R u121 Z2938 121),Z467⟩,⟨(R (R Z675 u30 30) u142 142),(R u56 (R u36 Z2028 36) 56),Z3318,(R (R Z675 u30 30) u142 142)⟩,⟨Z881,(R u101 Z2317 101),(R (R Z3980 u20 20) u84 84),Z881⟩,⟨(R u57 Z1244 57),Z2484,(R u57 Z1244 57),(R u57 Z1244 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2369142 ok2369142)
