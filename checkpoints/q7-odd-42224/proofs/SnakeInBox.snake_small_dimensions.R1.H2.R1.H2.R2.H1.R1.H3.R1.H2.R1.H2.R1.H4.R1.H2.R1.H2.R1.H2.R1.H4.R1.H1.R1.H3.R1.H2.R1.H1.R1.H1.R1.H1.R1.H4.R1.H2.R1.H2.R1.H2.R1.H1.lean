import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2296215 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 15033172035) (lf 548869) (lf 548869)) (lf 8560118009301034123400) (lf 51132995510293) (lf 3457321)) (node (lf 82209907429036952849055752) (lf 106114751766697) (lf 139103053766869) (lf 3539285)) (node (lf 7969714099905612644488) (lf 1423169371576303644) (lf 128108541313192) (lf 10470088732)) (node (lf 123705863938201) (lf 12101424440460528091144) (lf 140203706269886) (lf 105564391079976))) (node (node (node (lf 581639) (lf 14362001487) (lf 581639) (lf 581639)) (lf 1417261) (lf 1540278906820018198) (lf 3522869)) (node (lf 46731190509587) (lf 3557072917) (lf 69825498701855) (lf 3408225)) (node (lf 85837127537679366701088780) (lf 96114251527134608856825886) (lf 7315497005) (lf 14228185172)) (node (lf 29139809902627) (lf 1794253) (lf 3219847) (lf 109962706092076))) (node (node (node (lf 79791760605864921497911300) (lf 16913170516) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288719399) (lf 123709622493385) (lf 3211583)) (node (lf 116558702772373) (lf 101716973658265) (lf 1585320401457348640) (lf 3506535)) (node (lf 6375596059) (lf 12953526433) (lf 7449976913) (lf 102264782405656)) (node (lf 99517413499043) (lf 14832738501) (lf 3227913) (lf 116560312827956))) (node (node (node (lf 385041) (lf 17047715966) (lf 385041) (lf 385041)) (lf 26941189365801) (lf 6241869851) (lf 3457353)) (node (lf 1253401) (lf 104466155389082) (lf 195720318058532) (lf 3539315)) (node (lf 35736342749209) (lf 13691846853) (lf 136904768684216) (lf 102265050841116)) (node (lf 22542605918217) (lf 6510223437) (lf 3490073) (lf 16912957498)))) (node (node (node (node (lf 1335431) (lf 17046683715) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 12544200348022960848916) (lf 3244331)) (node (lf 11879456905) (lf 864788446912512144) (lf 123709890928797) (lf 3473751)) (node (lf 7969822190145161560200) (lf 69823350956091) (lf 7449960491) (lf 11543830572)) (node (lf 1335331) (lf 128106595147973) (lf 17114800353) (lf 13892911144))) (node (node (node (lf 1630343) (lf 15435874383) (lf 1630343) (lf 1630343)) (lf 90673421184014633310388236) (lf 122060287959190) (lf 3473719)) (node (lf 46731190542357) (lf 12349513876) (lf 105784551419033653416149022) (lf 3514795)) (node (lf 121506840682645) (lf 140200551866543) (lf 130307833036972) (lf 15033491552)) (node (lf 29140078370853) (lf 1925339) (lf 3285391) (lf 117659287601196))) (node (node (node (lf 900803498022609030) (lf 16644751446) (lf 900803498022609030) (lf 900803498022609030)) (lf 7449468967) (lf 119311307448473) (lf 3440961)) (node (lf 17044108140563) (lf 136902151184553) (lf 15101321425) (lf 3506539)) (node (lf 86441664369572614550798358) (lf 680003) (lf 202317522370640) (lf 10201194520)) (node (lf 2751782947) (lf 15906480269) (lf 3260687) (lf 16644472884))) (node (node (lf 1433745) (lf 4362477615) (lf 14832853147) (lf 3195211)) (node (lf 18143619751945) (lf 4362559533) (lf 196819964190758) (lf 3219847)) (node (lf 35736342732825) (lf 98530627489893313900199942) (lf 16980484317) (lf 10469629980)) (node (lf 1333091880732508196) (lf 5436416017) (lf 3277083) (lf 12885549120)))) (node (node (node (node (lf 4630585349) (lf 117661166649416) (lf 4630585349) (lf 4630585349)) (lf 10994736874783114616866) (lf 120960776315028) (lf 3359023)) (node (lf 14027202705) (lf 3557187603) (lf 139103053717661) (lf 3178845)) (node (lf 102815008792731) (lf 69823350956063) (lf 15906726059) (lf 12483354682)) (node (lf 11208532131) (lf 8560262142083443769540) (lf 16980385985) (lf 126455112319016))) (node (node (node (lf 40133852209157) (lf 2064463) (lf 40133852209157) (lf 40133852209157)) (lf 130304007577741) (lf 123709622509781) (lf 3391803)) (node (lf 46731190509573) (lf 4228177943) (lf 122610245099679) (lf 3424613)) (node (lf 990879889489084556) (lf 1144019321196232862) (lf 8523735143) (lf 2031751)) (node (lf 3557105701) (lf 6241787981) (lf 3416479) (lf 16912842796))) (node (node (node (lf 24740152582149) (lf 16644833376) (lf 24740152582149) (lf 24740152582149)) (lf 12819243183) (lf 136903761928345) (lf 3547567)) (node (lf 47830836387863) (lf 1116998273120764072) (lf 1925283) (lf 3441009)) (node (lf 12819095707) (lf 5704851525) (lf 202317387923504) (lf 123155503644696)) (node (lf 6912532515) (lf 909391) (lf 3457297) (lf 12482797626))) (node (node (lf 1695919) (lf 3288702993) (lf 53332555817045) (lf 3440973)) (node (lf 1261025489527668744) (lf 3959791645) (lf 128108608413863) (lf 3408255)) (node (lf 35736342700049) (lf 963883583378350214) (lf 69827243663423) (lf 123155772080156)) (node (lf 1333091880732491784) (lf 5839167571) (lf 3178785) (lf 123158187999296)))) (node (node (node (node (lf 78582687194285503361908741) (lf 16913072200) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 129204227498147) (lf 47834326425623) (lf 3391797)) (node (lf 82814444134824463330082835) (lf 3959840803) (lf 69825498701915) (lf 3277151)) (node (lf 1286173) (lf 69823216705583) (lf 893035) (lf 13422362631)) (node (lf 1368227) (lf 8560262142083443769480) (lf 139654889996480) (lf 98967589650476))) (node (node (node (lf 40134926016521) (lf 117661971955796) (lf 40134926016521) (lf 40134926016521)) (lf 8707655931444491223180) (lf 136904298930391) (lf 3244349)) (node (lf 117108525703317) (lf 170428463366166) (lf 53332690051153) (lf 3359079)) (node (lf 2214846487) (lf 1441187619047604256) (lf 69826438324271) (lf 85772107743256)) (node (lf 3557072901) (lf 7315496973) (lf 3514795) (lf 12080144436))) (node (node (node (lf 112711552966797) (lf 16913317990) (lf 112711552966797) (lf 112711552966797)) (lf 16040452263) (lf 9150593986187708924056) (lf 3342663)) (node (lf 84023517438318590189256710) (lf 94905178124557991190806554) (lf 23891640356) (lf 3539313)) (node (lf 14966841503) (lf 46734412128261) (lf 203417839091762) (lf 139648178307096)) (node (lf 783718705347707014) (lf 1958095) (lf 3375385) (lf 117660227125306))) (node (node (lf 3288473609) (lf 4362477585) (lf 53332555702301) (lf 3391829)) (node (lf 101715094446217) (lf 3557138461) (lf 128108608430249) (lf 3539327)) (node (lf 87045020344130017658339344) (lf 44535120453701) (lf 1720444884831944766) (lf 139648446742556)) (node (lf 6789194545579406164104) (lf 1744981) (lf 3309863) (lf 139650862661696))))) (node (node (node (node (node (lf 548883) (lf 15435874371) (lf 548883) (lf 548883)) (lf 8560118009301034107016) (lf 1531274456545771588) (lf 3506473)) (node (lf 9731940489) (lf 97318390276241) (lf 121510733455517) (lf 3359063)) (node (lf 7969822190145161576596) (lf 1423172670111186972) (lf 1925227) (lf 11274616839)) (node (lf 106113677893777) (lf 1477220814650114056) (lf 17114833145) (lf 11274838056))) (node (node (node (lf 1122439) (lf 14362992726) (lf 1122439) (lf 1122439)) (lf 3288703019) (lf 1540282755446259734) (lf 3359031)) (node (lf 46732801122323) (lf 1387137825643986964) (lf 69825364451415) (lf 3440993)) (node (lf 88521223397525) (lf 106115691405487) (lf 139104127639725) (lf 14362001415)) (node (lf 2751766563) (lf 1925325) (lf 3227907) (lf 11543371820))) (node (node (node (lf 92919001391241) (lf 139652204838996) (lf 92919001391241) (lf 92919001391241)) (lf 4228259887) (lf 136904298930389) (lf 3350935)) (node (lf 116560313385109) (lf 136901614280873) (lf 12986944728738600452128) (lf 3539303)) (node (lf 4228112407) (lf 869299194036617376) (lf 7449976881) (lf 105563317338136)) (node (lf 99517413531813) (lf 15906480325) (lf 3162383) (lf 117659824472116))) (node (node (lf 647185) (lf 3288719405) (lf 6376087579) (lf 3490121)) (node (lf 18143619768341) (lf 12550750362) (lf 1892455) (lf 3252619)) (node (lf 53328528793625) (lf 14228750533) (lf 8523833451) (lf 105563585773596)) (node (lf 26940786663433) (lf 5436448785) (lf 3522841) (lf 139650460008506)))) (node (node (node (node (lf 1327238) (lf 13422420040) (lf 1327238) (lf 1327238)) (lf 58827831894059) (lf 1531274456545656852) (lf 3260715)) (node (lf 14026940553) (lf 434227) (lf 139103322218653) (lf 3490135)) (node (lf 1269787) (lf 4362592287) (lf 13355992209000642732074) (lf 12080021511)) (node (lf 2617548835) (lf 128107668906183) (lf 17114800321) (lf 116559507521576))) (node (node (node (lf 1122313) (lf 15436734566) (lf 1122313) (lf 1122313)) (lf 95119232770189) (lf 118761685827734) (lf 3506487)) (node (lf 29138736029701) (lf 101167217803412) (lf 123710025195735) (lf 3539297)) (node (lf 121506572181645) (lf 140200551866527) (lf 1957999) (lf 15435874311)) (node (lf 24741763391493) (lf 128657491869900) (lf 3293443) (lf 123156845821996))) (node (node (node (lf 900812294115631238) (lf 16913186902) (lf 900812294115631238) (lf 900812294115631238)) (lf 7449600047) (lf 136903762026649) (lf 3473729)) (node (lf 1677910035) (lf 136902151184537) (lf 8302034753247350751392) (lf 3285391)) (node (lf 12819112095) (lf 1613893) (lf 202317522370608) (lf 13892780056)) (node (lf 3154452519) (lf 663631) (lf 3293455) (lf 16912908340))) (node (node (lf 1695889) (lf 35737416605737) (lf 14967070875) (lf 3244363)) (node (lf 1261025489527685140) (lf 4362559517) (lf 196819494158374) (lf 3416479)) (node (lf 53328528777241) (lf 98531217785703672605851654) (lf 16980476124) (lf 13892812828)) (node (lf 10920688686960707141640) (lf 6510223377) (lf 3391773) (lf 13893107776)))) (node (node (node (node (lf 2483134469) (lf 123158724870216) (lf 2483134469) (lf 2483134469)) (lf 96218878664867) (lf 118761551593620) (lf 3178801)) (node (lf 7674638256168252833928) (lf 483379) (lf 139103053652125) (lf 3195229)) (node (lf 120409073885339) (lf 4228341807) (lf 16040943787) (lf 12885426183)) (node (lf 11476967587) (lf 7969930299079227113608) (lf 16711950529) (lf 16644374568))) (node (node (node (lf 40134925950981) (lf 2064591) (lf 40134925950981) (lf 40134925950981)) (lf 130303739076749) (lf 119311441764553) (lf 3506491)) (node (lf 46732801187861) (lf 170428463464486) (lf 8265145767599913156766) (lf 3457381)) (node (lf 990878240020267148) (lf 1581121) (lf 7449927727) (lf 2064391)) (node (lf 2751766533) (lf 6241755205) (lf 3424517) (lf 139649520484396))) (node (node (node (lf 42334217707533) (lf 16913268832) (lf 42334217707533) (lf 42334217707533)) (lf 11745452199) (lf 9150593986187843240136) (lf 3178821)) (node (lf 5838675991) (lf 1116998273120665752) (lf 15705358498) (lf 3457393)) (node (lf 14966579355) (lf 46734143692805) (lf 1007699) (lf 126454038577176)) (node (lf 6912598055) (lf 1712335) (lf 3490065) (lf 109963645616186))) (node (node (lf 927837191354318982) (lf 35737416572945) (lf 53332555816989) (lf 3178833)) (node (lf 101715094462613) (lf 4362510381) (lf 1071984270166769830) (lf 3441023)) (node (lf 53328528744465) (lf 1035941177416278150) (lf 69826438225983) (lf 126454307012636)) (node (lf 101716168335497) (lf 6107603027) (lf 3309861) (lf 126456722931776)))) (node (node (node (node (lf 73735) (lf 139651399532616) (lf 73735) (lf 73735)) (lf 129205167038635) (lf 52232641372183) (lf 3424565)) (node (lf 1220629) (lf 3959840787) (lf 53332690034719) (lf 3318163)) (node (lf 2214830101) (lf 69823216705567) (lf 7315742765) (lf 13422878792)) (node (lf 1400995) (lf 8560262142083443753096) (lf 139654621561024) (lf 102266124582956))) (node (node (node (lf 40134926082057) (lf 123159530176596) (lf 40134926082057) (lf 40134926082057)) (lf 1062944631225090188) (lf 136903762043081) (lf 3277117)) (node (lf 117110136316053) (lf 106115288703145) (lf 53332690051105) (lf 3408231)) (node (lf 4228128799) (lf 12953575609) (lf 69826438291503) (lf 92369177608216)) (node (lf 88253503491431971867082756) (lf 100344827939109294114897932) (lf 3547567) (lf 109963242962996))) (node (node (node (lf 112160656195725) (lf 139653412798566) (lf 112160656195725) (lf 112160656195725)) (lf 16040583343) (lf 1794139) (lf 3375433)) (node (lf 118208171548823) (lf 104466155389082) (lf 195720318058532) (lf 3359091)) (node (lf 1318945) (lf 5704818693) (lf 16712016089) (lf 92369446043676)) (node (lf 1035923583015338118) (lf 1712209) (lf 3408153) (lf 123157785346106))) (node (node (lf 5435957257) (lf 91880723694654925561987088) (lf 12839366271999406604316) (lf 3424597)) (node (lf 119309428007061) (lf 1423172670513905708) (lf 136904835670185) (lf 10200743943)) (node (lf 106113677910169) (lf 40136939708425) (lf 1720444884026638398) (lf 94569274638376)) (node (lf 8560118009301034123428) (lf 51132995625029) (lf 3375401) (lf 13422362691))))) (node (node (node (node (node (lf 548899) (lf 2031683) (lf 548899) (lf 548899)) (lf 1400875) (lf 1531274456545771540) (lf 3522857)) (node (lf 11879456909) (lf 106114751766673) (lf 139103053766813) (lf 3408215)) (node (lf 7969822186296669536392) (lf 1564735) (lf 7449976939) (lf 11275395112)) (node (lf 106113677861009) (lf 1477224663142154248) (lf 17114833121) (lf 109962437656616))) (node (node (node (lf 1237127) (lf 15033172047) (lf 1237127) (lf 1237127)) (lf 3288703013) (lf 122060287959238) (lf 3408183)) (node (lf 15944596496389) (lf 101167217803412) (lf 69825364451359) (lf 3473761)) (node (lf 121506572230805) (lf 106115691405471) (lf 139104127393965) (lf 14362402902)) (node (lf 3020202019) (lf 1794255) (lf 3252619) (lf 13892943916))) (node (node (node (lf 110512261243017) (lf 123159664394326) (lf 110512261243017) (lf 110512261243017)) (lf 7449485359) (lf 123709622493337) (lf 3375425)) (node (lf 116560313417877) (lf 136901614280857) (lf 1585320401457250336) (lf 3359083)) (node (lf 6375596055) (lf 565315) (lf 7449747505) (lf 10201096216)) (node (lf 94569275629730) (lf 13758931085) (lf 3211535) (lf 123157382692916))) (node (node (lf 9961593105864873607174) (lf 35737416622121) (lf 104576584825608357357961242) (lf 3539273)) (node (lf 13745439023113) (lf 104466155389082) (lf 61029808136231) (lf 3449251)) (node (lf 53330676293663) (lf 1630279) (lf 8523833435) (lf 10469531676)) (node (lf 26940786647049) (lf 6510223433) (lf 3195163) (lf 12885450816)))) (node (node (node (node (lf 1409359877) (lf 13893173320) (lf 1409359877) (lf 1409359877)) (lf 58827831861283) (lf 120960776315076) (lf 3309867)) (node (lf 11879587985) (lf 3959857203) (lf 139103053717709) (lf 3539287)) (node (lf 10404224882845128286226) (lf 8523358271) (lf 16040960235) (lf 12080701492)) (node (lf 2885984291) (lf 119310502125705) (lf 16980582625) (lf 117659019165736))) (node (node (node (lf 22541129293829) (lf 2031695) (lf 22541129293829) (lf 22541129293829)) (lf 130303739125901) (lf 999917878962077846) (lf 3522871)) (node (lf 46730922074117) (lf 12148048020) (lf 123710025195679) (lf 3375461)) (node (lf 720662262378037388) (lf 864796144299262110) (lf 7449960551) (lf 15436144742)) (node (lf 3020234789) (lf 1679437) (lf 3326211) (lf 126455380754476))) (node (node (node (lf 1155085) (lf 139652339056726) (lf 1155085) (lf 1155085)) (lf 91277957943850287122169894) (lf 136904298930377) (lf 3506497)) (node (lf 47830433718291) (lf 136901614182553) (lf 1925351) (lf 3375473)) (node (lf 14966595743) (lf 46734412161093) (lf 1657385143260282928) (lf 116558433779736)) (node (lf 56628003282983) (lf 647239) (lf 3326223) (lf 139650057355316))) (node (node (lf 1433759) (lf 3288703017) (lf 122060556427418) (lf 3260747)) (node (lf 1261021641035644936) (lf 3959857197) (lf 1612349146650951718) (lf 3359103)) (node (lf 53328528777233) (lf 98531217821735768159698950) (lf 2089087) (lf 116558702215196)) (node (lf 1333088032240467976) (lf 101553310987325458780586000) (lf 3359007) (lf 116561118134336)))) (node (node (node (node (lf 2483200005) (lf 126457259802696) (lf 2483200005) (lf 2483200005)) (lf 102816082665643) (lf 120960574849172) (lf 3244337)) (node (lf 1812111379) (lf 417827) (lf 1826911) (lf 3277149)) (node (lf 120409073901723) (lf 4228341791) (lf 1925291) (lf 12886007872)) (node (lf 1351843) (lf 8560226109437932765320) (lf 139654890193120) (lf 16912810024))) (node (node (node (lf 22541666230281) (lf 17046683727) (lf 22541666230281) (lf 22541666230281)) (lf 792728653582860428) (lf 136903762043093) (lf 3522875)) (node (lf 46732801122309) (lf 170428463464470) (lf 9371954918371161129118) (lf 3506533)) (node (lf 990879889489035404) (lf 4362592289) (lf 8523735087) (lf 2064519)) (node (lf 3557138469) (lf 7315497029) (lf 3449251) (lf 102266661453876))) (node (node (node (lf 42334217674757) (lf 139653010145376) (lf 42334217674757) (lf 42334217674757)) (lf 16040452267) (lf 9150593986187843240088) (lf 3211591)) (node (lf 5838659603) (lf 1531963) (lf 7315431461) (lf 3482023)) (node (lf 12819095703) (lf 4899512325) (lf 1007667) (lf 16644243480)) (node (lf 88859811084653856798556166) (lf 1695943) (lf 3490067) (lf 12482895930))) (node (node (lf 1187857) (lf 4362477609) (lf 53332555767885) (lf 3277139)) (node (lf 101715094462601) (lf 4362510365) (lf 136904835915977) (lf 3473791)) (node (lf 53330676293657) (lf 1035945575865442438) (lf 1720444884832075870) (lf 16644276252)) (node (lf 101716168319113) (lf 5704933395) (lf 3211559) (lf 16644571200)))) (node (node (node (node (lf 188423) (lf 14227767375) (lf 188423) (lf 188423)) (lf 102816082649251) (lf 1540282755446358086) (lf 3473717)) (node (lf 29138736029715) (lf 1482805) (lf 69825498701911) (lf 3342687)) (node (lf 2214830093) (lf 8523341871) (lf 893005) (lf 1695879)) (node (lf 1351717) (lf 12175328519692063703106) (lf 3187075) (lf 105564659515436))) (node (node (node (lf 79790579942186610048679940) (lf 126458065109076) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1062946280693858444) (lf 119311441666201) (lf 3309885)) (node (lf 117110136348821) (lf 106115288703129) (lf 53332689952801) (lf 3424615)) (node (lf 6375612447) (lf 12953575601) (lf 1076488969238724782) (lf 94568200896536)) (node (lf 95119098552483) (lf 14027432133) (lf 3178761) (lf 12080242740))) (node (node (node (lf 112161729937549) (lf 2064632) (lf 112161729937549) (lf 112161729937549)) (lf 8781505959783715651750) (lf 6376104027) (lf 3408201)) (node (lf 86871620378758) (lf 12752216234) (lf 23891312676) (lf 3391859)) (node (lf 18144022470681) (lf 97926090784102505085681668) (lf 16712016057) (lf 94568469331996)) (node (lf 1384489) (lf 53331750395977) (lf 3424537) (lf 126456320278586))) (node (node (lf 5436088337) (lf 97318524526761) (lf 12839352759550854397980) (lf 3473749)) (node (lf 119309428072601) (lf 1423172670513905692) (lf 136355080093896) (lf 10201653272)) (node (lf 88521223381137) (lf 44535120453641) (lf 17114718399) (lf 98967321215016)) (node (lf 8560081976655523119240) (lf 51132995624981) (lf 3408169) (lf 14227767363))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 2064451) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 32438613270563) (lf 1531270608053633044) (lf 3195179)) (node (lf 10805715081) (lf 106114751733905) (lf 139103322218709) (lf 3424599)) (node (lf 7969822190145161576584) (lf 4362592315) (lf 7315742763) (lf 11543085063)) (node (lf 8265006124671624741008) (lf 1477224663142137864) (lf 17114833089) (lf 11274936360))) (node (node (node (lf 1368199) (lf 15034081376) (lf 1368199) (lf 1368199)) (lf 59926403915789) (lf 999917878962077846) (lf 3424567)) (node (lf 29139004497941) (lf 12349513892) (lf 69825364418591) (lf 3490145)) (node (lf 88521223348365) (lf 140200686117051) (lf 138554371817676) (lf 15033171975)) (node (lf 3557072931) (lf 1925327) (lf 3260675) (lf 116559775957036))) (node (node (node (lf 756688309946753158) (lf 126458199326806) (lf 756688309946753158) (lf 756688309946753158)) (lf 4228243495) (lf 136903762026697) (lf 3408193)) (node (lf 1237015) (lf 106115288604825) (lf 1585320401323032608) (lf 3391851)) (node (lf 6375858207) (lf 581699) (lf 7315529777) (lf 109961363914776)) (node (lf 1368103) (lf 15906611405) (lf 3244303) (lf 126455917625396))) (node (node (lf 1302673) (lf 3288719401) (lf 14967087323) (lf 3162443)) (node (lf 18143619768329) (lf 4362559541) (lf 196819964190790) (lf 3187075)) (node (lf 18143888220177) (lf 56630687899719) (lf 8523833403) (lf 109961632350236)) (node (lf 10920688686960707141640) (lf 53331750363153) (lf 3244315) (lf 109964048269376)))) (node (node (node (node (lf 2483101701) (lf 116561655005256) (lf 2483101701) (lf 2483101701)) (lf 10994520702001000833058) (lf 990910679573102740) (lf 3522861)) (node (lf 14027071633) (lf 3557187619) (lf 121510330736797) (lf 3359067)) (node (lf 10404368998033204142098) (lf 69823350956079) (lf 1941739) (lf 12482723847)) (node (lf 2886000675) (lf 128107668971721) (lf 16980582593) (lf 123156577386536))) (node (node (node (lf 22541666164741) (lf 2031823) (lf 22541666164741) (lf 22541666164741)) (lf 130304007577765) (lf 122060220711062) (lf 3359035)) (node (lf 46732801155093) (lf 3422871575) (lf 140202699612375) (lf 3391845)) (node (lf 990879889489084564) (lf 1144019871287591070) (lf 8523735147) (lf 2031623)) (node (lf 29139809902597) (lf 5436448837) (lf 3350935) (lf 16644407340))) (node (node (node (lf 15944059559941) (lf 126458870415456) (lf 15944059559941) (lf 15944059559941)) (lf 11879702699) (lf 136904298930329) (lf 3522881)) (node (lf 2080579607) (lf 864792845361676440) (lf 1892515) (lf 3408241)) (node (lf 10671579287) (lf 5167980613) (lf 202317522141232) (lf 117657945423896)) (node (lf 6912548903) (lf 778319) (lf 3375377) (lf 105565599039546))) (node (node (lf 1695903) (lf 4362477613) (lf 1810525) (lf 3342667)) (node (lf 1261025489527685128) (lf 3959857181) (lf 131407277777095) (lf 3383707)) (node (lf 53330676293661) (lf 127008023060679) (lf 69827243663455) (lf 117658213859356)) (node (lf 1333091880732508168) (lf 1008921229322190992) (lf 3522847) (lf 117660629778496)))) (node (node (node (node (lf 4630814725) (lf 16644636744) (lf 4630814725) (lf 4630814725)) (lf 102815948431523) (lf 1761367) (lf 3375413)) (node (lf 1812127763) (lf 417811) (lf 53332690034775) (lf 3211615)) (node (lf 119857371906203) (lf 8523341883) (lf 1941613) (lf 1105987)) (node (lf 11476983971) (lf 8560262138234951729288) (lf 139654890193088) (lf 139649252048936))) (node (node (node (lf 40133852274697) (lf 17047347326) (lf 40133852274697) (lf 40133852274697)) (lf 1062946280693907620) (lf 119311441764505) (lf 3195197)) (node (lf 99516339658901) (lf 170427658059798) (lf 1843297) (lf 3539301)) (node (lf 1302559) (lf 4362477601) (lf 69826438324327) (lf 17046757502)) (node (lf 3020201989) (lf 7315628109) (lf 3482023) (lf 105565196386356))) (node (node (node (lf 95118293082253) (lf 16644882534) (lf 95118293082253) (lf 95118293082253)) (lf 12819226791) (lf 9150593986187843141784) (lf 3227975)) (node (lf 5838725143) (lf 4228341803) (lf 23891640388) (lf 3506545)) (node (lf 14966579351) (lf 5704884293) (lf 679987) (lf 16912678936)) (node (lf 127004935774371) (lf 1827023) (lf 3277079) (lf 116560715481146))) (node (node (lf 2214731785) (lf 3288670225) (lf 53332555767837) (lf 3375445)) (node (lf 119309428007063) (lf 4362444829) (lf 136904835915945) (lf 3506559)) (node (lf 53330676293649) (lf 1646665) (lf 1720444884832075838) (lf 16912711708)) (node (lf 128105521160357) (lf 102157552558725185994768402) (lf 3227943) (lf 16913006656)))) (node (node (node (node (lf 319495) (lf 14228774996) (lf 319495) (lf 319495)) (lf 1053937981860438178) (lf 1540282755446358038) (lf 3506485)) (node (lf 46730922074131) (lf 3557187621) (lf 53332690001951) (lf 3375457)) (node (lf 6241361941) (lf 8523341855) (lf 892973) (lf 14227767303)) (node (lf 24741763391523) (lf 1695949) (lf 3195139) (lf 11543273516))) (node (node (node (lf 79791760533807327459983364) (lf 16644735060) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1433647) (lf 136903762043033) (lf 3326269)) (node (lf 98966516727957) (lf 136902151184565) (lf 1585320401457348688) (lf 3457383)) (node (lf 2080595991) (lf 12953575585) (lf 1144045712696787118) (lf 98966247473176)) (node (lf 99517145063587) (lf 15906513101) (lf 3211529) (lf 13893009460))) (node (node (node (lf 139271) (lf 17047683198) (lf 139271) (lf 139271)) (lf 1450033) (lf 6241869907) (lf 3424585)) (node (lf 117658348609670) (lf 12752216218) (lf 195720318058532) (lf 3424627)) (node (lf 53328528793629) (lf 117111747322053) (lf 16711884985) (lf 98966515908636)) (node (lf 26940786663461) (lf 5436448841) (lf 3473689) (lf 16644522042))) (node (node (lf 5436219409) (lf 106114751783085) (lf 123709890978005) (lf 3490133)) (node (lf 6789122479188201341064) (lf 1423172670513840156) (lf 136355080093864) (lf 10469212167)) (node (lf 106113677893785) (lf 1477224663142154308) (lf 17114587327) (lf 102265856147496)) (node (lf 8560118005452542083208) (lf 46734814781461) (lf 3424553) (lf 14362001475))))))
set_option maxRecDepth 524288 in
private def p2296215 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10aa33cc6eb0cf221c2508c03902f117c625f83790839040604d810082f301940bc85c30dce17c243dc6ef10f5283e29884e8885b0dbc21646538b3a194a2e4c6cb0b9128360e38a0b8a5613ca504c28b130d281e3ed87e3093a1f6245cc6ef11711806151860103d10ffe1ff84dc940b0fc42024a0387b20f54279472d8e5a002a500c34b0721024e021809293ff06d426c49fd8aa6100a4fdc3f1084127e61f2855093ef031c21449f5818e27ce24a842893e306f410b823493df090415949ed8482152a4f5c0d301d927a602282008b831b8c2e049e788a213ec022839a93cb0dfc20e86830cb51a1e069816b083e13042dac5b50d0d19be337839c93c706c40f849e1930626964d284d893bf0a2c15b49dd85e61eca4edc43308212766240846c871b10a41c6842e93af026c07849d58d46131a359c3f106a2101c35984d693a7114427d8045072d27061cc84f3005627024e8c5530809273e06780cb110d27360d8891e93970d4426b49c98546155c20249c7818e245e24a842e8c03245c30049c5887610a24e1c6b109ad27060e381ee937f034c15a42db82220b6a4dec28504fe01ca309c27b0c2601922eec5dd0dca1a8c4d445e38dca17722ddc5bb0bc517162e280649377186432e49b986ce139a4dbc0bd055126d602c823a9367147c2d8c5b10c8d16de2db86009363019433986e70b851abe28f85b18b621aba2ffc6e50bfd178646684c68b7317840f785b90c0526be2c68854935b07c4444c339111217fa4d5c3e502ea0e1c19c88890cbd26a61f284c68cd719ac1ce48fb91f626624d3c6010daa177a4d2c9110bf9268e25d80ea93430d44270499f82ea03aa4cec0b3133711dc4cc490186a224024ccc3510815265e0b58995807603c24c9c0af080d19b60d581f08b530e742d4866c9323031c492431383960c4c159498f839e13aa4c6c6a90bc1262e44485dc93130f941c24987839e0aca4c2c01d003e0ada357c6af09b1260e0e781e89303073c0f6497f89021052341c6ef0d0525f6380897b899e002a4bcc7670ccf0dbc212459d8b3a199c1ce497787f6135a4bac531093a15ea4b9c27907d6154229fc2df08d6160212dc50d0a7e096c12a82dc92e314c4437496f80f201dc19c496d82a611ac25a496b87e2107a4b4c5550af1259e0d887c88cf71b9433d494f8502253a4b2c3170569258e10b82dc92c312bc236495f84ae08024aec5310a91256e28b856a92b30dbc21749578386030415646698cd20e724aac0bd1265254e17487e086570b04154432986520cac0394951862e1fe24a7c1bd03f1253608882e29297085c1714325817224ca191c3230649252624e85789143228416e494784fa01ca4a2c2c1128702dc1544941889202e408048f78e4223da43ac4fb10e924fe17982e70f35064610081910405237e46f86b8927b10a43a7467f8cfe16e449dc61f123d24e64548406926f085c11b493585e61ec2499c491082124c626883aa925f0c1416f492d85e61eba495c58f0f2924a60e082ac924f070415345eb8dd617aa062c119018924961b7842a924324841b148c18dfa2302491c4470ac124861cc839706be0fba48fc28b054524762c7881880b708d411b83c900b50c9619280728d671acc36a867c92371f2439888f6923309440a58072922f16dc30e491587a60f541cc49138d9e244637586ae921f06fc153490d89c2242e35785b10d9e154247bc87711ed24261608451120f13ec2b0490588a215821b1c399072e0ef41b145b58b6a1a8a481c2cb0ac124061f884068bcb1ba42f248ff8e2a21da47ec731001523ee26388c9919219e2386c70d001523e6384800a8c0f1ba430344ad895a11b247bc2c1054d23d633e85b70d66137a479c451089220fa478c71500151ac637286b08c171b2c30548ef8f6e23b63e5858f0f9123ae16282c10f2523a6228843d1091239e376869e91cb22342fd43c187820d82471c00b11c3065415348df8dde1b3246ec3170af1236e07586238c461bbc2ec45338a6614b446cc065073a171446bc6e90cd123561a5841291a7122420848d1890e1042467c4c1119b1934353c6a90d4d232e225856091931bac35048c78dda1b3235ec6e50d79231605d82a88c5b16ec31648c388ee05bc26046ed8dde1bb2460c877054d22fe35e86e50de522f616e88bb8336002a45cc6b909d122de0a780dc916b044c23648b3893a1302458c4910ad522be37986278dca189a456c6f311571b9434346218b761882454c8950c3d229e0ce82028db71b6c2ac48a580ca01042e186e70b79228e05e82ac9143085c00545cd8cb216be03285af0b99227e0cb81da913b18a42db86bf09d1226e202889981360aa244bc43f102122562dc867e912706b40e784d909d21ab4448c6ef0d71223e322888d8dde188a445c19509a522263728648910f001c032859f0dd217122d2c0070b4716942d1488589b21874441c6d50d65193e2dd864e91031bac33c487f81360ab243ec007073a168c371866a8c3716d430d45ad800e16bc2d6487b8c460ad230cc6eb0c31184e2e186e70c2521e60e182a690ef06fc005487585861582439c7d30fae21c61a884028b4317142d0859f0392001a437c1cf09d121b62428493075521ae0e9853309d121a606b849f0616107c2ab82b490cf0f8423c84c690cb1f7c431c2e90f5d) (q (ReplayFast.packedGroup 6 0x145c324864b0c9a178c2ff865f0c221a9c2a58a5b0aa214ac40d83db06de13d44e04a49860e0a4c4c389bf0b1a159c25482b3130a031c06781cb149229345288a6694d303c41a985df0bda0e0a533c293060e0acc0e584a9019e031c4c28567130e26fc4008825108a213c4b2827510260ce401d8a6582e2038c51985c90e020d4c34c83830cb6197437688810af2102c22e83ec949b191432586ed0c2215dc2bc8495149a12642b583d10a2e09d429784290ffe15444b98a5587c22362526c58d08522112524c83b107220f40ba827512ca0ce440786450c9200ec376865f0af2262424a8365084d1e6e003860d04211c2632f86a714b51bbe377870914921e6c3eb8741149a0c34529c5830fc52936135858d0b061f6c3f1817506721914324864d111a224437685e30cbe1a9c4b88a5b0fba1f4c21d8a5d140e25a2524ca4905d21cf2524c709060e0a4c2c6858314a61914324864d111a178c32f86a7137e293452a82e90f4229243d58a5f82ea296a526c843109a215421d817514b6206a384ca5f149a1c24174871094c706741534a5f8e7a0ba43a04a4d8b1a160c5268a5e94c325943dd4a5f8f361f5c3ed87e304d605d418683390c8a1924326888d11221bb42f1865f0d4e25c43ee8a5b0fa629744b484950cce281a52ec9bf056a1ba43ec4a5b80760f944ca8a59870e295e20084c6949b0a4c1838a530c8a192444685e3137e261c5268a55109a215442d817506de28dc04d812f116e25b42134a55860e0a4c4c389bf0952031c17487a912ca1eb2526c30714a6192c3088645111a29343d98855103615ac13583e50a2e1542529c2e90f5629460ba8a4f84ea0ce2526c307052612a44df80c7149a0ba43d44a4d8856292e1b984cf0ce9292617487a6948f067443f46878b1e160c3fc8a2f08ee1c9421d8686948b23940f44a33862e0a4c51984a89487157c520c9270d8928fe3bb82eb0fc128f6493869a94770b4c51cc92711f928de4c880ea946b02a407880eb005e00d451a8477098e102c1e58345146528d640088251467227c1594a3193ea1302516c03b131128a62c78742913f072c51446878fde0fc424e86868ddf1bbc44f8a2c945f163c2c687f0945b1ebc3d88a278b1e1e7244fc89f0fbe0bc43ba489f8e520bc444f4997932e289c06987ee945719dc34f840b098e0d2c1ed839a945307244e74a27862e0a4c4cb80f1018e1764446898712ca1fca449c5310a3e224a4eac1ad09b126ce0d689e0932f03b431184a8913f1d8c2c787768e531f3c2c787e08e4b02a42c7858d0fce1fc4390c47702d617744cb471b8bc6275238bc26d0aa11c162a885ff0da1098601d85fb0cb61c141c28387068e0f341a989cf039609840f747058392067c0f64701879a17341b646fd84de1542377c6ef0eba0ba43b046ef85d60bdc3cd46eb8a3e1542374c0c712c91b9e15f82a88dcb1e1c3c18886829f053c06f469d8b5e1a72256c281058e0d0a23fc6190c490b6e14782910b490a161e383c30829045608a847f095909fe13f828506460b6c03946e388d20b8a370c1b10eb51b7e14582b48dbb0a2c15946d5842a085c32180728da7085c47846cb835a26ca364c72900151b1e39a800a8d8b1bf400546bf8e42002a354c72500151a6e380800a8d271cdc005468f8e0a002a345c71b001519d6014800a8ce31c5c0054027804e227a1bac3d506e90dc61ea837086e70f541b946438e3a002a1b6c3cd06d90dae1e6836a86d30f341b4436d868e0db21b5c34706d50da61a383688c7f190c31f40658d360192003c69b000d169e36585a68bef1b8c2fb46578dc6195a334c6e90cd1167e374859e8ca31ba434946378dd218da2d9c6e70b65052632881488c0b1944302460f8ca2183a2eac6e50ba9006637280188cbf1b9432f45d38dd6174a2e7c6eb0b9d18c6375863081331aa404c45c78d52171a331c6a90d151986354866281031b5404046118daa1b4a2f7c6d50d7d17b636a86608ba31bbc2e844658dde1192126c6ef0499172e37785ca8ab31b842ac45d58dbe15622e9c6dd0ab1142e364850a8ba31b1428545cf8d8e142a232c68f08c90fde33a83f6877719c41dd424d8c2209320a4c5ef0291172e2f681488133175404c40818ba202022e3c5d30101170e2e7808080cb172c03245b38b8601922d5c5c700c900662d98018800f16ac00345a78b4e001a4e7c01d139d096e1ec825a914b006c452496588762492254c29312c9075600f81d487ef0d241fb43ed879e12a21aec34506b9010600d8040807f006c01f403d803600f21b6c02106d90dae010836a86d300841b440d987960fb2025c01d01b1008e011804a808f008c0234049804601221f7c3d307dd037e01280de81bb009406e489f84a6227a29ec3d90a79076601381d883b7009c0ed44b587ae12d2259c3d7096525b61eb896c916f009445b48d787e21a5e069841e8b93172403245a1839616821cec39d11ae1a5a2cfc59f000d2896063842a944715242a8852f04ee2362510c4950b01287e1a8837e8c6b194431a452787420ea4293462f8dde18ba48cc08d1231287630b86db8dde1b6a450c0a3110d179e38a88a08b47043c00385a30bcd286e24a84248d731bbc35c84e69433067426c4327864e0b7250bc3f310f9285625384a311b116862d0806494270ffc201487186ca) (ReplayFast.packedGroup 6 0x82603285c90c1a17a4108810f05b1081e057829d0526185c4b382a280a720fc3aa87f50b2221442c3885f14520bc43ba895b00a506ae24c84a111b1015601a817301e1014e13682930ace0f7c416872f100a081c44686ed09520acc2bc85770196072424c852f0032026c05680e301ca04d451985ad009a0fac337808108ea1a9426340198952032c0288a3303560062028c26d006a05cc1f580f10bbe0204029805110f9006625480cf146616bc017866f07c211d402a835900320eea103c26d0526159c1ef882d0e5e2014392809b013e02b409a812f009a042c2e186250c620b6410382090b5a169452645c3895228cc07180e507d6170a526c6290c4e1bcc2bc8499094219bc2d583e1006a05cc04047258d9a176413682930ace0f7c41688050e4a06ac0cf893d02e628cc31386f30af212f42a84a43807607c2514ca290ad528d623b816b07be176433b869f146a219c26084c70c4e126437985770a5e12841f588d894531ebc28b87f50f921644428858710be20b43978805052628ec04d88fd145222344c384cf10ad28ee49488fc94531764149856707be1c940d181b3147624f607880eb006a273a392c6ad09b1089e0238a29044e1c9449e4a35896e05ac51a493d8526163c51789510fda159c1ef8a430fce24f44df898709521fbc37487f2927b02bc3f487e50e261894313893d0c322204379816302e60a8c2bc85c5034206bc25d859f14930fd42024a43852602bc4ddc03b07ca06c41a882a313760e1a113c725044d25462c783038b061fe2113c303044d1a1e21d87e6844f0a4c2c78a2f0b061fb438987e50fd21e743fc826d0ace0f7c4a8893d137e261c25482b30fde1fcc06380cb039225943f3803b07ca1a1c4cb85b70c2202040f882270aa1265e1f286a50bbe1bd426389950aee11c423a80ad0a5e21f249ec6290c56189c2f6898d0d4e1bcc52d85790aee1f9c24a849d0a621fbc49e87f292a30a4c2b383df04da1fa43f2871302c605cc2d78951137e261c2548a330fde1c043f980c701ce06ac4b287e7131207c4302866492a309b43f487e50c52189c30886f30af215dc24c84bd0a5e19bc290855086070c0c392c58f0b062542181c2210b1e0c0c3f64687807612a40678a330e0202b452443038526163c2c187f90ace0f7c51787e90fca1c4c51d8a4306061c94054868708ee265c015802f006a28cc446862714561bcc27a85770a621fca521c2930ace0f7c3f487e50e2618e431d8657148626fc4c384a905661fbc1b687f3018e032c0e485a512ca00bc05687e7149303c42658988948718ac31386a70de615e42bb84a1093214bc2e485a907d611d42634a3b82d6058c0b98863860618dc2e243df839614d415988af0aed011e02387df05ce011c3ef8863008e1f241998a3a808f011c1ef8a3785ce1f821efc2e71485011e1ef87e10f96011c17487b093e7147c4d0492180560d8a023c04710811bbe42c8699899e1b1a284c03b04ea26aa023c047012b0bac3bb4047808e157c49386c6808f088418382930eae20cc04a89bf130e212c42c850910c21624429817504ea0ce4324864d0bc6197c3538a5b103213d41b78a37013604d402b8047124114261838293130e21644df884b1062201c399856709520acc06381cb12ca206428482750d3200ec0678567060e2992284c3070952031c2b381750a121a6619c86450dda27cc2bc450980760a4c18382b3039612a40678987137e09cc5198701015a29a2265c5ed0bbd02561838757111a191404a88610b12294442940958c4e1bcc44686450c56198c31485ed0b6e189431883070eae20c440387330ace15dc2bc8495012a214c26583db04ea14d4298852f067205840b880650b9216bc30686990cb229341f6866f07e2034c210836b00760d341c340958c4e1bcc18385670af215dc44686450c562634312863102320a4c3ab88310e6605d42508499067209cc13280650b9218342f4809505b2142410881890d8d0f7e37783df14871f5c3a0858d0b061f6c3f18175061a09d419c86450c92193444688910dda178c32f86a712e2296c3ee87d314ba25a424a8a07127b10ec33343df87be1cfc3a68a430b061d642b38307127a189c37985830eb215dc2988753099e1b1249ec2750b061d642b3858d0ea21d2437d8745060e0a4c110898709520acc3a980c70396072449e86f90dee1bd432786350cc2198c308833902ee059403285c90b5e16ac30685d70cb229241f880d5093a169420e836b14d70f940198353070d2926063874f0096259404b874705b20f9410885070aa124f62c187590b1a1d442bc8495093a24f21efc58d060e0f7c2af8a6b02ea09d419c8645111a29ac0ba830704ea0ce45248293137e192432685e30cbe1a9c52d8a6f08761f0c49386a894df1eec536c9270d1529ae3e28a67924e1b22524c7c11383249c35f43df8b06163411089c1060e1894314862b111a189c31885b70bda198c32286f314920f7c528885487bf0c1c2b385770af229441ef4095821e025406580ea87bf0f442b383070e4e200413a85350a6214bc19c816102e201942e485af0c1a1a6432c8a4d07da19bc1f880d308420dac01d834d07be0e1a526c29308c60b6410881c9031a07a2524ca51107527062c1858d060e0a4c4df89871492210c426885510b605d413a856b0672))) (q (ReplayFast.packedGroup 6 0x2d561208279139d2d4e4df8b2711ad065e0cb821e96a30a2c18682b4969f0c3419c4b4d85ea1f2a4f5c03b13d52d2e49c82a2969306c41458600968f0bd43fb4b4586d2195c3354a77836229da0e6c4e909ce07345a04b438852212a518c98d0d4e28c25a0c5cd06d12cfe05c8410967b073c4c384ed167717bc3144b3986c21032052c02f014a03c2443c5550aed033606880cd110d2cde0d6826d0a3e278259ac295052e167a599c1cf09d61b0c360862d0cc6261c2ab841c966315d4597c8c70a912cb624e85749657102c543834d11b12ca6054816913292c9e331862a964b231c2a74b238bda19f2299c5510a960fac1f0853296430c5c14988ef115e26fa58fc7bb09ea1f1a58ec293062e261c45787289637204c1b7884496330fd42034b179222275258ac36d07092c4e09c814509812c4601780ec961f0a642e9431385260c4a561cac309b92c3615881ee961719a456c8a9d11b12c264888b0786b62c160d984dc96070a4c18b82d8960329d426888f095ff14bc2bb467386920d1420140d98ce6036257ec3cb07a2152250cca1905592bee5398ab111b12be601b80f095ef06740ac4af5833608d2579c52d09cd2bc64ad89728cdb067c2d2802f0cd9067e0cf81c903d12bbe159889f05692bb60e582b295d705c42d54ae9805e06cc0f84ae7862e15da18ac0cf05260c5415a4ae58a3a146426a866f0b5a0fd404f84069363152c2a8824913620362571c69108f52b8624a857895bf00d40b380f095bb148c52d4adb84da09d43ce4ad9863e0c742e24ad78362136256ac1a309b12b4e2b2857895a300d40b880f0959f256c1dc4acd82da131a565c19d03d10ee62a883b907d6171214dc29b07ea174a564c5c7080a2ad655b8ab495570a4c5554ac788e21302562c01d003603ba561c19d05592b061e583d10a9d0ebe1d883af08152afe1338247049607a426a854a8c7b001c31e4abd8cde16b414c86da95770f2c1e784c495730f8423a84be956f10141d98406956b16a434a847a8beb167c2fa4ab38b8e0fb2558c349068a101a557c161028a03aa2e3c3f308ba10122d1c1730b8d11961f9847109321192231c4630b452a062b38145150104f609d813d0af1168e04b85a2955b0f441e7857495570d2436d45c7806a09dc1f585c69553159c2508a80877315442a583e107712a9e2b38319153b14d42bb4159951213741ab86688027004c3ca87930efe1e2c2c7858d0b061e043c7879705ce1df454e82e90abe1dec552809b02b12a96494868e82b31cec2b38307146a2a843c680c7154a1e141f28351085610a41b2849506fe05642bc4aa5885624941b28791153214c4551c6f50bde139a550c4a90c46267a54fc5d50de528d6069849d14692a76174877b124e1a3a54dc51d0cd52a661848728952f06e426e4a9587ca23ea549c44d04c12a463d881c10d8d2a3e2988574951b1314545c5450af52a2628c84d8950f0fcc2388404950b153c25e857a950714bc28c854a95030c6c2bc4a7f8d4e180a53ec06d00ce0a2253dc8c70a9529e626788fc8ca700ac078435d8ca60d7253bc4dd0d6e1ad431088950546155c4c94a758fd60eaa539c01d003603b2518ca3101d529c632286ed0af529be32b82db06d20a8c2738a6d8bde1872534c30f062216aa390c0a90e412996488865c94bf159c184894894b71efc1d5450d8a1a14f2526ca6d0f4129060ba81690ee11c9613a81750e4a0ce251ac3f1133e107c514c6830bb126ee440840a8d5f06b4357470987ca153c36c86d10dae16ec38449a39226152a4cbc6a70dad24360548477080923be2b3894890c7256c26c47298ace011a392c64d0d4e192432f85e314bd0e5e0f8802b072e0d2c26e460d8aea22b420e45c384da147c1f2890c877711c423a866e877314bc33443598876098627a8560808f14c42bb401994821cf2009c047002621043ab80190fc1089e2d5865706d5081e06983f10c2e187c341898d112a235c4d1840480a306c41a884dc803321743fb858b0b26214c00c88611062201c399820705da0142103c0af062e0a4c4df89870952212c42c80c712ca26ec40c41598cbe1bca028c0af05260c5c2b383df0c4a18ac44686270c3218c4440898d146a1bcc15180550af215dc0d081af09421264297893d041212ec524401990ba1fdc47782bf11321fdc149858b10c20c5c2b383df0b26214c41888070e66056410389bf130e12a4159884b10b2031c06581c912ca20641f282270dda15e42bb84990a5e006402885210355089e2ec805504c1081e1368831100e1ccc314862b0c4e18444c686f300aa15e42bb852f035614841f0855082b31fdc2c988530b16218418b8567052620c4403873302b226fc4c384a90566212c42c80c7019607244b2881900760d441f283870cb619742f686ed1102265c2bc84bb0815056614983170ace0f7c315888d0c4e263451a86f300aa15e425088628027011c00987290fbd004e02382270fea004c18b858710bd014e0a8815908d9004e3aa883f0fea161c2c8885f10a2014c17680af0526159c1ef882d0e5e2014103888d0c5e1bb425486dd0af215dc06581c9093214bc1dd803504ee05cc1f5805506b2176c2ef861901020a8c1dc801310f90eee24c86dd039212a406780cb0ace0a4c177820886b309dc1f5805505e3177c108c6110aa1) (q (ReplayFast.packedGroup 6 0x163c3e787db0e1e1f443ea86d7059a0b143bf87b504ea0c345298a5784ea17fc35881b1072d294e32486a30da21bcc19c857b129205940bb85350a5e159446c83b914aa0edc25f46d78fb61d0436b82750efe0b0c3da828b061a034c4df89ab8c56189c33186f3171d1b5e3ed874102ea1b5c5a748738bfe178c07882a103e11b5e3a086490c9a178c35384c507b60e6401580d301dd18365ae87d68703232426040d186722d842a6409782ea0f9413c80370672192432685e30cbe1a9c0788a57070100f6439855b0b1a163c3e785830fc61f6c38787d10faa1b5c068816502ea05bc0bb874108a210fc22587d30fb21f5c1f283f1062217342d585c50b82179401e80970cd11736187853504d22c942bd431188ea0d3455c810d9192100a04bc56508e212fc34f868308ca25ac04b810c807b0fc41f285630a5e2cb437886f70dea220433086110a9e0d4413a8387080e003401e40d18e1e1f443ea89ab07ca0fac1f087d308a210ec22387410fb21f5c1f88b9f0c8a1a7c5b284c108e22ebc06888ab0de617341888a8b0671173652988d906d6158c297860c81a31f4c21d87d9088e1f5c22887410e1e1f545d6896b06d603442e64baf8e1e1f443ea8baf0dee198c46b4baf8a6225d459683110ac623625cfc3e50fa610ec3ec84470fae11443a083e107d61c3c3e887d50d061bb45d6896b01a2294c1b5853112ea2cb41878a698ac62e7a529c6590cae16bc53485350af526ae262869f0d46223434186ed0cbe26ac29585310fba294c38884f306ca2eb43e9837106fe10d41a887d6975b10ec22387d90fae2bde1f8841c94a7071c1868969056526ae262869f0dda0c342bd46d790e616342c18a07087610d43e987d706a21f543e8870f0b1a1f6c2c187e310e6281c21d87d3086a1f5c2c787cf087e1d040ba855b0dae26ac1f2849909422964529877f175a17b44418611070e153c015825f04d2080c57b85c4975b0f940ba870f0fa21f5432586a50dea2d942638475061a2e8a5d5c37f09ce224432d4a598faa1f4438789ab07ca128424e8a590c961a94263847516ca1c040d5837f0cbe1b4428c854896cb0c3c134833894b317b4308837f0a9e09a438049ab87ca128424e85310a6a14bc38081ab08ea0d342638b6506fd1b5e1f2817504f200dc36b854f0ae60d444d546d78db21b4436b85bb0cbe1a9c52c80f09537146454d4ba98aa22e9e237895a974b031c0834ba38a62011c2bd856303552e8648984d6973f159446c4989893a06ac380834f06fd21ce2c1858d0b1e1f3c2b087e30fb61c3c3ea830d10e6138c27a84f70fa61dfc1f2827513121be437a864f0c5a2e7c3088339018e153c2a8816502de05dc36f85350a3e2b4e2e286370601262613a87db0fa60f943f1830d0e1e1f443ea8b9d0a6a14bc4c48629111a18443228551067214740b2817703562b4c46c49898a5e09d41f2830d0e1e1f443ea8ba10af2252425084991312193c5cf8b7d0672031c3a0816f0dbe1d844a187b493130f9433286d90aa21474585866b0072195c1b68988974314bc29a8275061a1c3c3e887d50aaa15bc2b282b5018e2e7c35586d9098a15440b281770a3a23625cfc64f0c422df419c874102b605bc0818761013602dc4e687b4973b1f6c3e983e50fc60c342a7857b0aee1b3424a8a070aaa22345c5c9f7056921ce2c187e30b1e1f3c18685610fba14c443984fb0efe073c27486c30d7a18b437989870aaa011a439c5830fc61f74298858f0f9e0c342c687db0e221f4c1b983e517322e6c4398b8b16ba1d0424a81750af6239c2624b9b8a621b0c35e862d0de6011c2bd8555092a0ad44b7c0c7084d21ce3eb87d307ca14c4186870f0fa21f5443584e9038e073c3bf83511736011c2bd85550aa6158c24a8427018e0ad43128629111a22042f6864510e60e1c23a896f03552e6e37886f70dea2444330861109ba0e1c2a7819d0056097c0fc4b998fc614c43ed87d912ea0d9c5514b8b8b061f8c2c6842b16ba031c06d8495096a15ec24086f9082218b405d8b8a972f12042084b958aca15d252ac3eb14a9229e45384dc9727034c4df8557083d2e462488760971f107c2a98948971b155c5774b8b8dbe1ed25c4c339111e1b7a466c8cd06712e1e17a8760970b0f942a74b838a3e152a59fc17502de1d043b0844b167d2c5e2a88b170d9d2e06367891113952dfe440840496fb05d419c49a5934a07c25bdc4e70d821af433186f3083a154c59648fb87ca02a40b5847711f52d264e681b11692185c30e8891110613a45bcc54309b12dde0d884dc8c7b18f417f4b7586a229da5b9c8950c552dc613589b296df148c1d5450f8a1e14a253bc0af14ed265e23b83e502de265a5b6c17504ea00ec1f280f10bbe178c30886490d46153c19c8573098928a620f8a2901d522760e78531113a0ada0ffc86b139d02260cc856103f607fc223808900912dae0b580ea96670d9c5994b69930e223c19c4b678cc61b02529c27502ea1c242988a52934f00ec0f889a701dd265e26389970aa12d962f686a496c709d452143c1878210425b0c6110c952d7e44682b296bb10d42124b5b858621e25acc59f11eb19541b4425386a223d44cc419784a6065a5abc1b905452d2e007801116952d560ba80cb0b3e16fc5aa83390c9219342f186a701e2131403d83e50081) (ReplayFast.packedGroup 6 0x10bc1c58428980307ec0de88fc968b127424c8b4497ff147c131854a97fb0094014842a97f711bc2b54bf98d7a1bcc3944bf791721a7a5e2c1a71789244e28f89ff122625721b8c02906e12fd635a86a702012fce24e810096f714c45bd4bf186c210521d1c3a306c10f9e1f38177098d2fbe1f384c497db0f9c1c34beb869e0d5443e4be9893a25242a9841c8fbb0d441f287dd13312d9e48786c687830f0420948df96ce108229dc8df0a950c3e187853b0aed1f660b784770fb123fe47f82a697cf243c3644be5862e23ba5f1c2a717c306fc47c4bdf8ace297c1498a9e97bb1fb413787a697b71fcc13787ac97b31fb42c7884097af0c5c3944a2f945e214a5eac511043d2f4e56c85c5094215e23ecc7d909812f460c881da840713ec0228202979f0d241a284088ba329542a285d0979b02e4224840e979702ac01880f08047008c0834bc9804a25ea3b5c76b0755043608684be96f70d9c24e8b7a978f10c42438b38973313e41b784f295c3154c570846c85232e6415b409d83620a4404e82a2978b135457283f3080d2f0e239849909810fde33583f70ac61b6a5e0c3e5097d2efe2b5851709ad262604d898893ff147c4ff47df807a1f7a5dec11b023e131a5ddc473093212fa5dcc5f70b552ede122824109d12ed60d385a489c306c42704bb386de11525d8c07900f615425d7c07b00ee13125d6c555137d2e7e2dd80ec973b10d42b04b9b886a104245fc8bf0e21248e21a89230ac213dc1b98b2685e305cc13b82f101dd2e660f080ec9723031c4384b8f857e0a9a5c4c047170f22fc4b84b7f966a17125aac175129203bc5a7c5bb0df12cfe2ab8420967b15e447384c0964f10d452b49c7938e1302591c6f1161b244426b4aa383de239415c4a65813e02b42cf4a5d8b76181458680ee94b302f44694a25808e14c453d4a1f89ae29941bf4a0789ee158207fc02b02b603fa38dc71b01e126e60d881e893130d2c20a492389f6248a49fc5350a5e2362499c3e512b900f601e87e0920f13dc27947dd96460e1a3eccb7f0d411f5621d89068fa322fc27645f18d4e17c420147118a6226e2387c3a108ce2ce2306c2c512090e5e05e841082030f94262403d8b1a1f6c2c787cf0b061f8c01e855f072e0c3408087b505860b143bf87410e4a14243eb834b16da026c20941018b061f8c2c787cf061a163401e855d072e183420b87db07ca157c38787d90e820b343bf82750202031c0798b890dbe05940b781770c521d842f68611170a14c429a87011266287c3eb4101872e00f43ec8741059a1dfc2c787cf04ea160c3f1830d0b1a157430684170fb60f942af870f0fa2056c0b281770e22189431486190bda18445c285310a6a1c041c2802b02022732388c28b0e22261c4bd87dc8fa309d414587e3061a1f6c1f283770e1e1f443ea8b6906721914324864d111a1bb42ff865f0d4e1b745ce84c5039614bc4f184a1007226223ecc5830fc6163c3e7830d0b1a00f42ae83970c1a1f6c2af81750fb224fc3eb8a07144a236e46d86de940f160c3f1858f0f9e0c341cb83770b1a1f6c388836506e6138c1a88a0694af10ac59f8424940f05d41f2809706fe296432f86a3098924fe2c787cf007a24fc1cb83770abe281c2068361148b14942b54a078b1e1f3c2488b868fb300f42af809b015e029c3eb89330ec11f4e43986a28c1b1f6c3f183e50fb2281c306877f04ea0ddc38883710e1e1f443ea830d14a62e6431388ab0fba2e4c3a082c50f6a1b740e384f30a561b5e2bd88c71709183616682c30e821ed40ba80d3061a131436f862d0d550e5e3e9803d0abe15742c187e30b1e1f3c2c687db0e1e1f443ea86d70c1a1ed416182c50efe1d0413a8175061a0ce432286470c92192c44688910dda220448885ff0c2225c459387dd169e29743eb855512d20a541cb8ae90aee128424c8ae50a6a0ee2306c5830fc6163c3e7830d0b1e1f3c3e986d70c1a00f42af855d0b0616343ed82750fa61f8c38787d505162a8c0b28177167a295c36886f316aa1f740d88a850a5613cc0e38a4505652d5620b85311736073259ec36506de1f742988b3c95470a2c13a8b6906721f74324836f14ad183601e855f0b061f8c2c787cf0b1a1f6c38787d10faa1dfc166874102ea0c341458aa30fae02bc30686450c8e192444688910c32178c36e86df164e0a8c07880c70316003c213849516a91836186817506722d9413c860c9547160c3f1858f0f9e00f418682cd0abe2d3c1b2836f0fba14c4551836f0fba14c459386c30c5a15ec4fa86de969f10ac5ae8b3f82ae0372593c36506de1f74545c53109cd183638787d10faa2a2c35586d90df22a3424a84a109322c942638b270a6214bc3ee81ab06de11d43064b278aee15242b183b703552c962a28a550ac615da545c28b0fa21f5431085bb0c5a1b7436f8a5d0fba07444e780ab0546003c07846d78fa600f42c187e30b1e1f3c2c687d9140e1b5c1b28a8b04ea1dfc16682c30e821ed4069830d0dbe2c9c2114a8b8fa61b5c1b285830fc61f642c68a070b1e1f3c3ed870f0fa21f5454587d707e21074455830d14a52a2e3ec858d0b06281c36b83650fc6163c3e7830d0b061f8c2c787cf0b1a1f6c38787d10faa294c455841d0aa615e437c864f067205bc5c88b3e8daf160c3f187d90b1a281c01e855f0aba)))) (q (q (ReplayFast.packedGroup 6 0x133c0ec4915836207b240ac1d70c850eb6022891487230a2c18682b2864f0a5c06582b6860700dc1c341998a9617442a440898576243a043c4cf064e021c044858f0fd502262c783030b1e1fcc298858d0fe2251c3db87e50fd21c4c117879d0112105c2688c37075a27fc4d189130d5a09c413183e50dda2d0418f8ba28113163c2b689470f6e1fcc117858d00521fbc619808909f614c43ce84930ad60f0c1df839113a60e544ff89a3088e1d0c01586b717ba02bc0698b9e810f0c9c267808713b9030e24288b4810f021c4a387bf00e201bc2b68333065e258c17987a4810f021c044c4d1186d021e1178947092616342b5851707920f0c1df8199032a066c16e82e30222021c206855f0ab6112c04440878666205400484fb13ce030c09a81871232021a40ac333102a14c45ed826f17ba1e844e586b10da224cc3d54bdb8a961b3c4888bdb13461e9c4e587a097b71f044e587ba902b1eb43e38bdb107a213c40a81b51342242e1f2890a987309bc4d14c378756044c0cd82e293bb0c9c61a822f13b930d62c1883693bb0c9c4a3858313ba1f324d1c51f13450c9e4a387cb106608bc3d884cf10b2201c39980090336134416e82e313fe0c1408986ad0756224437683ad05e61fdc193832310c201d42c98531008e15ec43588530ac606aa4d1c9a313fd30be226843906e130b64d086b10da230861f28548928f0b0c4874931828603aa44fc89f09b123d62aa82b28c7306c43e34353951216a20f5c249048a07aa117c217185a08bc61b427f911a031c5a84251913e2b5a117c0091842085c6168125128e2dbc42e851704fe08bc128825f1082088408c8c2f0f960ab404d80b70eae30d42678859039e1fdc1a988f504be07bc01a89310366201c41882d5031218e4314862b0bde2634267885909d207fc298899f10c227862c488528c73201c39982b3052e169431c830091eb097c49881b306ee201c39985fb111a22442678859039e261c27582b9166a034c47a493193c224c2617c2170362133c6178858986b0c144b1494b861a252a617c2dd060a252a614c8a913992a164fa857893d702bc3aa494d8c921b4454283389297260c4728a08928f085c61689ea81b3167406c42518f2a25341284931899e2162092c4cf024a258a128c00913e20a0c4a34125985a085c61b82510012085c6168125185609fc0ca823b0a2e30a44984251985a00244f8828304a230d44a54c2992ce1e4a498c7f510ae30bc3c94125824a111c61441259262110c09249319262112c0924c3184ea1df2498c93112c527e613a878e926330b410b893113d7065411d49318012145c61c894b02a209440398283042e09fc12f8305187630c4498809b13d627e442949eb8fe227ac3f74c3b886a30a24fccc3b0c9618444fc881893d720641f285510db2193c2dd8795187627ac3a14c3b98760ce2498c009187224646168c21026a123c4984c3d851626fa61dc1750ead30e66168217186f065411a4c2d984230b261ac15100e530ce3f887e70ff22dec3f94c31984212442b58b6f8a4a2dba617c27513c130b602c8930985707044514c258f1e1e143c68c250f2130a66108125185224c24dac0470f8d049610b83c1136a103409282e2936b085c1b083c3032a26d2614c35f091e1032613c43f08a20dc2612cb7b0f2d308e18b82b29843044c4a54bc5815e2d5c5e282a2962b02bc2024a49813e29222a0c565093215d42a084be913f14c44d145c386a2170a444c579049615d2384c173006a03ba288c88113910fa628882dc834306bc0d085a486a72064384885304ea00ec4188733100e1624430830d07d205840b8816911122c540e585af0b8a196444f8353039e206401d81b3148618143018665131a0e0c07680d306d9227e44f8b3501da307e31182b4962b07bc2fd85fd111a1bb444082b30aaa155c4b48a218aee14bc5644889813e02b40718c1e87d309d401d8339111219240e781cb0392178c32f80f101de02b453280d3139e19541f48b148e1309d401d81750e4a1c24182852b061a297443086ab1442040260fc5a115452f3e0e784eb0d861af431686f3168b25a44c34b2b81de188c15c4889911207ba043c08703f92c9631686b694db073c4e68a6d09d50f2e1e58b249363007c4d842f1806a0bc2564cab11591170e0d685c296170d1c5a24a53893a294a556caad1615288e57e8a228ba30f2c2e84ac1979e2caa4d8cac113610bc61f582f08a672b042994ac9879e2b22044c19501112dfe00d8b7e97d70d145f549238592248a49fc3d1127d29561e58a548b43007c2d04b8d86922e32066c01d01992d2e05a8b4a942b0f3c50a41ab879e06aa5a2c3cf168930760ee80128dcb1c0c3724203859a080a232c56508c91c060108700983702f435f4c19816e1b121bac82f075500a6014837486e700a41b94af387e60fd42d686590cde0da45794b7f806a2dfa568c0ed15a22dfe0178b7e8ab326fc3168558982f1ab426e4c1581a62daa609c3e506fd262e4c580ea952f070434940df80ce010c06f810686ab0d5454b4c11906e0eaa607c7bb16f61f0a2e8c5470ba12dce5b989be981b192419c4c0b858630264878692980f064c10f4c05893a2d4a601ca7910ad2ffe16e821711f92cbe597857a968314c44ff89130d5a1ac41f588910da22a2c5ff8b408717) (q (ReplayFast.packedGroup 6 0x20fc2e18a3b0f5d333e0e088fc968b08bc3454ac386a20dfc1c184bd09720ce40f28a129047133c0e2433786a21e8207bc8570fea03dc3c982d1061a127407d89170bf61a7c356885d055a06744c184d9066e145c4114917911a1bb45a240f790ae03dc474881681ef0b4407b80fb06ee114c3fa879306ee0dcc186883f06a2245c3568ac2922f22343768987122e25a2565c1cf067219242ff8acb0559332617982f50ef221b63d982e710da1f8a082c105008a332243bc09b1201041605d81050556009443b4ccd98be1582321c643083d30e62988c38981f303c3e34ccb94ce1eaa664c0bb0781331e3b98b7b0ecd33161798c869987225437b4cc1899a104461ac481186932fe0a1841e94bf1b1c1178c948f6b1ed452f87c2997b0bcc3d6822f0e59327e64f87c68f7f1efc3e44cbb893a107a563c499158d32e61ad84dc8d7314c435c4ba196f62e8229bc2eb05ce1d7a10ec21d11f90c3e2bb830f0a6e06aa65bc56f09d132d617587de9967250c3b84cb18d92249c17b87aa995f0aa405d86bf0eda249c17b87a6995b1dbc35482f7124e1ea2655c77508961db2654c07d02f10cd619a84c0883b0d1c1a487ff093a1072415c82b0ef91d2e3a587c2994f0bcc3d44ca585e61e9a651c485025d328623b80b31409327e267870c97df05b45f74c9d8f5631fc3ed4af7893a2bda113c3cd044d326e64b87a699331bb4341834717d21ffa4cdc4771102266c50980a10162068c2d24c7d890231f264bc22f0d7d325649a87ca94270d44488888114262662649c1650981324651b87ca991f231441f489991321f624e0c5510a3e27043d34c8d85ea1db25d0c81117421d9a640c78d0f161d6c5d0c49d1901288e3e087bb0f9630c41f28351021a11bc2b58517174215422f8c3f10de21bdc44086630be126863f683f1093a1f9c38987e507ca0c440d88351021a11bc238856b0a2e30b44d085350d5a1ad435886830d4e1b444b581010272288a645c2f30ef53226173803c990f2e043d84c7b98f21ea2249c485092631ea640c3f1190132160df88fc9907243c47e4c8181661f62028c91100a131fe11786c898fb123463dc4cd075531e611786a898ef1c041c24c7398e61eba63ac4af0b0131ce406877498e306140bd807298df312c3ba4c6d919615aa635c437064931a6081810901b6010c0394c678c223182632c0b9078103d607a836298c701141b14c6184ea2e1262fc4f709f60dca62ec0790355282e0e383651415316e3f98c59899e23c23a0c2f505e60b9c39c873d0e82315e11786c498ab1494249856a98a3148c1ba4a37946e1fda3b0cc5105ea0b9c3b04c53989e1fd23ebc7ed05ce1f5a628c7cf05de1d8a627c2f505e60b9c3ba87af189b20343ef4c4b890a124c1ba4c4985b2081411a4c4782260eaa622c34b177d287e28b8a1e98870bbc3bb4c4188de218a61fcacd05ce24d43f08125824a1b1a61dc373084907ce0f98398935f27844d7886093c3160c4f04c379086160c4204c35891a29d2611c1b503621dea608c36f1435301e117868e90db08bc349406b80d621b25b7c06b16dd08be035822e824b01ac09249bd80d626f21d5c06b07550ca60358328864701ac191407380d601ca600c06b045e002a5fdc06b045e23c25c0c06b045e1b1a5bcc52318212d861338700969f24d43fb4acd968e1dda4d5cc010f5d232e240848d06e920ce17387de905f146446c408b81160244100482b85ea1d6a413c3c30ad5207e1b78a56901b01ac11788fc8fd7133c36447bf85ea1dd23a5c2f50edd0f6642e88530872212a1ebc2f50ee10f5641f8775092221721d8c4c1076213120ddc43b085903761a8899280d720bc419806b0b1a209a035c06b07aa0f6406e81bb10550f4e27b82cd11950eb624e89aa81bb03745b087eb0f7e01ac1ea83d316f6203427d83ad0e9605d41eb881f088e0e6401580d3061a03bc5a7897487af2d843f587bf01ba2dec40683ad07ae1d2a411cbfb09810f5e24e830d11ae22b44ba43ad80d613ec22883ac81bb0f541eb882301ba26ce21f8424906f2e042a440dd81ba208a3b5c76b0671205648889fe8fa72e9c26347bf986a20ca3c4c01111491c761f58acc8dab18fc17f45f3801e22921f1c5ad0cb1076645b842e837720544834007800e17cc0dd406b80d61e22024c04903f1047e1f1855080d701ac417411b96f215ea038c11f02361302037c119022d01ae38e807100de01ac0ec87bf1066163c2c187eb065e0b9c17986d50fbd1e9604d89cc8c87154c547439f82ea09d401d87d3020107664198583106e163441386430f4a2d843f5827503ba0f541eb851f061a26cc41581d909ea20341f285c30aa2207c36686d916ba1bb4327882314be2df43ef839f0e952f761f8849d0fb1190e4198583106e16344138b610fd609d418686431056073c29884e90d7a2f6e379894c8c8707740ec855d0c8506560ca81c496c3163c4194a0396fa1914446868317251dae5b0854e8dab0b7436a87a4874f16b428e866e874b02dc156439f8fd60e941d3839f0f4a0bcc17b87bf14061daa5cfc49d12d20a8c5a0c40109b9280e038806f074e02dc156832f180e0b7201fc03f0b8216aa321c9270c8508ae0bb85ae825b08ac09649e7839e0ae24eec1d10b3d24661498c2281bb0f5403783d701ba10ba0ecc0711406) (ReplayFast.packedGroup 6 0x1af437989b4914302c42cd88a119111f660d8828b039e282431286290c3224442f789cd196e252a1c1c7d907052286179849d18f6125401988a10cce0bcc5ef816504ea12742508495061a26143128629111a189c2f686450de6253419c853502ee1c04561498593ee2d42450ccbd02cb09d41868a090a62189c5ed40b18b3600cc05881650079183627a860c82cb0c342b385790df218b425480c70526261c18980f70dee198c330864f04ea0b9c19c815b02ca05dc4c287b90f7a22843e18af719a629ac1134985816e0b1408148a1882e09d43dc87bd0f8e186c53040b18b3602c44d088a08daf0c340f583e506a21b5c1888177021a11c449f48a1993e1e7e1868531170e15ea30dc30d03d60f9436b816502ee1734298852f0e0216bc1f283bb17821a7c35186ed0cbe15e41bf834d14d102c62cd803301620a2c186861b0f460f343cf48218dba2bdc505857a879b0f341e8882115ee22b42bd47a3930a1c8a3cfc30d18f206c407a83451932305a30dc2f318461e7c38387a30f5203d61f8828b061a09d44e18a530bfe186c31388ab1372278c4e68869039607245a58baf114102c6058830d0bae038420b804b045e2d1433a872d06b213d407a8924943718644888ca880970c3413a804b003a006c00f8aa28097319c18681eb02ee05941f285cd0e0209d436b852f1666012c115846f077615ac1a28a1e8163105c1798c2314361e8405887ad14472f244924a1b861a0bcc3d187070f3e0d4402886470c4a197435086f114122d4436e85790396158c1c183bb045607aa2ebca1b1411012e1868b33061a09d40f583e517821b5c0b281770b9a1a7c350852f0b92223444085d716a22b04051804a943714c431386f30af52796028835107ca197436783870a9e0dfc01c85350a621c024e1c69f0d561a84376864f122215e42bd83390aca14d40bb815902ca17124d0c0b70499266e33387e692df0d944b749918cce1fca4a5c3ff0ba50f8e1f18a36926f221c15948cd838224da040c49d118500b60168080903b159c54284a8885b1bb4446836f085a031c1ee47d9897612e419c827303c631da3dfcb81146d1dfe1738c8b0efd141649687c881630c340e78a090c4a18a431389110bde1bcc56b84dd09d613a4058850506ae2c2a2f8c36f13220f7615a8a1b12d101ee03d84c6816314c42bd40338162112c42880b108961fd4058844b0f2602c42258437089200cc1fc8cab102e21240b7830d06fb12740f5c275119a0402058c03301621fc43b881eb05ea1f141628cb086f3249c00541eb90a202c601980b10f021fb43b187f5087e11443f787e70a0e1edc3df82c5093a11dc38987e50fd217c41bc89490af619dc340867b0d0618143518af712d612fc5f782a716260f741be819d03d629a23dfc305062e1f3c33cc2c5054e0b740c988f08a0f1fb43c0843d994202cc614437987e211dc65084050f6e026c126c2c50551068605989c9080a0fd40d040b1806602c43c5875b0f2610fc640878d0efa12741f882c5113102c601980b1087e09343bb830d108205bc425849d11861aac3278a4e849b114421f824d061a05bc21e87fd103a20e4407849d08a61914323864d111a1a0c37689110d4e21a45f4896917de131466983791609114e0b78a4e887b05bc23b843d0c9a1a9c461849d1352204221ec16f06720bd461882c50552026c5ee8cac849b114421f8cab0dfe1da43b2876f0ece0c3424e83f106a209d41f28a53021a2e9c4e1422b82ca08aa058c033061a20b4402883f0eea11dc0b7824d109212741f888c3167a1a7c3558555111a1a0c32787d910d20ce4058827319a5093601987750f7e10f440b816f107e11dc3978805105a0c3422986450c8e193448886a71786230c26383e709420f744cd89cb0b5619ac282850704ca072c126445382de0ce413587af147603ec51c40f7803a007c15c40338066112c2cd4033806603dc4a187c50fe20b9c1798c9c8067166c6138451087e03dc0198781184a114c4a1877c88a71e143c5878d061a1e541a883e5093a0fc4086846f0ad6145c597852b0ab60b4627981c709ae2c9436e40338b3603dc01982d10fed0dae33c86a085a3166c22880f7006610fc66b89a10fdd00ce6138451087e250c18682d10f821c7c3fe881d1072203c145827514a606c42ff8627115607c443480390066334a168c2d1093a0fc451183f1061a0a2c4c284530ff6202c0d8827514a6252c2ff861b1156278c4dc89cd15ee2d2c0e480a306d5114e186828b130a0fc424e8b3313ca114a4c2c01d075a2612599c3d104ea1b5a4f2c347068a0f944f24453861a1274599845307e2127431c805106a209d41f28a530de2043430d86b1173d114e2ad845285a30c343e1881118ce211c2ad82d098cf0c34504853118ce18a2603cc070ef5322e6038c8a99af250c3db4ca983622d065a089cc897b130465484be87c72fec5a7436b87c60daa1c1c3e716261c041c1837f03c60f7419c8a69097a15e2668c14b065d03de2af80f710a1328e0898ca281ef157c07b4bdf968a1e82229c0510c4a1bc436e8a0d0af50b463e1881100a2189436786dd038e13cc2958c6081ef1fd43c98cd1082e114c07b82d101f623cc66b880d0fbe0fc45ef4cd790460ab266ac1350ad60f2402e4cd385660ad406a85a099a30b4407d88e9102e))) (q (ReplayFast.packedGroup 6 0x8bc186849d184e223434186ed07222bdc2bd81c70a56139438ac9070e591b5e18683f10f420cdc3cf888d0dae1c523cfc6770d5a100c2378bbe8e2b127434186ed15ee15ec1b3852b120e1eb236dc43f0ede31e4653450783160752187c6ed0f721c2c186855512d20c3c24a842d0f8d02d605a835b1272141a33cc4a11925179e19c84c7048a0f2a2ebc0b506b6141c454840a8ae305dc19c807f098d141e05a8b5689db23fc3db44c398a6246c01644bd85ee1dd221ec69b05ee23e2051c0a31631106617a877505ce31321e8c3d1079e15ea209c53113450e0e0be80de824b147c137890b13e503de2e98355142d012e186804a806703dc3f8402d806600b43f880f70f8a0b1466582c505ee32ca07bc2f30f560b9c17a87db009f31fc3b8404b87061e7a019c851005b1664025804f005a00cc12687b6806700b462c802d0066012c07b843d05161fbc3c087f3039e104c04d89cd14da185c446812508320ada209c02d0f021fcc0e78033009603dc21e828b0fde104c1a581b109ba1ab44468891024a0adc20c898e887b1e0462c87f31412189430c89110f4a104c1a58b7682cb12745e0412591221b6c2b8886e81ef012c027802d0f0209343db80f7060a0c5c3e78125013623c4267819b0fe60b94536896d06ca2d72092cb9b0902123458040f7805a1e04019804b009e09343db80f7013623c426787f3097a226207bc02d0f0200cc025804f049a1edc2eb8cc10fe503562f3879c809f1fd4016c02d01ee012c027824d0f95013e0168acd00960494016c02d009603dc0198325049a20aa016c4ed01ee012c0198165049a1f0c38587b90f7a12741868325087a1d7c322864b0c9a05bc44686ed0d4e25a44a4857b05660ad42b185650a6a09d40e480d501ae29542618479127e19ac2d2804f0059045e16e811705c513b607b804b09da093605d824c89db012c019832502ca0c3421e8645193e12f6446891713ea279a21ec75f02de30c419c41658066012c0b282f5064a25f43b940f781ee21720d0c2970b4103de3c9804b006603dc19287c90176104446581a1084b133442b41a18eea05bc05d830d03420ee63d780bb14750ac6034832e834309ac56540f7809603dc61f412585e60a743d88125192103de17a804b00660c943ba404b80961fdc02587ed01ee1fbc24e859b0fb20c1418b87cf0cf21edc3c0831d063e03842768377087a06c418f831d084a1c4c3f287e9034211bc238856b0a2e286c34286cf15ee0ee413b82268343127418e831f034212f434186ab12d62bdc30282b1044e09dc0f444ed8f021fb43f787130fd21f9c1f2835100a2141c32e86a1070e28440804425893a1c4c3f287e9039e22e430b86ad1952068207bc04b0b361f6418283170f021c5401980f70ae625ec3f981cf092a1f3c33c87b70fa2109427647d1892a0a2c361862d13ee0ada07bc41700961fb43ec8305062e1f3c3c0831d063e1c5407b87130fca1fa40e78531129a22e436687d10a9e179c56d47d18a620fac1f085ab14d2195c54783690fa1068634f86770c2e12fc25e83eb034216aa45cc5311171253629883e5129a11bc2b58517106d25362988bf71781252e31289f70dbd175e1c185d68fb3166c02587d911eb1edc471c2c5119f1c5447148998c2e27323ecc03300961f643c08495093a1fbc1c1889913361fca44cc7ed0f020e0c1f2849d094201441a889e50cba0dfc13b8b60905f0eb436f4821911a1a0c37688208fb3012c3c087150bae03de4bd87f28097166c02580f705ea1df416287d8884b0d9421247d991c60024347477f88ee05bc59e855311311ba649f8a690aed03de2cd804b0eb603dc4d0877c81ef012c07b875a8dc315ec2bc8565127d1b5e0e383908c3724fc2e6882f165d114e3748b50839b2a3419c40f78efe012e2cd803300960c340e680f708a6192c30882f50f820b142b0861b04ea20f427a880f07ca270207bc1cd093a12540b7847705ea186c36b816f061a11dc13a83390c9a1a9c4d4816f061a09d419c864d0d4e192c30886450dda223416285610dc213d43fd80f68dc3200c07bca8301ee128424c8867098e0fac52a8aad039623d236bc30d0f8e1f0c61883390c8a193421686a713521eea30dc30d07050736186816f039a114c322864d122e1a9c41e82f50f820b142b084f50202203a0e6c477061a05bc13a88cf0671045e0a8811681eb14c413a849d09420ce43b5864507ca0fac44881cc816309d42988a710671012e2cd803301621db4025849d0ede0c3407a875f058a0e0c3b983590ece170c30d4383929a2e242aa898681eb125424e876f0eca1bfc07a8773070625e207ac30d0fb1012e058876d0b3600cc02580f50ebd186e51e875c81eb0b143b287690dfe0c3407a876f07e21e7c3b9856104ea13d452987670c4e22ac43486d681eb0b143b287690dfe105c13a879f0ee60d6430d876680971db43b287690dfe012c3b786e101e9012e3b687770f3e1dcc07084170096288c3b34383893a12841e7830d06a2014432386250cba1a843788b510dba072c1c140b181621662450c567123222bc2bc40b18b3602c4450803d05ce26843e048a18162166c4d087c105e6326a058c8a10162166c18689a11296253464f494b9342252c64f494d8c4e1bcc31485ef039e32dc023494b861a138c4c389710aaa) (q (ReplayFast.packedGroup 6 0x225450284c10fde12544e243b1975e03ba000c00102090d7629c866a843700bc07840018002086c64640b181ea02c210dc00104361f5a19bc0d3105d04ce0898ca30266015c0c3421b8436000464b43358c9a1a9c32286ed07620cd4260432b8aca137426c851d06b9086e0008ca4809f148c10d82368003313c00082f30f560bd4173804f00790006186800086230d5c2054001866e05d4057802500021be437886f70c9e18842dd862d11021a9c5b28339133e03c41888abb00f206bc14f800f06560aca0d7c0af123d000619b8175000209e41f583390c96193430886a71752131a000c3d1015e05d41de8001035d0ef600e88da800305d4057834700020d14558828b11b6033c33b86810cfa223432786210b7617b41598b650672247c07881df182622920d7c3d102ea1a6c1e88175015e18644408511053e06bc46d80cb019e0f3432286490c9a22342f186a7056603c40c5800f0b3e16b44e785bf077a01041dd89a8879b02bc54383d102ea2d94261817516ca0f4405783cd080a102c3558553002e16ec2bb857901e214bc2508ac1114906be1e88275035e2df44478aee8d7f125445a469b8c8e1a84563861b0d2b11d41f084c68cc324fc37486e104d212e4068461b96ca0ce437484a11519144654382a3139215544b484750aee142e250893e89db31546234337866e313a261c4750dd10f9e2b585250a460eac0a5c113194604cc02b822d030e052c1704337804a0b9c19b803c87c71864288433785ea1ce41798336879b02bc5438175162a19e42a9836a877b158c18685390aee1be4327862d13de0ce20e6c5d90bc61bb432486a303990e0e4c6850a86d7179c2bb43498aa6158c564433798ae1cf219ac32508fa1a542d485630af215dc25085390b910cae0c589ce864b159424c857886230d241a287fd13261d12115c56509320cd42bc417d952e0a9a012c0250ff205f43e6822b058a26843bc8693124e0bdc3d9422b804a217a0bec0250ff20bd43bc87f905e621b2081c1bd03ae07f2048c0870d9100ce4a386c8804b009401680330f8a0b045f3408b85d61dc2019c033004b16640818025005a02443f7817d08960b341e98ccd011630ca0bec1030fe90246012802d086e166c166809082070094016831102061f2c0818105959a1efc5a74103804a00b4081817d08960b341e98ccd0122022c0828c0e82fb08ac08c802d004a0fe4081817d0f9108ae0168025020608ac3af831181760caa115c02d004a08ac05c832a8457040c3e4417d858232ba081c025005a166c22582cd07a63334048808b0205043622583248207112c14e82f5064a331c3a5408b859a112c02284fb13a60e641af808a812333343ea8b5d0856055c25a83a109022ce2012c02d01220b3408184ed004a2d1c0818763004a0f8a081c025012200b407f82f5004a024414e877705ce297c01e40ff8f9603de4a386c68123009442e408f85ee1ec2012c025005a130c3f688f70f8232343f688f70f82322404386be804b023c261802d059a23fc3db80ff011e00b426182cd140e00943f780291866011427d89d307320ef4045c3ef00d202445e8808a804b023c01684c3059a281c3f985310e261f943ea87e707ca20dc48985190a3a1e74012876308ee02cc4ce87dd0cee19f433d88910c221a8c435854f18ba2f02012c02d059a281c3f987d50fce0a2c38987e50fd200943e788f10ace0c5c0c480470de2244414d80f681ff023c261843f08a21fbc62c8c3281af147c1f286fc811f0c34261802d059a023c4a38675128a1a6c3bf8495093a26cc354408f861a130c01682cd011e05bc23b82f501ae281c3e380ff0f8625d4473808081ff1f543dd89a906a21a7c35086ed110227f44da40d788ee10fc22887c30f760fc41b58080811f0c3401684c3059a035c503808f0f8e1d7c07f80290f86303c24e8975008a13ec4e986f70732198c1de83ef12d605f45d240ff859a14c43de87b90e161f543dd83e5106e0d4428f85190a3a1e64012803d0e1a159c1498a9903121bc437b89110536174c33084dd07e60e1c337800f0b59023e01684c3059a281c07f808f02063222047c029061a0b343b78773105e2e84063804509f6274c0838399011e0ef41f74103805a130c1668a070052040c02284fb13a60e641de838307dd040e17982cd06e20c3411586250c562204353810d093a20bc36b80c7045e040c345422b86e20c345a88391018e071c08686d7045e1a2c24e82cd045619dc34f810390ee040c0ad81008457127434186ed15ee15ec1b3852b0e29043604386a881ff130c644802d09860b342b08c5f09ee1f5418680ff0dfe1da43b287670ee60f9429888370a2e14742b5846f0856031c36f86290c56189c2f786a70de621ac1f38ba281ff0b342b08c5f09ee1f54186842b018e1b7c01282f301fd0096166856118be10ac0128c0081ff189c379888d066e1eb402385530f3d035e186843f08a2035c3e183f1093a1eec3de87b90e160f941888351021a173423784710ad6145c597852f0cde08ac5fa84d681af3224228843f061a0b3436d849d105e031c17980d70ece2e843b983e509ee208432d86770d3e0d4448084c5070e026c07f40d7861a20bc06b843f093a0f341f8828b0f46309c22886d7045e1cb434f86710d160f941888165020211c40bb861a8e5b) (ReplayFast.packedGroup 6 0xb0c0c9868f09be03942e243af87a21ba211fcac5081627441d783450a1504b656383d1013602a415482ad058619cc09686950dd104b604d823f065e33440a882e301ca1dec096875a81cb072c0f380e50571137e59a8aee86a72d7c33b425399061e4a092c34509bd046e64282ac81ab19e42f385770187159c2b18565060218fc33740b1861a00043e2822b01621df412981750f721c2c061875f015211dc040869f0d561a84376864f11020ce42058279121a2a1c06a408188ee02a40ba8ac71186020433c84c70d2a26a424a87c307d61eec21d84fb061e17643298a2a818700043e2822b04a605d43de87b90e1614e423a847101861a7c35586a10dda193c488833916ca09e408d86e8818700043e2822b04a614e4238847508de04640618125007a09ec37c864f0c5a05d43de87b90e160c542a041258f8a1ef43dc870b05aa15ac28b85b102490c0e376888d087617c2092c1750672130c13786f1060224441a940c380021f1411582530a7211c423a846f02ea1ef43dc870b07ca040424a84a106a204943cc80c3007a159c2a086450c921bb432f83030a15150619c8b65098609e446c86f112222a22061c56b0186315456e4539823205d43de870b0a721a7c35586a10dda193c488833904f215041bb827b05aa144408dc4a10235150650987ba8a7305d43de87b90e162b1c33c84c1098e1a544d48495093a0fac3dd87c308760c3c32284c30a221be4149862d17150c3e3de87b90e162234376830f085a1ba415981d30f8d14460ba833916ca09bc56944c3867209e430d427b8f7600f43da8567061210ec4da8c110af103d600080f50f8902c6129822b00021f1413d830d03ba30c40ba87bd0e162df439286450c921eec34186ed0bfe02c43e38b1f098607a40e384f30a561dac25c857a89870d941b78af70f8509ee00087c50456094c18680f583ba30c40ba87bd0f721c2c5be87250c8a191c32687bb0dda22043538ac7098e13041ed83e107d6127407a850b0f861f1c58f855308760dbc500840284a700043e4422b804a1d44000873f0b360c3411584770e72094c13d873a84a7094c1fd427b804a000439f8751061a08ac23b873904f60f9e60c83cd8096133c3a9427b804a000439f87510b360c3411584770e7211c423a846f07ce1d1c186827500961d4c13d856b0552145c1e643e784ea07743a886fb0e8a0f942e1873d07ce004c0ad81eb06721dac2508649127e17fc01c81f089771cec025881f0ea50b6e0258752845700042cd80250ea21cfc37d87450e920b6c04d822b0e760b0c129873902de1dfc24c84a1093a1d3c3ea874713521a7c35586a10dda193c440833916ca102c13c834d0dd1094e4a38c1884570b6c04d859b004a1d4437d874504561d1c3a487450df6026c13a84bb0e9e10ec025875304f6295a115c2530a3a08aa25dc3f114a619ec20242db8002166c012873f05b61cec1fdc2c305510b6e16d82ac8457284c32386a10d9e1bc42b88679045624fc63042db85b624a436243cd8aba157c1b1802b13490b6e0ee804b10461d4a13dc6fb0e8a1d241b2836f0e9e2bdc4558a5281ab154c1ab850a8003000406a87f6835f236433f8a8681ab06bc00082db000209ec0d78305036a03521dec5390f010a7e2928a7484f700043f680250fe209ec2cd84770ec611bc3a180af053e1e0429c87cf051a0a8c30e888310c50a7e00087ed04f600943a180af14ee0fec14f87cf0ace0a3450e82a2853f00943a187f108e202bc16a891f0c3a220c4ff83cc84f700040d780250fe21fb43a187f5015e0f8c35085db04f61e0414f876302d603ac26380c707ca1f9c1de893a853f0a7c16dc3170f9d0a7e29c87f484f71fb43a187f1015e0f8c2ed80550de21b3c35085fd0e261f943f48b7514ee1f9c1ad8357157e09ec340867d0c42220c1518a8905b613642a0866a84f71fd405787130fca1fa454389c9140a187c30e87ef110610ec0ac8a3102c61712105c0cb0dbd06be2cd80010fe200940d787ed0e860a7c10581b10f0209ec3e78567034e06e425d86f11102159c0d381b909761bc448884710e261f943f48ae512ee174a25dc0af0e261f943f485770af214bc25d83bb11b6032c2d6427b8fe2082c23b85390ec5082e14f87f1004a1d0c38987e50fd206c428887cf0ace0bb4177820b0cee19ec446862f0dda1a8c5548aa70aee15e4297849914aa12a415980cb098e062c0b982088417159c05787130fca1fa4543840b1492281426180170fde1bc437b86f50c22069c4cc8ae506ae16b42d287e70cde185421d852f0b9e2a0c518820b02e609ea288c0250e861fc40d88781015e1c4c3f287e90a2219dc340867b0dda16ec35185390ec605ac5e180f1098e219c00783eb07ca17b628580410ac616742de4511804a1d0c3f880af0816292450280170fde130c37b86a70a221d8c0b584c714620f94343451185aa1c4c3f28119034e06d431e44c38816130c1a887e6835f00043f680250e861fc43fa80af035e185c30f861d0dda22543538883188214422dfc7cf0a73021c4784511950e1c4c3f287e9080a154c2bc8577094214d429784c314aa1f9c2638173158106be01281af0e85142e2bb850b0af1130e2028a050aa61fbc2bc8047087612544c8431188ea0c421e6c7e50fd211dc23a82ff06a70d4c31d43bd8d4e))))) (q (q (q (ReplayFast.packedGroup 6 0xfec0e5853506a61be431686050572039c0f343538aee15ec2aa835306910fee3c78727100220942d585c50a3e0f745218ae903d219b426f83f50c4a18a44408611156e26c21eec5fb0bfa223458484de805f200441283390c8a192444686ed0bfe07c401a802f15de0f742aa8a9c87bb19242ff86450dda22343938801104a2bbc26f8969052a17144e784a713ce2114521884f10262c6c21d83dc87db262c19c43b58f1e012c42789f9100220941b6815b02e2058407483ed0ee21e3c3938801104a0ed42bb85350b9218ec18082d50926004a1f6c801104a1be4378862d0c0a2c241e7c1e903e22bbc0e58b7e876b15542a9856701860c0455b863b0cee17244468aec81d302b404f80e901c6168415c88e503cd0db63938801104a0ce432286470c92223437689110bc617fc58481e903e22a240e581c9006a24f45328aef013e17144b485a5094a136426e83b50cd50abe34e83ec847f00144284211956a2742030c459187500162cd822b01620014186806081cb01ec04b406180c205d413783390c961844072812d08de2bc2106c78d0f0a25943c840e582ea026c07240978c9a1a9c0ba823e80c3025c0ba857105520b0c13783390c8a1924325864d0dda178c30886a707a203ac56380cf024a018409681bb08de1e0c567412582ea039632485e301d6033c32686a70d2a2b1c32286ed07a2191c4408571047e11bc2b585171562198206ac3d115de137c2aa8bd2812f0aa4161817504de0ce432286490c9a1bb435383d1158e1a54072846f07fa15ac28b855f01aa0fac06884c50a5e14c424a849d0ade04943c187910f1a19a421686550f0a0db404b41258bfe178c01a870903ce0abc2ea40d581ca05d419c864d0d4e1a5456386490bc62b1432286ed07a2223406a87830a1619842aa80cf056903560ba83390c9a1a9c34a8ac70c92178c56286450dda0f442ff888d015a1c9402585390aaa25a44a4849509420352072c175067219343538695158e19242f18ac50c8a1bb41e885ff111a04b433c84c11352125424e80d50f061e343c2850b0dd210ec2aa842d0566074c3c840d58dda0f4444680e500961ba43ff87fb024a200a002c30d0b3608ac058800101aa084400241bb82ea015413980638bc6303202fc56700c6017c0ba82790672191432486ed0bc623bc2bb8a990af214bc24a83cf01e203ac02a8037018e08343c2879103761e321e7c47108ea02b404f83fd15562af2108c46f0ad6145c0ba827907d60ce4108864a824b10ec2164005804a000411580b10b360354238847508ee11bc09283cf0007159c00180050c8a191c32486ed1102178c1e88aa90aee2a9c2978afa800b159c0ba833916ca097c13a8005128e0b0c2b886710a161be42dd862d01e2246401581c703f2070c47c40058ace0b5400987030eb61dec3c18787024e0a4c55080cf0196142c2e4868f0df217a40e08635021e3122001c56702ea0fec2a086450c9218bc37685e307a22aa42bb8aa7158a1ba42978003000a0a4c104454182ea0ce413a8540879f11bc01e856b0a2e11dc0ba85450672191432486ed0bc62b1407583cf018e0f44238847502ea1c9451a80cf0096198440187ff12ca1fea2a2c03d08ee09d41e7c5b106990496000822b0162166c06a8175079e0ce432286470c92223437689110bc62b141e8847108ea11bc0ba856b0a2e151415a80cf024a19822a2c555024a142a29cc9bf056a2bbc06387ff0ff6249440143cf81360fec1fe847108ea0f3c2b382750e061e0c1498a9f0a150f3e1fd8477007a09d41a6cc070eb503561a680d480f7192432685e30d4e01ec078434d82ea04b613c83eb0bc20ce206ac1750ae204b401e81750a720ce42b38b3d094212641e7854501aa1a7c35586a10dda16ec440857701e2102c12285ab0b8200461a2801104ea24fc1a6804081ab04b42a2803d02ea159c59e849d092a131c06a8aa1018e0f94106c2c3128e19d452686a90876109a06ac175025a151401e853905d605d419c8567167a12641e782750d2a1e0c06a8aa10df21bc406585bb1102083407880110815151601e81750a720bac19c8567167a128424c83cf013602b404f83fb0a8a1a7c446862f0dda15dc12285c904ea17a4372810f052624640c782d88a8b05d404f80ad007a14e4175820d898e0ce42b38b3d094212641e7826904ea1a542a285470b5e1b943c180d50cde1bc410685ce8a73191432386490c9a1bb444085e30d4e2b141e5c567167a126434a86730a1504b60ba812d0a72185430d83cb00fe01e438d461b8e0e2d6c13a87028c2b128433c8b3d0d42179e44089d0879704b429c83cb0b63251c5ad88f8879705d41e5869f0d561a8444686ed0b7622041e880f1081627441a285b0879705d455d8ac7098e09d43c1826913520f2c37c86f10b7622040788789081516c60088b3d0aee126412283af0b5617141a685c109be010211fc4c7158e191432386490dda22042f1823e8a7305d42ae857104f214e22b8c01d0036007c595455d82ea128433c80cf167a1a7c2aa887a8a7302a416a85390d3e1aac376864f07a2144229cc09b05520b0c16a8175157614e42a0caa50ef514e6054826515a504b60ba83390c8a191c324864d111a1bb444085e30bfe1a9c33c84c707d6131c5638ac507a208fc04d80ad025a0aa4156867305ba) (q (ReplayFast.packedGroup 6 0x17fc574864b0c22178c32389111062201c56a802e81170ccc3ab808b013f0a7449a8acd17023242045c7cb058a26843bb82f7054d020611e823b042a0a2203dc7950096216202fc2f30f620bd460087768083010c084403384de2e0a008c34709cd001e0e18be0800b333c3d74003800621442b6833307f2000400187c5000a00cc3c74005866615b400183f9000a001c42981ad047d001e199856d004a000c00281dd07f200043e287ab05a6299a002c005035a000c2b6833307f200043e28005033a0ab400188530f5615b41998005061a00943a881dd1002209404d801118fe001c52089f908de0ce42b586490c96145c2f186110366068c017c54b0a6a24f2008c09b0006214c3d5856d06660fe4002819d061a00943a881dd007a0a4c04586c913f2012c427806b183a056c19c86450c9222342f184a9137e2654063884512ca204a003c0030f5607744fc804b109e31fc04d80030ada0ccc18680250ea21dc452083390c8e192444085e3140a2ca44228813163610ec52b40038ada0ccc1fc800100061f24199856d004a0fe400080030e7e05d43de87b90e161f2c002830d0192001c02f826f0c8a1924325864d0dda178c30886a7158e1a54008846f12b600bc078800f00820fac01b8baf0a9a1eec24e85310f860c0c3e340418a1619842b184a10b3a04042de8040805f0ccc2b6802507f20004001873f015a027c0ba8005061a001c02f86450c9a1a9c008864b0c2209bc3de87b90e1601ec1f5854d0a5e00ba03dc3330ada00941fc800100061cfc056809f02ea0014186800700be191432686a700221a5456386ed0f7a1ee4385850b0ac600be1dd81a50b59004634a8ac7025a03942604007800615b419983f90002009439f80c9000a0c340ba87bd0f721c2c003802f007a159c008847108ea01ec32286490dda178c13d8af90a1501ee2b381750f7a1ee4385833916ca09e428586f90dea16ec316861101e2003c18a88d9127e229428c8c20802305d430a8010805f001c001856d06660fe40008799000a009439f87cb061a0324040875f02ea1ef43dc870b05aa3154017846f08e211d42b585170a46296c089807b0c8a191c324864b0dda22042f1861115c203c4203800f06a225cc2f6407b82ea0ce45b28301018609e431d850b0c1616a4378852f0b9e0634107402f82ea185403d812d0a21001e001856d06660fe40008799000a009439f830d019202040ba87bd0f721c2c04d809f015a034401e8567005e11c423a83fd000e2c3c32386a10de2130a017c175025a00bc32286470c9a1bb444086a7079500be2b38175167a1264250812d013e2d942e285e514ca043c14c818d05b218cc31886a70de200ba068c0030ada0ccc1fc8001000a009439f87cb061a0324040875f18aa0344237856b0a46052c52d40d18ada0ccc1fc800100061f2c00280250e7e0c3406480810ebe31540ba819d025a0344322864d0d4e2b1c260869501cb19e44d48495093a1eec3e1843b061d034616a875f0e7e05d43de870b0f960ccc19c851104be04dc0278a5b090a04ca040c77d02ea1ef43dc870b015211dc04086150d42179c00840c9800615b419983f900021f2c012873f000a0c340ee81750f7a1ee43858c3116fa1914324864b01ea1bb42f1861108de11c423a821b0ad6145c0d18a8312e60eec33085ad013e03241f640978ac62bfa03dc17501c9017e0ba82250671000e0018017866615b42cd4003800a0674156801706da0b0c02f807b007a0bac13285670f0e1e0c381830d000a0ccc2b6802507f2026c00882e9000501ee1b6805f061a0b0c00b835d0f2a05d4002819d055a026c04b834d04de0fb419c80c70c9204942f1807b07d603c423780370ad6083428b853101a1025e3c387830e0611dc2ae80110aca2744464812a802305d4096809716ca16cc2de8339167a1264095869f0d561a8437685bb110215dc0788011081504ae0ba812d012e2d944d4869509861be42dd85f301e1005e002819d055a017c00b803d02ea0c34002809b14a21914324888d0bc624640f080f0802f04ac02f830d000a0674156809b0376005c09282d516fa08942a2401782ea15c41da801701e20d144dd85da8257017c1868005033a1ccc4038831025600f443f817504e62b1c0dd801708ea079c5be81e503be03c431189188257017c1868175100e1ccc1398ac7106200140ce82ad013606ec00b847708ea1ddc0f38b8116fa08943d84017837605d41da809701e22df42ec85db111a1bb4440822b002e102a02fc3330ada00941b682c30e7600140ce805f0e720f9c156406b825612140358b6f043208ea02fc36d058600140ce82ad013611dc0b783330ada009454a8bdd0e8e1d3c21d84ba800711bc02f847108ea000a1dac1bb03ca025c5be436d94c60012153ca91054d00162b6833307f200121b5c87917c50d7624e8c0511ae0d4e456896884e705d434f86ab111a1bb432785bb16fa086c1154005800a1662132c315115e2aa20f3c6450c92079c2f1821a845709cc13280d4843702b410d41e78dda223457780d50aaa0a5c14a85770b4a0d72058cb810eed00be33c836a800b08ac0588005047e00bc18681e705ee0b0c43c87aa83cf1e3c0b489f906d900be11f800501620c340198005047e08ac0008025076a2094400878f04d600bc0b8816101d2) (ReplayFast.packedGroup 6 0x13d43a8874707ca255439c816f0672192c30885510a3e0062045c30d088610d422387510e9e1d1c24e81eb02de022a05ac4e305b500b62b684450059022e4db873880f7008400f84ea8007000c04588328007000c03d408b8116000c01787c903261dd2045c00305ea01ee01787c8806314540cd84d28007000c0178a78800700bc018800310ae12dc1868181105a2014397807b0fbe0a4c2b38a990df21bc4327862d110203a42548315123207440e989cf0b8a02b4328835b0ba6039c20583f30a3a11ea03dc0c9005e000c01887750916215c29884b7061a15ac28b8c7304de29ec28b882d100a011c298854b113e1b3c0ce888103e60ab2018c02f00f6105c0c080a902d2215c298882d100a1cbc045827904d202d437c86f50b7617bc08780f1019e032c2e285af0cb200c41b48a8a8063215c402872f0062277427440b58a62000c25b830d0302011c2bd85550aca02d406782ae816b307c087408b830202a40b48531000612dc18680b50672033c32286470dda2204023857b0aa6158c2b28ab3156e0e7203dc02f000612dc186818103ce1e4c41688050e5e032442480d300f6138c0458775091603643ef829309522d4c312862b111a189c25184a71222198c32286f313f603a455383af026e14744e540d98ada15ac28b825b0236212406983f1105a201404d88fd03ae084427c84f306ca108434288ab11021bcc06c8a210af1084642486b3102d022e0c080d307e20c340b480a9016a043c514827904d21764253808a80f700bc0c0884901a6215c108807b0fbd0846064802f00060604069830d10ae14c410685d9021e1dd424586ad0ad6145c50c80c9005e000c0c080d3061a215c298820d0bb2043c3ba848b0ad6145c33b84b7105a201404d8c7301b209bc512420d911a1bb444389be83cf00bc0f341f3813603620c9c80d125906060c081f3005e1d543ba87df10ca0b9c3e480b7147506060f98003019200bc2b68180827304e409e85550569060619987550eea060440685048303122c0c080b7041a0b742b582ad101a08740c98bd4841b02dc2b58135055a04bc1198111056233520f9c2f5005e07940f3c04b18050506376888d0a6a072c49b413f8dda22340a0813f12d20ad20f2c79312361d520bbc3f115e504b60bb812c83bf0c3442a418d863a0f7a0a5c317114104de010822682670ccc648412b878a0d82092cbff0f5d043e0b480a901d503d655785c715f503a60b882790671039e591804681cb135c067840101d50376160894310f21d7206cc5630aca154c10840d1998a1dda064c56d005e0ccc2cb40c393ae0ab203dc07b153100be001858d005d02d60b480a907d902765c88a8a805f030c1998c91018600bc00180c90e66201c41887cb061a036442c84f7051602742a985630aca02d440c844d1526034406e8b530af6212c37c862d08a5037600184b7092a039c333884a81a314ac2b78b5310960dbc3338b99099207ca05ac28b015e0d4406e80b50cee1a0433e888d0c42220c15a82a309ae032c0d383a6813b0a2c01784f70006027440c844d01a21be431689bf08a6212a068c28b015e000c25b85770af214bc24a866710960fc44df82f50c4a2204564409d851620c4403873306ee0d4406885770af214ac24a80e5013a03a4312894b137e212a074c61911022f1204ec4b7013a0f62072c2d1185e0dc4586894a81b30c340578831100e1ccc00185310516039406c8b530af61be437a80d10c4218b42f782a316ae0ad454581a701962d6206cc5650ac6154c145853109c602bc4188807000612dc24a80e707b2212c074837701ea185c33b86ad0d9a0a8c06c82f50a3a13542ce8ae30811036626b854b0a920d5c13c80d881eb223435c896f056903a640c837301ba109c13f867681cf0a2c05789bf05ea1894440834881cb0a2c41888070e66011c37c86f501a218b42f78819056a26fc545844d018e21c442540d186a21be437886211102244406e84d70aae2f12064c02f01920b343ab40c9805e000c19987570f96113c503885918721ec45c08acc818703dc017409d87e21562017c0030b1a00ba04cc8bf008d022e2d5888d0bee26fc15c829503a901ee45784a880bf18b406389e6805f1e54045802f00be02bc13a8831100e1ccc03d89e315d200d414589cd08fe2bba03dc1b1015e09d42fd85fd0bfe1bb430c8911013a0a8c2aa828f0aee2c1c2d28535181a0584575405f805e0c2401e873500bd00be001807b0f2a022c1868275096e026419c8645005e2234376803d0ace0a4c2548579137e031c24a83d9168502663ca808b061a09d441888070e6605a40b0817101861894314862b0c4e220448885b70de62ba404c81a3019200f42b38aa70b8a0a6c2cf409984ea2ba44c6817102c203a40f881e901ce072c2d08ad10b8a0fd4524809908c20562061c831100e1ccc061803d062628cc2e283dd15d1030e41888070e660b5406480d10bf617f4376891109b2147428f80c3060215dc31d85350b91034657483ce81931ddc0d68c86805f00bc3bb86cb190d00be325861104ea2a0c32485ff15d2178c322888d1062201c399800302d202a45948819089a00bc28e80c90aaa159415a82b30cd6032c0e485a4819319242f186450dda223441888070e6615dc2bc8535092a10b442580d3137e129c568402f8c92))) (q (ReplayFast.packedGroup 6 0x22c0178447012321d43e540878d52021c419408181221f7a017c02f003220e418680d3021e16340b0805f893a096a025c08b0032038404f809900962c9c1b2836f00be1e3c18681750f221e0c381878700eb2a2c35c86bd0c8a1b3437980e916ca2e8c1f0851d12b9017e045804b0032038404f8099164e0dbc1b2805f088e0ccc06c8081059e2e741c4840d092201d429b87de80eb05d418680748103006404f805f0132022c223804b12aa29040708b2706de03641b2830d04ea01d45be87df03ce191203ac33304ea2df432286490c96193444686ed0d7217fc30888030e562ba40a080d500ea00d42d18973039a26b402685170f5a0674040404b81160264223801901c20ccc02582cf04c2017c04c80190096027c08f830d07f206040458377003209d45be86450c8e192432586830dda24442ff861107a2064c4ba8949083a18e42b18ae90655064e1e887ff108e1f0c02381b115d22a0c195418193f2213c3e282510a2e0bd445887708097027c00c811f061a012c13a827304ea2df432586110c9217fc32281410dda223432687230ffe09d40ba833315d2035403a80350b4625cc0e689ad009a145c3d4819d047608f412782888097006404f811f0fd6012a08fc78f0f1a1274132404b81160264223805f12aa006404f8a4103020c3413a804b16fa20a442388030e56047a0c0c56d108a1c9c400882503be27e408f833881b3012c4274099813e022c06c843b003207cc017809910760c3413a8b7d0c8a223437685f081b300640f9809f02c200bc06c8838813f163402fc0190f2a022c04f843b01c20c340178841164e0d941b78859179e263c24a86c300be10a204fc3330302027c3e5418180320604429879510960366069849d061a0eb415c82b50326155406c419383c6280a0c0c7950116006408784471062201c399884b04ea0c3408f833902d229643bb411f8c8a1924325888d0dda08340a085ff0c2226fc2978ae9052a25a414b85a50946129c2d5866b0a3a047a04cc02f0301022e199856d0116166c0458193000620fc04c8431090e10344138bc684cb0c34069825b875a26fc1a98b92847f1dd40e188a28133022c40b801910920c340698099180507ae64288a2813302642a9827a839b09ac0d689ac819b1054142836081170064070823f03d6099411f80cd061a064c00c81cd01161f7c17387c316421f12045c37104fe0a3c26784f704b61b240ba849d0202022c34f425b8ada1ffc39188450f8605d417a876f092215ac28b825b07ca241c0e383910c4a18a4315888d12221844353864509ae15244b9810116ca0d3c29781aa84ff09fc147c7bb10220cdc409427f84fe034c1478337181d0a3e3e2884f0dbe2cec388427f908a1f0c42383e505e614c417a87a90ede3154248856b0a2e148c59786bf075509ee1b388df0e210996066823f05862d6c4a389b7087908fe11f8193066608e62b68238847f03341618b5b128e0aa401787a718360bdc3b64181809620f2066c18100320334070802f03d61e2a0f9c02f0f15060600c80cd061a0734070818103d710d45fe81f28303060401d800304ea1c7c3fe883b16fa05d41f285090c9626b40f5876b069e135430884a1093225cc49f41cd8b1a064a0c0c003101d03361868193019a00620b8c55f08210586017883a819b09940c0858d07f203343c287bb10161fec38c8811102609d40d8849d02ea2df417a89ad006a0cd2066c1610f0e1e0c3be878d0f1e12740ba83e5039a04042e68bcb0d3e1aac35086830dda193c48889490af60ce407485530a86136420f81a70199058613a803b04f612442b58517047e09fc0b0817102ea211439388010362278c2fd85fd0bfe1bb448886d109c22a242a5834f0a6a2854370427f807609d419c88730c9108fe3e1823f0f8909ee01d827514820ce44d686490c9a178c35380f105421f0c5f987c4830316340c087851022204c13a8273893a280a0c0c2650b1a09cc3c789f9108a00ec069806302b6290424880bd136e04d42af818084e705d4139878d01a612741d68b930b6a0402139c175007609d45b68a47135908e6017823884cb00bc3c58839101e163441d823f82ea0df211cc7c10b1a0002115c42f044f22dc236419383262172112c12b0829046e069888d0d06046a10ec09b07810846043800a8327064c068c2e705ea03443ef41f394962c9a00dc02100360e120c9c01901c2043c0c98b270d320dca0f3c6ed111a20720c9c7cb0326075e07b87948327206400c884b0f96043c01d830d01a6064c42980d9075a2eb20c9c8191096034c186803b088609d4031815b02d21ddc05e8489026a0606095840e80c7018c077411b967e26fa087c02f1081036618680d316a9022e069888d041a283415c402d82560d841e18238803300b400c87c9106600b400c87c905e60bd4639402d803200b4045810f066615b401280d905ea16343bb80b911a5043e2b68333004a16343e5408b805a00bc04540d9889e0092016c019005903264fa857a816b317c52b402d8e821cfa00cc003003203243aa82c1107e0ccc016856d0666009405d80b481930b14161873b079a1b1205ac8d110b9006605a80190006323a05ac019118a000c00c808b8ada0ccc012858d10810066001874d0eaa0064460873a80330c343ab80b50ea609d404585610b1a) (q (ReplayFast.packedGroup 6 0x4b612b833b03f1047e001884300661d62087c0af014e1fb4248876281ef2ee40ea40f587420ea429440e9886a1032072c5750af6090c5344017893a1aac34687e702ca04040b181730d2e1be435b87130fca154c22f8575127e0ecc00b40d58006289c3d740d188921042064c1ad0f0102d60ca88a2811f051436f407580ea160c3ca80b5066628dc05a8333159a2e0404740c3895e089c07b4081886a020205ac075011e2d6c3e54081858602d45ce4075811e01d420c87c880eb023c19980e100ea026c0404075811e217403a858510a205d4402882d0e5e0884061884901a603ac1f685d90bbe097c1348279111a1a0c08d8611172626fc15c8869092e155414982950b8a01943ef86070bf2083c0ea88fd09ca233428b81988187023c019883f10ba038406487df05d6030a064c73112f6032406a88b708d2034206cc52518a1035647e8b6f09a231b2061c0c30f25034607b80e508660dca064c8bb05c501d6182830700e9030e11f883e811f023c2c180c8811f030c04787768193030c25e87ae8187030c2c180330f2620fc3d782f303d61f22061c85d03ae325204fc1b9176900ce0198003013e02b666487cc813f000c019885f015a302c2c68003006621540ba879704ea027c19c86490bc6086c2ff864511221a0c44687251036202441a80e102c2047a056c03300c7000c430406183161362019c0d90b0600cc06c809f0f2601843ba81690152035423b8275025a0ce432286470c92223444085e304361e4c4168b8d080901860308033015e1e4c402882d01b2027c2c2885102ea09d45be81bb0c8a192444685e304360a2c577406180661e4c402882d01b2027c2c2885102ea09d419c86450c92223434185e304360184087884880c3036401987c907f2038403087df05d203443d74061823231cc06c87c90b0a21440ba80330f26027c13a83390c92178c10d864712222204322888d06660184237812d0f2620b407082d3171a226a030c95b13a900ce06c8583189e1f24019877505ee1ebc1fc80e112ad00ce06c87c900c20ddc41681dd013e0fe407081190b0a094c42881750066212422a80d300c631cc3ef8293137e2d4c315888d093e2634322899f01de0ce407480ad0265018e069809f07f209bc19c83ed00c6191404d802b02360ab41b281f706c500ce06c87c90232018419980e100661ebc63981c318aa03242bf80c30ad2148c1ba846d116e05441c6838b065a095c07a40c38f92070c06140c998aa1f240e180c918960dd42b584af01ca31d4236836f116e14341c6838b04b203d613e81fc81931f240e18523018715ac06487c8806703642c2885102ea07743e482530232018404f826f0672191432386490c96193444089110bc6184435380c3006603d42b54061989e205c06c809f07f203843e481810fbe0ba417587af0eea070c2c28293055a018404d884916e62402030c731055a002c035856b16de12bc26780608303036440b81810eea23ec06a418181b2205c04f81190b0a31cc428826f02ea0ce4325861101ad036606c806881ef12bc21440d990ba027c06c87df052603dc3ca82750302212c4df888d0c8a16245be885283031e5413a809f07f2162442981750e4a2da440c8859087613d4492836f018e248403140d9900e20c404f80e10b12214c0ba80f70f2a09d43928b7d10321914324888d0d0622442f185ff04360584087885901b2212a0b0c275039e2da44f381ef052a00d40ff413384d22292034cb4d00d1047e087885b109a10ec40f411598be10aa072c4af04550326156806b11f900ce28b83f911221cbc402882d10a20384110803310ae13e428783bf07860e6c5d98394806709bc0ba869501ca03240198a49098214b408a40c3805607d406140e588e2039429940f582ea1a54448888d100a20b404f846f189604b452484c10a06047c63987df0526109404f801910d602b407a411f8a0622443978805105a109408ac51f09b221ac0db81a50b4a21f424d85aa821f034c4df886905721c240d040d989ea10ec1b7842b018e22dc15c82df038e15f4279409f8006027c39b8305060e22f43f140d58b0a214204fc307013d034651d88fd038201ac2b5801316de048c4b04081855a0204154409f813e1f7a064c3eb0fa625ca04fc0c90b060c1404f40c9860a0c1c3f082dd0e6a22ea058c51304aa14f204fc2dd033623f204cc13b126102462dc80ee811706fc1564069992a02c4099404b89a20eaa00bc3b709ad000e017804b000615b41998017090e166a00cc2b3056a074c0e889ce802f00bc00b802f0032313c3e440198096000c045802f0ad6110400c80e10ada0ccc4aa877505ee0bac3d787df0a46149451c837511fa0b4c08a81c1042e258c197806904fa016a043c0bf172d000e0178003107d02060e182d280eb2ffc3ef404b90ba00be045802f00320384025843b0102021c2c68b2706de0d9443a807505ce0bd43ef8bfd012208443b94091861a2a2c29886c30d7a18b437980c916a101d63de870b0f721f1c3e2830d02ea01d2043c08b009600bc21d8bfd10ea0ccc04382f50eee28dc6008c94810f022c025802f08760242040c04b005e022c21d8875066608e4087402f811600bc04c858d0096111c43a8019061a020402f874b010e1f0a02fc0d300bd02063e283d705ce020204cc0d10096) (ReplayFast.packedGroup 6 0x12fa00bc861135e005c3cb836700021f3200bc951002e1f3406b87b3007605f408f403b8f9a035c3d9816904ea0f94126875900760b6c2a881a90cca1aac5168387135213141a584d508de03a44d3841b109906a601d827503510b6e01d82750db206a63278a5d16f9035e2e180d7035a210c36c824d0c0a2d8c3ac401786de254400b81a10eb1005e1cf82f505ce06a424a87790fc61ecc16d801686df25440d0811e82d305f43ac811f02d20db43bc417d858a05f21b6cc2b00150d9e60482c310bd0cd6622840c86170ae415b830b06690d964ae88c70e510d7601882e2860311f4180869086b311ac14141a983520d4e13683e50433290c2ff86d10dd5043640d8333135e043417b8778821b0b5c0868c0b1086170c3cb402f85a600bc3c040ed8432148c11b4087810e03b201fc087007d07ae04381ea801f021c007434f810e2a6a0b0c08702c1039604380e4869b021c43e4019810e00620d7c087035d0d260438a6882f3021c0bc4177810e05da19bc08717890cd60438b7e865f021c309432d810e0fda195c08717d50ca604383ba8647021c5e9431b810e2e8a18cc0870b410c4e0438ae4861f021c577430d810e2b62184c08711b1056604381588607021c57d4301810e1672176c0870b51084e04386688413021c33741a5810e16ba0c9c0870b89061e043866a829b021c2d54143810e24f2094c0871465049e04382088247021c4e740e7810e2292046c9eb107d01ae2c781a4802702dc07382ed060223c40e080b707f2004c03588f10382084c0c987f680d723c40e080b706061fbc0358129024602340a1846c811b048c093812908da05340c3808d15e901ae47881c1016e0fe4009c7f7045e01ac009430386061fda109c127047a084c11d430391e208bc3e780b70e861fd40128b2112a1084e53e808d04250c0617688f1128e1fd2176c0b70066000c3ac87570b061d52109c21300e5039e39e80330f39021e418882d010e000c07341e795fa079a0dfc17f037d010616380408127061404942db890622d216bc4b70b310b5625b8594830f12dc0c342d1896e115a167c4b707dd0a0e25b84b4837712dc25941438956050a0ccc585028504662c9814281ef16440a140018b06163c2c6800081cf163c3f440878b0620d2012c58d0285005e4588c5516f100060008003199100062cc87f50286000417682f90fbe1d8c0dd83bc8003050c3fc87f500021f9438980250f3a021c2488bfb0fbe03dc22d88b1002e145c206800b0696159c127853101ce135c16b831b06321ab435886d1033103de00080f71161021e3ce80010fea1fe4012829d02861d8408c8193002e021a08cc0010ad612043698116817f046405f427d850609f40394041830a0102166c22b0ac10ace16389e8855f0b0c132414382862142153c25114ad059e18e853513da1b72076c0f101da059c4e74287923212a40ea80cb0be9050e4d78003145d045640a86ba80f310d408a8b9c807f073c14582b71412050c4c18915048601e401f4093850e024a151c217045e045a150c963001500260048c00853f00241bc42618012098214cc00918e10a5e0048c68851f00244914289801226f213fc009065109ee004832280e70024039413d894204f42604279814e2daa139c10b125d002e004800a84df0a4c1838b688063138c01840b189c602c20ebc60d03ad09a633381d684cb281c0eb41038206075a130c97b03ad096e1e981d684b325640eb425786b2075a12ac92503ad094e27881d684a30dbc0eb424f899e075a123c4e30a0108fe27781d6847313e40eb422b89ea075a013c4e3004d076e27181da844f138c445421b899a075a014c4e30051084627184fe841b138c27e41ff89c60dca0fec3c3078e1032004c00903fe23c400181fd0d2507fe398858f0e6907f639885830e6907de0b983b083eb02ac5ab41f3886610a20f7c3eb04ee15420ebc85910ae163c0eb41eb87ca2eec0b2849d08f213145f7815f127e03942a741e7927e03942a5413b820204e609d813883c306d448f41df886e10420ebc7f30006160c42d4141863a05020e9c56711b907360698cba82bb033c0ae80ea831719ec0c541a18b1e16340d041c386ee2fc20dfc0b9026906ee25b8221021e2d3c0d0c5830049043e145851f13aa1fd435b81a90e8618841108b4f0546026c08780af0b061fb43fc8017082103be0df88a280ef05cc01a84c700fe07c2032c48f06be2f32007c0d3015e0a2c33b8681111a1a0c31085bb187a0adc4fd82a301da03ac04c82470522003c03b88a500ca0d9c2fc80ee832f310c3e540f783261e72025c40d06be012a077c1e10a0d038e34186ed0c85005e25b856d0002111c0d083710ab61f9c3f78b7b0fe616643a180170c5a16ec31080ef01c6145c63e856a81df2dec3a187130fd206c40d3828b00be034c18f831d056e03bc07b40e396f61fcc24e80e3032e2c843e740e38aaa154c15184d90d5a1ad434186a7083e038c080419787ca2cc429584f3099a136435686b50dda1a9c2bc8101060a05ac16e82df0ec613b40cb41b78ace2b9a0d2c58d0b0600020d0c43508720002077c03702e603ba0cac0a71829064e291829e83171a8c4594181939a187444185b7036229b44c0837b09b9000600087f882eb251c478416184ee099c46c4145800630da099c49d0845)))) (q (q (ReplayFast.packedGroup 6 0x39c3fc80170159039e2c7885e810f05740c580871762039a0cdc173176203c202ec2f300b9047e117817080bb0be402e8170821b02d418940c3801205c200bc3670f2e217c00980170eb2066c471851f01862dc40eb40c390be004c00b875903360434471401781c2217c0e087f9023e030c0b88861002e206c2238954818707043fc80c310bd070642f82bf11c21a4a0cdc33312a221820c5c2490a96090412186dc82cf059c197855082e31dd43bb858f0b061de4001876282d31144166415186860b2c16a414f8bba03c208bc09f0b4e0cb206ac2d3053d030e17b801281771d5c01988408143076c100404b87ea02842024013809602ec2c1884100960a7c16282bf0026025205dc04b053e0b1415f8095002605a2058c18b1409024648e87e680b70d6c0a7404b80b6160c025858b0fed016e005804b0186024405d80b1053e254412682c3005e07042b5824f0336145c2988b1d03861f7c12f835d05ba016c0a882b08177030c048804b186a134405d80c38b1e024611080908177012c478409181822e3c16b404b8096000c430804b0006005c40d84470d260d9c3cb8275049a09c406a80c1049e09bc3ef835306ba0c1445b81ed067210a40488644816302f40b889b6812b0b7c005404b84c2160c04a82270176002c0588435164e07fc061804a816309840608583012a089c005819b038202f451f80b1022e09fc2938297010a08ea113c411082a111c2af82ab0746089a060c9e106d9004e00980c086db0094031c063004a04643fb42218382002a0b4c11f0fd903d611080f480bb088402e40d582d203521b0ca4501a903b607680d485470a8c06a427d84fa0352081c10301a90a7e14f80d481b3036406a402d805a0352027c04f01a90d7e51c80d4845f08bc06a435392c6035219bc22115b50c9e25680d485130a2406a432193e20352185c94f01a90b7e49480d480b7016c06a405780ae0352116c22d01a908c611880d4846708cc06a42b78a46035214ac2210a51085e10b80d485030a0406a41c58442071210fc221043d08ee11d80d480b3016406a424b8a4a035211bc23701a908f611e80d4837b06f406a41c1838203520a3c1cf064e0adc14a814714ca2c442cf41478496190432a8033052613ac1b488d70ae6051c1904297919a035208ac115141d08565fc8a0e82f70b1c036817b052d07ee10a80d483cf11dc24e81e683f307e40fd804504190926124824b0db9023e0a3808e846b08d406a415382a61d5a006c1cf10de06c436186210c5a18144e6800d007d054e2c7875481630b7c16e80b10a7e054c2c042718b06163c13842cf84da2e0a150c51f0e2d0a1615080d48507224c13042718eb2000c3a142458aa209142a4420984321f220fbc433054d002600480d4812b025406a40919122073c275834710d6283c4468b3701aa024410c89df01a6160c1044091839e160c426895101a609d40b4830b012103a60d6835281af105c01481190b1621845bd881909f6035c42080e908a2318a074c0e90ead035e40c841703ee035c3ab41f7888e13ec4e9804506be0e64167818501bd079e1c08ca081ff2a7c54740e9900e1ccc07f800f815e12741f8805f01a6235c145800f040e0c7c514868911562adc19b8a8702e6184437981e681af206427d81dd0666201c3998371173a212c08c8b2100be034c24e831f063a038c2ec869f03ee064c31b80e9043209e406b82fe83b706440ed422398be2e7204ac22304e200f41b6809480eb01d439d42718016085c37182a28447088c3fb422591c61d0a111c2bf053d055e24f8cbe8047008c033c70f0505008e033817b02ae008a10cc8ed0f6e000c3e685830f95070e29d886e837f167c186414f86a20d5c0bb40b5816a131a087c499172902d622e84c4810711c4201406590ba1e5415787ca80bb070c06a80b5021e1fd402e87550446300a02ec10f0fea070c40b8219092231ac05c81bf02fe019402e8083025e053c4a0422381ee161c42f872f100a035a087c0b50432070c06a858f0b061fe43f384470fca1c4c0d080250e86043c3c080d7054e1fbc59085be81af14c420989ff122609c413182230d5a1adc35883e111221bb40a486d1151603941a485d1092e089205ac2190922070c05a82850b1e0e5c3db40b584321f2406b80b4850b111c2c787e6844b14c41b486590cae08944ae854b00fe0f840d2831f0635089628d852116162e540c341c3838608665ec883e83870d842c781c306ee02e42488225037d070e1b081c306fa03541f287c906961d5413681ad043107863828a428387078445882850922070a0f0c0d5036a026c4588517110a07821b0c37d01aa0d843db87f511e225441f28913049d0d8624880bd082a0ddc45883c306c10df607b80250fe90dee543834c86f312e42a4414982c60c7c0a440a5814a050a1b5c46b02a7054c0dd4149819e04fc250814886b327344c484e083db054c1ac414d85760daa00ac5f702990036006801503d90dce2a5854900fe0cba09ec4990aca2b1c444803b027a05e21b8c44705990dbe36c860513c503563d787b10b0603543d9434b8f260aec641425d85320cfc12e42db91d2225c40b4209941e21320d4c467037505f636a8208807700ec2604109808a112408440ef8112002a074cb670f29035e077800a80fb243c005403b80fa) (q (ReplayFast.packedGroup 6 0xc14127825100da005a06ac19f0209018e03180958f020024033877c80c71fdc04a82f700c61fdc00487cb0177038406a409580c61fdc04780e10176025442e81ad0a3e09ac0b8881900121f2c03a813309b604444a94133835a147c0b88819088e2352088c447035a09ac35b8605130609ac07086b70d62193c3688b7d059e0c14497852b0822044445b82550352005a04ac7f701c202ec00487cb00ea04ca034c033026a002410480750129018e3ab806300e201a4126885c80c70414047885d026a018c00985c3103202ec59b81d68387016c20540df858e037a0ddcb07007d067e00980050ea906660cc8134820b0414038408f811e26bc42e419980661d540098104832f0014082413182c6128459e405984960162064c113019204c413d822d05c1062e15e80b7055105c61f281e0819b01d40664147831201d44ed408b80ea022c0054137831215aa099ca910559047609580da820b002410440e98ace0b642318578804b163c01240c980ae04c2063c495018e0962038c0710fe9027605681de80e301c43db8025020901c60b88013166e0982035c531036e1be437a862d0bde02742544025804a00043db402f83fa2ce2012c8e3005e01ac012822501d2004a035c0250026147c11288e312a201ac09a87e7088e051c157878101920cdc03882a70fdd01c614e87e50e26127402f80d316420c1418f831d05e21f3c09b830d05ba04cc31b82050d1a1a0c2dd860f0c0a1a7c114819f05fa01c408e80a4828f25440358135088e004c43a8196805f00bc46740e381c61762035c1470f6e0fe403587f680b3016411e4175828202920a3cc5b028e05c60ba8780828f08940b8837700261f9438981dd066e062c3f781cf01a6051c06481e8828f073c2fd8603111a1a0c448898d0572051c274418b82e210ec0c5419791261e020c5c01310ea2cdc3c0417182e225443fb41718fce004c28f89cb0d621b4449980250fed021e0538086826304c40b8412f825e05c202bc05702e1060e0c1817082ff05fc0b84189892205c205bc0b702e1016602c81708227044c0b84111822205c20b6c56d0661005e2c0801682d312bc00b41618afe005a0afc587002d05162c58016807f06c401f40d580260352041c3f3010504b619e812c827f0c7c09f413b802631ca017c2c3005d03ce0798bd8800b004c002413581e61fb207dc48d06c1002617a817105ce0bcc00440f98b0e2f5c00b406d83760dac036821f05c9007e1798208803b007400f89de802b00540ea40f3828a20fa047c199002d001600283b9107d00161af82bd011e005c42e819906be0af43fa80050fbe23ac13a88fd05be093c05b826f02de05c2002c35f11d6217415e808f002e1fd413a800501b2145c1fc82c1012a23f407980f901f631cc10b82e308d6093c2148199042200a44cb8363102d021615188fc800b00141af82bd011e005c09a88fd042e0d4c14b823b010a09fa09ac35f057a1fd43ef82eb074a05c208ac305060e0d4c3ef40db826a05c2004c0090fbd035e044868a817702ec3fb40bd85f20822051c2ef0411023e00187f480eb02f40b840678f26018e03182c5005d018e3ca80630f02000c032c583002d018e4708b8f038a004a017c2bf005e1e0403a80168047162c01183f9002e000c031806b0b1e23d2031c01700c6008c00187f70596019c032808f0f2a170c0b48818811f019400187f7059604ec06b80da80cb019410c81b50a3e000c3fb8531022a224c4d18c2d038e1e5412f881909f60aca033c01700061fdc16588070e66018c01180650432023c377853100ce057c27d881907ca0d4441b85170a3214740b0802b070e1b1c32d865d03121bb44408911021e028c0b2c3550699058614086c7037a0c2c013823680cf114421f806682bf000c48187f681b7212c21f8264811f005c00187f70596036c482808e8277000c3fb80e7859605a2047c795100e1ccc03180170046019410c881900a3014435d8971011d036e3ca8017100e1ccc031802300ca086406d822b1032023e028865d06a20f941c3803906fe1bc4350862501ce14d4297808f034a1c041948164811f023c09d40e780a219741a883e5070e1bc43678625036230b45c2810f0a3214740f18161063e1b7206dc7950e660384298824706ee0032032c00301c2089408c80e70026147c14e884b087e036c40c83e50b8601940a8c531106d036e06d801281cf004c06b80db9212075c449879481af105c03386ee80f312742988ca103ce05b433b867b02be1bb43518b2d12ea2ae418e83488047035c011818a80cf20645bd884a8047035c03c802306ee112c632402383420a7401181970fbd008e0b8807906ee035c2258067002e000c0d087f70232201c39980231096036c10e89cc81b7185c30f861d0dda1a9c30881ea8047068400b807906ee035c225806703ba000c3fb81190596008c5ce842916ba036c12380c7047e094c17c828b0512039c0a88305056a18941e086190f4901e606b80170386000c0488371059601e20e1c067002e03841458531113a007400640d7802e000c5ec40b98a620032033c01700062f6400b800300ce01e60d087f680cf163c3ca825b0596112c08c80d710961f5403c80b901b6019a0e0c84b0faa20620c5c24d0431039e14c81fb04b902e61118b5c815b02e40b8401790c2) (ReplayFast.packedGroup 6 0xcc0018071000a1d5441f872f100a0a04010802900da0822014c477015205ac14580530bae069c0144021800e14c43aa803310ba1cbc402834b041202bc145800f00a621240ce81b9034e016401087df009e31bc1ba811308da15ac25880c903060cfc03981fb05c100a623b8029121a102c543831300b61b0c44885bb0c5a1b3404340298cee1a0433e867b112216ec30886a310d601a2010c0070a62159c0db80210de21bd423a85d30bde05da010c0070a62159c0db86f10dea22042e985ef03850016003800300e201041308005001303cc41f40058052001c001807100660014104804d06a200241f28531106e2eac28e851900420d1c2c7804308ee267433b867b11221a8c435871d035612fa021c03305020014104817f06860c1401587df04f6015c19086c680570d44003853107ca2eac1a38021106e146428e8567042a06dc0e886f11102244414d808302c900260148351000e000c038803305020ddc0028209009a217410683e5001202cc23b899d0fba19f40158883114d0026140817f068600240158043070e09ec32d87df0dda03e2014c007000601c4014804192561e4a014c0070006017401980410052001c00180710502011411c80e70129010641f81a1108100a6003800300ba001c001807100660a040028209009a0114014845111d2201439783f1093a01e414580ff02fe159c1a187df001209ec1c7808e80530114003800300e200cc14080050412013402f8047034213ec1018733100e0d8c0ce8079008200a2023c007000601c4026805f08ee00cc002820901660a04402872f00f22124020819d0372069c0fc81c7141e1aec36086bd11021a9c37989d100961c740df80468083001c0018071009a017c01980050412004428b806709f6217417787df018a05ec020807304f607ec170856b08d201ba033c045000e000c038803305020d8c0c886748023001c29884d9113e1ab435888910dda1b44545801100f62edc087895d06d20f841f580b480bf01c40198281000e05fc193805d008a041c004815509f623f40de812d023e05b202ec091102d005648c8aa7002900ce0038283000e000c038805d0232017c033805d000e00cc05e800300e2008c04080c101ae2dec04486a8817b001c02f806700ba000c038803301e6035c003805d000601c41f280bd0183163c37740bd8a3e0544003405f80ba001c00180710232082402f80bd000e0f9448986ee817b001c00180710b1e017202fc007000600cc048805d800e000c038885d01ee147c019881707ca01741368b1680bb017c42e83f9000e000c038834b00ba082202fc26110ba001c41f851f0066205c4e5800300e21ac4368893301ed00ce0198b370182035402f8007000601c41b882bf017900ce003800300e2035406880670b1e00ca060c0d5018e030206ac00701aa06b428f826d113e300a06ac007000601c41a580d184120be402fc007000601c402f8119000e000c038805f016f03dc42e405f800e000c03880c7016e01d43738007000601c405b80c700ea0fe442e83d5028e21240c5856b0eaa03d402f8b21060a1f7c15483e906820dd41e480da819b0dc4164892a802f1e4c045875502fe005a063c0cd01e6001c0018071016e033401180d100ce054c15f889304ae163c42583f1018e001a068c007000603bc03840cd800e000c03880b705060d2a063c1cd0d5e1a1205dc6ed08ca09cc192407d94ee0d6c14589cd0c02185c30f861d03960724446898d112a220c03e8163028502de1bb8261041206d4003851f122614c426c841307d60f8435682630d0622443768a8b00f60044087831b016a0da424e8b2d01ca154c0ab40b58caa196410981a50ac6128454740a18dda22340e980c70951026e41f81f71091024e11082a4811f015c049408b809a1cec164875480fb01541888a870606048c1488a8880db0534033406981d6032c09185a503360fac05a834e80cb073c5a44063816627340c08a6d0c2e1874010888d0b6e220c0dd4053923e187c30e8207112a220c1888a87151232e45378186809b0b1c165879280670aec5b3403188ee02a4025837a803f008c42e400b830a037a003c00b000d005e05681088017057c0a2885c800f001c038400992be0282003c00905ee001a004c01700e2002c0048033011604d2004c29d03ba00240f2400b80e2007c0034009858601f2003c07100ca018c00b8069033203ec00584d1075632d40048209033e001c156800b049e00c407d801309a2232c036856b0a2e045404d808f02de0a141ae805302c2042c45b827d03e608d4424804d01a630542ec85db0bbe2234341811b0bd618445c982b909ca0de4090406d811e07fc036816903b22762034c19700e10196038806900c602dc0328754816f005c06e8104812b040c47e406d85a22ce2031c07100121f2c009885c809308f411b8057004e012200bc095002e01c4031806d05ee01c4019813500120824070807505520194169406d802e01c400480bb0411005e03880d505ee018c0828017031201d42b580650eaa0344066401780e2023c031810501aa04d42e180650eaa205c59b82e90fbe005c2b5821b18dd005e2b480b70a3e06b415484d901ea147c04781ad04d61adc358864f0c0a1b440f882a10a9600ac1ed852b04360a541e483c301b6056c07e83390726))) (q (q (ReplayFast.packedGroup 6 0xda432b834f0086128418f80cf027e172a00cc0010412029c0708033123e067402788cb017e276a00bc021000e00a401983e50002029c0b5879305021cbc001888d002e26a40a786ab0d4a00dc31081490c22247c0b3819d0a2e013c63640178dda223401083e50002029c0b58007051611bc23c84730ad6145c00b85db0bbe178c30c86110d4607d448f85490202011c2b9820a802f223401083e50002029c0b580070516000c002803301d603c40ae8bcb019600dc0b386d90c4200d448f4013800e00a401980130696098458e87df053e0cec1424001800e00a40008015900a163c4034001800e00840168001006600c401285670312005c18b8293031a2c745908015041215ac28b8019111a18bc376803d003a0c5448c84a9064a025c00f81c90196049a00cc6170d5a0d6200ac031031200cc00980750126212420a834113b60472000c017005a00cc012803b0a2e01b41048019002a00043974019800e0c5c14680210e520d9437c83eb0c4218b40fa8018802b00cc0168031004a001c18b8017004201b4590803b056e092c28b8209051a03841998005007e01041f280150c2e196c34f86ad0d9a07d4122801b0df218b401c401b800e00841f285490a5e1544122800500662aa4192801b065e0c045d883b317d9005601083e5000e0c5c2b38033111a18bc3768315123212a455381d3064a025c0658495075627640858b03031e1e6c00a832b015600aa020c33300b900fe066809a807b0ccc2c7805d0142212201dc02d026e00c2012c3330fbe0094639403992320184143401b804200cc26382450aa205cc197801b0e3100d60d38116805b005c0108007005a21743778041007a2c84425843500d500b60028840802f003c00b82710ea9005e01881890066067c1048021000e05fc056802301b6015c04e87df109215ac5f2851701b208b411982310df21bc44bf802d0c4224441ac801680630014004401f804209dc0f7803906dd003e00f8756800b003c018804d00420fe40028033001e004c10c8a7706b60d5c1a280af03621ccc145807d139a099c13b803e8063003c003800300e2163c019800f0026086401083f9000a001c00180710e66201c3ab803b103202e4073400f806a003c01083f9000a1c8440b800702d602a423b80b110921cbc40280510062159c1498b1d031a02842ec805903460292018c02107f20014007803508ee05ac054800701622124390881700aa1cbc40287df00a601240d1804b13a200c2025c6770d0216ec0ba4031834606cc054802102d611dc019800700960c442028031062616942ab852f0c12063410783830149015601080070d5a22444b8825100bd012602480551986016a024ca890152008423b800713a2136433b86810a3a16ec024405f8d6e1ad42dd86a7138e03aa02ac0a90042001c0ac805b0cee1a040a085bb00aa0c8a02dca8901520084003800300660c44176863b05f5014e0108007150e02ec33b4035801e0384019800707f2000c038872f100a00840028051041204ec3ef803508de30741a0835e806b008400380350366068c02986f90de21bdc37a862d11021a9c308812903de0fac0b9810c80a700d40d181b3000e159c149818d062e00840198097064a016c446862f0952014c065879a80b7068c0d98021000e19dc3668a490626167c0f78322806b001c0108567062e04c4149818d00660164446862f0dda24642548097064a07240658a55024e00d40b98277098e29fc0f84059800e00842b3831702620a4c0c685fb0cee1a7c3568077149232e40c9831902b212640a5405180420fe4002800f01c21cbc40281b1011a0a2c03e8a77139a099c13b835706b600fe30b861f0c3a22344c68883061e2a2404c81ae801f00cc0cf820900420fe4002800f00c60982007c033033e082400383f9004200144b3872f100a00ec0078c730fbe2c7401f861912222d0201fc0070de201640e9400f80420fe400288050e5e00cc0cf8209001e00ee0108051000d003e019819f04120a2c01083f9000a259c4028007000600ec48883e309ba0ffc1ab85d30aca003a01dc033033e082414585d700420fe4002872f100a001c00186250bfa1a84378803f027a016455c84c10076003c09c818d02f1016640b87550042001c24a849d10920b6c1344057825e044c042405389520c5c54080e880932b7c539814102ba0c22023c1a7000e027c2cf834d069e14bc04b8a830a9201fc18640438066001c298886b06e5008600380210051010601980c2805f00cc206802f025608ea014c00300e1008608c80b6801f00cc00385630ace05f2002c007000601c402080330042004c104800500021bba002c0330042004c1048007000601c41648005009a21043ab800f02d6079c47d81c0801f00cc00982090eae201c399807105920a04014800e805700dc0b9804280530f940038531106e145c1bb80af006600a40158049033a011a007c8190066004c1048007100e1ccc164800f0faa212a026c00700060092010c0211805011e0198c2d05fe146431f8328808703c42658386804320fc00287550e5e2014003800300e200cc298802107ca23ec41b834b0a3208240578029065218fc17f802b800e0c5c0154029800e14c41f288370a3214741a8840b0fba19dc340803711221bb40a4886b021e0c22010c0070a62) (ReplayFast.packedGroup 3 0x232c017400b80061d54003802901160984019885d0f26011400587df062e08540e3830b11f9002e00288f30066001c01482610022002c13d8124802300cc1bb841700221ab400b84810109005e00288f3066900460038531004200a4019828111221bb45458a0f021e0da40e3865703f20d3c0ce801080070984003885d00421cbc0098209000205ac05380191092006c3ef8003102e005c2ec86170d3e1b3413c8bcb123e2f0c43389330196069c28c834c8037028c0004019800e0084000849d032a034c071400386ee0084000816b0066001c01485310f260a043978003082e006430b861d11221bb43088a8b021e)) (q (ReplayFast.packedGroup 2 0xa400180230016163c0008757014e0192005c0070052163c0038029001e001c014802300321e54147884a800709840098209000e0004010872f000601944b88531014e1b0400686a707ca2ef2001c261000e00a401080330f260a0442e800301161d540058817041a2dec424843711fa06f44d580ed004e) (ReplayFast.packedGroup 0 0xe00a400a8005001209840098209000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296215 : (runProg 6 (evenMask 217) (s2296215,get4 s2296215 0) p2296215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h44 h50 h52 h56 h58 h59 h62 h64 h66 h73 h113 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2296215 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4089,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1021,Z2135,Z3512⟩,⟨Z360,Z1219,Z2361,Z3715⟩,⟨Z594,(R (R u30 Z1525 30) u62 62),(R (R Z2696 u114 114) u120 120),Z3898⟩,⟨Z797,(R Z1840 u44 44),(R (R Z3263 u123 123) u125 125),Z3984⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4116,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1076,(R (R Z2194 u44 44) u59 59),Z3570⟩,⟨Z447,(R u30 Z1305 30),Z2392,Z3759⟩,⟨Z674,Z1577,(R u56 Z2769 56),Z3922⟩,⟨Z866,(R u101 Z1891 101),Z3320,Z4005⟩⟩,⟨⟨⟨Z164,(R Z4138 u62 62),Z164,Z164⟩,(R u7 Z1135 7),Z2260,Z3608⟩,⟨(R (R Z488 u66 66) u73 73),Z1434,(R (R Z2458 u44 44) u64 64),Z3791⟩,⟨(R u7 Z720 7),(R u128 Z1651 128),(R u56 Z2862 56),Z3944⟩,⟨Z895,(R u101 Z1936 101),Z3353,Z4025⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4167 u62 62),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1183,(R u37 Z2285 37),Z3656⟩,⟨Z546,(R (R Z1497 u94 94) u125 125),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3841⟩,⟨Z764,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z3102 u122 122) u123 123),Z3964⟩,⟨Z973,(R u56 Z2025 56),Z3437,(R Z4063 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4101,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,(R Z2142 u58 58),Z3521⟩,⟨(R u71 Z366 71),(R Z1233 u120 120),Z2368,Z3721⟩,⟨Z598,Z1557,(R u37 Z2716 37),Z3902⟩,⟨Z811,Z1847,(R u128 Z3296 128),Z3989⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4122,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1099,(R (R Z2219 u105 105) u123 123),Z3577⟩,⟨Z453,(R (R (R Z1337 u89 89) u94 94) u122 122),Z2404,Z3763⟩,⟨Z691,Z1594,(R (R Z2802 u114 114) u120 120),Z3926⟩,⟨Z875,(R u101 Z1901 101),Z3324,Z4009⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4144 u60 60),(R Z189 u66 66),(R Z189 u66 66)⟩,(R u7 Z1148 7),Z2264,Z3616⟩,⟨Z494,Z1438,(R u128 Z2469 128),Z3808⟩,⟨Z728,(R u37 (R u1 Z1677 1) 37),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3949⟩,⟨(R u27 Z919 27),(R u101 Z1941 101),Z3386,(R Z4031 u60 60)⟩⟩,⟨⟨(R u71 Z321 71),(R u56 Z1191 56),(R u101 Z2311 101),Z3663⟩,⟨Z557,(R u30 Z1502 30),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3868⟩,⟨Z770,Z1787,(R u128 Z3198 128),Z3969⟩,⟨(R (R Z992 u28 28) u52 52),(R u56 Z2030 56),Z3446,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4106,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1046 u5 5),(R (R Z2166 u105 105) u122 122),Z3536⟩,⟨(R u71 Z370 71),(R u57 Z1245 57),Z2374,Z3742⟩,⟨Z628,Z1563,(R u101 Z2736 101),Z3908⟩,⟨(R u65 Z840 65),Z1865,(R u128 Z3306 128),Z3994⟩⟩,⟨⟨⟨Z156,(R Z4128 u62 62),Z156,Z156⟩,Z1118,Z2250,Z3591⟩,⟨Z458,(R u27 Z1358 27),Z2421,Z3778⟩,⟨(R Z702 u94 94),(R Z1605 u91 91),(R u56 Z2811 56),(R Z3934 u60 60)⟩,⟨(R u50 Z879 50),(R u37 Z1907 37),Z3331,(R Z4015 u62 62)⟩⟩,⟨⟨⟨Z259,(R Z4150 u60 60),Z259,Z259⟩,(R u71 Z1163 71),Z2269,Z3620⟩,⟨Z500,(R Z1442 u91 91),(R u121 (R u113 Z2532 113) 121),Z3828⟩,⟨(R u71 Z745 71),(R u50 Z1726 50),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3953⟩,⟨(R u27 Z932 27),(R u37 (R u7 Z1974 7) 37),Z3395,Z4051⟩⟩,⟨⟨(R u71 Z332 71),(R u56 Z1198 56),Z2330,Z3674⟩,⟨(R (R Z572 u28 28) u44 44),(R u30 Z1508 30),Z2630,Z3882⟩,⟨Z775,(R Z1813 u97 97),Z3226,Z3973⟩,⟨(R (R Z996 u28 28) u52 52),(R u57 Z2067 57),Z3469,Z4072⟩⟩⟩,⟨⟨⟨⟨Z61,(R Z4112 u62 62),Z61,Z61⟩,Z1056,Z2185,Z3564⟩,⟨Z410,(R u57 Z1253 57),Z2385,Z3754⟩,⟨Z652,Z1568,(R u56 (R u50 Z2754 50) 56),Z3915⟩,⟨(R u113 (R u65 Z853 65) 113),Z1869,(R u128 (R Z3314 u120 120) 128),Z3999⟩⟩,⟨⟨⟨Z160,Z4132,Z160,Z160⟩,Z1125,Z2255,Z3601⟩,⟨Z479,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2437,Z3784⟩,⟨(R u7 Z710 7),(R (R Z1631 u28 28) u64 64),Z2821,Z3939⟩,⟨(R u50 Z884 50),(R u37 Z1915 37),Z3337,Z4020⟩⟩,⟨⟨⟨Z293,(R Z4160 u62 62),Z293,Z293⟩,(R u71 Z1174 71),Z2275,Z3651⟩,⟨Z515,Z1473,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3832⟩,⟨(R u71 Z751 71),Z1730,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),Z3959⟩,⟨(R Z964 u91 91),(R u101 (R u71 Z2000 71) 101),Z3432,Z4057⟩⟩,⟨⟨(R u7 Z340 7),(R u56 Z1202 56),Z2344,Z3708⟩,⟨Z586,(R u30 Z1517 30),Z2683,Z3886⟩,⟨Z779,Z1819,(R (R Z3234 u59 59) u64 64),Z3979⟩,⟨Z1017,Z2117,Z3505,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4093,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1022,(R (R Z2138 u44 44) u58 58),Z3514⟩,⟨(R u71 Z361 71),Z1220,Z2362,Z3716⟩,⟨Z595,(R (R u30 Z1526 30) u62 62),Z2700,Z3899⟩,⟨Z798,(R (R Z1842 u44 44) u52 52),(R u128 Z3291 128),Z3985⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4117,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u30 Z1078 30),(R (R Z2195 u44 44) u59 59),Z3572⟩,⟨Z450,(R (R Z1312 u28 28) u58 58),Z2394,Z3760⟩,⟨Z679,Z1581,Z2788,Z3923⟩,⟨(R u50 Z868 50),(R u101 Z1892 101),Z3321,Z4006⟩⟩,⟨⟨⟨Z184,Z4139,Z184,Z184⟩,(R u7 Z1137 7),Z2261,Z3613⟩,⟨(R (R Z490 u66 66) u73 73),Z1435,(R Z2459 u64 64),Z3792⟩,⟨(R u7 Z722 7),(R Z1653 u94 94),(R u56 Z2863 56),Z3945⟩,⟨Z901,(R u101 Z1937 101),Z3382,Z4026⟩⟩,⟨⟨(R u7 Z306 7),(R u56 Z1186 56),(R u37 Z2291 37),Z3658⟩,⟨Z547,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2594,Z3854⟩,⟨Z765,(R (R (R Z1763 u66 66) u97 97) u114 114),(R u57 Z3116 57),Z3965⟩,⟨Z976,(R u56 Z2027 56),Z3439,Z4064⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4103,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1038,(R (R Z2143 u44 44) u58 58),Z3522⟩,⟨(R u71 Z367 71),(R u57 (R u27 Z1239 27) 57),Z2371,Z3722⟩,⟨Z599,(R u27 Z1559 27),(R Z2722 u49 49),Z3903⟩,⟨(R u1 Z814 1),Z1852,(R u128 Z3297 128),Z3990⟩⟩,⟨⟨⟨Z141,Z4123,Z141,Z141⟩,Z1108,(R (R Z2220 u105 105) u123 123),Z3578⟩,⟨Z454,(R (R Z1338 u89 89) u122 122),Z2409,Z3764⟩,⟨Z696,Z1595,Z2806,Z3929⟩,⟨Z876,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3325,Z4010⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4145 u62 62),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u7 Z1149 7),Z2265,Z3617⟩,⟨(R u27 Z496 27),Z1439,Z2483,Z3823⟩,⟨(R u71 Z739 71),Z1712,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3950⟩,⟨(R u27 Z922 27),(R u37 (R u7 Z1962 7) 37),Z3388,(R Z4032 u62 62)⟩⟩,⟨⟨(R u71 Z322 71),Z1193,(R u101 Z2317 101),Z3665⟩,⟨(R (R Z569 u28 28) u44 44),(R u30 Z1503 30),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3875⟩,⟨Z771,Z1788,(R (R (R Z3209 u94 94) u122 122) u125 125),Z3970⟩,⟨(R Z993 u52 52),(R u56 Z2031 56),Z3452,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4107,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1050,(R (R Z2167 u105 105) u122 122),Z3545⟩,⟨Z386,(R u57 (R u27 Z1248 27) 57),Z2375,Z3743⟩,⟨Z635,(R u27 Z1564 27),(R u101 Z2742 101),Z3909⟩,⟨(R u65 Z843 65),Z1866,(R u128 Z3309 128),(R Z3996 u60 60)⟩⟩,⟨⟨⟨Z157,(R Z4129 u62 62),Z157,Z157⟩,Z1121,Z2251,Z3595⟩,⟨Z459,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2430,Z3780⟩,⟨(R Z703 u94 94),Z1606,(R u56 Z2813 56),(R Z3935 u62 62)⟩,⟨(R u50 Z880 50),(R u37 Z1910 37),Z3332,Z4016⟩⟩,⟨⟨⟨Z263,(R Z4151 u62 62),Z263,Z263⟩,(R u71 Z1167 71),Z2270,Z3632⟩,⟨(R u27 Z503 27),(R Z1445 u91 91),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3829⟩,⟨(R u71 Z746 71),Z1727,(R u57 Z2924 57),Z3955⟩,⟨(R u27 Z935 27),(R u101 (R u71 Z1988 71) 101),Z3397,Z4053⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1199,Z2333,Z3689⟩,⟨Z575,(R u30 Z1511 30),(R Z2645 u123 123),Z3883⟩,⟨Z776,(R Z1814 u97 97),Z3231,Z3975⟩,⟨Z1004,(R u57 Z2070 57),Z3495,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4113,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1058,Z2188,Z3566⟩,⟨Z440,(R u57 Z1254 57),Z2386,Z3756⟩,⟨(R u30 Z664 30),Z1569,(R u56 Z2757 56),Z3916⟩,⟨(R u113 (R u65 Z856 65) 113),Z1870,(R u128 (R Z3315 u120 120) 128),Z4001⟩⟩,⟨⟨⟨Z161,Z4133,Z161,Z161⟩,(R Z1127 u94 94),Z2257,Z3602⟩,⟨Z482,Z1431,Z2439,Z3786⟩,⟨(R u7 Z713 7),(R u128 Z1639 128),Z2824,Z3940⟩,⟨Z885,Z1931,Z3339,Z4022⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4161,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u71 Z1175 71),Z2276,Z3652⟩,⟨Z526,(R (R Z1494 u89 89) u94 94),(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3833⟩,⟨Z758,(R u50 Z1732 50),(R u128 Z3095 128),Z3960⟩,⟨(R Z969 u91 91),Z2011,Z3433,Z4058⟩⟩,⟨⟨(R u7 Z341 7),Z1203,(R Z2353 u62 62),Z3710⟩,⟨Z588,(R (R u30 Z1522 30) u62 62),Z2693,Z3895⟩,⟨Z790,Z1822,(R (R Z3236 u59 59) u64 64),Z3980⟩,⟨Z1018,Z2122,Z3508,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4097 u60 60),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1023,(R (R Z2140 u44 44) u58 58),Z3515⟩,⟨(R u71 Z363 71),Z1222,Z2365,Z3718⟩,⟨Z596,Z1553,(R u37 Z2703 37),Z3900⟩,⟨Z801,(R (R Z1843 u44 44) u52 52),(R u128 Z3293 128),Z3987⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4118,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u30 Z1087 30),(R (R Z2217 u105 105) u123 123),Z3574⟩,⟨Z451,(R (R Z1335 u89 89) u94 94),Z2398,Z3761⟩,⟨Z685,Z1582,Z2799,Z3924⟩,⟨(R u50 Z871 50),(R u101 Z1895 101),Z3322,Z4007⟩⟩,⟨⟨⟨Z187,Z4140,Z187,Z187⟩,(R u7 Z1139 7),Z2262,Z3614⟩,⟨(R (R Z491 u66 66) u73 73),Z1436,(R (R Z2460 u44 44) u64 64),Z3801⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1666 1) 37),(R u56 Z2869 56),Z3946⟩,⟨(R (R Z913 u66 66) u114 114),(R u101 Z1938 101),Z3384,Z4027⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1187,Z2299,Z3660⟩,⟨Z548,(R (R Z1499 u89 89) u125 125),Z2613,Z3861⟩,⟨Z768,Z1765,(R u57 Z3117 57),Z3966⟩,⟨Z982,(R u56 Z2028 56),Z3443,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4104,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1041,(R (R Z2164 u105 105) u122 122),Z3524⟩,⟨(R u71 Z368 71),(R u57 Z1242 57),Z2372,Z3724⟩,⟨(R Z620 u5 5),(R u27 Z1560 27),(R u101 Z2729 101),Z3904⟩,⟨(R u1 Z817 1),Z1853,(R u128 Z3302 128),Z3991⟩⟩,⟨⟨⟨Z153,(R Z4126 u60 60),Z153,Z153⟩,Z1112,(R Z2221 u123 123),Z3579⟩,⟨Z455,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2412,Z3775⟩,⟨(R Z699 u94 94),(R Z1600 u91 91),(R u56 Z2807 56),Z3930⟩,⟨(R u50 Z877 50),Z1905,Z3327,Z4012⟩⟩,⟨⟨⟨Z247,Z4146,Z247,Z247⟩,Z1151,Z2266,Z3618⟩,⟨Z497,Z1440,(R u121 (R u113 Z2525 113) 121),Z3826⟩,⟨(R u71 Z740 71),Z1723,(R (R u56 Z2883 56) u64 64),Z3951⟩,⟨Z924,(R u37 (R u7 Z1971 7) 37),Z3390,Z4033⟩⟩,⟨⟨(R u71 Z330 71),(R u56 Z1195 56),(R (R Z2325 u105 105) u125 125),Z3666⟩,⟨(R (R Z570 u28 28) u44 44),(R u30 Z1505 30),(R (R Z2619 u52 52) u59 59),Z3880⟩,⟨Z773,Z1791,Z3211,Z3971⟩,⟨(R (R Z994 u28 28) u52 52),Z2033,Z3460,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4109,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1051,(R (R Z2168 u105 105) u122 122),Z3547⟩,⟨(R u1 Z392 1),(R u57 (R u27 Z1250 27) 57),Z2382,Z3746⟩,⟨Z641,(R u27 Z1565 27),(R u113 (R u101 Z2745 101) 113),Z3910⟩,⟨(R u113 (R u65 Z847 65) 113),Z1867,(R u128 (R Z3311 u120 120) 128),(R Z3997 u62 62)⟩⟩,⟨⟨⟨Z158,Z4130,Z158,Z158⟩,(R Z1123 u94 94),Z2252,Z3596⟩,⟨Z460,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2432,Z3782⟩,⟨(R Z704 u94 94),(R u30 Z1609 30),(R u56 Z2815 56),(R Z3936 u62 62)⟩,⟨(R u50 Z882 50),(R u37 Z1911 37),Z3333,Z4018⟩⟩,⟨⟨⟨Z266,Z4152,Z266,Z266⟩,(R u71 Z1171 71),Z2272,Z3644⟩,⟨(R u27 Z509 27),Z1447,(R u50 Z2560 50),Z3830⟩,⟨(R u71 Z748 71),(R u50 Z1728 50),(R u57 Z2925 57),(R Z3957 u60 60)⟩,⟨Z940,(R u101 (R u71 Z1997 71) 101),Z3408,Z4054⟩⟩,⟨⟨Z334,(R u56 Z1200 56),Z2340,Z3703⟩,⟨Z580,(R u30 Z1512 30),Z2681,Z3884⟩,⟨Z777,(R Z1817 u97 97),(R (R Z3232 u59 59) u64 64),(R Z3977 u60 60)⟩,⟨Z1010,(R u57 Z2074 57),Z3500,(R Z4076 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4114,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1060,(R (R Z2191 u44 44) u59 59),Z3568⟩,⟨Z443,Z1288,Z2388,Z3757⟩,⟨(R u30 Z666 30),(R u27 Z1571 27),(R u56 (R u50 Z2765 50) 56),Z3920⟩,⟨Z864,(R u37 (R Z1888 u5 5) 37),Z3318,Z4002⟩⟩,⟨⟨⟨Z162,Z4135,Z162,Z162⟩,(R Z1128 u94 94),Z2258,Z3603⟩,⟨Z485,Z1432,Z2444,Z3787⟩,⟨(R u7 Z714 7),(R u128 Z1641 128),(R Z2855 u120 120),Z3941⟩,⟨Z891,(R u101 Z1932 101),Z3351,Z4023⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z4165 u60 60) u62 62),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1177,(R u37 Z2278 37),Z3653⟩,⟨(R (R Z540 u73 73) u91 91),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3835⟩,⟨Z759,Z1734,(R u128 Z3096 128),Z3961⟩,⟨Z970,Z2022,Z3434,Z4060⟩⟩,⟨⟨(R u7 Z343 7),Z1209,(R Z2354 u62 62),Z3712⟩,⟨Z591,(R (R u30 Z1523 30) u62 62),(R (R Z2694 u114 114) u120 120),Z3896⟩,⟨Z795,Z1825,(R u128 Z3246 128),Z3981⟩,⟨Z1019,Z2124,Z3509,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4099 u62 62),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1028,(R (R Z2141 u44 44) u58 58),Z3519⟩,⟨(R u71 Z365 71),Z1225,Z2367,Z3719⟩,⟨Z597,(R u27 Z1554 27),(R u37 Z2710 37),Z3901⟩,⟨Z809,(R (R Z1844 u44 44) u52 52),(R u128 Z3294 128),Z3988⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4119,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1095,(R Z2218 u105 105),Z3575⟩,⟨Z452,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2401,Z3762⟩,⟨Z689,Z1583,(R (R Z2800 u114 114) u120 120),Z3925⟩,⟨(R u50 Z873 50),(R u101 Z1896 101),Z3323,Z4008⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4142,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u7 Z1146 7),Z2263,Z3615⟩,⟨Z493,Z1437,(R (R Z2461 u44 44) u64 64),Z3803⟩,⟨(R u7 Z725 7),(R u37 (R u1 Z1672 1) 37),(R u56 Z2875 56),Z3948⟩,⟨Z917,(R u101 Z1939 101),Z3385,Z4029⟩⟩,⟨⟨(R u71 Z320 71),(R u56 Z1189 56),(R u101 Z2304 101),Z3661⟩,⟨Z551,(R u30 Z1501 30),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3866⟩,⟨Z769,Z1773,(R u57 Z3118 57),Z3968⟩,⟨(R Z991 u28 28),Z2029,Z3445,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4105,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1044 u5 5),(R Z2165 u105 105),Z3534⟩,⟨(R u71 Z369 71),(R u57 Z1244 57),Z2373,Z3733⟩,⟨(R Z621 u5 5),Z1562,(R u113 (R u101 Z2732 101) 113),Z3907⟩,⟨(R u1 Z823 1),Z1861,(R u128 Z3303 128),Z3992⟩⟩,⟨⟨⟨Z155,(R Z4127 u60 60),Z155,Z155⟩,Z1115,(R (R Z2222 u105 105) u123 123),Z3589⟩,⟨Z456,(R u27 Z1355 27),Z2420,Z3776⟩,⟨(R Z701 u94 94),(R Z1604 u91 91),(R u56 Z2808 56),(R Z3933 u60 60)⟩,⟨Z878,(R u37 Z1906 37),Z3328,(R Z4014 u60 60)⟩⟩,⟨⟨⟨Z258,Z4148,Z258,Z258⟩,(R u71 Z1158 71),Z2268,Z3619⟩,⟨(R u27 Z499 27),(R Z1441 u91 91),(R u121 (R u113 Z2529 113) 121),Z3827⟩,⟨(R u71 Z742 71),(R u50 Z1724 50),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3952⟩,⟨(R u27 Z926 27),(R u37 (R u7 Z1973 7) 37),Z3392,Z4050⟩⟩,⟨⟨(R u71 Z331 71),(R u56 Z1197 56),Z2329,Z3670⟩,⟨(R (R Z571 u28 28) u44 44),(R u30 Z1506 30),Z2626,Z3881⟩,⟨Z774,Z1799,Z3225,Z3972⟩,⟨(R (R Z995 u28 28) u52 52),(R Z2061 u120 120),Z3467,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4111 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1054,Z2170,Z3563⟩,⟨(R u1 Z398 1),(R u57 (R u27 Z1251 27) 57),Z2383,Z3752⟩,⟨(R (R Z647 u69 69) u73 73),(R u27 Z1566 27),Z2753,Z3913⟩,⟨(R u65 Z849 65),Z1868,(R u128 (R Z3312 u120 120) 128),Z3998⟩⟩,⟨⟨⟨Z159,Z4131,Z159,Z159⟩,(R Z1124 u94 94),Z2253,Z3599⟩,⟨Z478,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2435,Z3783⟩,⟨Z705,(R u30 Z1620 30),Z2817,Z3938⟩,⟨(R u50 Z883 50),(R u37 Z1913 37),Z3335,Z4019⟩⟩,⟨⟨⟨Z287,(R Z4159 u60 60),Z287,Z287⟩,(R u71 Z1172 71),Z2274,Z3645⟩,⟨(R u27 Z512 27),(R u30 Z1449 30),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3831⟩,⟨(R u71 Z749 71),(R u50 Z1729 50),(R u57 Z2928 57),(R Z3958 u62 62)⟩,⟨Z947,(R u101 (R u71 Z1999 71) 101),Z3427,Z4056⟩⟩,⟨⟨(R u7 Z339 7),(R u56 Z1201 56),Z2342,Z3707⟩,⟨Z582,(R u30 Z1514 30),Z2682,Z3885⟩,⟨Z778,Z1818,(R (R Z3233 u59 59) u64 64),(R Z3978 u62 62)⟩,⟨Z1011,Z2086,Z3501,(R Z4077 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4115,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1072 u69 69),(R (R Z2193 u44 44) u59 59),Z3569⟩,⟨Z444,(R u30 Z1293 30),Z2389,Z3758⟩,⟨(R u30 Z671 30),(R u27 Z1572 27),(R u56 (R u50 Z2766 50) 56),Z3921⟩,⟨Z865,(R u101 Z1889 101),Z3319,Z4003⟩⟩,⟨⟨⟨Z163,(R Z4137 u60 60),Z163,Z163⟩,Z1129,Z2259,Z3604⟩,⟨(R (R Z487 u66 66) u73 73),Z1433,(R (R Z2456 u44 44) u64 64),Z3789⟩,⟨(R u7 Z716 7),(R u128 Z1642 128),(R Z2856 u120 120),Z3942⟩,⟨Z892,(R u101 Z1934 101),Z3352,Z4024⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4166 u60 60),(R u7 Z303 7),(R u7 Z303 7)⟩,Z1182,(R u37 Z2281 37),Z3654⟩,⟨(R (R Z545 u73 73) u91 91),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3837⟩,⟨Z762,Z1749,(R u128 Z3097 128),Z3962⟩,⟨Z971,(R u56 Z2023 56),Z3436,(R Z4062 u60 60)⟩⟩,⟨⟨(R u7 Z344 7),Z1210,Z2356,Z3713⟩,⟨Z593,(R (R u30 Z1524 30) u62 62),(R (R Z2695 u114 114) u120 120),Z3897⟩,⟨Z796,(R (R Z1839 u44 44) u52 52),(R u128 Z3247 128),Z3983⟩,⟨Z1020,Z2126,Z3510,Z4087⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296215 ok2296215)
