import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2289809 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 57349) (lf 57349)) (lf 106113677893785) (lf 4899512325) (lf 9076870068535266394310)) (node (node (lf 1155085) (lf 1695751) (lf 1155085) (lf 1155085)) (lf 101716168319113) (lf 15906513101) (lf 1080994218401956012)) (node (node (lf 46730922074117) (lf 126455112319016) (lf 46730922074117) (lf 46730922074117)) (lf 132503030849709) (lf 9002984002601856041108) (lf 2023651)) (node (node (lf 1269787) (lf 14228676692) (lf 1269787) (lf 1269787)) (lf 483357) (lf 69825498701911) (lf 572022031244836926))) (node (node (node (lf 873787397950718084) (lf 3244369) (lf 873787397950718084) (lf 873787397950718084)) (lf 11476967587) (lf 8486430125394151096454) (lf 57731273269289)) (node (node (lf 1187975) (lf 17046757502) (lf 1187975) (lf 1187975)) (lf 1053937981860438178) (lf 53331750395977) (lf 132507192058031)) (node (node (lf 47830433718291) (lf 131952938975276) (lf 47830433718291) (lf 47830433718291)) (lf 8855301943827497287824) (lf 9076798002144061472918) (lf 8523800679)) (node (node (lf 720662262378037388) (lf 123158724870216) (lf 720662262378037388) (lf 720662262378037388)) (lf 69823350956079) (lf 140202699579551) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 3195245) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 30239724216359) (lf 114912455598217) (lf 131957033337000)) (node (node (lf 3288604689) (lf 131951596797976) (lf 3288604689) (lf 3288604689)) (lf 7449468971) (lf 132505178546321) (lf 508967238012370992)) (node (node (lf 118209782145171) (lf 139650191573046) (lf 118209782145171) (lf 118209782145171)) (lf 34638307680295) (lf 1008925627771322520) (lf 8389615675)) (node (node (lf 10805829783) (lf 16913129596) (lf 10805829783) (lf 10805829783)) (lf 140200686117023) (lf 123709958062288) (lf 3195157))) (node (node (node (lf 40134926016521) (lf 10470088732) (lf 40134926016521) (lf 40134926016521)) (lf 127005875364007) (lf 1925325) (lf 8389533805)) (node (node (lf 1812127763) (lf 126454307012636) (lf 1812127763) (lf 1812127763)) (lf 35737416622121) (lf 14295916691) (lf 974947)) (node (node (lf 101715094462613) (lf 109964048269376) (lf 101715094462613) (lf 101715094462613)) (lf 9076653869361651925142) (lf 68725718605909) (lf 68727664902236)) (node (node (lf 53328528777233) (lf 138553498501216) (lf 53328528777233) (lf 53328528777233)) (lf 106115624206496) (lf 7248609378) (lf 3195179)))) (node (node (node (node (lf 286739) (lf 3211591) (lf 286739) (lf 286739)) (lf 123708011454621) (lf 117111747322053) (lf 9076870068535266164902)) (node (node (lf 95118293049477) (lf 14228185172) (lf 95118293049477) (lf 95118293049477)) (lf 8560118009301034123428) (lf 15906480269) (lf 69826572574827)) (node (node (lf 83418980732527781374738436) (lf 100067101294636) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106114751766697) (lf 52232641470535) (lf 2056403)) (node (node (lf 10404369013426501156891) (lf 15033983072) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 532509) (lf 69825364418591) (lf 1148555360443678942))) (node (node (node (lf 4630683653) (lf 3342675) (lf 4630683653) (lf 4630683653)) (lf 15235080355) (lf 40136939708425) (lf 860233)) (node (node (lf 1302663) (lf 100065759117336) (lf 1302663) (lf 1302663)) (lf 1417261) (lf 53331750363153) (lf 140203773452463)) (node (node (lf 30238650327059) (lf 105565330604086) (lf 30238650327059) (lf 30238650327059)) (lf 417827) (lf 119311441764505) (lf 7986798647)) (node (node (lf 86321998758028) (lf 139651399532616) (lf 86321998758028) (lf 86321998758028)) (lf 69823216705591) (lf 1843297) (lf 3178761))) (node (node (node (lf 319495) (lf 3211631) (lf 319495) (lf 319495)) (lf 56628540137507) (lf 8560262142083443769540) (lf 7449960547)) (node (node (lf 11879456909) (lf 94568469331996) (lf 11879456909) (lf 11879456909)) (lf 11879702695) (lf 8855378520966094717072) (lf 132507192107185)) (node (node (lf 7896026205551422750854) (lf 13422362682) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 531458844581576742) (lf 6376087635) (lf 8255266875)) (node (node (lf 12819095707) (lf 123159530176596) (lf 12819095707) (lf 12819095707)) (lf 1144019871287591070) (lf 1013431976446263456) (lf 3326231))) (node (node (node (lf 79791760605864921497911300) (lf 11543830572) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1384489) (lf 1925315) (lf 68727060930605)) (node (node (lf 10134659219) (lf 94569274638376) (lf 10134659219) (lf 10134659219)) (lf 26941055115281) (lf 51132995624981) (lf 1007699)) (node (node (lf 119307280507017) (lf 117660629778496) (lf 119307280507017) (lf 119307280507017)) (lf 106115288719529) (lf 68725987057741) (lf 16980590828)) (node (node (lf 53330676293657) (lf 139653412798566) (lf 53330676293657) (lf 53330676293657)) (lf 565315) (lf 1892455) (lf 3244337)))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 1204357) (lf 1204357)) (lf 123708011454609) (lf 954875284410613892) (lf 860263)) (node (node (lf 918828891648401540) (lf 15033491552) (lf 918828891648401540) (lf 918828891648401540)) (lf 8560118009301034107016) (lf 647239) (lf 69826438324327)) (node (node (lf 86321931657349) (lf 13087637548) (lf 86321931657349) (lf 86321931657349)) (lf 132504104607917) (lf 531476438915366934) (lf 1728691)) (node (node (lf 119857371906203) (lf 16912449603) (lf 119857371906203) (lf 119857371906203)) (lf 1024029) (lf 123710025195735) (lf 1148553160883421374))) (node (node (node (lf 11074084997) (lf 3277149) (lf 11074084997) (lf 11074084997)) (lf 94569275629730) (lf 468414498119122952) (lf 7584161833)) (node (node (lf 1695919) (lf 13087473688) (lf 1695919) (lf 1695919)) (lf 130303739076749) (lf 101553901283135817486237712) (lf 9372022478413690945710)) (node (node (lf 84023517438318590189256710) (lf 12214460470) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3691405331) (lf 123709622493385) (lf 17114783927)) (node (node (lf 4228128799) (lf 14362992726) (lf 4228128799) (lf 4228128799)) (lf 69823216672799) (lf 53332555735073) (lf 3326221))) (node (node (node (lf 1368199) (lf 3342703) (lf 1368199) (lf 1368199)) (lf 88859811120685952352403462) (lf 8560262142083443769480) (lf 15906726059)) (node (node (lf 14026940553) (lf 10469531676) (lf 14026940553) (lf 14026940553)) (lf 12819226795) (lf 6107603027) (lf 132507057660081)) (node (node (lf 18143619768329) (lf 14362001466) (lf 18143619768329) (lf 18143619768329)) (lf 105015777091763) (lf 14967070931) (lf 16980599019)) (node (node (lf 14966841503) (lf 139652204838996) (lf 14966841503) (lf 14966841503)) (lf 4362592289) (lf 876643) (lf 3211553))) (node (node (node (lf 110511187370117) (lf 1105978) (lf 110511187370117) (lf 110511187370117)) (lf 57177356419080) (lf 5436448837) (lf 139104396091627)) (node (node (lf 1220629) (lf 11274838056) (lf 1220629) (lf 1220629)) (lf 62126769446953) (lf 50583239802900) (lf 679987)) (node (node (lf 119309428072601) (lf 138551351017536) (lf 119309428072601) (lf 119309428072601)) (lf 101717040758936) (lf 68725718556701) (lf 69827243663455)) (node (lf 87046201075363972919820304) (lf 1614019) (lf 61029808136231) (lf 3277117)))) (node (node (node (node (lf 1335431) (lf 3260747) (lf 1335431) (lf 1335431)) (lf 2886000675) (lf 98531217785703672605851654) (lf 62129454243913)) (node (node (lf 253959) (lf 16107233392) (lf 253959) (lf 253959)) (lf 96218878664867) (lf 1695943) (lf 110621361574202983892762670)) (node (node (lf 702645114753925252) (lf 116559775957036) (lf 702645114753925252) (lf 702645114753925252)) (lf 132503030800529) (lf 9076798002144061571270) (lf 1040503)) (node (node (lf 2214830101) (lf 13422420040) (lf 2214830101) (lf 2214830101)) (lf 69823350956091) (lf 140202833862815) (lf 3195139))) (node (node (node (lf 13221601413) (lf 3277151) (lf 13221601413) (lf 13221601413)) (lf 1368103) (lf 119311039013063) (lf 132506789404841)) (node (node (lf 5435957261) (lf 116558433779736) (lf 5435957261) (lf 5435957261)) (lf 1062946280693858444) (lf 123709085556881) (lf 62129856716849)) (node (node (lf 100615985504407) (lf 123157516910646) (lf 100615985504407) (lf 100615985504407)) (lf 12282388627) (lf 1008925627905638600) (lf 2056315)) (node (node (lf 4228112407) (lf 15436734566) (lf 4228112407) (lf 4228112407)) (lf 106115691372719) (lf 53332622835744) (lf 3260687))) (node (node (node (lf 22541666164741) (lf 3244411) (lf 22541666164741) (lf 22541666164741)) (lf 127005338443943) (lf 12175328519692063703106) (lf 1941613)) (node (node (lf 7674638256168252833928) (lf 13892812828) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040583343) (lf 6107586579) (lf 1085498367919390896)) (node (node (lf 17593863946248) (lf 16912449594) (lf 17593863946248) (lf 17593863946248)) (lf 105015642841239) (lf 1126021967331868826) (lf 2072701)) (node (node (lf 53328528793625) (lf 138552827412566) (lf 53328528793625) (lf 53328528793625)) (lf 106115691389089) (lf 15772475619) (lf 3211559))) (node (node (node (lf 110512261177481) (lf 1105987) (lf 110512261177481) (lf 110512261177481)) (lf 128104447402149) (lf 7315497029) (lf 139104396091565)) (node (node (lf 15944596496389) (lf 13892911144) (lf 15944596496389) (lf 15944596496389)) (lf 91882494582086001678942224) (lf 134704738771141) (lf 2007267)) (node (node (lf 7969822190145161576596) (lf 1695811) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8254873643) (lf 1826911) (lf 572024230805094494)) (node (lf 106113677910169) (lf 1613893) (lf 4353927054535982366758) (lf 3326271))))) (node (node (node (node (node (lf 155653) (lf 3260741) (lf 155653) (lf 155653)) (lf 123705863938201) (lf 5704884293) (lf 9076870068535266394278)) (node (node (lf 24740957888517) (lf 1105999) (lf 24740957888517) (lf 24740957888517)) (lf 128105521160357) (lf 14027432077) (lf 1135037413930401964)) (node (node (lf 5704458261) (lf 131952670539816) (lf 5704458261) (lf 5704458261)) (lf 106114751783081) (lf 1098995421161226388) (lf 2023635)) (node (node (lf 50031738740763) (lf 14362001475) (lf 50031738740763) (lf 50031738740763)) (lf 1024059) (lf 53332690001951) (lf 140204578824415))) (node (node (node (lf 1089541) (lf 3342673) (lf 1089541) (lf 1089541)) (lf 12013838499) (lf 8486466157489704943750) (lf 925801)) (node (node (lf 1302673) (lf 85772107743256) (lf 1302673) (lf 1302673)) (lf 128654538801323) (lf 62128917192781) (lf 140203907735727)) (node (node (lf 30238650343447) (lf 138550008840236) (lf 30238650343447) (lf 30238650343447)) (lf 1466419) (lf 9076798001593970114710) (lf 8523800663)) (node (node (lf 720662262378037388) (lf 126457259802696) (lf 720662262378037388) (lf 720662262378037388)) (lf 69823350956063) (lf 8265145767599913156766) (lf 3293443))) (node (node (node (lf 1105927) (lf 3244397) (lf 1105927) (lf 1105927)) (lf 56628003282983) (lf 128107668906181) (lf 1925227)) (node (node (lf 5436088337) (lf 138548666662936) (lf 5436088337) (lf 5436088337)) (lf 4228243495) (lf 132506252353681) (lf 508966138500743216)) (node (node (lf 118209782210711) (lf 12885426234) (lf 118209782210711) (lf 118209782210711)) (lf 34638307680279) (lf 1794139) (lf 8523833451)) (node (node (lf 12819112095) (lf 17046683727) (lf 12819112095) (lf 12819112095)) (lf 140200551833775) (lf 1013431976446263456) (lf 3211543))) (node (node (node (lf 40134926082057) (lf 11274616839) (lf 40134926082057) (lf 40134926082057)) (lf 6715398561535624495238) (lf 1794255) (lf 7584194637)) (node (node (lf 3422740499) (lf 131951865233436) (lf 3422740499) (lf 3422740499)) (lf 62125695688745) (lf 14698602707) (lf 974931)) (node (node (lf 119307280507029) (lf 12885549120) (lf 119307280507029) (lf 119307280507029)) (lf 9076626847213796245654) (lf 53332555767885) (lf 139105000128748)) (node (node (lf 53330676293661) (lf 139653010145376) (lf 53330676293661) (lf 53330676293661)) (lf 869299194036617376) (lf 6980124740) (lf 3244331)))) (node (node (node (node (lf 548899) (lf 3227975) (lf 548899) (lf 548899)) (lf 106113677861009) (lf 112713432342661) (lf 9076870067985174806694)) (node (node (lf 112710479093893) (lf 14362001415) (lf 112710479093893) (lf 112710479093893)) (lf 8560081976655523119240) (lf 1062963875027648652) (lf 69826572574823)) (node (node (lf 86321931657363) (lf 11543199788) (lf 86321931657363) (lf 86321931657363)) (lf 97318390276241) (lf 47834326425623) (lf 2056371)) (node (node (lf 87421711769747) (lf 15436636262) (lf 87421711769747) (lf 87421711769747)) (lf 1024065) (lf 105784551419033653416149022) (lf 1148555360443678910))) (node (node (node (lf 306255770582843397) (lf 3178845) (lf 306255770582843397) (lf 306255770582843397)) (lf 8338730055520019054755) (lf 44535120453641) (lf 860201)) (node (node (lf 1433735) (lf 10201022488) (lf 1433735) (lf 1433735)) (lf 7315234859) (lf 62127843385361) (lf 9372026984762366017742)) (node (node (lf 47832446984211) (lf 12214362166) (lf 47832446984211) (lf 47832446984211)) (lf 417811) (lf 123709622509769) (lf 7986667575)) (node (node (lf 87971467526284) (lf 14227767375) (lf 87971467526284) (lf 87971467526284)) (lf 69823216705583) (lf 53332690051153) (lf 3211529))) (node (node (node (lf 581639) (lf 3244399) (lf 581639) (lf 581639)) (lf 56628540203047) (lf 7969930299079227113608) (lf 8255299691)) (node (node (lf 14026940557) (lf 100066027552796) (lf 14026940557) (lf 14026940557)) (lf 12819243183) (lf 8855446076609906966672) (lf 132507192074417)) (node (node (lf 1253401) (lf 647226) (lf 1253401) (lf 1253401)) (lf 531458844581576726) (lf 8255168603) (lf 8255135803)) (node (node (lf 14966579355) (lf 126458065109076) (lf 14966579355) (lf 14966579355)) (lf 1144019320927797406) (lf 123709555343520) (lf 3195163))) (node (node (node (lf 79791760605869319544422404) (lf 12214255623) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 26940786663433) (lf 1925339) (lf 8389501005)) (node (node (lf 10403094675) (lf 100066832859176) (lf 10403094675) (lf 10403094675)) (lf 62125695672361) (lf 46734814781461) (lf 1007667)) (node (node (lf 119307280490633) (lf 123158187999296) (lf 119307280490633) (lf 119307280490633)) (lf 106115288719513) (lf 53332555702301) (lf 139105000128748)) (node (node (lf 53330676293649) (lf 138554572243056) (lf 53330676293649) (lf 53330676293649)) (lf 581699) (lf 61029942616135) (lf 3309873)))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 1335429) (lf 1335429)) (lf 8264866511433774596240) (lf 1630279) (lf 7047274569)) (node (node (lf 139271) (lf 15435874311) (lf 139271) (lf 139271)) (lf 1400875) (lf 778319) (lf 69826438291503)) (node (node (lf 117108525703317) (lf 109962706092076) (lf 117108525703317) (lf 117108525703317)) (lf 132503030833297) (lf 531472590289027094) (lf 9224480056518695862450)) (node (node (lf 119857371898002) (lf 16913031292) (lf 119857371898002) (lf 119857371898002)) (lf 11658900736126495326236) (lf 140202833862875) (lf 9408965512754617893054))) (node (node (node (lf 13221568645) (lf 3342685) (lf 13221568645) (lf 13221568645)) (lf 92370051022980) (lf 468418346611163144) (lf 62129453998121)) (node (node (lf 927837191354318982) (lf 109961363914776) (lf 927837191354318982) (lf 927837191354318982)) (lf 792728653582860428) (lf 123709085556937) (lf 1974385)) (node (node (lf 84023517546408279781031942) (lf 13893025846) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3959840803) (lf 123709622493337) (lf 16577781975)) (node (node (lf 6375612447) (lf 15033172047) (lf 6375612447) (lf 6375612447)) (lf 96111964126363120197550110) (lf 53332622934096) (lf 3162383))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (lf 100616656707747) (lf 8560262142083443753096) (lf 16846282987)) (node (node (lf 11879587985) (lf 13087506460) (lf 11879587985) (lf 11879587985)) (lf 16040452267) (lf 5704933395) (lf 1085498367919587536)) (node (node (lf 18143619751945) (lf 15033172026) (lf 18143619751945) (lf 18143619751945)) (lf 105015777091751) (lf 14967070875) (lf 16980599003)) (node (node (lf 1318945) (lf 123159664394326) (lf 1318945) (lf 1318945)) (lf 4362477601) (lf 811043) (lf 3244321))) (node (node (node (lf 110512261111941) (lf 12885426183) (lf 110512261111941) (lf 110512261111941)) (lf 468400752277372936) (lf 6241787981) (lf 132507057873069)) (node (node (lf 1677893651) (lf 13087604776) (lf 1677893651) (lf 1677893651)) (lf 62125695639569) (lf 46734747664404) (lf 549504032302579762)) (node (node (lf 119309428007049) (lf 139650862661696) (lf 119309428007049) (lf 119309428007049)) (lf 105565532782744) (lf 105180088500219139439820828) (lf 69827243663423)) (node (lf 88521357631641) (lf 1630403) (lf 4353927054535982596166) (lf 3309885)))) (node (node (node (node (lf 1335443) (lf 3293515) (lf 1335443) (lf 1335443)) (lf 6644097059) (lf 98531217821735768159698950) (lf 62129454243881)) (node (node (lf 385031) (lf 16912449543) (lf 385031) (lf 385031)) (lf 129204361732267) (lf 1827023) (lf 132507192090855)) (node (node (lf 954846693886673028) (lf 117659287601196) (lf 954846693886673028) (lf 954846693886673028)) (lf 132504104607889) (lf 8191327264458147414166) (lf 974951)) (node (node (lf 6241394717) (lf 13893173320) (lf 6241394717) (lf 6241394717)) (lf 35738356211759) (lf 140202699612375) (lf 3227907))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (lf 25841275035683) (lf 114912455614601) (lf 128108608430249)) (node (node (lf 2214731785) (lf 117657945423896) (lf 2214731785) (lf 2214731785)) (lf 3288719399) (lf 132505178579089) (lf 62129722499121)) (node (node (lf 118208171548823) (lf 126456051843126) (lf 118208171548823) (lf 118208171548823)) (lf 417813) (lf 1008925627905638552) (lf 8523849851)) (node (node (lf 6375596055) (lf 16107044943) (lf 6375596055) (lf 6375596055)) (lf 106115691372703) (lf 53332488618016) (lf 3293455))) (node (node (node (lf 40134925950981) (lf 10200743943) (lf 40134925950981) (lf 40134925950981)) (lf 127005875314855) (lf 1695949) (lf 7584194667)) (node (node (lf 1204243) (lf 116558702215196) (lf 1204243) (lf 1204243)) (lf 8781505959783715651750) (lf 102157552558725185994768402) (lf 1085498367650955440)) (node (node (lf 17593863929864) (lf 17046683706) (lf 17593863929864) (lf 17593863929864)) (lf 105015642742935) (lf 53332555817045) (lf 68727732019293)) (node (node (lf 53330676293663) (lf 139652339056726) (lf 53330676293663) (lf 53330676293663)) (lf 869299194036617376) (lf 15504007331) (lf 3227943))) (node (node (node (lf 110512261243017) (lf 1597575) (lf 110512261243017) (lf 110512261243017)) (lf 101716168335497) (lf 5167947789) (lf 132507057627309)) (node (node (lf 1946361877) (lf 116559507521576) (lf 1946361877) (lf 1946361877)) (lf 91882494649641645491191824) (lf 1098997070630109380) (lf 2007251)) (node (node (lf 7969822186296669536392) (lf 1597519) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4501284809600976371738) (lf 53332690034775) (lf 572024230805094462)) (node (lf 123705863954585) (lf 46734412161093) (lf 127008828350631) (lf 3350935))))) (node (node (node (node (node (lf 286725) (lf 3293509) (lf 286725) (lf 286725)) (lf 106113677893777) (lf 5704818693) (lf 8781695141208057757862)) (node (node (lf 9887797121271134789636) (lf 1695879) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 128104447385737) (lf 15906480325) (lf 1957999)) (node (node (lf 5704491029) (lf 138549740404776) (lf 5704491029) (lf 5704491029)) (lf 132503030849705) (lf 1098997070629994644) (lf 2023603)) (node (node (lf 10404224882845128286226) (lf 14362894422) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8389091357) (lf 69825498701855) (lf 140204310257855))) (node (node (node (lf 1409359877) (lf 3227987) (lf 1409359877) (lf 1409359877)) (lf 15235063971) (lf 1646665) (lf 7584161865)) (node (node (lf 1433745) (lf 92369177608216) (lf 1433745) (lf 1433745)) (lf 128654404575394) (lf 53331750395921) (lf 140203773485287)) (node (node (lf 47830836387863) (lf 139649520484396) (lf 47830836387863) (lf 47830836387863)) (lf 450611) (lf 123709622509781) (lf 8523800631)) (node (node (lf 87971467575444) (lf 131954818023496) (lf 87971467575444) (lf 87971467575444)) (lf 34638576148527) (lf 9371954918371161129118) (lf 3326211))) (node (node (node (lf 73735) (lf 3309933) (lf 73735) (lf 73735)) (lf 56628540153895) (lf 128107668971721) (lf 7449976939)) (node (node (lf 5436219409) (lf 139648178307096) (lf 5436219409) (lf 5436219409)) (lf 7449468967) (lf 8855446076609906966728) (lf 132507192107241)) (node (node (lf 6715326495144419672198) (lf 548922) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 34638307581975) (lf 6376104027) (lf 8523833435)) (node (node (lf 14966595743) (lf 17047347326) (lf 14966595743) (lf 14966595743)) (lf 140200551833759) (lf 123709958062240) (lf 3227927))) (node (node (node (lf 79790579942186610048679940) (lf 11275395112) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8486285992611741450374) (lf 1925327) (lf 7584194605)) (node (node (lf 5570224147) (lf 138548935098396) (lf 5570224147) (lf 5570224147)) (lf 62126769446959) (lf 14430134419) (lf 974899)) (node (node (lf 88520954929289) (lf 13893107776) (lf 88520954929289) (lf 88520954929289)) (lf 9076653869361651826838) (lf 68725987057749) (lf 139105000128748)) (node (node (lf 35736342700049) (lf 131956831289446) (lf 35736342700049) (lf 35736342700049)) (lf 106115221553312) (lf 7248560196) (lf 3309867)))) (node (node (node (node (lf 9518817198302440767492) (lf 3260743) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863905425) (lf 117111478853765) (lf 1908841)) (node (node (lf 112711552966797) (lf 14362402902) (lf 112711552966797) (lf 112711552966797)) (lf 8560118005452542083208) (lf 1695823) (lf 62129856897071)) (node (node (lf 117108257235091) (lf 105564659515436) (lf 117108257235091) (lf 117108257235091)) (lf 132503030833321) (lf 52232641372183) (lf 1859795)) (node (node (lf 120407194837147) (lf 16107044931) (lf 120407194837147) (lf 120407194837147)) (lf 368669) (lf 105785658228184424664121374) (lf 1148555360443547838))) (node (node (node (lf 9463472261) (lf 3195229) (lf 9463472261) (lf 9463472261)) (lf 95119098552483) (lf 44535120437257) (lf 7047028777)) (node (node (lf 1433759) (lf 105563317338136) (lf 1433759) (lf 1433759)) (lf 7315267629) (lf 62128917192721) (lf 8855513644349823500462)) (node (node (lf 47832447049751) (lf 13087719478) (lf 47832447049751) (lf 47832447049751)) (lf 3959873587) (lf 123709622509721) (lf 17114783975)) (node (node (lf 1302559) (lf 14228774996) (lf 1302559) (lf 1302559)) (lf 69823216705567) (lf 53332690051105) (lf 3227913))) (node (node (node (lf 1122439) (lf 3285391) (lf 1122439) (lf 1122439)) (lf 88858040197222780681601030) (lf 8560226109437932765320) (lf 7449960491)) (node (node (lf 10805715081) (lf 10469457948) (lf 10805715081) (lf 10805715081)) (lf 16040468655) (lf 1728595) (lf 132507057856721)) (node (node (lf 18143619768341) (lf 1695802) (lf 18143619768341) (lf 18143619768341)) (lf 531454995955236886) (lf 6376087579) (lf 114248139091603012690067514)) (node (node (lf 12819095703) (lf 131955623329876) (lf 12819095703) (lf 12819095703)) (lf 1581121) (lf 1859683) (lf 3244315))) (node (node (node (lf 92918464454789) (lf 12214919222) (lf 92918464454789) (lf 92918464454789)) (lf 26391030841352) (lf 1053962173398220994) (lf 7315497005)) (node (node (lf 10403111059) (lf 11274764328) (lf 10403111059) (lf 10403111059)) (lf 62125695672337) (lf 51132995510293) (lf 811091)) (node (node (lf 119309428007061) (lf 126456722931776) (lf 119309428007061) (lf 119309428007061)) (lf 101717107875993) (lf 68725987057693) (lf 16980541676)) (node (node (lf 87045020344130017658339344) (lf 139654083887216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 680003) (lf 57731273252903) (lf 3326257)))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 1597573) (lf 1597573)) (lf 8265006124671624773776) (lf 56630687899719) (lf 7047274537)) (node (node (lf 253969) (lf 15436144742) (lf 253969) (lf 253969)) (lf 10994736874783114616866) (lf 909391) (lf 110620845065368920025317422)) (node (node (lf 117108257235077) (lf 11543371820) (lf 117108257235077) (lf 117108257235077)) (lf 106114751733905) (lf 531476438915268630) (lf 16980549845)) (node (node (lf 1286173) (lf 17046683715) (lf 1286173) (lf 1286173)) (lf 1564735) (lf 123710025195679) (lf 3162371))) (node (node (node (lf 10000375941) (lf 3211615) (lf 10000375941) (lf 10000375941)) (lf 94569074278532) (lf 468418346611146760) (lf 7047028777)) (node (node (lf 1187857) (lf 10201194520) (lf 1187857) (lf 1187857)) (lf 1062946280693907620) (lf 132505178579145) (lf 62129856946257)) (node (node (lf 100615582834835) (lf 116560447045686) (lf 100615582834835) (lf 100615582834835)) (lf 3959840787) (lf 119311307448473) (lf 16577781943)) (node (node (lf 2080595991) (lf 15034081376) (lf 2080595991) (lf 2080595991)) (lf 96114251527134608856825886) (lf 53332622934048) (lf 3211535))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (lf 127004935774371) (lf 876621) (lf 16040943787)) (node (node (lf 14027071633) (lf 109961632350236) (lf 14027071633) (lf 14027071633)) (lf 12819226791) (lf 6107619411) (lf 1085498367919587504)) (node (node (lf 17593863946260) (lf 15435874362) (lf 17593863946260) (lf 17593863946260)) (lf 101717107859607) (lf 14698569883) (lf 17114816747)) (node (node (lf 53328528793629) (lf 126458199326806) (lf 53328528793629) (lf 53328528793629)) (lf 35738289045536) (lf 7181492323) (lf 3277089))) (node (node (node (lf 92919001391241) (lf 12886007872) (lf 92919001391241) (lf 92919001391241)) (lf 57177826205704) (lf 7315529805) (lf 139104127639725)) (node (node (lf 46730922074131) (lf 109962437656616) (lf 46730922074131) (lf 46730922074131)) (lf 62126769446929) (lf 414377900465750036) (lf 2023669)) (node (node (lf 6789122479188201341064) (lf 13422362691) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4228341803) (lf 105181121531399715726917660) (lf 69827243532351)) (node (lf 106113677910173) (lf 1728707) (lf 4353927054535982596134) (lf 3326269)))) (node (node (node (node (lf 1597587) (lf 3342667) (lf 1597587) (lf 1597587)) (lf 441380254091886627) (lf 127008023060679) (lf 7047274569)) (node (node (lf 385055) (lf 16912539772) (lf 385055) (lf 385055)) (lf 129204227498147) (lf 1958095) (lf 140203907735787)) (node (node (lf 1237015) (lf 123156845821996) (lf 1237015) (lf 1237015)) (lf 7084346957107568115856) (lf 9076798002144061571222) (lf 974935)) (node (node (lf 6241361941) (lf 116561655005256) (lf 6241361941) (lf 6241361941)) (lf 35738356211743) (lf 122610245099679) (lf 3252619))) (node (node (node (lf 13221666949) (lf 3342687) (lf 13221666949) (lf 13221666949)) (lf 30239321546787) (lf 128107668906183) (lf 132506789159081)) (node (node (lf 3288473609) (lf 123155503644696) (lf 3288473609) (lf 3288473609)) (lf 4228259887) (lf 132506252353737) (lf 508967238281003088)) (node (node (lf 118209782161559) (lf 131953610063926) (lf 118209782161559) (lf 118209782161559)) (lf 409620) (lf 977398781112287384) (lf 8389615723)) (node (node (lf 6375858207) (lf 16107823216) (lf 6375858207) (lf 6375858207)) (lf 140200686117047) (lf 123710025179345) (lf 3326223))) (node (node (node (lf 22541666230281) (lf 10201653272) (lf 22541666230281) (lf 22541666230281)) (lf 100617059360931) (lf 1679555) (lf 8389501035)) (node (node (lf 1543675923) (lf 117658213859356) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 14430150867) (lf 1085497268139327664)) (node (node (lf 88520954929301) (lf 12885450816) (lf 88520954929301) (lf 88520954929301)) (lf 7010591510958326464662) (lf 68725987057755) (lf 8389615725)) (node (node (lf 18143888220177) (lf 126458870415456) (lf 18143888220177) (lf 18143888220177)) (lf 106115624272048) (lf 7315677253) (lf 3309863))) (node (node (node (lf 6198790635083801870468) (lf 13422362631) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 97318121808009) (lf 7315628109) (lf 139104127393965)) (node (node (lf 46731190542357) (lf 117659019165736) (lf 46731190542357) (lf 46731190542357)) (lf 97318524526761) (lf 972894631594852500) (lf 2007219)) (node (node (lf 7969822190145161576584) (lf 1695939) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 532539) (lf 69825498701915) (lf 572024230804963390)) (node (lf 123708011454623) (lf 5167980613) (lf 131407143297191) (lf 3178821))))) (node (node (node (node (node (lf 286727) (lf 3162439) (lf 286727) (lf 286727)) (lf 123705863938193) (lf 97926090784102505085681668) (lf 9076843046387410583718)) (node (node (lf 95118293082253) (lf 14227767303) (lf 95118293082253) (lf 95118293082253)) (lf 6789194545579406164104) (lf 13758931085) (lf 62129856929895)) (node (node (lf 5704425477) (lf 139649252048936) (lf 5704425477) (lf 5704425477)) (lf 132504104607919) (lf 1761367) (lf 2056419)) (node (node (lf 10404368998033204142098) (lf 15033172035) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 532525) (lf 69825364451415) (lf 140203773386943))) (node (node (node (lf 4630585349) (lf 3277139) (lf 4630585349) (lf 4630585349)) (lf 11476983971) (lf 44535120453701) (lf 7584161833)) (node (node (lf 1695889) (lf 94568200896536) (lf 1695889) (lf 1695889)) (lf 128654538793122) (lf 62128917192777) (lf 140203773485231)) (node (node (lf 47832447000599) (lf 12214288438) (lf 47832447000599) (lf 47832447000599)) (lf 483379) (lf 119311441764553) (lf 7986798679)) (node (node (lf 87971467575436) (lf 138551887888456) (lf 87971467575436) (lf 87971467575436)) (lf 34638576148511) (lf 9371950412022486253726) (lf 3350935))) (node (node (node (lf 188423) (lf 3162479) (lf 188423) (lf 188423)) (lf 30239724199971) (lf 128107668906121) (lf 8255283307)) (node (node (lf 2951695242168969035784) (lf 92369446043676) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 7449600047) (lf 8265082710607389065360) (lf 132507192107217)) (node (node (lf 7895918115861830975622) (lf 1597498) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 279253416822489110) (lf 6241869907) (lf 8523833403)) (node (node (lf 10671579287) (lf 117661971955796) (lf 10671579287) (lf 10671579287)) (lf 864796144030826654) (lf 123709957996704) (lf 3277079))) (node (node (node (lf 79791760533807327459983364) (lf 11543085063) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8486322024707295297670) (lf 1794243) (lf 68727060930637)) (node (node (lf 3025491222364862709779) (lf 139648446742556) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 35737416605737) (lf 1744981) (lf 1007715)) (node (node (lf 119307817394327) (lf 116561118134336) (lf 119307817394327) (lf 119307817394327)) (lf 9076653868811560468630) (lf 53332555767837) (lf 16980590836)) (node (node (lf 53328528744465) (lf 138553901154406) (lf 53328528744465) (lf 53328528744465)) (lf 1597507) (lf 7248609348) (lf 3178801)))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 1106053) (lf 1106053)) (lf 123708011454617) (lf 918844288368394372) (lf 7584161895)) (node (node (lf 918820095555379332) (lf 15033171975) (lf 918820095555379332) (lf 918820095555379332)) (lf 8560118009301034123400) (lf 663631) (lf 69826572574767)) (node (node (lf 117108525670547) (lf 11543273516) (lf 117108525670547) (lf 117108525670547)) (lf 106114751766673) (lf 531476438915366982) (lf 1859763)) (node (node (lf 120407060603027) (lf 16107724912) (lf 120407060603027) (lf 120407060603027)) (lf 1024045) (lf 105785658223678075989245982) (lf 1148555359906676926))) (node (node (node (lf 10000343173) (lf 3244381) (lf 10000343173) (lf 10000343173)) (lf 95119098552453) (lf 468418346611163204) (lf 7584161865)) (node (node (lf 1695903) (lf 10201096216) (lf 1695903) (lf 1695903)) (lf 130304007577741) (lf 101553310987325458780586000) (lf 9372026984762365821102)) (node (node (lf 84022336846697872777953286) (lf 109963377180726) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3691405347) (lf 119311441666201) (lf 17114783959)) (node (node (lf 2214846487) (lf 14362001487) (lf 2214846487) (lf 2214846487)) (lf 69823216672815) (lf 53332689952801) (lf 3326217))) (node (node (node (lf 1237127) (lf 3309935) (lf 1237127) (lf 1237127)) (lf 88859811084653856798556166) (lf 8560262138234951729288) (lf 16040960235)) (node (node (lf 11879456905) (lf 105563585773596) (lf 11879456905) (lf 11879456905)) (lf 11745452199) (lf 5839167571) (lf 132507057856689)) (node (node (lf 13745439023113) (lf 14227767354) (lf 13745439023113) (lf 13745439023113)) (lf 531458844581478422) (lf 4501428942933745877018) (lf 17114833147)) (node (node (lf 14966579351) (lf 138552693194836) (lf 14966579351) (lf 14966579351)) (lf 4362592305) (lf 843875) (lf 3178785))) (node (node (node (lf 92919001325701) (lf 475143) (lf 92919001325701) (lf 92919001325701)) (lf 57177826205734) (lf 1679437) (lf 110016824881924623630434348)) (node (node (lf 7748434236364146507923) (lf 105564391079976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416572945) (lf 50583239802948) (lf 811059)) (node (node (lf 101715631349897) (lf 131954281152576) (lf 101715631349897) (lf 101715631349897)) (lf 106115288604825) (lf 68725718556749) (lf 2089087)) (node (node (lf 87046200935750735069642768) (lf 139654889193596) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 811075) (lf 61029808365639) (lf 3244349)))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 1204359) (lf 1204359)) (lf 1335331) (lf 98530627489893313900199942) (lf 7584161895)) (node (node (lf 385041) (lf 16107044871) (lf 385041) (lf 385041)) (lf 10994736881380318609451) (lf 1712335) (lf 110621361578709332567638062)) (node (node (lf 117108525670533) (lf 13892943916) (lf 117108525670533) (lf 117108525670533)) (lf 132504104607913) (lf 122610110881943) (lf 2023543)) (node (node (lf 18143888236565) (lf 17047249022) (lf 18143888236565) (lf 18143888236565)) (lf 35738356244535) (lf 140202833862871) (lf 3187075))) (node (node (node (lf 11074117765) (lf 3244383) (lf 11074117765) (lf 11074117765)) (lf 94569275629700) (lf 110514274869385) (lf 132506789404873)) (node (node (lf 2214731789) (lf 13892780056) (lf 2214731789) (lf 2214731789)) (lf 1062946280693907596) (lf 132506252353741) (lf 62129856946225)) (node (node (lf 118207768879251) (lf 117659958689846) (lf 118207768879251) (lf 118207768879251)) (lf 12282388643) (lf 123709622395033) (lf 16577650871)) (node (node (lf 6375596059) (lf 15435874383) (lf 6375596059) (lf 6375596059)) (lf 96114251522628260181950494) (lf 436900847076114464) (lf 3244303))) (node (node (node (lf 22541129293829) (lf 3219847) (lf 22541129293829) (lf 22541129293829)) (lf 100617059377319) (lf 876635) (lf 9224444023324234498218)) (node (node (lf 14027202705) (lf 10469629980) (lf 14027202705) (lf 14027202705)) (lf 16040452263) (lf 5839151123) (lf 8892402629997261095088)) (node (node (lf 13745371906056) (lf 16107044922) (lf 13745371906056) (lf 13745371906056)) (lf 105015642841255) (lf 16846119067) (lf 17114816731)) (node (node (lf 35736342749209) (lf 131955757547606) (lf 35736342749209) (lf 35736342749209)) (lf 106115691389105) (lf 6913024035) (lf 3326241))) (node (node (node (lf 110511187435657) (lf 1597447) (lf 110511187435657) (lf 110511187435657)) (lf 92919941079177) (lf 6241755205) (lf 139104396091597)) (node (node (lf 5704425491) (lf 11274936360) (lf 5704425491) (lf 5704425491)) (lf 91880723694654925561987088) (lf 50583239688212) (lf 2056437)) (node (node (lf 7969714099905612644488) (lf 13423370312) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8254906427) (lf 105181121517887267174711324) (lf 69826438225983)) (node (lf 123705863954589) (lf 1859779) (lf 4353900032388126785574) (lf 3277119)))) (node (node (node (node (lf 1597603) (lf 3178833) (lf 1597603) (lf 1597603)) (lf 11208532131) (lf 7896134315035445444742) (lf 7047274537)) (node (node (lf 9961593105864873607174) (lf 17046683655) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 95669055742114) (lf 1712209) (lf 140203907735783)) (node (node (lf 30238247673875) (lf 126455380754476) (lf 30238247673875) (lf 30238247673875)) (lf 8855234388183685070992) (lf 9076770979996205891734) (lf 974903)) (node (node (lf 88521223348365) (lf 117661166649416) (lf 88521223348365) (lf 88521223348365)) (lf 69823350956087) (lf 140202699612319) (lf 3260675))) (node (node (node (lf 13221798021) (lf 3178861) (lf 13221798021) (lf 13221798021)) (lf 56627600613411) (lf 128106595147913) (lf 131957033582792)) (node (node (lf 5435957257) (lf 126454038577176) (lf 5435957257) (lf 5435957257)) (lf 7449485359) (lf 123709085524113) (lf 508967238281003056)) (node (node (lf 100615985488019) (lf 138550679928886) (lf 100615985488019) (lf 100615985488019)) (lf 1499191) (lf 1008925627905540248) (lf 8389615707)) (node (node (lf 3468267126628559306774) (lf 16912449615) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 140200686117039) (lf 123710025113761) (lf 3178773))) (node (node (node (lf 40133852274697) (lf 10469212167) (lf 40133852274697) (lf 40133852274697)) (lf 127005875298467) (lf 1794253) (lf 7315742765)) (node (node (lf 1812111379) (lf 123155772080156) (lf 1812111379) (lf 1812111379)) (lf 26941189365801) (lf 14698586323) (lf 1007735)) (node (node (lf 84122774184073) (lf 13087801408) (lf 84122774184073) (lf 84122774184073)) (lf 9076653869361651925158) (lf 53332555816989) (lf 8389501021)) (node (node (lf 53328528777241) (lf 131956428636256) (lf 53328528777241) (lf 53328528777241)) (lf 106115624272032) (lf 59380608024644) (lf 3326247))) (node (node (node (lf 7379454313395251101828) (lf 13422878792) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128104984289445) (lf 14027432133) (lf 1135039063399416012)) (node (node (lf 1677893637) (lf 123156577386536) (lf 1677893637) (lf 1677893637)) (lf 106114751783085) (lf 1098997070630109332) (lf 2056439)) (node (node (lf 7969822190145161560200) (lf 14227767363) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 483373) (lf 53332690034719) (lf 572024230268092478)) (node (lf 88521223381137) (lf 5704851525) (lf 135805189808295) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p2289809 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe0c4554bdb899e144a5ecc4a70d852f5e1bf895297ab0e0c4a94bd3809e014c2914bd1862e0f8a503c8710165251e4a38a06979f0e0c4a14bcd823a15e428e42a18caa0a825e5c6f50df20964350860297930c645e3c079051d2c2e37a86f916152f1626a857b0a1d2f0e39d877c9783021c0ff81aa8f2b21543ca800c9003214c4004bbf820604140f64bbd80f60a3a3d6c8530f592eee2b28bb9966a1d825dbc72d0d3e180253dc36914f52ed628f852109c616925d9c30907b92ec638a850309fa137429f4baf871625ca40ec81d08b12eb6313827497570c941a64ba98e0613ea5d3c715174b137429384fe974712a42194a7386c60d8416a8a7297431c3430545058206056a27ec4fd0df614125cfc11d02a92e7637f835e9737133c5ccc3ff09e52e5e03d844e972b15942784b938dd213c25c8c123023e28525b6c3ff16d92e3e2538434971b0cf437884f09477094c51d4b8b824e1cac1a54a09861e0bfc05942f785ee282404f47b58f6a027a5c4c415170f173c2f94b8581d6064a5c1c0fb06792dfe38486f716fd2e0638486f709f605b42814b7f8b9611fc27d4b7d8396064a5bdc09f103e21543d94b418cfa2d025bcc25b06bd2dde37685e096eb133c2784b73894e16ea5b8c14106c52dbe38f8940902f205c22c4b6d8b9e177a5b5c13d0a3d2da61ff86250bcd2d9e11c826e96cb07a40aa4b3781da2cda5b1c1050ace2d7a5b0c5e30dda13ca5afc3ff09ed2d7609e836096b7018c0ad4b59840206aa5abc71b13d12d56078833c96a70df44ad4b51820613ca5a7c38112b52d361c088e6955f040c19e476d8e9e256c4cb89c5155e1bdc3b64b4b84021da424481aa96930c5c36e4b4782ca0a1a5a2c63d0db91db61bf89250cfa1db25a1c25306bd206641887a188b21e8440c4b41811a0ae259fc241074a0d2259ec7090dee2cee204852709f52ce61678227054d2cde0e38192966b1b9c2f04a2983f628a2599c6331663129c2194b2f827a0d8a50dc72914352cb6023804906992cae30a824504dd08de122862104e108c61188013046d2ca61058315164f0dbc1f143b7813e0edc592c7b9109a1fda3dfc00d02121e5442a87be9647137c2814b218276147258fc6710da52c7634d85d90c012c6e2c88b1989c6146258bc13901652c562c9878896270c941a54b1189be13ea587c39f0ef90c1618280b2961b1cec3b04b0b84b6181a584c1150a012c1e038840d089d2c16383878a96070ef43c54a8f8e9e2a3a183c31b060e02ca580c4c10165204e06982cd01651e5e3cb881308b12bfe09e841d0a3d2bf634585810efd2bee1a583490256092c1248a1495f3215c3cc4af7895a1b0a57ac4230c76107a579c41d151a1c343034af1817a02ec1ea4aef8c8a19242ef4aed8396154c2d24aeb899e14423c0c5cf0e4217d23bfc7810dbe1dfa574c6e50dd61df2573c201040625aa561c30915852b9639283a906952b8e10783e48ed31da437b876c95c323bc56fc37d11d92b7616a828e95b71a2c35e4ad9864e0cf256bc38111552b5620e852295a7205422c4ad186fa22aa567c63b12d92b3639883609597249c1bf890895930dfc4a14ac78b2e1cbc3c64ac5875225ca561c22d050d2b060898abf8e2a2af626e84fe8f4f1e9c40e4abb8b021df255cc389156f0df44664ab58dea1d9a559c70d09fd2ac625985ca955f1d443a9846c955b1c543b34aab84062aa625e85370b952a9e1c38aa586fa242a551c3df15430efc1e080b2953f0a3c10f8290953b095c0594a9b870e0e2c4914a9989ba1cbc28f4a97861a19e436e4a958e121daa549c4850ec52a4612d828c951f1a7c3c5480d909a2032546c41d0e66147a545c3e503860f72544c253066e0d8a543c3bd0e621e2a542c3bb07b52a0e0108a8187e20fcc2274a7f8e3e29f6192834894f7095c538ca71077229e6382836494ef094c19b835c94eb0b2c539c1c3016529c61dc835c94df0c0c12b828e94db0c0c0594a6b8cca1b0a534c6790ec9299e26f84fe94cb1144227847f0821298e107817694c31cbc28e4a5f883a181a52ec7c30f97215c3e54a5b8cca188c2f34a598c46178a52bca5706120c344b74a57921a0c5c4904a55852a1f843ec4a538a6a04340bd4a518ace13da3f0c8570fc1293e1b78309050d26064c08020949b173c30885e2949722244d680b29493133c2794a4789c203ba522c94710e20082521c3170da9290618b86da947f0ea43be4a3d813e11643da8857102928ee1af8363039a051a51cc74f0ec928de26e851e83c7159c0f185b4946b071c0768144946716042da4a3189ba1472517c6590ec928b626e85189457043427084fe945308340594a278c3e268a512c09f00d21ecc42a87a8944720443dec09f0f4e1ef2510c31107c1287e1c189a6943b07f410880b2943709141a44a1987f213ca4fec72913f9285e15c82b704420a9a50ac00d013e1e6442b87b48f3b00343cdc79d0f35284e271852294230c9419e4a0f8b9e1782506c00d08b21e6c42988169417130c18c86da8f4b00343d387a494131ecc42a87e6940f1d543ab846c940b081c0fb80b2940708241f04a018c72096c14749ff87fe13ba234c469004127f612285f50dde0d224fdc72b024e144a4fcc24b0d1a17d24fbc12d0b060e744fac5110de20d2a4f9c6230c2227924f8c6231279) (ReplayFast.packedGroup 6 0x23ce4c98020916322c401048d3925a008243bc95f004121664c2802090af262c010485591a60082429c997004121364798020908f2444010484192ee008241dc97d004120b64bd80208ff721dc010446788ce00821f9c3f300410f9e1f3802087eb0fd4010445d88ba00821f8c3f100410fde1fb80208ff31fec3fc47f58ff61fd23f6c7fb0fd91f7e3fd87de8f931fec3e447b18ff61ec23d7c7fb0f5d116641d8458813f20ec04f400d90760032402c83b1009203e41d880e8f3f21343cf4803909a200a26dc85309b51f6e42987da8f8b214c3e2480b90a6202a414c85715a51e6642b8798904f215c420482590ae20b23ffc8570ffd1f0642b87c08f6721543d9481b90aa211a403c855100d1d3642c874c89b7209426d47bb9052136a3dbc82709b5116640d8458813f1eec04f47b38f66027a3d1c7b7013d00363d1800c8f3f1e7c0064afb8e4e2bea54ec36d15392a060238b9093ef1cac4fb4815892a2052532ca8114c9326630a8a0e944b01145124af38e662bca4fcc72913f12f2631e8bc89553083c5544b078a6a2c1a64bc611141d2bd61f98af495cb0cb45724a6f86d229ba128c04904a10936024824c825f011c097424f8092093a26dc3ed09b51a5e24a86968963123c2584695892a1a5234cc4950d31163e249858e8b17124c2c5458d89261632203c3e9080d01a6022806880cf0114033406b808a01aa032c04500c9106e025841a8833012c20c44178096105a257c48f095d04ce02381328263011c0984bcb8c722f2a409c49d10252c8e38a8b2280ff013403f407d809a01f2264c4970991131e24b84c68997125c26544c5892e13120a3c04f028d05260278148828b013c0a2426580a20992356c49d0d59098e028826284cf014413345a589361692207c3f1081d1aae24e86aa8d5f127435745a78936169a2d1c49b0b45108e1f98422883f0fcc20f46b1893a1ac2210c3f308410a8616982a095db126c5764a35809e28d2290caa10a41315e2b28c568a4316643c785210b8d0c4e1898c14992b0ef41f14c938d1632462e785f4991f255430e8948991b165c2e24c838e6610743004c81899e049c2884b97883a2e5a3dcc7b9013d2be60068af90f850c4e3c88c83179e139c1898c8107c1322e38c8c549913134c3794b25964a0eca640c3b907762fc404381a7035603ac08d8193002600ec2358c80990f049c1a64c8398620c4c6414c85824e25423ccc7990019320e1c18c1f1155320615382b298ef040c63b4c7f80da0a1a189c7910625316e1ff843086272f3c62d831298fb1a2c3bd4313979e0c4c1f04c7b87de1bca63cc0f11421304e2bc87928ebb15943b04313979e1d741c1831315423014609892718f22842609c38315522dbc1ca892711da252419286350696304c2bc85c50b8e14b424f89510a1a30a61ff842e981f18ac5eac3ff0bcd1d765e78c0506262a845ea83950aca30a42b28383124e303c3ae4c7992b6255c3308623161a13b42f3467f88be11ac33f4313814a028c0438bc1034e03c4085819308d6154c50b831317aa0f940b685c4862719642b2831298ef15945c64a7581a629d263ac7070c0531ce37785e098e305041b04c6f8bc22eee377833c8f9b165c25e852b0b810c4e5dd8b9486030c4c18080b28f37061c006879b0f99205622c8695102a215c4244c6d8af21462635c73702860d82634c70b0f19319e027805111421cc41b34be597ca1e3412b8c658e160d7a631c52d0a393186117828698bf04f428d4c5d8706281e4a68a0698b70dac1f24c59877a0d9262bcc5117b931561c1895a98a7040c0aa4c5182062e32627c4d10de530f661e834a986f30dc13a47d797f213ba3d3c4590f4e1f5a3e7c7cf013d31362d984270a1d312e342860a8ebb1d74315862911e907b604f81ed0f9f1ecc42a87ce9893029405183ca988f1a2c4aa4c3f89e21ba461f4c458d4a1e2a290c49f0d0a1b0228dc51b0e061482621c38312ad3106399841d0a4130fe3308760987b04740bc4c3b820613c261cc11d186f01540bb4c358e3e30c2619c3b5164b2c9404f47b9909a1ee2618c383124d30be28685f6985b12b417986c098570e0c4384c298706255c476892712a618c43ae4c2786e20f6a612c37107c9308e34f8b05176d30864938c1f82062842607cb6f181e307c31b841d0e660e0c493895b064a0d2439d877b04721a143044b6f8e322dba607c383124e256c4a883250e76303c3b04c1f8706249c4768955183b0c9450d4c1b8e3a1c7c49b4c1992a6256c2c08950982f0c5c6024c1587220e0c4664c13872a2f0c4ad441187e21042608c39507c1303e2678bfb17f930361c888c8981718dc34f86da98130e444654c0783a60f82602c36f07c9300e55080b305fe0f82600c10316e92ffe20e851897fb133c277475d8e3e0c943ae8a1097771ba43b0475d97f22eec277875d17f717743794bf98dda13ac2f14bf7823a2baa54ec36106be04e454e4bf5839a02ca5abc71916ad2fce388851c97e30eec1dc80b297df127424d893311f226e43c7839514352fb63848788944f289c31a861d1201289e51388f497d72a842cc878e97d304145ba4be786fe22aa536c31514d92f96398878f0f1a1274385865306be096c3564be387860f140594be1827a05f23c8c38312991e3e3c886ff0f1d2f7e1c188ec97bb)) (q (ReplayFast.packedGroup 6 0x36a640b85d30f39369e18883129b4b0d141394da3902e202c51e8589082d368639a85db04be180a6cfc40516c11fae19687ea9b3b0e0c42e4d9b826605626ccc32d1435365e1d4877a8fd70ea41bd409b8fd60bea049c81d0fda1e9402280490126026c17d82729b2b134427748198d121dea2b9c8190ae52b361de8acc9b27018c2194d918ade199e33387609b1f123c24985b29b1b053c1384d8b87da0fa42774d89837206d41bd4d87965a21aa6c2c48f092a1af26c1c5d30bc128660788a1890bb217447688fb1ac2229256ac73315a935fe34385f290bb21746bf89589b0308f41374c9d869232741a54d7f918635844e745218a42300a6bec37f124535ee1be89589af307943d14d7780b209d26b2c3a70695348e6868d231abf198c4144d1790921a625bdc6bf0d860b145bd84ae9113270400f8015003a234a42ec85d1112253a655c37f123122263b48889135a0df44b3832706fe246433e8675067a0e0407888db1a2e06ac1f08d6507c9257e4d6895e90bb35d431588ab10ba1da43a38719195532b63a98751116e00546564cab8cb222dc45a885b115e0c9c1bf833d0bc2179c45380f7020e2fe42e884030cfa19d46a18543003e0054655485d918a0c9c3b488b710ba0dfc19e837d114e03c408288ad0cfa19d445181ab1a2e357a6bac62b1ae71da432c8d71820631ba6b7c7510ea632fa6b6ccbf0cee25ba6b5c6790cfa35a64de801f002a00740104d678e3a2baa6b2c371010e2fc26b1c2dd07c12446488890c9ac3040c56c4d5f810e2a841f04d5d87620ebc3da4d5b8cb231ba6acc1b902a9355e02e81e502b532b645b87510ea632b266cc6c319b212b43da4d319a6213c46aacd3b0ae9354e0318270925731ec196892a9aa3156c2da4d4f808e01140ac457f8afe16d26a6c48f092a1b026a5c47308e213da6a4c2f107a9351e1fa83f70e25351600687f29a8720743d28d41866625ea69fc48f092616e269ec4a30ac616ca69dc4f108ee13ca2bac7a1106215d269ccd310f661ee441588390b16133c52484f108ee15d269bc7990fb134d61f683e909e534ce0eb81bb02a934c6268854509e134be2c081329a57079c695454d89a2156c2be854e81c315340704d058e8e06ec682479b836206cc3be41f18f9e07c2070c0e10f3534b624a84930ef131ee1f68c7a9a57017417984ad018d349e1998d269a531d1c2c28d049a4f174c5fc86f299b31b0c35f84a319b134963a383ab0d1e1dea691cd0d0bce100c4144d1b91f2346a690c6850c05312e11c8c4a9a3f198c40b4d1d87321df268dc015003e00744264d19873233b268bc2af141206ac0d380eb031a005408d4d158d161c843bc4d1381d6046a688c49f0b71343e2dc86b90efd343632d8d0b8ba21782684c4d10ab613c2683c6890cb61afa682c3ad0ef9257e00a895e9a070f941ef83bb1411340611c811d06cd32fe4b28cbe994b00546524cff808e01140ab4cfd88261a143004cfb87420e8c3d14cf989621e5c40f4cf78cc61b0a67ac74707322aea679c933003e005400e888499e303f42b384f099df1d1c55d4ced8e8e31f2675c0f7020e2832674c2cd0d59339e1ff85e299cb1e94671c55b0ac62072670c78b0cb2337e34286be99bb1e2416c878c99b712a42508cc899b31a244144abb8e462aea63ec72118f9335e3d1880b0831335639482450c2a173c2fb4cd38c5a33461ff8b60994f00546534ccf893e1b0a666c1c903a21562665c6790ed133262be85851479331e02e81e702b53316031863304e92e865d08522996301641384ca3935a32c46514cc3922e248433b8a5d802a2972660c4d309e132fe00f801d002a21da488c7670ea61da433e867512ca32c400f8910997b1c941208348995325346544cbb8cca2da265cc09f109e1a52654ccb1195132de2518a3c996b146c28e805309c6139400f83f498b718b462d4cb38c9a1f9600687e5052932c63b387690ea21d4c33e801494bb007400f8846830f03840c38a5d026132be3868518995b007c655c01d116132a63b387690ea21d4c33e8ca7803e00745224ca5803e007442a4b3380c62cca651c7670ed21d443a9867d12bf007c4af4c9d84823272650cb8b11e60e542bc878c993f15343cd4c9d847a2a0264dc4911446106a640c6590bc12e463928348964f1cb4352860095eb18ac47f4149838e03b40a44ad38dee1c2427f482d84720d3408e817704f605e21f3c3e7105a2852559c6f91565265e1848b269327146c28e87330841263e03b84c101b1262e194832b0f3926264c282b7090e140a4c2c4850a0501b603680d893031744379497d8afa160440e87a10f6e1e944bdc5d30de525de37e87110a05181630287010c11257e00e8860925b0fc42814911803a21da479c72b1901008644c80209123224448848d3913a23ca458c85d1161221643688d290ef21d443b48619112260242cc88d10b1215e44a885690ab218442a48539142214a426c8651099211e4348846908321fc420487b89322bd2236c88508d920b6441882c8ff7010c3fd43f380a60fca1f3c87907cd108e24c8422883f126420f44218932108241dc8851075106e248841a8833124420c44178922105a20dc3eb083510661f58418882f0fac20b446d90f611b200fc01f08d9005600a846c803b00742364021931e0082488c9890041) (ReplayFast.packedGroup 6 0x2eee27d84ff07f203c45dd4e91872225647488e97929e3a561c68e939ce6242a748c10517193a3e3ca87fd080d3a2629b83891286083c2e58ab1097e3a24746c39112b13a261c48943041e3a242e24e8b8cca242a744c94d10e20e343b4890b0cea39cc653894f0b2a04145048a0714220f841dc89269d0f1aa41df878a95230db45484e8586da04e40be4e8386da2802740c7db0f4539fe38a87629cfb0d8c3888a609cf71cb45474e79820a2e6a6cec2051b3939c634d85d91905302e34d85d90c05251e30689470e361c7438f871912aa2544493895b0c46255c34f86290c562524476841d04b618124a3c94712b2302c31189571cbf332c5534df98d361b52605c62b11da302c30889549817251c605823904b6249c53e8395128625643118957062e0f741b788ab183e253c38a8df89817250c4a389591cbe242c1c688cd0c1a18a44a4862312ae0c5c7388e790db6302c3508a07040a2f241f08369189139e64a68871098202cc5e58df89ce32c0c45581f507ca0f841b48395039a249c5898a11024e040c4a8894f0a4e2bca72fc9471cf22562603c395180d251e4a38e709b3b07d40594947928e284e1c58942928f39ec30686110c5625544768d9d062e0f344a68871142639f44a98a41093e12d4260894712b6397c4a88733083a320c302870d0bb2096465380b30b3a1464291852703820c4c4a749478e5a251c550878a9cbf1cec2c08e5f03a616e272fcabb072a0f6c4cb83691156397c4934a13862e1a1434d86a10d3e256c39d87790ef60e54509857912b6253443886dd07c2196433d8a1d161a329c4a98c190aca1ccc20e84e30a32149c4a74a138af21a7c350869b129a21c425a84bd09820f846538c1901660704399841d142539f625e86da9cf718a44a44b01981639a45804e79999639c631189569cdf02f405f86c29607080460246a792b239cc438873116061a9c634836b06d22172353c73116060ef43c68e6f12b21a9c73889528d4f25344388593041228743b488cd0d4e0e34653867d121539c63988b03077a1e344388c691cde25641b588ab1ce2233473bc38d121639cc4a78e758ace3142739c715195139c61de87310f1a0714438894d040a02cc6f38e709cdf07141c78c151cde242a634c3bd0e620f7c1ee8c69102539c64ac87670dfa1c541b3835f129e04741b583691156217408181d302a939be1de894d10e228241f0820501661a8c354895712aa391630b8e449cdb196464b4e6b8b2e1e22734c69f0e5a1e240e8878a9ccf02fc05d85b89ccb36b42874e63831a15625f5c6d90f1e130c2cc80b28d970c6c18386cb17d5397e0938e5e9cc30c3436a4e5f8e4a144428a8dc70de2104c342834d047217c430289549cbb0c945c54e5b882a145272cc1e702b12856120823d1429395e1a685f7023a104c28f4e559b9e1ed207ac15701ea04043cc4da59b4a0562729cdcf069939461cf872514f9393e34589569c9b0e540e983da9c97074c0ba4e498b0615ec51e4e47823a0d8a722c661141d31a60e081c518d138a610281f517e238a2721c3ff129139061ff8dee9c7f189c1374e3d8b0e1c8c34587789c770fe42814e398d1e1a2451e4b9582062e5271bc02f00760a3271ac4a70c322b6a328c22f01120ae41598651054d38ce2508a3c9c6303740974e2f8c1e1c843458b869927183c6494b898e461a2c5c44e2d8e1a1c045b54c6998d20d82715c3370e6a097c1b34b058e5a1a7c582860a9c5328241ee4e27894e16e2712c51f0a32073c07481449c4716bc3604e2198fa1b9c2f94e1f87aa1dfc55d81db03d61a3c3448745147a336465b847d0b65387628d851f176a1c440e88c6a9c231d0c7084e1b899e143a3c0c28f0472096c3c089549c330e8417283d49a3f196c68f4e1781c604ba70ac4dd09f5384e3458c7d0efe1d0c6644e118e8a28f2707c3fd085d38364c5833c9c17047428d4e098dda17ca703c1150a0200cc0bd4e058e8a1de2584c40d161132de2568cb69c07049c5c586f10a213806209851499d7156c2b18cea9bff10542f94dfd8cca1afa6fdcca9121537e64a687690ce219dc6f68ca69bef1ba46e34df5840a37ce18a83e49be30b643564def82062eea6f6c7530ecd37ae08e8579132537a63e381309bcf0b5416b878a9bcb202420b4de38e4a378a182c3190609378e192839f0695378635a842e97772eec2f14ddf882e37764058816944717d42f982431446105a6edc1c10289376627d8dd789fe375601e840e81f3016407c815a9ba71bac3bd4b1786d62fc41af836104c22c5a685c65f1a15049626a84d7141904860928121142937461758b2a9b9f0cbc19887989b9b165c5164dcb8b0216ca6e4c6a70f15371e39185810ef133f6391850f19fa1de21fdc4f71a120fec51e4dc58bbe1bb42774dc3828213945464dc18c921bca6dfc3a919dd36f619683a9143536ee1d383a50f45148631585209b3b0e3c4854b7b812206aa290c85d1b3a253c455838b1286040c4a5886f129a21c41c7890b06260b74188830f1412255c0d68c5712a614844ad873b1b220cf437884f1198a09d4137875f00ba2dea6dccaa11ac614826dbc4d309e536d604381aa9b6706bc0dd85b499131f844248694866b0cd46444db1858a0afc1374b3f865a2cfa6d7c32d024635926d6c6ed0bed36ae137823906bd))) (q (q (ReplayFast.packedGroup 6 0x47c1a64f578e5a3ae25d0c73317413d56231846508b6083c10089b50ada29e25c8c32d17213d4e10485c6869f18ac4814347869e1b941a34321856608ac16483209ea318ac47d4f4f9a1a20727a6c597083d3d2e37786e1069131b67178d15082631b25e6cbcd0ef93d2616686ae9e8f362c07b879895f3041c07b8af91c613d161c589289903320415b4baf975e27ba7a1c73b15753c660938f189e8319f433a801e9e7f185431389e49e7b19842f34f3b80c22e8a5c8c3a917213ce60d3808718053cde0808d9e9e6b0bcc1718cc89e671ad434785bb0b66079c6644f318e8a15f43bc86b50b653a46748876a998b18c40318cc504e23afc2f38d8305c61004797c7990fb20942796c76d0ecd3cae1548aca9e531c2c7624f278db6120436a4f25924e2b2c6658383127d13ce31483ff09e53c8e33887689e431df416387789e3f01740ac428385061b5278ecc31127d3c6e0e4819297eb19c467940cf809a0f941ef82cb019e2fd278cc06302b13c5e2c0850f1cce10640338f158f5e2042789c36b06c13c462cb852d0b891f3e3e781ee9e1f2ba450d4f0d8c5a09d2690c2391a413c2e33d867311113c2631186c09df30dbc03a817492fb31ec4be4eed80ba3962698cd351a61368e1f58da29bbf0fac6ef4aff8e6e2bfa755c4dd1d553bae02880530c09387e24c849d0c0925f6249897c9a87160470f44f587d2350a1fdc4f507f534e62498d389a63124c6984da38926368a72ac0451ca93b1e1f48eec99b7124c66d4e498e463baa71cc4951c7132de2478cb69c07124c72449f58e5627d250ac04914291fee3958e028243011c09043e78ff60f9a664c493199138263938e088e030da43804ddf8926377a747c3691df138f61f48e8e8ca3004c3284b898e8a38f2092c3ed024929ce76c8a7295ff14bc57f4a3b803228ea307c60f1711308e3968c2296db0c2c76346138c262db2755c7151d553b5e3988ed69cd71cbc7354b6b8e6e2daa2a6c7450a99326e0258c9a998735ac6614b718e6e2dc2778c7371de139c631b8e709ad719d46b54b278bb22c9a52ec91714b9329e4a68ca690f7014c43d442380a6108a210c05308413c0e4e280151e0535fe26884d30f4a204440e84171afd395602e80591ca93c1e2e7861319cd3c1620085e29e07271400f801d10a53c0633a87688aa307442a885a49c1338242894efb8a46387426e854098ff0c5463f4ec7845e31fa380c63b0e6a096c20e87010c0e0c541818efa887b148c21e851c94bf01cc630470184b618ec3808a5e9bbf16042be8dde8e031c3c380825b0c763b1a77ccef91bea2fc277fc3f9085d3bf61ca8cee9df71c3c635441f80a6107a635cbf118d602ca77cc3dd07be0c0c6ce4ef78c321a2c7444ef58bb609543014a3b803628ea779c40f0a053bc627281410a453bbe25485b89ddb0ff42008a0c9dd7160455d86e90a1d3ba61b181cd06bd3b9e0e885229dcb230c1c588ac9dc71cec3bc4ee1823a2f6a76fc3e507ba0efc6ce4edd8cca3afa76dc339028d3b66027805106c53b5e12b83c306bd00c61448031051d28ee19b8a3a9dab08bc1484b43866e2d0a6d6cdad0a2535f61c18d7c838f03b40e34ec79d8e0d7c147807917e13b4e39d8c7c9da312142084ecf8d0a1812766c337067221da765c41d089d3b261d48cec9d8f0134028828e9d8b0efc351878a9d871c946ae87b51d8316143be4ebf8b9e183c2f04ebd8e42324a75dc6610eb93ae624e849b0f113ade32786b09d6b173c759c60f0be913d61f683e909e93ac603c82909d5f07a45ad41c7838e051a756c603087a182a755c52509fd3aa62c987570f193a9e19b825f06c53a960bc802f02f93a8e00982649d4300cc2084e97866e0fca720c62d1c813a56008801b04652dc619c8b70994b26a45b189d094f32364652435d94f20d72744c4150e4616042f986e70ef12c3e38c8b0e9cef137429287151bb11826399863b083a182262cc2d105aa08aa5f6c499093612743978bed0a45311e236801d003e0fd41f988590b2e1cbc29185190a5a051208cc01d002a046254bc32b10e303cc19e44f389e61bb42ef4781902e1edc3a186f28d4f1a9c4558a9712a60e4473b89588d4f3a241c48943071a242c184839112b22a5c4a9894d10e20dbc74b8e9500f63a843538ea312ae1e0431d89550b9e31623c0c28f0f02096c6234ea3861219e431e86dd09822fc41ee4c5986de3164184868b0bea08e41438ac3045e291419c813506ba0d8c1ca873715fa2542353c95912b61db43534ea18c1a1844147825b12a93a5654b8953072225644a48e9516c6253a74bc39112b2249c74b8e9f820a284274ec4a70b653a6e0b183629b5317446d44e918e12140a1b2c36f062a0c0c5f880b302720d92746c13514a53a1e09e87370a5228da62cc7170e361c7438c895512a2256c12d813d18b12b8e3968e86952f3a347448ae30c1a18a4311894912ae12f454b8e9a95c72b8c74888aa95c70e244a18e8915c63a6e1c6890a95c70dbc1848ae29d3319643b44e899d1222ac476862b07222564748c0fb1ab7356c3b44e8991da3a3474489491d223a5a2afc55f0afa16ca58bc735162d3a46315810519a12a3e3a78e690e5a2a3c18383bf16013a2674489530c560e444ac8e910ace253c29a871517761c2474c8a2f0bc13a66377819d0679) (ReplayFast.packedGroup 6 0x12343cac2391d691b3e7a9838111b11236049879113823da44e2802d06d211944dc868b0c2e0d7c37e80930f22270424682dd145e1afa246c02d06d20f72232c02d0932127412d835f0e1e182a231c0f301fe1e9222dc309062500b647c87910059097e50a834c833b126424d849d1741066624d849d072a0ea43c789c4805b118c232845b005a329a053c19d033216d2040cd810d8609d43ca84a7095a1ea4033402d805a24cc192871f1e3225942318465092e126c22d8081138a0ea43a386cf0efa26c42c089b51ea62202040c02d12660c944e0826917dd00b64a68f1912ca2704231846508b600b438587090dfe1d3c4e2808106d612344d8883b136a33bc1ca836106be04d411c80a706fe26e448b825f18be22061c08a7890773dc4040448d8932126c5b34081938200b43a789c50e32024c4a68f1912ca118c0578465092e126c22d88b71a4a0e041938a791ea626d469489ad032620ec10b833d012625e4440848d01e203fc079879d0f4606a40408d2a90771d3c4e2871901262534694837f122e116c2318465070229e41938d250dfe1c2c383897911021264246849d1076317c01182390c1626e4676823f072a0d9c08e8eed0f4621c6438879c935b26d4049874f138a22dc39c86ff0e121bdc38384990936127477889b11b8e1a2c4dc8601067a03c408189ad09fe140c221853e98bf119405882a708c602bc0c9883b0112317c01d81a898bf024c159847b85ba38fa016c02d0e62271462f847b116d317e39889c50e6a26e439b89b1129a3c644b2836b014f024c345874719da371c1ca89b5041e0f7a016c94d067e3c644b289c104d2118c23284970936116c75c89c50e321d1c7b088b706d63dcc53c8f53040226d46948ad906fe03c448b802d136233bc1ca83db014e26b438a876b055e06aa053c0930c62371c344868b0b0225e424681071ace38c405381218f92338a053c7190b02133c5fe8121189a0b7478b8274805b126423180af014e126c778813d18be064c0ba852f034200b403f4f73870225327b8cf1912ca125c24d820f0b8d3dbe08284f09ec33ae44e2847b8126253438c8d25067e3c644b289c108c6119424b849b08b60e041938a791ea626d469480930c6225e4440848d152e0cf408180ff135a1c547b085e71b06331471e879d08f634ac3d14f6d84020f6a7b5c7ef07253a06740825098bf126424d8c5e9ed3126c24e874f0e621e4a5f7c74f17dd3d9e044811103553d8e3748d149ec3024c32c86610ed627027afcd8304a13d762e9821c9eb7047428a4f57826a0d8a7aac6e70be92d7639b8b5c8127116c23184651cee024a78cc46308ca116c73bc37d194d393603387ad0f452fbe7ab8bee995f32bc3054e1f83d61ef25f6c245068d2d9e09e8522937b08bc01a82b89337126424e87070dfe182a3aec50b0bed1d0678287be8d9f126424d849d14360d241a589b9047204745d0409381262592341c2bb04e1024e4de84970126127436c8311122e118c232845b0ae30dfc65342e98dea1d92090c581157639342da409396ce3d8c4de809312ca0ba4090891685d3024c4b289bd08c6387a16fc4990936127438b87190e361c7c38e89c5137224cc4d8878f1ebe2fb4383835b0c1504863068659093212741738c97137209bc2f082390b9a182c39687350d9d024e4de8b670c1a3d8c32c8979091a118c23284970936116c0498cc30ae23d9c4e28c99137218dc4cd8bd5135a1a0c7a98e7714f226c42e085c70a66074c45b80631e1a056407c8d8305be0ba4090468393361c645ea89ad0e6a25e44408499093a26d468585e10bce173437683fd0c1608e4137827105be0ba40318429199222dc2878e87136115c63068269126615c44e286cf0d061d044cd86371eb91d065ea875d13591a0e38f860d0932126c24e89b5192e26e431b85e10bce266c2e686ef0dce1bb41ff860b0d0626b411c89b1069a137408e85228d9f2714499871f0c1a3d7431b8733133626c42f085e70dce1bb41ff89ad0eba26d4341c581157614442878345085209c22b8cf610e5a3daa049c9bd0cb23d8c5b389c108ca116c341874112661c7c24c849b093a3da404989c50f1e1cb44a683951d720cb41a487070472182a049cb67137a18dc4cd86591ec61d04499873b0ec215c44d6875d136a15745b389bd0c6e266c32c8f630c1a360c367874112661c7c15483cd12f212342f085e70ba210041fe809314222a5c06e88b716263d54608475d892e126c2e085c70a4a14cc0e989b11e3222da2b8c46308ca125c24d845b0eba15c47ad89b49ed724cc5f7832d12991d063a08f69993226e23a0c60d0932127431b87350e82182c2e685e08e83097c3a04f67893612747b3474193361d047b4874108c6119424b849b08b61d842e381d31eaa082445b8a7900c606740ad4f6993362204246846308ca116c4da875d135a360c2f085e70ec217442b6855d1d8e29e406d883b0112045c0d58f55152e22da5b3cf63137a196424b849d0db60b747ae862b16cd387e6b5838b1e152d9e5b38e1e8e83118c232845b0e82329a7b3c3bd0f1d3d8e4de84631ec635ac785845b08ca0e0c6534f6581ba0d327b1c8f9137a125c24e8f6512ca0c5c36d86391ec53d961c389169ec739b44dc4f618e9e3ae27afc7311d713d7664b89b89eb73d4c53c4f598662)) (q (ReplayFast.packedGroup 6 0x55408e8949094e2dcc71385791a6615142c78523106a104c412857708ee10ba5cfc1e909ba046438b85271916107431d8b9f0a322c9c078859b09fa13fc20487151111322e1be871b12a92e7e26e8527173e2a32633c71d17612ffe1fc8b2297630df44a84b7f84ae02ca59dc38313dd2c1638c88a116de0464550895b07022c5c4734ab189ba2cea550c719122f2d4c4b946cb86723a5a2e4cbdf1209046608c8bdf02321c6448386e5120a38a455788fa82670e04353411982663abc5d88119077a0efc38f8c1b10da165c4d685c50a4a245a08cc1331d5e2ec42e48119092e040c7bc41198e2e3aa40a586cb0b2e2b1c26e85250f1e1d546468d0315a608245bf81188d971c7c38e871b0e2e3aa438c8c1b1116260c4ea8cb51f0a125c07880fb01e623741048ab1083e267c6458f7b13ae1c2c37b87090d3e308c5828c67130a1b2c1308aa096ff1c242cb852516fe2ffc35489ac996b1d5476f4c8b8cc233125ffc5190b8212cc2104ab18a622ac25d8cc8b0b933abc099871717621c6c38e871f0b9224fc4f389d9113a0ef42cb8ac71d521e3c38487550d5222244d68b7f17fe32d25bfc52516fd172638f874f1e72165c7148ac7077a0f041df893510da39044d680b3125e12fc29585c89e731c74372862b1e722abc4e34bb19d5e1c6437289ef0e3a276c5d88aaf13a13e1600a801d003e2162765c01d002a007c4484eaf88e63b2c757874f1f0a3dfa7c4c38111c93e1e7bb88de9f0b3abc31587090dee1b8424b8f838bc638ee0788e3a9e8b3dc44f34eaf9d963d14099871b13961c7c49a8f61139a18c43708eaf0bc23a644e74f7f939e3de61c1894e9e8b3d1438d8f711e8a3b2c38f8f791efe3e06792893c9eff04cc7b08c429efb12c42d94f7b8e3a306c7b089d69ef33d143188eae9eef0e044a94f7588da3dce00e801f07e13dc61c189549ed30e0c4a84f459d961c7c38d8133155a278449f89e71ec23d144f54f618d3e2a1a7a2c62b0e3a276426e871b13ce1b8438b86b3092e03c42f183f91e8a269c3208063166609c420982390c0e3d4e37c85029e8b0fe429384fc9e830e044934f398e2a1b842f0865914713c6600e801f002a215a78bc8e51df70e044ac4edf8d4a2a1a765c71913a23b2c3b68eb89d971c645568eb998aa27ba757c6e112653aae34f8e6a97ff14ac5ff4e8f86fa255a714c71517dd38764b58dd586fa254a099c1331baa11cc4b34dd586fa04cc239894e9b7318dc5db4d9d881a13f2099c1331b03314c6b6cbcf12e134ae00f884098a70e2c6bd41338e2a2fbc0994beb92de19c46b646cf8d9e178a5d7c6350c62269255fc677096a1b4a099c14b06e61c644838abf0e3204cc5d787190e3a276c5d8ceab093703c424b41338e321c744ed871f0e3625cc5b7814b0e2e278c0f4849b18a626a42a0863500c63abc0ac80f101f603cc5d7811d09ce1d645d883f9086a10c4250841308362fac40488110af220943e485b50aee04cc2a181ad0b49314e38c871d13b6149c55fc47313a1126e38c897313c607a438e89db093626a40318eaf0a0a03c44e88abf175d126e38c897313c607a438e89db16ae2dbc38b841d1546047424d8c5313a1126e38c871d13b6137424d8715071627ba681c04f00a6147a65ac905196a269a634cc69150d32d672089ce98d7013c028835c98bf1b8c05789c8988f06e40ac483b81e220ea601c239072a0d725f8c69f0c052fbe3a78766819f16ec2a2858e805b00b40674beb805a3bea380c02d0e0129b60168a6c97c700b47a04bb5805a3b7a5d0c02d1e710d960168364823300b408c4b67805a311a5b2c02d18d52c5e0168e8e961700b47144b01805a2c02551c02d1c391b2e01686ca954300b45f54a9d805a3672547c02d151d2a6e0168db8952700b458b4305805a0c1253ac02d1a0500560168014803b00b400e4a09805a2822539c02d1969007e016801e945300b45f84a1d805a29d2502c02d17c527fe0168c02938b00b455049c1805a2a72180c02d060126e60168a72936b00b45da4307805a0c1a4d8c02d145126b60168a1c933700b455140b3805a02ca4bcc02d14092596371856513fd01ce039840b1d9525367a2893e926719842f0491788e624d247ccaed0a3923660168d9d1e7122de54d8971071e243241dc3f909f900ce0818b64805f08bc1458033005e13f23c8c63b083a2c2a367c3f9176100f627d803d09fd127627d84ff1526375224dc6e516aa13fa24cc35307c1125e372833c88e71b9455742df8c4e17820ccc0cd00f902c62da84730b7102be1ff8b50805b0b7c016894c81270bd41ea402d805a0df44b2402d8f22270401689c50e9e20ec75c402d83320e543c889c1005a024c24c80b1015e12743b78497136225341e58ced0e6e26e412d899b0c161be43b34497916e253424d84970d9d22de0cc8395136a33bc4a64199916e06623fac7f5072522de37f883b8dea1e443b389c0891b08e4232c11d06b906660cc894c833b1e944084199891a119449980930932126c24e832d033220ec45b8b8b069626c408e8523033a1c244dc879319da271241dc02d07020dfc46c89170f2b08044cb448d88ca24cc11c894d065a06641a444658f22270401680931ed20da44e2846513721a2c246870b0f2a0d7a246c0930f2227047b489c5005a0da423289b90d16) (ReplayFast.packedGroup 6 0x24bc31480730e3e22a460d8a05186e24d2502c52915820e2446545178a5e107403d863b172e2c9c228847f19e6166c58c402388e6145c6348517023211cc38e871b00e61c5c65a813d14e20f1461a836d04b62dc41b1870f0dfa1c4419b8aff198a2e7c788896712d621dc4b0800f004601bc1ff8a0518ca02d44b784a7175d3c4612d836d08e60f0c1e28f10973f18345f88b9e9e230e1c1be8e079216281c5b68a44998b04f42948e871c0e0fca61ac11915c129c628b8cb5027a046479c8ae08a2f11cc3a781190e3a01cc38b88bb114a29c445683bd1ec20da44608c6b17661c044538517116619945b488b8975f10bc21a841b1e2a019208cccc50e3e046461a893e823311cc08c83bd1e22331438e87171ed204f4789870b1e221c7408c8cc508e60ef41b58c6b1ed21c5c09e8f130e222bfc24d83db05ba0d7411c8f61175e09ba7cac13d0a523a1c75286ca9e2333140398e2d97ba230a662c6e10c563a642f04c69877a0dac63586de892f005400f8cc4823331a465a849700e622b429789610a5204644b34c69996a125c538852f0a520df47cb8790892f11cc38f871d0e322a8424b8c6912d224a42cb813d14c21bec7968d8098d331a46c04ca98d520f0c3c949b18b2e146c02989b11e2131a6550849718cf11cc3a7871f0e2e0df463385970f121aa4634886d13621712634c59706fa04f45308aa70df632a2633c71d12a1125e6c08c670c562a847ca8967092e258461bc3ff18d1125e633896b0c562a8438e89690e3e24a409e84730dc210746208e2d0af236e44b7849701e231a42f084ed0b6a16cc0e986bb186d3e5638e89691f272b043724c679f26319c550871f1c820df44a9837d1f2a3e5e08c89489f2b04f4620862b0af2125c63480f109da16d40e983d3186d3e4e6c08c6715422ae456087909f230e2c4ec4e8180923a027c7cbb112d13be65608ab896df2b444564aa180e622b4538c07315a111ce5b7871900e62314450871d13b604f42398aa109370dac735826114e111ce38c8073118a1c744ed8b6f027a228438b8aa106d6126c483825b06ca3ce45b8836314520cdc03a8ef908e6214a24dc71900e6231438e89db093614bc4d485290232274224dc71900e623145b78aa106d61c744ed813d093605e27c6c38911cd3ce61b6825b06b90d9612d8364988b1d5462245a18b4202ca792c25b06ca0a3a767c5230ea61692735c20b03f202ca730c6391cc138de12c80b299e314a45604cc5803a22c263ac17902fe04ec03a80b298d31b842f14b67802a2d9a632c3051401317e12d836d17a602cc3878c098d5221ea3d3c7a703dd2f4e76c8a05138108560528214974315e43c74b6580ee2d925cac07701652d960ff817e960b231439288a8942701bc1b6825b06ba0d8c6458e3712f328740ba462d80de3a940bd8a1d08e700ec14341198dc20462149c23908263b3a08cc3ff0c5a178a039c717023201cc4bc871b0e3e2c1423981431276165c1de83690f1a2d0c385829316c911ce4bc8073160a1c7c08c814b0e2e2e842cb8acb1e3a165c5658b9510da1d3c5098ac715c61a9434f89c5124e11cc1c088ca972b38a45ca8c09127d2e8638b8ba118352d9676b8b65135a0c5464a4ba184b60ef41b48acb06ba0d7c2cc8eda972b14941048c8c9597096c1de836918ca1e32509c74f0f1127c634f863913e121ee305887b0c0527c663a8e6a92f325e44e9c71b1f1525e64bc871f1d2d25e64bc8d8093430e0c509497980e6046438c814b0e2e245c79c8cb50b2e38a456387890d4a1a7c3728f2d0df62f4c1e1847314091b9655c8cc488e725e43b485c70972035c06586810356069c3288d1280e7046438b8b050e361c7c239807312760ef41b48b4305263d1436fc74f18d10a4e00b800f10ad01ce239871f0e3a01cc58281190526274c49c825b077a0da41ae804f0e02317c4d0429388e61c7c0398b0502321b8c38b8f8d126a0a4c5ca893e852701cc38f871702322c142398f8d126a21b437086df0dca1d3c5718cf1072a0f044e28a6d124e2b2c1c088cb1e4a2a7404389f119020a4c5d0818106f533c63a78ae30e3e21b460d86e30e2e1e342d08a6d01660f841028cf111953e3612d83bd06d20d741af804f0e1631a27b4cf6913b13e2e4b68f7b86fa255279cc74f1b013b7e00b800f003221dc757c37d14893a5e4948e4186fa249a239c07308e61e42662c9430702233a65ac71d18ce25a23c8c9670d9f0df44a74073960a01cc38d8e291e89050e38d871d13a901ce38f87910d9e2c140a18c3102321c5c12d83bd00e60da41af870b1ec22e7c37083831266255a0a1c71f160a050c714893e8287046458286cf0f22096c1de836906ba013c0a18a6d07b9145e1b4825b077a0d741af870b0dfa01cc26e878d0a2e1272645c70f04b6181c01886ca8f231b3c582811902961c5c60d825b077a0da41af835d0e160ce40a381cf0f191e0e1c189d88d9f1b3c5e7838b0d9d01ce12d84dd0a4e1e446e1841d0c76182468185190c0e2c9c2cd87830e1e176c6a3807300291b3e3678b051c5225c2367cb0502321b3c38f871b0e2e0df4493895504b618e434f86030df21c1c3b38958973f188c31489a48d9f0df44a98b0518ce2e7c1c4837d09ba1c74273871902961c5c64580f112ae256431186e10d9d322e0f489570c46)))) (q (q (q (ReplayFast.packedGroup 6 0x21cc4ae89630a5214bc4b3893b12c1006e6ea8e171f1a006c09e8b811c2f2d4c00d813d0c86006c09e811d1c2e006c0b381630e2a1d9c0d28753166d385e071833f029614e42128e170732254460c8d67129d006e00d8dd49a7702ec3e7401b96a608a400d8ab897030e245d74b5f808e012c28a44738712236a170c49107d6133c2c08afd15761dfc3a187450d2634ec090408b8712237200dc01b154e1c540898535178205c423981ab011201fc0ba808b0ecd048624883d501622e5417084151029006e00d81210c872d7c47641218a721094071833f02960e1c5c08e17072a0e641d18c1912a221bc4a78d6704ca05c4239836706c205b40908bc1034a0974503818d17c61da20b8c6f50dfe1d9a090c9451296052c0b6817103560694044808d148a036c0c7801d025e190c0904e1799522ec42c08cf515761dfc4aa894b10de253c37487430e8a1a2c3498d67172a34ee0ed81eb186f38443dc8d3b0f8e38c25cac3d5016216e41778cf893a701345ca42b185e218c46a142659b1e0e8c2c08b751ace16d471881eb0f8a33ea00dc01b04531bf4385876680371cdc00d836301c60d8416a8265045214bc2108aa70792074429186fb0e12274a00dc0e30a5e108439b816d02e2006c3888339066e148c5538ab915da30dc0d0401b9572385c0b8816d01c614bc2108737154e006c37d8e7c80371cdc158801b06ce08a44e942b18e1239f200dc7370356006c1588ea7079207240d24ea798b21c3473ec5231ce72bb40d242b185621daa70bcab902da038c2978421028605c40b681ab154e30de0448eae952316046b344a98ef61dfc39d858113b1038e071836d095225cc4b58a91119e30dc5904be98ace2fa266bc747128530de294852f12ce2d8c4b04a91895225ac4b980e306da2a44590c96912861d1c3fc4a9186da096c39a813d0a5214bc5b88f39140a259c4b08877001e04440378a1302ea18e450e896f050e08bc65d890c8953375425486e492f31c5479648f981ba1efa3fcc58104b61cd455d8779072a1a141af870f10f512a61be895b01c60df425487f90f2236047398aa68ff30db412d87350bd20cfc0a584e70a72109403d863b186e2a44147822f061a0bf418588f900a61b2c77480b289530db412d813d16e23ce45028aa7148a08bc007811100de25e414343b383c23bba071c6e5164225ac4b988ef10e6258c2f4819501c6259c294853512d225842c086350766389c2da80b10b7212a44a183830e8e371c79087f91a521ef23fcc83310a215dc22b8694876725ac4b989690b02065443989630296250c3a38f21076634a40f643b38182018413a40e3964225ac4b988ef12ba258c2f4833f0296038c66b84250a5e25a42c08cb51ace10644048811198a1f243fc87431b8e2aec790864903720ecc19a812e99af2c8466b88ee9bcf25846eec635127533ae384876681c725ac4b985e9067e052c66b84250a5e25a42c08cb51ace10640d788110f9238c409780e30679335e4b58cd392c218d44ae887312c624ea590cb211ba9203e40787dc998b16d4058855b105132d62c08e1a986b124466b4b2196420df44ad837d0a6a253c1be852f084a17a419f814b12a225144a58c19186932a61f58e491305319e023804b17b6222a62fc581157639245fe85b30e861d1420c84711bb930de1c3891b121e24542c08c35899e359c2878c1b88322024408880b0f92306c2da80b10ab620a43a18dc7157619241d18e170de5306e26781db07a238c455d8d091a761d0c40b4baf91ba33d44664b9f8f4633ec17083d496432c846c04b81923633d44854b5f99ea23f2590caa116412d5e59b81a48117044c0d5808b17022c9e243840e96431e4458ccaa706fa39ca565c1130a2d2a8656f837d0c562514437894b12762522538c5a50a45281639a8ea68037006c3a98f1b0349274e38984e313632f8c3b2408b8ea61d4400a808b035524ee1ff85e30fae334c2e885d319d51f5e1ff87d716bd23e630386050bb23d2238bcf21102a1de20e5c1670395145e085811110c111ce0b881cb83fe26e20a1c4e5028203bc5768ef082330ce4272814111f203ba039c9b50a36072c0e281a08047008c0a1871b0e3e24ec03988bf027a2d5c38b8119077a0dac7898c6b0e1611cc53d8a0488e71c6c011871f127601cc45f8143027a046438b8b57077a3c4c1b583370e160d746f382648233274c011c71f00e611cc0118119183622a42968517041e32324b2c52d0b2e1a7c31c8eab13e2282c3c7870905aa2c8405945178e3e04644948c1b00e622a4011852d18ce253208cc02308e61c5c08c825b0a2e165c4b2813d06da14b473e49658e2e11cc01181190a2e165c5658aa08a2f0464239871d00e61c5c45d836d196a0ef479c8b2918d604e462f411980460464239871d00e61c5c45288fd027a165c2968a610e1232a44d840238e3e145c0118f1c8a2f145c011847300e629c412d8965077a0da41ae813d1c592596538825b0a2e008c38b8b19027a0db479c8b7106c61bf4388833715fe3314788896b12e225844b289669633008c0398ee494e3008c08c85c88a2f008c38e8f6880471c7c011871708e6306c03988a9023223ac436874f0a2e24a4571836f1cd628141e08a6d07c9281659485a18b421e3228bc0230e3e1c5c2398c1b023223ac03988a90a2e) (ReplayFast.packedGroup 6 0x16e20b7c16f01e20d441a9cad912850d460b781610036052c55c811102163abc165c33701e20cfc1c5837d12b223b40e58bb10e6e0b2c1ca836704722a9c6658c9312ad0b2e1be838712160a8c3be8c7d0af2255c28e86790df62a52151c6eb067905be0b782a3023a04f45488968854705bc4a1874706fe0c9c6c086e511de17a400d814b1cfa25a412ec73704ba15e428e84cd04cb173c379425d8eb20654439895d12c634543bc8e890d22158c2ad8797107e19bc64c416f82de33d419f814b11da072e65a84910b02359c5af85071306133c17083a3074209941e785630ab609747338c37039628f212ec61f04e905be0b78bb0845715f46a8416f9572006c21f8c4f003617a403f825d00e20c74165807702de1b5c39b8119027a08ac151431d8e221b2c5b542a38e6e04f41b38239053b173c30885f6845702b4026873706a20d4c0e8851d0a361c341fa843b04560a8c14e8a73011a06aa151c31d0546195466b42cb803617a403f825d0e6e0464165425d8dae006c2f4807f0e6e046409e84e702ee074c0f981ff136a014c059851715061b2c12e836718b21c3428e85790b4a117c2088d1108a5145e39b89b500a60df46c088ed0c3e0e1c28b890b12ae0224180867905711b5e00d85e900fe1cdc08c813d175e015402680710596347421d86cb07e6087c1b381d10a3a138c1c5837d11da256430f83870a2e09d44858d6b12ae0b7436b8685170d347609e873716d6146c38883f50aa2087c1b342cb80e204f439b801b136a274c21d86cb07e609741b382cb05b2335e1c5837d11da256430f83870a2e242c4ab86790dad2ebe2f4807f0e6e046409e817703a607cc0ff89b500a602cc1be873719ae1b2c1f9825d06ce0e541ea88ed128e0e1c1788bae99af1cdc01f803708a6127c2dc85790a3a138c0c981a8989f04f439b841316d626d428d871103e615440bb836700aa08e41be8cd70c2a23b221fc01b0bd201fc39b813d189e015421f8b6b0a361c442a883670472183466bc37d04e223b2627c01b0e6e04f40bb81d303e626d4209860d070e145c5d7cbaf17e710145264baf8b9e0e2c64b85f30bee293469f869100920fa4201866f108620fc4c587970e8a313a28bc68b0e6e17cc2fc86e7047231f43bc83950af22fcc1b3407f827a1cdc2108b6b136a146c38880ad014607cc2a8817706ce3a8c03f443190921a5a00dc01b122d0fee116828705fa0c2c059424d93da3b744924215838608541e441e386da3abc55380e3801e01bc49682fd045e095c143401b80363872045c7990fb2093200dc01b06da038c045887507f615e42c089690e6e04f4294852f1512259c21085231de21c4426683f503c610c21fdc08b01c625b41fd811d027a25a428b89670a6a396c4b045179ace25a21fdc08b01c625b400d836d0a2e233c1fd8969175e259c29a89610c3a1054601c50f0dd21bb43be8c030bed2ebe5f4896887f714a41fd89668a2f022c071896d00360db428b89670a5214d44b489611286187420a8cef072a0d7411c8e648a2f022c00d836d09ce0fec4b4853900f6291c1ca8a7706ba095c43a892d10ee042c28b4a4799de250a1fdc0e312da21cc4b1801b06da1cdc2978a8912c211cc1ca8c6b06ba0d844a1825706721d1c69483ab10ee1de4348892d119e159c08283b307f524b603781110a2f34640ba81f3016511ce66b877c8863233c2b38f6e83971a446e3408b9b02072c071808b023a04f421885171d5611cc3be83991292396c4a844738dd21d1c28889508117072c045852f086314d40a1c9c719ea253a045c1cb0862050c2c084730115050e218857901c610840e5801b0286145e1be8c1882870db439b85290a462a243888517028510c60718eab08622ae2239c52908e510c607181cb00360db45d785390e2a044c68c84310672291c0c58b7f072a1df43a38949125a2542218c36d02263464218817503e60df45bf894912a20e54496c4151c9110c61b68055009a01bc4968a7715120e54381877d0a061d1c1fc894912a2323c20a8430925b0fd44964d1980ea07fc0ba4baf8a5234744a74357871622720f1c1110285072e6c08ea7039614bc08e81e30b022ec20f1cd671a3a25420e5c1711d4e14bc00d81cb03c60cdc19c801b00f60db41ab8ed902e90d5e00d807b0a5e0db407181ff03e62dfc1ab8f7b072a18f45d78581183234644eb4b7f98d62dfc1ae435786ae0f24165828e975f18f43be877f0e8e393a0e5c52f00f60db41b182530396078e045858103c62eba0e5c1cb02ea042c76cc1111d5d3a9e071801b1572139c29c813d06da3a9c08581111db20cdc7574ed98e6e0d8c1298eae9d4f139c29c84211d4d3aae4aa8d1d8e8e34720a1c13d0e6e0db476c836106c6072c0a1825305aa05d4037807507ea3b9c0594ea7827a1cdc753871106720cdc2918eaf154e2bb404481a89d4f04f439b836d06c6072c0a1825302ea01bc7574ce78b9e339a744cf210b6a16cc3cd80c303d938ce733827493070fac1f689830b02143a00dc01b1b0124ee70886f280371b9400d896b12e623bc071896d0c3e21cc4ae8963127625a42c08e7d12ce14d4089871512c210547448515178a143c79d86910d261334374850315760fe40dc8e33085d39f64b5897312da133c65a89430e8e0c9c70bcdc70bde1bca49dc96b11de)) (q (ReplayFast.packedGroup 6 0x15e43428cae85df0e7c3a08975133229f450886d701ee041c17783d3142a161455e4b2180363902584cae90efe1d0c3a2812106912bb60ed8e1e957b0e7c6a48b0f0e861d145ca42cb85961b923a0c04700920d1a165ce1d00360b2c55e88ef0a6a258429489691252052c31a887312ba139c0ca8a11156e16044fa8abb14fa04ac373823d0e812af6165852900362af457689b591d623f4482858113692bb64a68aed0a520e7c1928b2d0b022c3c374873b0e861d1465489b9137e39444fb850f0efe0ac4090c2410ff207ac0904aed8a523e4255ec01b059614a455e8715176216043b38739161d2bae01c840e957b24dc67a892685970b2c70e4aa38ba6174467242cb95c22a8c165801b12522ade1d4894295470b2c00d83c8936b1cec58742cb80360b2c4b1895d1252259c60e8aa3084a14bc4b48cb508322024405884b13692a8e66989668597006c16585e914ee10942978aa3126a221c4bf89ab138e160458782b10e861d1453e89f7172a09040f587f8954714bc550419d833a1062550c4250bd220fc5d84a7795421e42539c3ff14221f5c2f180f7020e158c2ad86e707de34b46d445178e76364471c42cb8036052c16584250a5e145c51382e11395289e170883e8a2f145c4ea42cb944e006c72085390a0e052c1658f7a94a7100c5fe89fd88fa179a3e7c0c30f9d26e6122861f1e1e2fb47a58c2e86a303041a849b58b022aec574877f0e861d141a48829048234f434a48cf87fe179c3eb85e308fa156c37385d10ba63d2c40b877b058a1f6c127483f8a0e32a465a8abb092210643a1874518be20242b188288ff32c3c574877f0e86361c24a8cb88e2f10142f146d78c560f54137827503b607ac12087a30f5a195603380251b3d190e37987730be918b62c088eb11f60e7c58786eb069232d42f8877e85c316045af8abb1c922ba43748a1b0a220b8449a45178296145c297893711fa154630f839f0595145e49788f5073e289c16543c9873e0e6449342cb848a286c5f689fd06622ba402384950d26161409887c70f720bbc137429d8f56019a00dc01b122d072e2fa86e71a29050e7b185108037387400d8d8080e7294c08a83f2803701cc1b6801b059621d40a185511641050e43a807306da006c4b68143084625a42c0845312c2072c467829d0dea1c0c5f4896716120f2403d887506da05f4529887714ee0e540e18afd0c8625ba14ec36d0b02114c4b0887517d2259c14e83c9823a04d409c85110c861ba468a896e853b01ec1b68a8902f6294c08a887683970db42c0845312c2072c37a87030caa259c5fb836d0b02114c4b0807b02fa07fc0f98b7f072a291a0e5c07b039604746b3851112ce133410ac7150ca9072e1b68517151205ec0888876828725b41b6801b0e6e072c0a1842106da1cdc09e801b00f605f410a82390396104c14e42cb803601cc165836d0792154412d873506da2ec42c087f919ea1ba4288811d1e722a241b1862d067229122a8c25b0e6a0db409e81cb16e23ce4544862d07e5050e1b6814302161542321c07b0c7a0c145838642859705c41654655822613fa165c2cb1571190e54f8a82842b08541ae42cb80e60b2c03d836d0036145c2a8811906da01ec28b8bb10b0233d44a78d67023a2a240bd81111489155676e8918859701cc1b6801b0842072c1b68bb10b0233d47558949191e0b2a2a8c36d027a050c0e58a8902220fca1e4c0a901560f246354517826a042c0bd44538c3a0b2e20a82ca88773bdc42042cb9eb6300a12ec4cd0a1d072e09e8aa280e7387400d80731b021b9408cc715022610ea03fc1b90a2101ce03988ef00fe1b944b3894306fe243469483270e8e25b439a887312ba258c0a58195023225a42c084cf0a1e371c7448f210de6104c34285630ab61734324860b0c021c5c51e82390c1a0bcc097ce6704e504664a18747003604f409785790efa04641ca8111021638ac43b412f92ce21cc4ae89631882379a08cc7350036046409e89430e8e1df41ca8e2b10ee02240d581a903e62bb40c985550a3901ce0e5807300fe052c09781131701072e0398655027a01cc078807f00362ae4088810b1d5e3dec71583950f220a8c3be857918822a820b7c4cf189a2ff2039c073032a1b92039cab71b0201cc03f801b029610fc097c33f0f22260c1be894b183225445758cb5099e2a842128c1a80e7360400d8ac10f222ae400d813d00fe1cdc08c837d154e25545508a8d083a31040398551011238ac757407f9c3a17a403f812f02de25a44a18381119e044c73e896682df04bc03f88ef12861d1c09e801b02960c9c1bf86e50226360412e8966825f01fc4ae896302de17a400d833f1286050c4b485170b021d1c0a58d29196a359c6e385ef023a1a4419a8179025e074c66287c282871cdc09e8aa3107e05ec4da842080ff01fc32a8d8100fe139c229407f80fe05bc1658143067e052c0e542cb8dae006c09e8737154604f40a58ab90222042c16583f280ff05bc3c885e900360cfc0a58ab900fe072e32181cb176101fe39b813d00fe2a8c41f817b136b01c4365483f8e6e04f40bd8179019a26e228bc9671b02250c1bf890d0e8e006c38a8abd12d2160468a896f0cf21c54569876a82df05bc28b86d78f22195608986e48a2f36040b7845380361e4421fc71508772b4c3b34351818a) (ReplayFast.packedGroup 6 0xe5437387750bea12340a1409383ca024a528c7430e8a294260cc77b0efa1a3c69c47d397ee07bc11d879d0fa529463748a50980734040ac4bf7808a34ea2b7c56f0cd61d825e6c737165d18b63fc862d069529f60338a7d095d2ebe00e80151a5529e63a8875314f12e8e33e8768972b19f467941d783ae35e25c9c219049d062e1f483ef0bbd04fe36d86dd0ce21ac2077c13f031603ba5c6c63d060a3ac40594191832203ba50ecf39143a05f25c4c07502fd2e1e20184ee97030fac1f785f28c331054345861917121b0435f85f308ea12ac2ea8a3c96f31cd45bc4b21972234843bd49fd8ede0f342738ac0820304044fe4b0f80c63c32551c2d3142d29466aa8b9282b729440ad802715452c2633b8768902b191440a48238f7a33244118f7c95f70b0c2fa4af38cfa32fa576c56717192b060198967003622b41a9c10306a52a8e27b85bb02b602fc6a5842d096201a453ec7af10452996202898a948f399c0ac4a279316136c37949fd80b2056a4fbc40309ed245e2b184a30b75233e33e876a806700cc6c042a38f321eac034403380663752057c7a5107900ce151801b12fe233c3c8837d003622ac0818a1103d2040c0198505015e0cf2177c743105102be3788329065602bc5a884050f321eac3e18069012a34bc73342a380360a8c48b8e41073e2a843c8897f119e158c2ad862b05dd245e1be89168547006c134837306fa233c4bf88ab0f22251c4a581e9020614140b882a3198e016419e8323131620fc7608b9e93731d142be877c92ff0fb41f4897f16a222ba4a6c47713f9245e4558c510f21233e02388870066216a41fc395079e36aa406c0611429006e00d89168ff31a2c71042e1845a0954145401b9c3a0b8400d8d6c8f771c5453341198c522bba00dc2e1003604644b48929156e291a08cc1190a523e4a254c7a50f750b861708d8085f3375c70a42e185f22c8408c801b0dca2b0417042f99642046400d852905c30df44a88581073e0c945968ca91ca22a8425489f71c921dfc0f583d30be20b143fc8c350c5e350a08ccd810f220be4170880d156e04623f6c611170d0a4e31487d6823325744b1811904d229f43f68581196a1dfc4a682930be2258430688ce8fdb2c4c08e8a7d0232052c4b487ed064a21cc4ae8963159e2a8c07b8a108fdb08e41928249137225b44b0863b15e50be6170839f0036394417c8ca917620e7c55087410b0212a441f89f7196a1dfc0f58415058a29943fc42f985c2378c08e8e51073e1d04406811904d2052c2838b0f0dea1bec0b7851d070e1d1c3a187450af21dfc1628afb161225143bf8aa119c6289c3f68aed0d160f541a882f8944f158c3bf8aa119c620545768a26961f0b841cf880d02e21d9c384873902dd2c261cf8aa11ca2378c3a08d8b133236cc0988aa30f8e091c3dc81eb07aa03142dd4afb820e2842567c107067920fe1cf8581107e32d43bf8ae90be20d22406c79105c204644068acf0a7225a465a8ab712992b3e192852f1372258255ec0f71b6d2a8e3d2879f0f321f1c098809d012a36cc761874319c526e6439895d12c60cf408380f70c520ffc3eb8aa30bc52036406853905c228441cf8aa1195210941928b2d020e2ec4254883f13ee07ac57d480d85c226e408c839f154239446f1852f0a0e0c941be833d020e03dc406894895431254249877e901b0aa4134814b128e203453bc3e907de178a406c39f0e82203404e80950b0a076c6d98b0f1c4e0f543a182f90fda338a406c1310f861f1c3e28799101a091c124841b0f462bc45d149b98c4226d61c38ac8929b160453e877f052617c456742938b0229f43bf82930be225b2310caa512190b8600d8e968233046470e42cb8c42105473242b18b023a720b7cbcd162504866f5877c82331b9400d812111de05bc165811302320ac44b484fd07f2052c4b189710e7616040ca88731d1218ac3af85e6856323bc49484dd12e22adc192887505c23074158896c8aa3264439d8c7a890b121434044a98b020e7c58786eb0dd21d0c3a2834913ee143c3bf85b9058a17c4252ccb70d2a205442884a50f790b861a58deb17850ac6546841d05c1048600d8a77137226d40a5894d073e15441c58991113626fc4ec8581161e2c4c37487430e8a04b41588e510a1e048425449b994ee2e04165811902dd15461cf89b90aa129de6c0816f05963be20e5c68b039529ce71c8e110ef529963bf877d0d1e34f47084a279a1e0f524eac4cf09a604c24ccc0f7198125d6338895e91f308f447c429394fa32d4149877e8c5b104c7054473848a3242177ca1101ee041c2768da90bc505be0b7801b12520b2c4778ab712ce006c49488730c5611cc2bc858112d218b44b682ef14e6258236bcdd3069118b62e78615048a2fb408e851b082617da1a3ca65007e113a177c41d18820b8608e834682df2c841cf801b0dae0b8447b88f110c623ec47e85810c5a20fc58787430e8a29f40b7877f058a158c671881515da389a170c6d71642006c0a582ef073e1d0465489ab138e16044fb8e4915760b841588b0885df2c8436b814b12ea18ac177839f0e8229ca4bac39f0036052c2128aa1144e15444ea46d795be2c84283839f0596052c2a88a771ef61ccc20e8347023a310454685790e1a2ba43bf8c4b06910d1e3998347069608e43758ae90ef6))) (q (q (ReplayFast.packedGroup 6 0x2be057858c98b335ac661867112412ec624f86bc968b13045a24ac7864a1a761938926876f01e4226432386460dce0198b5286470f4408183230066314c3b68395079e0df40aa81271c821cc455389471996255c670876886470f445d8803318a61db40818023072a0f340a5872f158e0f3c1c3837d1a9e307c5fb81551a7e047434e8927128e255c60984ad076e0b1c161832306c20d9c1b9825b1d6a255234ec72f0d661e343c5859b0d3a330c3b44ac7872a00cc629876d158e3752627c4ad0b75304e36085b90d0a304a625c8cf013b11b400e809c93ef158c4fb4c198e9e25625fbc1b11ab12fd638e8e1a852f0a5c7ae4bd39a5a1cec4df4b9f89da1bcc2ee87608ac31584590ca130bc500ce0198aab98a62a06553837d1996255a4fec3cd13fa1e422b0c5611b2927f65408c5313fa2c841e68387165e2e7c55586e4973f332c4894b2f9d322f52590c0331d1d2a0662980331182332c1c388a694b318f436d48b1802e003c45849fd8e321dbc1e6801b13fa22e2528c3490696092c1248a808ff716043fd403d807a13ec2048f7492770cb45c5483d946a1562406c7170a051fe611f82708fbf17542f947cf8e4a2c823d3c02315811dd608b81aa8daf043c08b889082431d1c0908ae48c5b1c5c27e450589aa14421e4c71703550e8e31e8305153d0e8608a8d9c807f00fc1f8439980b62032177c67717e90a7602580490bed078e05d827482031f7c428409793b204f44614033812e00cc081838903c500ce6298759012e1dbc27383cd072a0e8c1d0839907922514437894b0046040c01983890eea16a41e783d1128e04742828a51053a25540808adf05de0c8e1918aae82030e641d183d1012e040c4a5886f128a355c0808e0d173d0bbe39a825b06cd0a763458d150d8202fc69c41ef928a1d1c49541e587d20fbc52c41e3812e33fc69a80970e32024c55089fd0b52314c3ac8c18813b005400f8d46812f1c6431186b303ca27f42d483891542078c04b809d05ca349470c868f03de25143bd86bf0fa2341c3d341e393fa1acc0f28ad103c616a414e832514ee18b46258e5104722a843a0837d128a255436b82f505de06ec096877d0efe254437386850d6e182472185de8daf27f435981e515a2078c62985a907120c9453b862d06fa2554625883d1ca208e4550874107aa1b5c2c487cf17ee1964360876b0d0a1be437a887b0c1618242098433129118b63458ced0ff21dfc286857912a214b4316483d9ca208e453b811d0e7231f43be877b0af21a141be89550e0e1c2437f8c6310f50bbe04f87bd0f721f7441e87c705de27541278009043604c4529893a8f4f1d146af46d78b121f3c361429d87121acc0f281e30c621d0414e41e383c639022c4c1af0f361bac1a5448d8d1e090436b41b7836e06d4574834a85df1a2c2468c7c83c72b44625836d0d6607941e686e506fa21bc4a589450c460bbc17a82e517a625540f18951189e16242c387719a461ed2177c6b303ca0f541be8945129621bc62989fd079a1b945688c4b06da0e242d487a712aa078c4a88c4f0b12161c3b880970d1e07bc36086bf0ef61f4423a82ee8ee31dc45974c4f84b61cd43bf868510f6359c3878e4683c7096c39a836d027a2dc454481e28ee306cc3b887cf0d812cbe12d873506da1dec3cd86850f9e1b0c32c8b810ed61be437e8b2e9703096c39a836d0e0e1c2c597cb2f10f51e9e550868b18fa1b0435f8b810efe1d0c3a28475018606cc3d34c4b87121acc0f2837d15be21bc318829c97a71a2c2e78c7d0ff21dfc3a187450bc23c1c3318bd28dc7133c3714c45820e3d1a617c735185d2f563148bd4925b1cd449644738e5211ca5abc73116ad2c4e31d8b12988312043b448239b1e208a371c6e31afd18b6390862c94e72a845394c378d123cca0b7c02302dd294639d8a50894b12542524c359a7e331250ec36d14390b2e39382ca985f0da4792449d8e2a12725e9c04b1b452e5e1d78cbc8f9f123c3e741cb8e42072a3fcc7210ff1284e1f78da892cb1cbc4b2492d801e284a290c2690a411856007892c88e718542394b5d8e4632d21fdc01907f52d5e1b68bd286cb1cd41b247058e0a322a4f8c72f13e12c4e2978b9695e3008c5d540ef867203ba575c04b186929de0118b12907f1cb462247d38cf23c2a38bc48715d50a7653b82f107aa2a844fe85a91c7e2eb45788717067a2b3c07b87d30f361b9c3a285e31a460ffc14e47178dd61bbc195879b0e2e1f4a30cc63111490c8603a828683cb0e641cf892707120c843118399115623344fe820307460e841e78aa7107e0db4437894512960e545bc8b5d12aa254434586c103ca186424f8d15129215e429b85c286430e241cc8c5313fa22ac4668203070e242c190883f866e0ce47b38a4486430e64476863105e20e541908bad1c7e08e441f8061017e252436086c30d161ddc32c89550ed61cd437d836715fe04746b38950907f0e641788e3f047221bc4a2894b07460e841cf839519f61ed43ed8d23185e150c32c876b0dea20fc1b3816116ad0c861e687070dfe1d443a98ca7011a069c0d58b37021604441b381931d5e028c10f8227064130be64c8f5e98370114024886305e218c41394c1994a21df46998c188eeb040c1e881548b17373c1a5448d8efe1fe43758745069614342c541e58d16) (ReplayFast.packedGroup 6 0x44c0bb820110ee0d5c1c382150f761d3c42387110e06224a4d6c38107220e34749889c9347139c00c800f002e02ac05480a100a6013c51b86f51aae2b2c42a8381140d25b64508229947e281a0b8c8d902e208a2440c6ff0dea29a2436c38110a908a64408edf064e236443680510032003c027801706fe211c4b6822906c525b600c8017001e25b4430836b155e22c24b6caad0ed23c043a9867d08d9240600c800f002e3aba46cc881110b0e0c44e4881815202840558a0682f722043aa864f0f161e2433a87550c9e2a1c1d98659110a05ec6908391119905ee69983c1077e05ec4e248858b2e0f041df8395113a27644d68a09110a0f920bdc8d902f622fe0758b7c910b24fc72e8c9911860dbc48248818cb20ecc45f801f002a0074442890111a61d3c3c58ce91406220452249018cb20ecc45f8d69110a007c236801d002a185c1c888550412280c1878a9a910b007400a801f08da0e544e283bd07820844187888516ce0f9400e8015003e326472e884d06de125a45fccb516290ece7a28b770766277445f8f7b12da083c0118895158224042e585c51a9e1da424f85790e2a19644e5862b13ce268c55484bf13ca178436186e705ba0f841ca89c50efa27a25bbc8bf0766277429b85331346272c560890113cf3dc44f387690cb2303a560c8bf1ef625b41b783b313ba083c1f283091ad90406080869893e718ac6ad48bf917e3d1438a8d4e917f272c45f81031af126de5bb851092ab01ec09e8be114f639aa48fc7310e9e0ef43c648e1895a0bcc36143b387663dc474c89e687670ecc4e58f7113ce1c5464a89f31abe179c1fc8b2312ee140c38187091ada224e38a8c4b0cea39fa1d9cc9513e6224c64a83b313c9224e64a89e513e630fc4f38d5911c2139c48f80230b521dbc5608d5f136e224c08180f7020e22fc10081a5030215345fc8b2109de100c5098d4312a930fe2b286611771247e61f88bf13d235644708d5f112a3e2c10081ab0ed235ac48f8bc1055e27141f04c3f992a27944f9810307670ecc6ad89e68767159461f42b19a1a28f20eac4a70abe0ac42c0856b0b720ecc0ea8e3918d61b026bfce6b02ce29ea6bccad912a935b648f8d6b86fe25525f0c52f17c1353e3b387691a9e255433e837f123d357e4aa832716a92e0e1928b82992b25541c1837f13ce332c48f45a18e5e27142d04b458982029431e86db1d6e2d125abc369062e32543988b291cd63ca45ab4d59870225526abc4dd0a5213fa513c023144d05ce226817308911cfe39f855d0ec112361d7848c947f1d1c51f41b3824605545fb81b313e907760ee8f1e9aab106457588090482394a6a7c7530ea23c626a5c72f0f15351e1f283df077629b2190c36d066e094c1908b56991308f464482948eeb02243ba4d39822606aa58dc2ad161d1f360f3805d0b76031413a45f98c6e37e2165c6350e3a091420a82cb0f9a2f142fc85830dde175c2ea8f4b069a0b1c0958d38827704ec0bb428d820631443af8c6e840f01ec31d828c82f7081c6da407380f614a41b68737027a3a1c544807302f5006e01184e30a322c6c2cd801a96fb154c5be40398072121c2084d4380460c9c3a386f29a7718e43828b78826f139409b851e9a733cec51e87b509421e6402d84329a6b0d341a481b902612ea637a8ba881d305740748dda9a67226444e8e45112934be20684091ee534ae3aa8dc886af0d5c43a4d21982a3e2268ec23914fd08c6118821f10f53446464838112152bce579890c9a1f11b400f8015003a0fc41fa84fa9a031c0c04e4cfb880e20143ee4cf58e121d4c3a88503130a005420741438e46050a672c68d048617e2670c06119af0bcc139412187520482669c7471b2d333e2bc8e5a998f017c72c4af38cea2bca07ac127099e144c479834d171608f41228241037a2bac20c805d01ea202212fc32d1b5e097a662c7730de52fb61228bed08e60d341638e5499871e9c4b94cc185e60b8c51e473d8e7a19743b048219002208265ec4c10db532e62c0851497ff196433a85e717fe125a65acdf11d511f7e34387de962b1d5c58a4caf8c463cf25f8c72d17e12f8e55687690ea62f8a654c45f08d61a02649c2c31865323e2928e14991b133c0ce8587102e2834405812b0832144a0cec4cf1ace143c095819c99171444287812d15d531c61758e3e98d71de43bf82bd1c21318e08b810f10ed0fee12983fa8faf0ffc3148b6101ee041c59087d698bf18e45db4c0984b23022623c3971b31215e308885694c30f440f649f1874e06ee0dd8a768f9b1c7420a861d0bed0f160d88c46812714942cb84dd14c21cbc6818093078a1f342e081c10842130c71b89f09843096c5bc870f0c0d2e8e71389a69557049c4ec4a818e161e4a3b8c33918e10f162928c8c8647047453b411b8e06140a049c5251b9900ce0198b53079a1b94629809303d237545538ba315023c043b4865906fa0f4c0e98947194e164c66785c6812730840198c530646052c555811b06fa024a1e1c59f1cc5024e19189451296251c4a9810302aa0f5404982e50ee1046e6a48adf154e1db42738f2d17461bec780837d0e62329c2c98ea907aa15641e183c505ba063c5038651010e081c08d81aa98430df461047718ee206ec2dc86bb18dd1dc66848d4f0ee12c862b1855b09da2c822c6c21b0bc1)) (q (ReplayFast.packedGroup 6 0xeca00cc39507b9005e1f083df06120dc2007c019001e005c522890110ea21b41ab8043041200640078017148a05c419f80ab01520284029805107060dfc0d5889d108e02343b48ccb1e0211b40d282af0ea6154c1f087670b8e17141e586f90dea01340bd84450c0d013624184c88087006400b800f029a2184448804300d208a45f4888d0a5e2d8c43f4043815602a405089a31dbe003c00b801910aa053443080690452224443c8883008602fc446852f10fe01341b78ddd10c901360348171040201340278c7902e902fe034800f002e006442a820102e2013402780bf142203c40ba836f046502fe0d982a902e21c7c192814d0452141c29c8425001e005c00c83cd0eb22184034814b1122220c0218acf03d221943158a1114a603dc15187ef072602fc429876d0ece1be41da8a7f068236ea1dac42502e21c7c02988791106010c122823d112a06743d28db90af63d3c44c434184de02f413842a382e221e402187ad0f3a08f41378271017a019a0f4c051009a293a0d9c869015602a4050837f140d0536615889d02e21c7c11480690a52223400c800f002e22440b880ab0152028471488a1140e02fe2c08a3e80d305c41928171003222c4007801700d2307c430406980d22234114852710fe137405f81710032003c00b889111b206cc32c814d113219c433b846d081e31e459141b38e2a01a444684dd0152014c0278a390ed61bfc767414d80a6013c71385790a461ccc39783b31c6a228205fc019116202fc0a68892817f003c00b8019112222c40f481d903ce05c438f8229015602a4050834b069a0b0c05f8541036622845728a068367220c021876f1c52221461940bf8032003c00b88911162079c0ec82c303d201a444682290a4e218444180430f721f540b88bbf142101a60b8871f003222c4114800f002e224444180430a0e049c29f853b12da214c03480f1036605540f381e91c520c9472e889d069a0e0c64940698032003c00b81710e3e224445882290a0e14fc4b6853b024e01a428880bf02b2079c2c18171024e1c7c4f382a3076a0d32151c32502e102fe00c8171116202fc72e41258832203c12740bf8032003c00b889102e21c7c45881270452141c29f853b00d214442bd85830af227ec28f896d10a6139c212887900860e5405f889508321cb4404880b0f261ffc342869f113204944328eed00b23552092c42500a6014443c88830c76181c2e686231a3e27a42ef86bd08e2101a05fc019001e005c44881710e3e22c409382290a0e14fc29d80690a22160c2bc89fb0a3e25b44298879110604945f689e91756173c1ca842502e2220c1618341144a1bcc0f380bf0b760a8c1fc84f90bbe19643ad8a3911390a8e3c6811b8dea046a092c1710e3e17b45d5406982e21c7c00c800f002e2244114851f12da214c2128127099a1bc426b8b8b069a0e5415185790b06142403481e702aa056401280bd017e16ec1f383b30492215c37684cd1106010c70486850f261bd428183f915de177c23e812487cf08a422186850d3e3c2444c4069858605c443c888300861ecc3d483b502aa05640128a1500d10ed644182c300861ee43fb8019001e005c42981e9076a38a444242a382e21c7c3788b8b024e0d3416184d509ae1bb42668019001e005c448896d10a6109428a89ad048a09244e582a307ce27a407f815693d305c40128a10854721e40218bf7078a009415149cb83ce291a4d6c425045221e444188950832202c221869f1132188c68f85e088871cb40288eeb1d5a110c7a9496d884a05c409385810ff632e428883af07621bc4374834d1b8e17c4342889515d63bac776863b10c9147e0b8812700a21c1c37f87390a3e25b44508dc70b0232e434285111d5a1bc41d985f1069925b638486f70eae11b4204850284530d5c114451f82e2006400780170eaa22846df8a44845325b400c82291162003c00b889100a6013c4d6888d0a3615e42da81d303be215428f872f1ce5147e0298019001e013c00b8a370a3e21842668c3a935b028405580a9135a292c00c8229116225b400780171122272c4298e2911b1279607f833c93bb32dc0f385ba939705c438f8e5d024e0c941a682c310f2010c2c08cb9076228cc2d9851103ce1ba426a8dc70be212945758427023126b600c8229116230044b6c1710e3e006411488b1001e005c448896d111a224c07889ad13ca27a44e5870309fe27724f4c88d13cf39740b849e582e20064007801715a621842b288f3113a16043b649cb8032003c00b8229116226b444980f11396299c4eec10310c1272e0b8871f003208a4458896d0152168c1ca800f002e22340938a4515ca1e3442949ad912602ac05480a10206292c38a89a398ba22724b6c053009e25b437a86fb0a3d25b6029804f0a3615e400c800f002e22440b880ab015202844d188610aca2274675896d1a05268e029804f0a3615e40b880ab0152028451b896d8e5e25b2449ca1102e108a6026804f045205dc1abcc7902e108a600c8017001e08a4430889100a6013402781d306ae16d42dd8579093e146c4468bfd07f2112c1ff887e86af006400b800f04522184448856710aa080448088768453268c4468019001e005c44883571142160405480a1015605c438f822886af0064007801706ae26b442a4357809a0064007804f002e) (ReplayFast.packedGroup 6 0x35ec5a98b190f4d10a61d487ce83af03043f481d705f508de526823708523352185c30b05fa02ca49cca0104ae2d1c53d404394ea010a47fc3e7083a3892056c953070602b246fc3391ead208628c878f009e02aa257c471080e208425748bd8d0a07a2448c20b1711223e105892c8d373b1430283070d3521e61ab807b0e011e563858f128eb7096c1b48317179225b443c465786de3db2243c36f177907e654181f9060d04de20e8136879302ac3c442d185ca0e6c1ea4291876a06ca0c8c5270bb100f638a803c82d71d4405084430cad02b60568a4a82cf0ed418b867108861b5208ac96d1201036e500817c815b37544b589e10eb61c5466589f111fe0c2454680db06de045438587090ea63b2c33e80ad0a0613ec4de810d02d614d422e8ac3111e2a7a056c36f0612121c15b82b9142e08b401f80ad05a228ac08683db0f2a059c0c8411592d6332c4f888ff06de2a3418487150ed619f476584df052204547bb88df02260854573853507910a46117822d112228ac08685351de5045626f8715164613ec086816b022a14d414882871122223e028825481b722f44a980db0702237a06dc9e10eb637544b58ccb13be036c54689f111fe0c245a08ecb0ea639fc32c862303511b5e21186d68e272e44572824f023e34da36bc2a3066e1c4a0d4c5e11392179a06dc75b13c23754546896b199627c447f830913be1c54011888f130e08bc11688910c46036c2708f7711be38a436b89e30a060fe452685e30bce1bbc2e9865912a627943b58d250f321d4c3ec8ecb049e26240468b91054e06a449c8b3714f52a3633a8a8c80e701cc0278e8693e3277c4f88768951b1d4473f49f18c62196433a867d1d96179c16f89c987f21bbc5aa8b2293670fe42f3475b9c3a1d6c4e48103136507360a281cd03820f823adc8bd0eb623fc4f8830914952a0e4e283dd0772280253ac87900ea25b2503c96d07c527c65818f86923b0ef4503475b93c21d6c48e89de938b0dac18dc3df07ca0c6c4b6491d84d22bd448e89c893670cf41938952923b223c4c389b30ed2196433886771b06179c2f08c6f1d9600a420185d101ee150c506475b93c227144f188bd13920f344a9832706fe0cf448e80f1020a237c6348ae7169624e43ad8ecb034a2f040c689648eb71d6c6da892c8eb70f843ad82dd1655271645e895313920c9c1bf89f1067a247449c810506d6237c4e289ac93e30dfc0118d250e8e223c4c38b9119a60ea451f823d0d1227c4538ca1114db0c9c083810501ee1f9464f837a94d30bac1374a6782720d72527c02319a512ae2558c9a94972f5c48e4a4786da203a103c36d04b6081a51bc139016528ce0938ae494532af40838a1293d30f3452b89e881a70f7c16481c101a602ca356cc1f1422240c3568ce7020e240c35689bb112e02f6122832500460d3460e81b9165609c415e80bd1c9928962128aea86cf0a8c1b3400f801e369a50ec00f1a8d255600789549413003c6bf45a1801e1682503c00f16ad28160078d2e8243003c090403f801e00fa22dc00f08b5215e00788568747003c1d14a03801e2e3236fc00f0dbd0d9600783649403003c73549ff801e31d23d6c00f0f59126e007849a8e6b003c39a4701801e1c02355c00f0d5527ee0078a6c93d3003c5da49e7801e2c5a4e2c00f16151a6e007869a9383003c54e4603801e180a2ffc00f0bfd0c160078304935b003c53a49a3801e28221f8c00f07e10fde00783f688cf003c233499b801e2a0a234c00f08d10fd600783f488bb003c22e4993801e264a189c00f062525b60078a2892cb003c4ff492d801e2712480c00f13810c0600783009027003c4094307801e0c1a46cc00f133502ce00780b291630b24131431d863a04f41b58ea491431c54647489d84aa06ca44cc5850f3616d244ac5270a31224e17586be911b1cdc5b5813d0a5a29c21dbc63d09820eda442c3b50546096c0b848838d460efc3c745e98bd22d122fcc5e919d10ece2fc83b290ff317c1d9487b98120eca118c2310765081e10383b290f334ec1d9487597e20eca436cc2107651f3e3e783b290d33a0c1d94865963a0eca42bca1d076504fe2f4813e908f3bd41d9483f97020eca407cb7907650b8617083b28fef28141d9436586ca0eca382c70507651f5673083b28f5b31941d947a59e720eca24dc49b07651d6e41f83b28e6b25941d9473396260eca396c92d07651c0661783b28d6321ec1d946ad8bd23cfa355c70107651aa656a83b28d4b2bfc1d946098c120eca350cead07651a7e57183b28d372c041d9463f99060eca31dcc23076518e671583b28c6f39c41d9460b98160eca303ce7b0765181673483b28c072a3c1d9460199fa0eca2ffca93076517f66e183b28bf736841d945ed97960eca2edcbb70765176654683b284c309841d9425984b20eca28fc5fd0765095612a83b2883b10741d945098d420eca27cc6a9076511b635283b288871a6c1d944238bb60eca12dc25b076510862ff83b2881f1cb41d943e78e660eca1dac63907650d5e31d83b285471cd41d942678c6e0eca119c5e90d5908a62f4826683d3182c1d941b38c0a0eca0bdc603076505c630383b2829b18041d940bf8bd21aaa055c69f076502a62fd83b2814317641d940698bd2108a029c5e90d6101462f4863e809f17a421040439402))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4bc349c58106a1033634280b506d2217c46885a901aa033436c8a410f5a196431e85cf0d261a4446a85df07fa332258bc7470e322aec46e877d0afa1dec3428d2910be234463e825b1a4a1a245398c9b094a182470788d4895f0da42d484af03fa27ec1ee4b1586d20c5c25783dc83e305540f88156962703fc508458b9b9e162c1a4811f047a1e62585c40314192c0602e8cd695ff0c941388c3906992bd625e82030a6e1662577cccb124a2b9e1bf895a81df04d40858d1901de02ca08ac115066e0ce44294a15847205ea02bc2f300ae09d22f4c61d1bfd0c6618c85e88faf02d43eb44538b02114a402cdd105d6188c332842d0d861afc13a8db11a16179c25384a3004e1a642038805109d1ffe17586230cca10b424686c304ea17842f384a7094612b401386e7080e1ffc50a44af92da08442d4442d8c46199417582750bce1b0c7378027085a12ba571c41f02992a8e55182b686030c0436c4ad583fa084405949758cc21d8437382de905719dc4ba47978aee1e5c4154acb897a1142560c2090b8123de31e88f695531cbc298878c9543212c34a4891842207f44484a9d9aea2a6e4bc89d08793103c1e4489587ce137444a4a93880e200440b448f8cea2e520f8c0bb03e1075e24781d69453123c51440bd891e02f20eac48f03a90ac624782b08597123c1654a8f891e3a02546c48f19192a0e2478d1e94eb123c66047a7891e1e9a12fc48f04bd298e2478c6a94c3123c67c4575891e15d2528c48f164115862478560941b123c50647d7891e1f5a1ccc48f0731292e2478e109427123c5094a3f891e2c920f6c48f03d91b8e24786e2947b123c72a42f7891e0bda3c0c48f0f01288e2478ec6943b123c6714a15891e3b0a505c48f1c2527c62478a1493c7123c51149e1891e33624efc48f1b7507c624781f09393123c64e49c3891e35724dfc48f147913d624784f48ae7123c2b949bd891e348a22cc48f08b11e5e24787968f43123c3d04829891e20a240ec48f10391ef624787bc8f73123c3dc47b5891e1ed204fc48f013d1ece24787b2902f123c40b47a3891e1e8a4ddc4b70b3126be655894e93570dfc49049898dfe1c2c08a498797220d3464288aa92d739dc65f496386fe25224aac37f1199252e1c0894e83f307e44e24939897e112a2abc557032520de18b83dc906b163c3efc48f106e20d44058829082e1f7a3f4c4bf042202b2247c48f0fd10be626e82f89263130c4964895883a225248ac5bf01aa16f247bc4bd0db9235e228844f08fe005245ac03d0ecd123e24789bb19962452450c5bd0b320714108889181660c1c28486da904314dc1078598833b1cac0ce47d78e522942229c72108a51f3e3958c8a801f0f3400747a783622982049c0930fad116e1e6845a8b1306c42c4473581263772246c7250919022e024808a836f1c940db472386de24e2021c36f008507e61b581f88c77080469c46338c363392302c63319c1172e3918cb8890f18f424345c786de224209bc52f026d17163928a3e8b870dac4aa45a986d2287201ec49300790e8629a83a08a7316a429c45418b52150229dc5a90a75084e2d482128a7f16a429f44c78b52131a265c5a9099513162d484c48b4b16a42d245a38b52168a056c5c3015917062e380ac8b7f171405645bd8b8202b22ccc5cb0159083610680ac8423084405641f783ee02b20fdc1fb015907f60fe80ac8b231644056420f841e02b2292c525015914b629680ac8a5714ac05645378a6e02b22cbc5bd015912e625c80ac8987130c05645958b7e02b225fc4bf015912f625e80ac8b271664056456d8b2a02b2299c593015914c62cb80ac896f12dc05644b3896602b2101c2030159125629980ac8413082405644938a6202b2248c443163d123e24a848f0c463a6435e403d8e121d443a9803c84bb0f9c20e81708127097432c88a101250976049862f1b0a19843b489be81271244056825d11ee10943e789bb076a124c4e180ab141615b449689630126107c2ed81b30e0e096430280b281271cd4049896b116915b6055863b1e9a1e3a249c0230925124612e88f7004616a4410876f0f4e12444dd83171542301c69f44918922123c31788a10cb22f4c696842f0e721dac38a856c914318bc6c24821938620844d58e290fd12086248848f0c5230a212ec4250922123c31a8987116a10cc217805504ba15b61ff89aa892734b43a3894a84bb008c1fc8493092222844e1856d015a14cc410825d0a1e14544df86f1023a0cf41c580f114c6258a2b6c023092612442b689af0a1e133449889bf0e2a124c24785b31a7e066c46b85029263124424980230ada26bc28786ed091e16cc3af85e08adb124c2478529126226fc2d9856d09fa235e08988d6926314a438a8e149143124c248848f00462f4c12e80ad1a5a16cc69f86e90336143c46b8cf1135d097638a8493092214cc45089af04ba13ea410c7cf135e13741f385971326047409e893114ee0e5441089bb1a9a0b741788963041e0f82410c5971041261e31a8d9292d700cc4d547cf8b9e1f3a48ac91506fe252a3e7c0230c221f3a3f4c9bf0706252a243c317090d1f3e24884950be51e9e3d38cc3134225c438a87cf0fd21c246b78953930a1da23f4c7a7134225c45568cc28f9f1e9c66189a112e21b944a18c6306fe2f8c48647a79342) (ReplayFast.packedGroup 6 0x108c12a825c89433374059442b8e2a27f21cfc5c10b7e12f429e42fb892609b625e8598814f029c451812715ca23320cdc7f51039042624a8a2a814f019405388c700b6042447186e5025f083c60b410980b6042446d84950dca083c2df85790b8a2332084c759014e217c468805b0e3e133c4668ec90b8a2b945278b911a8634940958689043634c412781071a6d029e0538a4f1199029e192871f014e187c1228a1b0eee190c37685ef0a1d029e192885f11a2016c38f862b1422029c46d84cf159e03dc08488e5025e09b40cd894d170d09b611e85d3198a0d220cdc71f165e2a32097c7431b810426315873b0ade2e7c2b040a7942203c424a843f00cb3054472405b88560e4403283a90686016c05382011199029e032839f156d016e0158d810b0201941cf83b1075e1c7c19f83251b0e0d0c0a5842b0722054c01585510aba1d7c1d483950a7e128435988ed0e3e28442c0845508560c9401585510686052c09784e71dc60e44032839f07620ebc19f8d87071e016c4e187b303361f043f3863502120bec012827480b7029c38f858108563b8c34280651cce1a4c041826d0c1a016a250c3e105ba255c4a389e088ab135c0958510885701941d4802b12b1054e06181ed0b6904be1a1833f064a1c7c6c3802b00ca0ebc1d8839f0b02054c4b889cf17d2359c4728345040212840f084cf0a1616045fa8551072a158c2ad842b137e157c4f58455120a18d4097455f8c0a241429fc36f07bd142e3a18dc11b8d10ae21584191b8e20243a1882889430d0c0158065073e054c4b889cf17d2239410083950cae029c4f5890508ab0dbc5e8442b8ee61bcc3ae850a82a701941d4842b02a6253a215c3910e3e1604771833f064a361c015855100ca0ea42158565129d0d0e19f83250e3e361c015855100ca0ebc1d885810ad63b8c1c886850686115445c81271396128457885110a2a027c21582390dda135420985f1109e15a40d98e3915d111562b5802b0b0211542138152868701941d4853f1155066e1d783b1073e16041a181ed178a02c40cd453f98f21c7c2c0856b1dc61a140328507024e128457885110a2a109420a8239099a104c29f855e8ad71c7c01580650b02141c461812711e62bc42888515139e08e426686e90826371c34284a10be2109429f8c790abf13fc55986f503d1142e32484190a0b202c40b44a18b02049c4e58515068716041a183af07622bac3ae85eb0be2190a213cbf517fa109c2d9445591e61594461442b80ca0ebc1d8839f0b021c7c58685b5018616cc32281ed0942049c28289be86070c0c500419b8b021ecc3de8e39137e207c4088691096210642dc85cb024e07b20a9c73b00ca0ebc1d885810e3e133c2b2834316ba385c5fa80c315d5029e03285810e3e1fea015c065075200ac4768065073e0ea44a18065072a0e7c1d481530056029c455836f0335078606184cf09de31343e74035834a00d40d340a78e3e07840a9863b00ca0ebc1d8839f014e1a4c2568e990d850e66379812b1425078603283a9128d066e4768943106e255a061c0c30b6900ae315802a80b708e41a28e01036500ae38f85071306054c31d875900ca0ebc1d8839f0b0200ac053812f05e612b41a286c10b661b0c6b385110c8a11f426a87a11062016a053c58116be141c4c180a715d61f3c5e28df70d1238e465b80b10b6615ac0f640a78b022d7c283898303aa07b4713405b8b6616e40f0857680571c7c2c0806506862d7c0a9863b0eb20ebc1d8839f0106270c3d9809f104a207c427802b069a09c4137812b00b62bac3e78e1b178a1ba46e3869508aa2c74258819a80b716045af809f109e141c4c1805b0f32029c28786e90dda371c10e864d0d29029e2c08b5f0a0e260c285842b0b6616e40f6855f0ad6292c4148dc114c500ae03283af0762160438f8b5f0106027c42785071306054c31d8759068a359c28885150dd2135c26a8dc715d61a5422a802a810716043498e32805701941d783b1073e16041cc82750d26270c3d989f1104a1f9c17d8b1d0106029c0158427033716cc0cd85b8963b07b42bb85b482a71604093871f0a2a104c0328343069a08e431d85110dd2371c34281b30c1a0ebc1d88b5f1396027c4278aeb09aa1bb4283898315d2389c58e815314212ba630686950c8a178231dc0650b021c7c31d81270686144428a834d0dd217c46e3463b80ca160438f863b0ff7091430f875d0c860d0e37883430a21190e321834c8ebb160437687fb0a1d190e3ae86428ff71b9c2f78dc68caf01942c086568c7701941d4839f072a160431d86578286185c1a281ca8c7723b4455894312ae0c5c32b86a71199129603d853502fd11de08684e10022085431d85030a6a2c9a032c7fb0b02141c38f8741130627d455d877f15d204b409586e90e8a1d0c34283490a1e08e416284130be206cc252860d0b662c7c3d9809f0f9e292c3d487dd08ee10d41cc8065000a093a58fc5810e3e2aec3a287410a0e260c3bf874313ea04b45748349058a1ba428785f1094a16cc2dc82390d0a104c0d9860d1e862c7c73381e1086a11dc3d088310aee02e62768a10816f02dc05c85b88187030c2d94b1f812a1604283898315761dfc34986e90e8a1d0c28784a5083216cc404880b1052212c23e86c30d292c762538e9d1c7211dc21a412f8b02)) (q (ReplayFast.packedGroup 6 0x83449c817d08263b82037c07b0a6e2b2a021ce4b0b6900fe021806f006e250c037836d0e6e04f4544803706fe1b94486803f01c621da037c37d06da1cdc09e8a89154e2ae401f80e3148901b61548234808700dc7c7403f86720db45e684e504ae03ba01dc06f1da900de181803704fa0db421d8165044900de181804306da050c08680370b8604f439b8bcd16e2013c22980db06ba2a243888523007614b41de84670b4900de0a1836d021a27ec0398303006e036c08e813500da057401f803b08ce2164548850110a500fe01b836d02fe08040ae807300da036c09a811d0286010c181803f090e247408a822f02d223741c6891a807f00dc2e3836d04620c0c06d813502ba00fc036804300d2050c08689fb051e014422584cb08be118422e822f0a020ee405f82a505b505760368037008601a40a1836d021a27ec147807309ce0c0c00982210446075431e815d0462171c1dc8ed705b602fc23084110996112a0aec14306da04344fd828f03aa18f4181822d00e601b401b80db023a1834021815d07b60e541de824d03462a444eb41d582860db408689fb098a0a3a0b4cf07152226a2036c20f0b5100de01b814300e6139c03684870a722c52036c303045a28240a1836d021a27ec147804300a214dc1ed8395077a07541268cef15fa255a01bca0902860db408689fb051e01cc2738043060601b45038037088a14e4261805080db28241b68303135a08d201bc03700d9050e12b8a010b5101ce0a1816900e6082c430813508a6042c4a588da8417050c537830306da00ec229813913f602cc147835b165101ce0b48a6f14020c0c1b680730076114c09c89fb050a0a3a0b4c30306da087c54f89fb021b0eec533407384f21254105810d008601cc234885902d20c5c18a85f900422624543836282d3082c13c849514de28041b6828f04722a14086804300e62164233846910820db42d18287023a114c0b4891d077a1cc45668233150109e6105810d008601cc5378a0106da036c742811d13f62a7c147884110b208e4143420b808601cc034810d14de28041b68535160e3a144cd89fb153d050e021830306da183413f8279098a170c31e80690ad60d9429a8e8d0ade112c06d811d06b2172c2f5820b10b200840a188528417171c0898303008608b41058395192e17fc33281a3124917fe4ab831d8702238a0d1c71b0d16068a105c20b063917ae4b684cb08ba2ea45a143598086170c03485350896083c25f896d06b1036e1b680da8b970db41de873106ba2d0c09c84670a0115be1fc8a4d008515563a38dc686cb010c18184c50b8618f42b58279138e27341b2830300860db464b8e450cca273c48c822d129e2184634813513a23bf41ae436586da010c18184c50c7a15ac1078365026a218411685548ad708bc1d085558aaa2732280c731077a24741b68be507c6168c10744c5808607e402844b989aa144a24dc37f12a1043609a810d08a5036e53d80da88a70db453d8a0102e910ee181836d04ee01d44b6835c86cb01ec29b817c86070c0c2d443638876214a181c3030e450d661b683e31d0a27ea143c4150c3a1c6c6d6428586b60f6a118ca0106da171c51b8178844b01d450341438b02050a0eac9d713b633b44a84169809e3a1c086811590b221042298852812f255c1bf8a5680870db443c82a304b60d940218097050e1c8c03780750bfe25b438786fd0e220ce419b87a508d2119c22e811d027204f40af81691f0a132405984ff10f6218408a85a7152202b204bc36506da025c03a82850e0a17fa04bc1d5014a1c0430683650086096c151836d06b2291c5e68395077a025c116842304621a14357864f0ca60d8c73f80230e02183411281a31d710d8e43c8225004614040d1c77b166a1d1c745409784b60db41ac8bcd148e0ef41518363026a0e540ea820b014a1c043068365008621e401f849b007600dc117806d02fe127c04b86850d5e118423584c5166e12540d184b90d7a008c28086650ef61d1c48545019352274465d8924897326944eb89cd1cf2238a04bc20b06da05fc1b2804304b60a8c43c883f0d62173437c80a109721a0426284950ec6008c380860d0296089449989ef012e273c4ac8747099e0c9c37944b98e1a1be425c85030a71126e23483f70d5e1ac21acc1d50416028c1b6871106720cdc1ac813d0f4a05d41de803b0d96119c4464359866e0ce438781d5041602941b2804304b60a8c1b686b109360ef41ac86af02ea00ec234449b83aa082c1b2831d86da0f6a0eac36505460db42ff896d0e1e1bf43888339066e1e9401f8139027a02cc43d81d507b508961b2804310f208920eac13d023a1c043068365008621e4107820102ba28242808225004607940ea8ca511cd075618e888711b626740ea89c6863b2a4446e8b63133d08964d2802306da0a8c12d836512ae0c744eb849b148e17fc1b18395077a01d409a89ed050e1d1c677877b0d0a0c9c35885cd044a1bcc1fb84cf0076273424a85c68937255c1b2825b06da0ce419b802100de0a1c11789aa863b096c1b68bcd027a2dc42b5833714f6126c4e68021063a18542968b6311c515ae5e6813d09363e522b0c5431419157e23c8475085d07ee10681fb0165138627083f48aa300cc27389fd0ed914fe25f80b28a23083425f80ac8a17138420683f484ab) (ReplayFast.packedGroup 6 0x17cc6e387790ef6104c4eb8579072a1cdc28c8b711686111c6308020827f1c842e7829d1a521d1c3458d251c5e14e46e380c5082e202c54140cd8a7e1c8425783690dbe0c5c2d489e707ba0e541dc83bb12da035409f860d026623343a3877d019a1dea29fc3690dbe14fc4f388e68aab0fe4748453f86d21b7c5a745178a2e16ea29cc57d1c09145e2a285b883d7076c0f587b4855b0ab464b450b8ab613ba280c90511fa22944638cf111f5139627784d309a2283226dc2c715f504862928120898b1ffc4024485925e00dc47a4303935e00b41818485155912ce1bf88ec893b0bb457b44878e2a1c243a88753140a140a242c7510ea615c21a1c8c5068622ea181c9af060600b221dc68b0aa90c0e38a8aad0ed21c2432c8677130a03c41bf89570c4631ba143c2eb14d50a161bf895683ab1c543b48cf5155904d63a3842880ef0dfc016c02d1226075403b8287123101de03b88a7005a07546888aa5121a04d448c8b2f1225085608184f2841b03cc5dc85e10ad2284a016c1d5041a2424016891b042a2464181828500b62a94486876f0ed2196421d89211952121460f88a6890b14dc10785bf0b32169c24f81d11ac61b0a21dc02d12360834484828500b62a944868215123212f403b8821114d0c0e016891b041a2424142805b154a2434192860d0c4618ac308892111d212f418b889107c20f941ca836f1716229a142c303050a2a944868925042a24643b6820d12120c94016891b0ece1bd465088a70a6e083c2cc843b09660efc6958a5c86070a14552890d124a14cc3b48ca9097a082a142caa5121a249410a89190eda00b448d820d12120c9479686f517d2232465088a70ed219641428ca9192e180a142caa5121a0a143278a5d06062d2a142c7890f160f042d1421f8af6067210ac02d12360834484817d00b608520bec715116905864f8834c805b00b429389190a5e01dc453402d83aa00b468840718e0e1d9a016caa5121a08344848487005a1da46548161072a01c4453890b04020ea41f089250d92352a0b0c161023a12720b0c02d154a24343b48ca9090a05844538af509c60834484832502fa176450d88e882c3246403bc103043d00b601688a700e308344848485183e2462016c02d154a24341008303169605dc03b807116f500b6552890d090e047401681611696297424e8769072a0834484864f1a960a14492449d841a29dc484402d954a2434100802d060605fa243c20d12121c2437f87390eda242c1d4816e890b075455687150ea21d4c5588a5c88c314ac2988aa90fd224b2091c1d90762048a229c537041e05fa225c3f9023110ee56a85bf0b32164c29f439d8d66295c31e86d4846b1e6411a436589ba0f9c0b7436389ba149427f43598c963702198ce030f9d0a5e6228a10837f36cc1ce834a83730c945788a7f03721ed43f082970f3106de0f58c4e8247048c0db8585037d0c8e01989fc83c31c2401e880c81bb27542d885af03c213c406e8130826b044c198832306de23a409a84fd15a60fe431585e70cb21d7c73f8922826b0c8c1b788e90662044c100813509fa2acc569891307f210242068a4d06b205dc03b8b7a86b304743158913041a242457885e7047219640d28e7f0292248c12e897504ce2482191c20102260cc409a84fd122610342048b6516f505d61918174866314d409a8912860703c410f417d84020834484836f00f605f4297891b00b624946fa88d885b71af415f82f6859307642bf42a58fb61e8a143c2871215046616286290232336c21a842f00be17c464d4287826a229c10689090e3e0cb438a8629084a243c4338e29124a0ea45c88ae5149e17145c582c5123613740908525142203c40a7850307f210d408c8cda850b0ea4485427f872a1e3209ac1d5026a08567148924826b04d410a891b041a242401584950e2a2ab43b487090ea2121427d4135842a246c212820d12121acc0ea871517de24940158495026a09f662c8768842b14a42128215124609f427e8717072223245ac88b6842b14a426e82151a2109f60898c0c84f30094138425586623d92062c6bf018a1af211ac9c31391087e1068a111211083610f820d0c420dac453810306d223a43158c6f18a219643af8234849b18d46a9423193a62f82039c4cf0a6e029403b8073143205fa115c20f0a6e0f7c1f2896d01ae1662106c22b04621884485896d040a0832118c62104560eec1de892512161d1c38c896d016a0e5410f890f10ce08c41f285a905ba0c1c47489210c621df43bd8d251a5215f44f085170cb208d63b489228463188411583bd124a242c3a3871912da0e541f280d70efa15e42e040d381a60f72115cd110c42087c11588a7020608c41ae811d02aa074c1ef42318c420f741ef82c9138108ae310820107bd087e48c890b1afa087c55640e384b60d5c071422588f211d421a422389261494110c64115c5031606282f6843f1d443a98a5d0e12242c19386f7067a03c44a9420d87022322105c88315aa17020eacd7d1215068e11c8c9104b505a628584fc82cb15e42c08493097a16f20aec35704a9050e2be874504563c84061889903d904d63a984df0939045626785810c010396072812709b503be2b685c081c70da41dd896d13f62f1a037c63d00dd036e29985c0817f21d40558267083e07a2039c0b313a6))) (q (q (ReplayFast.packedGroup 6 0xe5e1968a1b072a1c7c122834d1722311c239868504d20e0c1cb843d070210e221ec395115a0d0c4b881270e9e2aa44b44439887a1e3c298843908f62aac461447b841238a442e443d93de239c3b68209155a21721cbc383048a0cb450d83951722311c2398685087a083c1cb89ef15de0f8423d89ec872f11cc3428c47065a286c1c1843d041e0e543c7837f0b260e5c016443d872a0d0c4b8874f0f1e1e2c29986f50ec60dfc57944399146049c46e442989a227543e4881c872f268c1f04343872e2b1213cc27901790bb64b38a9912e5033e06785b8856f080478b409b813e026a12ac27904aa1efa030c4a70baa129c79d82f300c21b0a0b7c2b7155a0dfc01681d501b60bb446088a90e4a0ea43a3877b0d121a146948d250b8a31f445c876f0686216c4578a7714fe047411c816f0e1a13340f48d41083a29b45cc88b282df17142bc83a90e8e31f40b786a90a810bb60ea88a907521d1c06d876f06860adc33c87650df605bc2e2857901b615040ea88a907521d1c3b783430e4a2b943bd811d0d0a10f435485231b7a10e452088a4856f32b415b8b0911810ade15b802d03aa22a4455874f118a0ea4656846f160a036c42d88af0cca188c6928d29137229cc17689e0856f075445488ab0e9e23141d48cad0ea21ce438486f70e0e036c33e8ccb118210a445283090686188c56b88a3011a0adc5518b3902de3b2450886a103d203c445985410826140c2538efe885317c421488b28be3036c3a781d511520d0c3a788c51156075458287390e0e22a41d48dbd083a169e5c8877b047222f2214c74f118a22ac0ea87390e0e22a42d38dbd0851169e21286b304d219020eacad1115a169c0ea45cb85d637f22b0c1071b3d0a4e3d580670f6a1a0c5d641d59156075445c82931182008c06d86191a1a2b44456875910b60c9c1c0833d159e03dc5fc8a5109de100c2b088c5123e15e42da81d310b915862778747028613d2149c1d50526229431588b910b622bc3b486590ce219dc2f385e11b0631bc24b84050806174407b856086333a6464b429395a222b40ea88b901b60da418b89e71146159c36f83dd12da0c6414988b283ab139c18181d5199623020eac5cb03aa22ac30c8327067a03c424385f083ab22ac193833d01e207522f8c715119e2ffc73f431986321d6a2eacc9b0f7a383c40e45cb95a222b42d3c8ab13ce0e04451457f92da0f72230c32d0de5036e2d388c110b622bc2e58715117215fc45480db118a11842ea88bb0ed219642ecc3250c462b3c0118d0d14a6325c2f085d31519039e09580e68bab1184459852b01b6231456888ad15ae228c10485bf0af2171445544618b961c5459788b881b72b4445683250b4e23042e586230e2a22e437d86f70dea008c2ec87890f1a0b641ca8ad50696047406d88bb08c2148c459841307fe10bc24f85c081b72b4445685cb0dea1bdc2ec878d11560dfc016878905b22b5449687150a0e175406d89150bd712fc29e45d9864a172c38a88b9159e169c460885b115e15e42998531117617642ea802c8bb3188c3328edd197617842e9819c8bab3c043b4867d092d15fe5b785cb0e2a12bc2bf8759041221722e5c7690ece32b445580778cfa01da2e3c7151621170e25e82671121169e6658be7005915fe56b88a28ae314c41e4456f84ce18fa2b5c6710cee25aa28cc3a5048e29fa26ac6c3057e1af2112c71b0fd9072e30d868b094e12b42518539044a072c3bf877904861b9c3748743149617cc414807f1bc9089630d868b094e12b425185810b0a278c2ea8cc91bbe18ca030c41b193620240308225105112ae207869a88ff12f441044478eca1bd430544178a6e16fa200c01f002a00741f9436388460fda188c7291cad08a654f8228854319a435f42898e363d5210cc62f17b101fe2c1807e842712b41a88f088363198c32d8719161e1adc79a82f31c4e1dfc0d88a6283831574798873e834715a433340e98a4a13746368d150dea1cdc5d4857906c60be44c9847f01d202b20a0cf2101861ed209fc9ad00590486188802c8233018c3128c5b095610d203cc0c31e42208a018c2a1053e0b3c0bd40219a420084465803111ce01e4451874f065a2ab408c407986de0dfc01683091766223c1f240318062008446580a711ba0ea4196871f0b8a33b452785790d0a01e44518349047218240668119955e236a066c4dd024101e610780518a5a16fa018c02111960ea40538747065a1c7c13480311d922b9453f85c51a523494527837f0afa1a240c3837b043229545c94031814e23741d48747065a1c7c468885f18fa048c57283490b8a293c08f82390d0a1a2430488d502320ffc20083fd12f9008601b88a306d20dfc01683090dbe12bc473874700a20f6c03c8021006101e61b4803704b60a8c407835d16860ce40e08855042608bc63f40518c460e544b680b5162d00c675e868b1c5e345411c8dc7082615e4144803111ba3bc411688548043033402884250c1a0c9c257853f0e421d1c63d8369079a09a42e7837f1a8600b42668309027e238c0d186910042275c2c08abb09aa0e541ed81d303ea081405885b916fe298408e89ca80430c241b48737082e0e541dc83bb12da1df432880790af20fec21e81410041105e39b830906d20f6c5a187711382008412b8a5e8347173c30687210346) (ReplayFast.packedGroup 6 0x2ab453c863586b21da2319c3b101890b4615986bf05760af453f426b86da3a6a0c8c7191a4904de26e819080cb0d5c03d815d026e266a010c02100c9087e6d989f08427087c50640a785ca388c168407787f21cca010c6e5119a01dc37b86f5014e231c0108632814f0c9c567837f0046234442f8aaf067a228c07b82130f3a029c13588e715ca1894465426b98d209ac46542138c56349c2258747119631a447340a780460c9c315833d17f2168407b8aaf159e0dfc468885f0426029c6828af88427228c31588e7042631a459f88ca8b431d244c0421391a2217c303821284d709ac34f885f06960e544ef878d016a15e42d086348427234442f87e51b12084a303c6e70e962c2c2f1444b9a4e08f41bc8f5c8427228c13588e70d3e2804468885f0f3a212c3d18699016a24b422586070f1a238c2bc82130b25029e0118b3f0c560c9c19e8bf901ee2abc567837f11a2217c3a38d43014e2b9469385d10fca1e7c6c48de880ef23343b38a7900ee1da2135c26b0dc918ee124821c8af715ec6a840739d0a01cc05946359ace2372135c8cd1a4209ac319c8e3119a0dfc23b44598cde1164422426b84d6231c01088cc8c4b0dac09f8a0107720bfc1ee426b9d3232620e5c6110e361a2c75e81cb0a72090c7848adb05e609ac32d866314160f144df462185b207ea163c33d1076179a04fc023113218844dc857d0a720b1c0a080c3013e1e6451f884f0372092434a4621902e262c011889910520504628897c8c3f0e3c1c1800f040222aa30ec9b90afa3c8451f409b86a2026a30dc04b19a914f62cc85c10b2214f230cc44314850be6292859105f216fc37a8ad5145a185602785ec8c170c947c0460583aa230a114c229051d180e42d886b10e600dc43146018056240a272c32d1b663592154c1e7138505a668685e716c2178c3318a510ba6139204ec3eb013904660b484fe80770ffc08c402d807600b2018c2a900610c0e1548302891f123c0164301860200b2185c30b005917fe7b3802c85c30b84016400f801e00b22f9c881005917c63ea802c802f005c01643fb87f600b22f7c9b100591756467802c805f00bc01645b78fa600b22a6cc81005915065b6802c89d32ecc01644b1932e00b223dc9a3005911de665802c88b7328c0164313862600b2225c965005910f65e0802c88632b0c0164087810e00b214dc29b00590a6614c802c855f0abc01642ff85fe00b217ec2fd00590fae33a802c874f0aa43404089811200b2184c309005902461548090863f0aa418f429f85520a7a1cbca1700590236046802c86b319f401642b5856a00b215cc2b900590c76339802c862319ec016430f8cf200b2117c22f005908b6116802c861b0c3401642ed861e00b204bc2d9046500ae4ab831d069a0f34188802b0412025c1f2402b92ae0bb4460835913da310c4f587191a52279c49e8a4f0b8a00ac4eb8b91131a225c50880f10206273438a84dd174e140c22589a486b30c4417688c106b22734019896f050a27a21acc9571c520d62188c34d05da230418889cd06d2307c49e431189ce0c441818715055237b413e4359870627aa176c2ed06de0d36747896e85db0bb4747896f006e31e449e4311988627aa176ce8f12de080458183df034a07244fd42cb871e116c01642b3858a0b1c53f41bb837a06ea13cc32500462cb41228279142109ce159802c84cb0f9c09b841d00f60d5c0ae8b071335095601f88ec832f24a401f88ee830b12b436080c10b6d037e268857d0e8a1c643bc868f0a9a22640a08d090a16030c2da87a30f9600a40cb80df0f3a35040c241518e86206205dc32d08e6091430f871f067e311c59f8a1b1b0e0e541d3839702a2052c12a83810176099418882cb06b208041bf802d086215942ad856304e628844f54273848a0fac1968a1b074e0cfc6c3834d17222cfc34382ed085226fc2dc82730c0a20d2218c3a7072a1a145d08152862311cc342843c85970e5c0a882550702099438f861f048a0fac196833f1b0e0d641a18431143e0b2c18885290f0510c60898245040214d457f435987062392188c78306220d0e1c189ce86231cbc122832d09ba173c188426584aa0cb450d839508e61a145d0826485db1a1c65b4265865a311c38f8b3f048a2e4450d83a7072e054430f833f1b0e052c1c080bb1b0209543a7815314221c7c30f824507d60d3408e833f1b0e11cc07882ed0606259c13282a91cfe14d43dd8af285db16e42ad84e906b230d465b843084cb259c38f861f048a0fac0278961059625a429482ec84ab09145c88b4d048a2e441c189ef065a286c1a1815102961c7c30f83eb072e0e9c19f8d87069a2cfc6238473032a2bbc05d89ed0d0e095448b842906ee0992139c687048a0fac1968a1b074e0cfc6c3834d167e09cc5e28a7504dd09ce34385ef0a1a1bcc2dc874b196d095657789ed14d200b4100819502961c7c4e8871508ee1dd4429821704aa28420a8c2451722054459d82451722054454e88c482a30cb450d839508e61a140a88383087a230a05dc1ed0176030413941518e3e187c1228397065a286c1ca833f1b0e0d3459f84730d0a1e3c2bc8151048a0e9c2dc80b10a8211ec3d9881f1aa612c21f5c3eb07de17da2a0c05d06a236920a8c15104e111ee12285b90d7209ba21ec74f156a1e2a21cc4a70a2d)) (q (ReplayFast.packedGroup 6 0x255c311800b000a1c540898e7f0baa1964653804393662c8a005c7670dea1bec31a8ca7078614cc2504007808e0124578886a800b001c629800500460df41c38927064a28446c389450d9e03dc0838325004600cc00585b5018616cc0df83d114fe29dc02182970f8607ac098824b084e0672021c24704921e8c3e280dc80171b3c1e684ed08ee195c1a6400798a600143678023070e00cc0ea837d128a001c1e68477069a188c69e800b1a1a024c03388ed06da00fc6b3811d129201ec04a80f1020e03dc5288042812b342419e8b6114ca205a033cd0d00660bc413782751cce158403382930f521ebc4de87b3143a342411d8c44800f076c3678023079a0e1c2da8477069a389c2ad8095006607541be81e50c4626f440487ab000e00fc47682f10caa09d2003c1db1c4e16e42678e1b00fe10641ea86bb1d7d00161c5837d12b20f340028e5f069900163678033000a0754011800b070e001a005c04700960c8460d400786fa001400386cf00161bc419d84f080171b3c1be855106e60014019873103aa001c05384a30b5e188c4cc81b7128a15e456780b900160b9413f83d481731b3c019800503aa160c0de803f1a922b7a005c0230562115c00540a78c46008c0db8389004225142dd81d303b60f4c78486c30c8a198c2ff80a7137e1344684854b0a160cec5fd40a78e620b143468e3f15be0db40da825b11be2912005c7b5137e1e64268854b12f5001e367837300661cc40ea89450aa2156c2b185ad0b56188c00588ed007e160c00382e505ea0ac2003c00707a9002e1788d49000f0e5460940058d9e0dcc1c5837d00460f340028e5f069a249c1928d87128a1b3c1b9876f064a06ec1c486230cae2b3c003800b017206da005c3250f461ed43dc879d0f960a5c41c84d301ee156c2c7818901cd001e15980a6800b0ca4367837d079a0e1c23b834d0372086c19e89270376091c4a383290012001400580070046195c6868a5117f2100c0db86f30a9626fa0dcc3cd070e11dc1a6837d124e0e1c3b783290012002c367855106fa15e40118033037629fc57883d1079e0e6c48b81b9081e185c2eb85310bee1a1c286842902621bcc3e2854b0e9906e653f83950f261a1400480050016001c3118f091a1a12b40dc45318bae3aca190cbdb007d0c365b9899c836b1cc41b6822d066e094c1908ee9061500b618683b5005901061178040830f06d40c344759cba24d2238c47108ea179a1cfc5cf05390996022804904e1082e29885c2841314d413241ab8e162e7206fc55b01bd05ce36386c502e505160d5802081df08e41b340cd8296187c60a40bf86fe2562048c035134d01be381870d0e8e169a032c71f019901462c88050806b1b9405f809101b601bc032847708be082418187690cb203bc25e85c10ada154c183803507c2312458a84b30c5635c2077c06f0ea601943b386fb0dea082407787690122082c23b845f017e14f426186d1006a0f842a9818d031e25b41cf83cb028a0dc430a8522812301bc3a9806508ee083c23f80910a5a107c37283030ed21d9c07786590df21bd41b7816d034a154c56086cd0d8e053464c861311e903be032806f0ed20f9418386d101dd02460378065041e11dc22f85990b7e130c2a98667006b069c01a809086470c8c36740659cbe11dc05f820b00c91b96010838d08ed0bbe7a884aa841701bc0b3c75315590196032896680df3c8c0378b0912d501be105861100de082c315862911ea1b945848d1a80df01bc23b84e7060501be10586e902ce1c0433b882b003e005400e836307e618a4420888500de0bbc60f80da8e031ba40b383170416183436f86dd096e18a45d746e98c22082e791820a89eb100c20284f48dcb12f413384908dbf0c5c47b420b84161da22edc20f1809082e10582e701b50f2619283c885cf0c3c32c84aa841719dc105882b003e005400e83f107e619645ea8a0f175e12f413385370891082e24a87151a1d02fe79180bf0ed2196433b830f041614cc17384ab01b611fc5d7857197aa0c0a255cc7307932abc181420b817e082c49886de85cf19dc3a786290c2212ac5d740bf8ed239b418786771e461d3c359840f079215c42998beb003e005400e83f707e6176c05f887f0c1a346c11c82e704dd1b7e3a7878d0f1e1bd43638a388d970e044a146b9955a1e4234fc30b045e09ca34dc733126d1a0e2018a1280cb1a0c2e1401b8a5e01ec31e863707ce1074032801b11ad1a0e273832315911a067908aa08cfb0dfc1c789588b13008c0dd85891c4d080e10180208cf70c241f244db89b606f40624653822600822e1c5c3064a194c4628aaf15363ae233cc23d14223634578467590961e8c34c8c2c8ca731544f78ae70ca619ce1f587688ca72b9c62a89ef15de27b43b4865906b23c0c2a186530ce627442e18995113e284408380f71a1a360c58585e68ca7194c31589068ce731544bc89ee8ca72d4c32989728cd314bc032c3e700c9199e1c6802080eb01d40ba4657864a2b3c3118abd02d1194e4ad837f06122c0c1c0802080e714dc03d80728ca322fc2e045c396a6170a325c7990525170e4a085c315ce18944b945c398aa27bc4bc89d1118a35844ad426d8926170c136464984120082080c66518e236c46858d8302020942321c8c313b224ec4ac402192aa3054472802111b6) (ReplayFast.packedGroup 6 0xe541a5811d02f225642e28a4f044e024c02d89cf0a522762113c4950a5a04bc4e789d913d60ffc5b4850d1bc1082601b893f142203c41b7807b08a6016c4ec852f056e05fa0f7c32712b107a6292864903a318b40a241cf8dde3c120bdc17b0855073624a8715038a1c2421e41c58e2a194c3dd85ee83871d441f58e7e8333149c10481ce82f71c5c0a24173806a02fa0b7c6591931007e1058293079d005600a8401003e00741fb81e882cb0b941e040d9920a11cc49f40d386fa0dcc05940b98c7a12f452040b1850e0ccc1e140a985ca1c1c16282c108020532018c01101560b943b683c106fa0c1c1b980b309420ccc1ca83cf00620d3c23b8767083e1be40f4823914fe3caa018c01101560b943b683c106fa0c1c1b980b300620ccc79180150802007400f8363029a07a41da8262806319dc25d86d8802300c43a98ab50072134c008841d00621d4c13380350d663e043b386f900b60eda01cc769061e196401c84d3002210742098165006a07e41b481d505de2d7424d40398ed202a437d86f50dfa1be42698011083a00c413380b102f600e41f283dd0942070c16a896d079500e63a98035060e333406983df06c200e40fa40b1861e142436483e507ba070c059838d040900460188753156a004201cc03900b63d0201cc38112a10046018845f02ca134c13380a90df202e40a68509038a004401c836f04c6004c20881730ed100e6269826701521be40a68509002228041f286c90ed100460e284d304ce02a437c814d0a1202e4018816503320c5c008827b04ee2a2c501401182ca00d426982670062117c05486f9029a1da4363816f0a7602e437d81c503320c5c01185090d0a150c21286b3089a3b4401c8011039a148c2bc859d016602d406c81d303de1de42dc80b10e8629820ccc50908be099c1318371002610443b486c90d8e0f940cc844c838b134c13380a90df2053428480b90df600c422f8165006a07e43b486c90d8e05bc29d81d1044e148c0e280b302660812113c499063507461ad835501a505be2248ea108a102a66f6803080fb05bc455403189a6099c0e8807d006202a411340b98df21bd40b840a98ea219c41748864806307442698267053e147c21080a9157e100433880b9076600c4090429f83a201f42698267059e089e584801c83a3134c133829f044e0b3c0e8422784ce089c28f80b9157e007a14fc29f0846134c13382e7156a0532173c44303a10a7e3a881d19612007a03ec16509a6099c03e82e7053e0b3c0e843b7826a2542167c7510ce2111a14fc267076e12d400a84430ce202e436a82cf053e04821dbc267006a124400a86770816134436e86d31162147c0fc853b08910b9e269863703a32c2400a407d89a6099c1fa846906c60fcc1f8845d00fa0f9c2b7825d0a120b9c13183b7062e19a405981cd0a4607440e283e085cf07e444284971a3618ac173876880fb05942698267006a3e1402d8cf303f2221429d8449089e130403e4427826e109c44a416589a6059c38a82671e461da43b38a050cee1c1c38486ff0e7213ec200814d0a4e1a147c28165043513c618b84e089a7134c3b486590ae20c3a270c36f04020f92269c96308ed008601082b91d2a064a268c3b5169112861338cbc81c31d1c1bd80e10ef90fee4b7803512e1057e09c815f07f511b651485de84ff13742928293041609fc4c94455810e069a225c579023a1aa221ec4950ca613fa012c029004a076a215c65309f910a632c8af30bce0fe42e343d38bde13820e7c4dd026e225447f81cf0f760f4a213c1cf07a5103e34283be817b21cc4948325159e02f2116c22d045e21da1eac08d0571025e1e7809707850c16088810b10ed07de2df891503ee02ca0d0c30514b1065618e8300811f06540474021834200820d3c1a7004106960d2802083ef07dc01041f383e600820fac1f50041021e04380208113022401041118222008208bc1170041067e0cf8020840b0814010420184020082085c10b0041043e0878020811b0234010418d831a00820c7c18f00410f2e3b783ca87a71dbc2d240538ede014a1e8c76f0d5d0f3e3c485c287871e342e143c18f16170a1dfc78f0b850ef62c985c2873711b42e1438b8b3e170a1bec3c10b850dce1df85c2869f166c2e1434d89f2170a199c3bd0b850c863c285c285eb1a8c2e140ab8156170a178c7870b850b9620785c2858b1d5c2e142c18eaa170a149c72f0b850a1e39885c284ff149c51842478666112a0a0c899028108ee37686e283e333fc0f840f58e5603d2119c29d13c508ae3a0858a84371c643bc41ff8e4a261a0f5c631112501c637c807083c31c9c2f441db8c5e2e3a0dfc3e9152506ee31382868373189c2e541b787da10a20dac4d10a15062638a81e082d70dac11541638242255a098c02b0d59044e151886c821b1cac22a41098a6e1442073c36b0219037638a8108817319c40b540a780560d3a026c0cb0099028e38186f50b2e3762033c2c1196500ce29985c280171c542ea400598a6002c58c86cf0066001406d400b98a60e240108387001607fc04380a3014a052c1e68673087a069c088810b0226155c5be8eaf000a00d44fe85c30ece1bd42df87890f1a05b40b182330fee0f1a005c14b18a60df41c3800b0b8610ac6fd400b98a60df41c48021070e19cc1c58c1908ee)))) (q (q (q (ReplayFast.packedGroup 6 0x3ac3b68aad07b203d41728071029a0e6c01a87690b8231041d3410b81d6013401d876d01a6082c19082f1155a00d43b386f9089a088407a89351e0e24ba07ac03501ea3b744e640f5806a3b7409840eb809a0f641b980d30266042a053c623014d00ee026803b01d60ccc1b4814704f60c5c4fd83bd077e103405840eb809a00ec07580f503ee0e340a441f781ea013401d81dd861207da07ac04d007603d417380d281eb013401d80eb127e03d40998148821b188c086417b85260b520a4c0bf01f10436174802a81f30c2417f40f5809a0e54075803b064a0dbc461871f171627641a58aaf021903ae01d80f5005603ac0268317081d03d6075803b009a03e431182ff05ba0c244fd83bd077e1a1415040eb81f20e3c026803b06fa034c1b980f5042203ac26185c081d7021c4fd8455028a03ac0c9846b0cfe0e5a07ac0f501f30e1435340f5809a034c108838f01b3021c22a88bf028902be1ef83dd03fa204a01dc03b029202fa01dc149009a00ec05780b1058a0b044ac8889064e0e043248b5506a902be026803b06660ef423d81f6807705ec0a489050c56052c026893f0e3e03e40ee83bf0d0a0364172834d07862b543838c2712b20b7423d832d035a2cfc6bb85bf06c21c7c0a4890502f60b944c8889b13d600ec093831b047208f4057841302e21904212849301ea273a01dc9d90a5614944d3803b139d077638f862b13220e540698959016a0cb45c589d913920d2c79b810d823a09fc4e740f9927e1c7c4828991029615e41de820b08f6276409389f5021a0e5417f8c2703ba074c4ac80f904bd0ba63068611062905261c78bdf02f601340a48441009a0ba4199840e85d3052c02682e906020efc1e38ad50882309a1e3c68505ea0d34239893c8603052c1de803308f6309c56a8595078e24f417a8301032a0c4467943c7877a11ec5c182fe85d30134069821106fa11ec0a58c24829318ac026866102920ccc20081f782660bfa0a4c17b0c560e441c1828d0292253a0bdc04d078e0ba41c783c7009a05ec0fb82e9887a0b3e167893e82f723ac452828706660dac107817a83ef0f1c0fb88a9009a0ccc174840f87220bfe32483e085d318ac16e847b02420ef446083bf0cc2337a0fbc391009a083c20782e907c20dac23d82ff02923e041de89350cc2104429b81f6881f0ccc61843c7878e02fc1c783c7878e10f4099840e889f0b94160839b0781103e482804d041e103c1f082e908f60ef41df868508e60b941cd83c3058a16fc2e0888902da120c0a243c787220f1a226c4bf10410f1e026833f02920f1c5ef440f8c920df4069837308f6042c1f243c78c920f1c20783e108830e0c0b1440f8c920cfc1be80d306e611ec1f283710217021c0a28455021605b45be81f6878f18ac3248661078e0f84200c2dd08f61afc1de840e878f19241e6837d08f60c4c7bf417b84f611ec1de81390f2a02c20a4c04d0c9205241b8801708020f920a4c04d0c921254329817b085616640d2844102910e261bf86a6815f144c28a854909ae02ba0fdc0ab076a1b6a026c005009901ce0fd803f06da01ca135c20302f5013656489a112e225e44d0897107121e4402688ad020600d401586231ab501364d08971071204cc01a876d040624443b486fd0dea1bec57983eb0066156404b83cf078616fc2e081c9069a14dc02683c7028a096c135429180460c945c5831b024e0e5411c83bf199e0a42224c71d0e3e065a211c0ab0be10e26211838911dd111e1f58d1a8887193434b442388860e261c484228887108c1c889710eda1ae408289f2803f1db4105801f0b7e18841e1442395c20014211443d81b6230a211c62b084622b46c0876d0ed22ab432c8d710f21108e4da89a1000a080c4b8876d0ed22ab432c8af30f2200cc2df8bd50a6e2582210c3ff0c5211b4279441197aa24ba0a4c5bf02ee082c0a4422b84ce12840d5cf270455051e1998369006e0a1c0fe8ad504ae29ec1af81ab067202c41058146881b1c2c16085f9101d01d61ca807501a5102e1ef840186fa11ea0bfc0f1034905e6184836907b503b624a8653085605ec0bf8179034a11040768b7d015905ee24a865302f50f5638a84dd174a109c08b87530dae119a071c39519da038a153c35907a9004e00982a70d3d0206175808087eb0804271834f07860e5466680d314ee11ec043811d07ca05140b6851c80a3083c02843e38716154c23d8455076f034c1f0415380b60f345ba84e501e2054c0a28579010e034c1e140bb817604d429b85bf0af2171401941358c82107c09a814d00661a145d885c0876700cc0584161829e05821b1c73b0aba15f403c43618d0a11cc055435b816608141f04355811a05120b0c05d147a05820f8c1f10f360552033c06701c10c6e38f8c86862b02ac36d8f27098608aa0acc46502b104fe09f81f5040a11ec2bf42ef840a02ca174c3dd07be0bfc56a42e7842237ca15bc31501a501e644c8078848b0ccc14383c084570b9405580d301520ada09bc127023a26441a28245045620244ec813708363cec4d342d584160f0a0dcc117081a25da080c10103710b3e77d80bf053d0ade05583c0853f080413b427b86660f8a13bc36b027d044604481110289098e26e8992844f3bec1008227017e12c2113c0230412269c01b893f142203c4192836f1136) (ReplayFast.packedGroup 6 0xf8c04b4147810211da09ec3e307160bba035c34f107a01aa09dc0ab120a269c18b822a826302ac0fa8205060e06aa040c0810cf904ae1c784f1120902061c68080820323ec01b8934810304340158031014e1db40118013155a04ac4bf8131027619940808a5b18e631bc4028b2d005203dc6ba8080827723046ba89cc826304340158031014e180433285e10dde0dfc1818aaf115504ae015810d0062029c009814b020a12cc095866502020cfc1928a11100a001c56780f703ca0202095c02b021a00c4142412981a607d41ef412587ba0f9410280d2821b0c6433e410b81260c0a084c65309490416100836f07be0adc27040eb95ba08a2015c02b01d62b2207ac253066e3ba41d140eb870e00aa06ac0d512c101c638a8b2312ee3404281402b800a00aa035c2e509c60d3c20e852280870ffc0da8dc50ac61082020c18d034900ae6c08043008211dc01540419b0201c41a9804080bf188c1ff84a7036a076c217805f0836326c4058a8309a9010600988731b02010c13488ad00d624a40cb8287099e2fa4049896100f601dc4a180eb0c460102075c36d060a057c5444041864e2b3c13484490b9e1bcc2d0836d12ba21cc1bc80cf0c0e085c10e8a4d04720fe446f887701120102067c0f7067901de1b6825b11be08b4103406b9d3e31e403588ad04d221cc224809312c201ec4a185cf0c460c94567895d10e602f403b84cf0b421bcc1bb834b0256181a03bc6230b9e27e44b088ad12ba21cc4b4852f00ee074c0bb811d06960ddc3d386f3095a030467b823a817b173c1928249043a0dd41a44077922e173c4fc823b0b421bcc3a583770fbe28341a58129196e033a035c873115a024c4b0806b0ace2fa408284f700ee25a2035c87312ba22b41928acf012625841ab82e500f601ac0788305042e057442382e112d21a1416e819d16ea16ac784408588063712035c8ad128609a4439895d0c4611241928acf012625841ab807b00d6074c05e80eb05160b7418581ad010a25a426785a101ea0acc28c86c10b5e067207ac62303da12b478486c30d0a1a6433181b31092104c5e2882881d709a4439895d0c4622b42248325159e024c4b0822f142234345fc866901ee29444b484e514a6084c6a085190e9607b465b89bd0182345c78440bd83a609a4439895d0c4622b42248325159e024c4b08239105a2bc41a4852f035e0e941bb896903da133c09584ad018216846a086c30cc6084a035c26910e6257431188ad08920c94567809312c2245c03580bd045e2844686866901ee29444b484e50b7615ec1098519196d01ae456826910e61124192809312c201ec16e830b035a07cc035834b15e20e941bb808512d2133c5ed8d4102490216297813a80d722b4224891710e625741928acf0126258408e81770a5e25a4267857b02561684109881d0a321ec43d787bd196e021403580c6817b09a4224891706ae01ec1928acf0d6621cc153828b04722bc41a4811d06ee02f44b484cf0af60e6205ec52f083a114405e817681b7083463740d785b61b0a06ac01b12d1010e0218ae0815f0d6422340439b02010c0578d75060502be6c080af0197001423b896e80e301c43c840af800a36043b680af01931c543b5865915e6030e31581a8815f004c021887312ba02bc3c840bd81aa132a057c62b18a2040c68685630129010e0028133008501c638a8910809b0414576404395923604009862b115a1db402687910e2a194c3b5865900862bca026c04d128621cc315856100460c9c19e8bf90b4203dc4ae88ad00e2294427785dd0de6181c1bc8f5d047e024c201874b102e202c20c881d0f920cfc4b080bd0df61a944b480af17b502f63b688ad145e01c2057cdb31c6101c6315856110e6024c4b0802312ba1d6464b8d830bce1784637840309da13ac37385d101ee3114506800d10121f443f9841907262f144b4813d0a5e107428d85790a9e060c2da80c3177d01363ac804d0c5615844398929142203dc5288bf909de0c94011895d0bba1bcc3238943048e181a026c62b0ac221cc4948a1101ee29445fc84ef08060c9404980bd12c2008c4ae8d830bc20a5c006879d0b9a17443e187f3042634d41c9896904720904272825d0cea099c4b7403b80c6300c126403386be3b6c1ae401f869a0592009c0130076013400f876d015e2ad41e0401f809a034c108801307ca035c064801f009a0e34176401f828a19440d34013802600ec026801f00660e243b686490ece0f8437a89fb077a0f0a019c04d003e00ec009836f01b60f5c01a802b0cca043425540138076013400f836f0eda2ab4019820b02f60df4069837307b21da42e083eb0196004c09984551a260512019c1dd0eda2ab41b780db06d2034c1ec80eb0d4e01c41ca80330ed20d641f5848f12763e12075c0d900e324542f585c0803f007c01d804d0eda0ecc12280b1077a01c4075838d00e103ae01a86490ed2193c1d38489028a2e140d34071809a0ccc03881330c91007e1b8803b003e0134107807101d600d43b682e501ea3b7449e40f5806a03d476e8e7f02de1802075c03b003e1db41e0804d003e00ec01a820f00e20f84166831f01ae0324099814502da1662038c03b0eda01341f0847b077a2ad41e1401f86e200ec03882930a5a007a038c0eb1e560134069810b0212107c01d80350c82)) (q (ReplayFast.packedGroup 6 0xc644b8403b800217442e98a1312fa1e74340853880570eb43d140218aa6069200bc1d903ce16c406b40138f721eda000c0a90042005c040802b002600ec02180a700820a341c180b10cc225d46578d0d01661cfc2b4804b00022ccc0df40b18086255a020c0430c020e0c43780b28077004c00b8021010200ac01d86230cc230fc39f80410bce31bc4ba8d0d016603fc2b481bf00920932020c01700560e0c05b8013002e00840158081007602c402040b38cc21cfc31180ab98de03fc06d40418cc21cfc3118ac713ca036a01dc14b008209a4315837107060a3405581d303ea0814059895706660a1c17a894f077e091438582c5058200ec2d18ca7167a2522055c16306660f82020c601070602ac0e981f5040a0f6405982f5077e15e42dc849f008202de1b488ec808308140fa80b305ea048436c8311032a0f641df814b1f020dc4653804103420d3c034894905222542055c12107c20ccc06980ab124d02c64318369000d01061da81308043005c040802b00420e441c180411155010e09081248043005c5ee80170722005c021862b0026008461f8661195e25d47228d0d03ca178439f85690dde20a440b833d1092200401484070432129c17186990d7900860218013002e18ac015836b01023e04305833d0706001c10080210316179c5dc80290aca01d40b18c108043005c021833d01e20e0c040802b04d21964010816307c10086040802b01a60dcc1eb8021010e11ac1cb40978c56025a054c391002d010e00b8391010200ac021801717ba005c015836f17bd010e020812506122292020c1250402102a00fcc730bc21b846c38a12802f010c4bc8efb008625e401180810056004c02088c3002e2a5c05b81ef13ca0cf406380f1127e0ccc143844f0162093458782dd05760f8405481f5040a00ec059870b003d02c649f8333089e03c431584e7134e04a477680b113d634340a3813b0ba6360c2f1866307f206fc20384fd0ffa149c40389d9083212e209dc62b1322226c3cc879d0fb204ec12887b504de06b416e835a828f0a1c130834d003e1c1c3508ad2827726441718db10d821afc24f86591506150c5028889011a122a094c11d029e18e4138823906ce0ce40dc88d2818f02dc49f88c3149a0fe4199828709ce031c58782dd07c2074c01d8b5b0dfa1c440788502818f230c64b8023149a11e42e78a970c56226c063812901fe0cec2038e3d0ffa08fc40d826f0bea3d7415f86b7088504a619e81570652016471e40c791862a5c44d81ef13ca0cf471e814f0ff102de4618a970c5609a419f8a1116260dc40118991024a0b7423d895904ea06b459f81608153264444d81d303ce07641aa8145034a1ed44448089031e1e6410b88d2802f00ac040804312f224141848041002604941b480b705ca02a44f5801703a607d410283d90166007c1a682590e0e0efc35885790c122e8a00bc93f002e034c055c087142203c40a240a985ca2414184813b015607ec21183b5084a120409880a9098e03641e740b7861204941b4893f064a230c01189911136139c30889e5018e005c0e98959016e27ac5268a111a1a04a405e80f30872288a094c32513ca008c64b8a4d142202f433180f31c7902de18485cf0c22230c0928369127e0c944c889e5018e005c10281f5016604a417a83bf028e269c027829113b20d3c05b85b70505051e1e6839d0cb216dc2ef82c509be0fe41e086f50a0504a608b810f033e234c14c854c80eb29fc47c8a768083010c4bc802b0102194c03a8905040204a402080d3010e0512020c65304020d5422783e11112010423d4129853e24fc315814b012f08dc13c4075840200dc1b784b100ea24fa00cc0191cb9010e09980810056004c02189cf1322226c1e68097118604a43158def155e04f6202812d864e262c7b54129920a0c240928369127e0c944e78aaf1185031e1ca87d701a502de2db82b9056a021c04680d31112005c14d81f50165025e4c8889b029608040358905053e18ac049893f134e284413c856101ee2fe452884ef012e27ac058c0ab024208aa04bc62b04f20b9419280230162025c1f0873905ba11ec3798bad035a174c2ee8e6f0c9502c61ca80d314fe29dc05a821e80d70c242704043810200ac3b6804304d201ac18c80b706e20ccc058844f003e04f40ea8d750c6a257a05bc12505da04a423d406b808600ac100802b010227cc078806a812f0f041e183e10d0a15e416e847b030a38fc0d689f080d71da40a28087055e0eda010c08100560df4069847b010e0082021c76d005602040098097063200c4053804311f6229460f88eb066602c400f8769027a02ba021c0310c020b94184853f024a008c02188b9126a1db444383cd0ed219641ac83eb05a2257c4a78daf018a1a141e083cf07b20f8a021c53f0ed219640218d711151010e3b687670df6307c3b483eb06b21964018860105ca1db41e6885b092e0b4402188b300d622ec267812d0af20f8c3e781d3016e12b47338351018d04b616883cf07861a141ca80c5025a29da082c4770c01025e01580810026041447d8023012e00c4053810510c623c40a580310c021894475832501261db43b386f504021da432c80af05a20f8c1fa88ed078623f40698153099e02d42b185a10661025e0158081028e1db408287670dea08043b483eb015e) (ReplayFast.packedGroup 6 0xa8c0bc825b14760ee41dd896d1c0e021c087814480a70064000873b0cc2188c1c18949005e22ac1c886490eb20034027892705a2014c38b84fd01e231ba029c719028a069c078810f146a07c45be812704c63da2027c64906d205e412d896d010e150406c8145015a043c0688431148900be000873b0eb2183c0748f68803300645ef80191342180409780190c022f740178b151f0100be0008719001a0e4407c864907060e545e18e5d0af216fc29289508033180401a800507f6241409780350002230c58a893f003200bc02789d914662562027c3b5001a149402982f9009e16dc30c4053896e2282027c03505f22222017c035118624fc0008719134e0c942e7802f13b2049c20a81e117161ddc28a402f89ba149402781330c9207a44dd85bf0b32028c7124019806a2c5449f800d0242000425e80d3092618f436f80b90b6e0c4418e826d0b3216f402982110b220b5c16989d900d200bc00c8451011e0a04139406d80da01fe3af8c9680db0c94000873b0e32173c3798b0d0e7a19ac1b18079102e377c07282250eee0d2a032c0651ef200b2032c02d00ca315a033c2950fd50196032802d019a1802032c9a1005b1804006802d08ee273a016c001064600b448288ef0002180418c8010805b18040008323001a00b40328b6301aa01b2032c02d001a00041918a570c0201fc0338065016203567c080a186d204fa040c00d00021d0c3a3819a80cf0034033860080ff0034000807f06de00dc49f892f002213a403d863d01d501fe000800d12e225844948197061e01ec31e836d0b020e74434828f0d0a184411c8289043500b6300833f000e024c0008323005a01b460f806480db0034033c47712e101960068001118617cc03e402d8002016c191800d00ca03541b78031005a276433489a680cb0c940008acf067e001c02d800d0646295c38c85cf00ca01b43a383811722293c1d4892b066a2b94694824900cd01b61b7833f001a295c4a4807b0c7a03ac1ee40658c22173c0008719064600344b8896112d20c3c03d863d0a5e0e7434282250bea104c11c83470515010e3b38753008302bc3b4402986de039a006c38f0019009e4ac83a900ca190a00dc35704ba182405082d907a10036006801b197601b2006c04100361acc0538665001a0bac2168d71037611c45d68a5b1cde009c53e400d80da0104006800500361acc05386651ae210f4014848512c100a600d86650d66029c6b8843d000a3cac086816b00361acc0538665005235c45b7402991de0d5c12d84e700021c640cb82070a6e01ec1b68347051e104c7708856801b006c50880f114b60fe40068303134e273c24984fc801b006c35980a70cca000438c85e10ba6284452d802905a2062c1928b2d1dba040c07b85d9001a1e7c3ee87c7049e34d2020c0410036000476e82eb0d66029c33281eb03761a3c2518e3f175a360c0c58a5b0092009c63780431e5e094407b8cfa8087006c1758e3f0092010c26240418102042402089a711ea24bc01b83031292358445940418212020400d80010cca325c020807f02160c0c48286ab13b1042e475893f126a066449b407f803619940008c970d66029c38c8581166a086c3478abb0bc21274376850f00fe2baa020c01b0cca001435980a70316178468686ef021601045578604808321ac02088a88217006c35980a70cca000452d83f90316325c0a5860301be26f4404841916ba0dfc12a869b11d5042603680438036199435980a70002062c021833f064a28440038acf01ee037c00f40818002001400d86b3014e19944b8895d10e6258404088ef05d60c0c021856101be27cc6838d8301ee2832040c01b0cca325c002897106ae020449482a304b60c0c00d80010d66029c3328b350bc2173408a825d12d1020600d86650002325c002805b010225a439983f914b503fe39289c3178503f616b83d081eb149c2fe83d481cf080408440d78d0a1ddc68e860881a7192417d40c7823e12a205fc74708c102c607e81df0ace056a037c41d07521714572806f0895006e1c6801a810b3d6408f824f198e0a92021c5630cda021200dc38f0036010c0b982848083040c4fb804081531c641928679162608d2021c37f12ae00040588043015100862138021112902c6315800512de25c443983030ed227cc2b086590ad603dc2f085e70a861a0a021c0b10002293438c8c9900860c0c4618b1b152e3264336862b0b9e0a74156826f1aee08fc71e40b186fe052c04b80b11f0207e44ab40b78472039a058cc990cb200143b489708037006c3008001136a02a600880be810300144b883c916dd006e30081730036000438c804300db0c0c05f40438c22173c2738c970cda197c14e897f0632230c020c1030129006e3008005003600d409589708037010430080010036080404080111f02241402d836f13b2010c4e7865309ba14a44ff85ed09fd010e44d8001012608244d3401b800200144b888ef076a006c494819706da141c4a18043083e3bf4089404386da0a8c1da820700f603d403687ad02721cb200dc8730002016c4b4801b02162582020c601008202047c08043006a04aa021c61102960004002805b008614041818226810308044e2404380021c643088a4d07d22fcc2e7829d192e197c3368325142203dc27682ab028618ec5064041800a))) (q (q (ReplayFast.packedGroup 6 0x257431587190322010c6c18c971a1a2b3c19e80f101ee06943f28181007e013a021c943000206443a3814b10e6257431587190cb60c9c021833d01e203dc6938bf9034a350c0c085cf009f0c9c00087470c5600342b0879d0f321f943ec837b04a20eb41a087a2803b00ac0078b6f0c560a3402b400f809e00740998649001a003c621404f803a00040158661161a18ac2f384ed18dd00760338057003a04cc324800d0ed201c432c8c5917aa013c29b85bf1422154c0bf406792b200ac02b800d003a27ac0998001053e3e043a3899111361924315871908fe269c1ff8cd101e203dc0838247034a1e7459f85e303021f8c2e8806680af00ac21e8d75005610f400c800102660c8c4c8803c803b000400c8323026600ac0f2803d087a18ac6868649001a015c3b4829f0cb20d641f58007158e360c2f38acf067a100c07880f7141a05140d28543055e00740c981c905fd015e0008019064604cc01581e5007a10f43158d0d001a1c6444d89590e8e0c9c6928acf067a03dc69387e5059e00fe57283a91a0a038201ec62b001a3cdc0818aaf19fe04b2015c03d13420034099803d0002006419183fb11de21cc4ae871900ae24a4039843d040600fc01584cf128603c407b81071a861d1c1938d25034a05142e785d10ba61f940c08089010e0a8c1bd8ecd072a2402039c03d00020064191835280d3003455786f1027a2d4202bc00100320c8c01e83fb10e6257460f894315ca010c000871900320c8c01e83fb0752054468285c51a4a1d1c311887312ba04cc00680571b8a100c0db8d4114da34c202bc0010e320064191803d07f60ea40a885c50c4625740998545129a15d2021c65b0cc6000438c800d0e8e2b941d48d250b8a34140db8d4114e100f601e8bdf007a04cc32482ca807b00f43008035120a003409981210bb610f408186490b520f840008043042a013c25e80b90dbe170416c85b70ada0f2a021c0350cb21b7c4d3862919a100f60998649001a006400086b30c4601cc48287690086196405786f90dea2174476806900ae00f476485c5026a15e420b4073895e04cc324800d008210f43118d73183e24fa038c0350c4a24f2034c20f04ed015e10788eb00830dbc33d403d920a0144020402b8002006419188ef12ba1e4438c800d1252065c1b68b9b14922584202807b00e60bf412b828f06ae0cf475e86eb06520cac63e82c30115009e00680010b9e1a2c4fc80c4803300140138bcf003218ac0138269001a000400283fb12e21acc0e1803d0a4a124c4b489610c82183c06487070dfe00aa01ec715004e00345dd84290e1239fa015c4930a4a107c00c82690002088c07e8170804f04cc013826b08fe00f4621802b007b00643158001001a009c24a8133041e194c076836b004610ac1fc826b08fe10fc0a584e7007a226c4c88959127e2b1c3a38ec9075228445cb836515ca01d43be89d90bce341402b85870cc60ac2024c82901fd00f64f5816704f9009e013838300560e4401e80d312ad00f60138391070600ac03488ab001a058c3248019129200f4078804880d30064013826907220e0c006802b02c61924612402b803218ac000873b0e3209a427386b312ea19841c88f3d1c8a0794686894d05be0fe42b985cd0dde151419e82c70ef203c4342811b0445009e015802702fa27ac09980d2804f00ac21e8019001a009c0278b0f05ba00f407880fb0c9201260a2808712da0bfa01ec24d009200f419e404f8122269201ec62b0dde178c1f4800d161e09345ad8f050576262c0eb402b887a0064315800d00022a5c0f28d0d007a124c027833f00d205f4324889b12b21d1c1938191067a279407884fd034a0fe40c085e3149a174c79787e50f3a2c04015837a80d3109400c8001152e18ac38c83cd09ce03ec1c0817d067a226c37586ef06520b7c2f186631c7a015c6bb82e30d6e1dec3bc81bd147d013e038803d803200040f2843d0c560f3400680270266192401e80f1028a06940f480690e2e021c0e389d9134e25dc4b6860f01de093201ec00d19fe0cf4377812d064e3c144a44027800204cc3248026805f03c4508869d0679006600c800d0b92059c0204019805e00640278759007a3602027c03d001a00144b880dd074221dc36581cc807b04cc01440198032013c4d04019805e013c0028971007a1c5400c8623092600343b58af309be2eea027c08f014600641e6802f092600341c1839110de014c02740a38032023c000800d06120f34017849309ce2b1c1c1839110de249c02980a306ae1a1405880ad1566046431f86f5142a07fa058c357113a0b8442384371751028e00086610c4600341688633014502b6087811707ee0fc41f98ba90299028e330862300021c640c58391161a2f0c0a88545129a15ca047c01900020034184802f02fa01c4099895906d2038c32483da80e30004249817d127e25641d48ec90e8e0d94321402f805e04cc135402f800a00bc04789710e2a00344884069801a070c0a2835500d21c5c038408f800204cc32484af004f2b1c0138aad16aa01a60c48144804f009c49f402f8eb200bc6c0405380021c6431186610e7600342e7868b1da6136c68a402f8002006438c83910c920e0c33086230eb20034455894910de00bc02985251ed201a4563892717160b4409383b1018a1ddc4db406986d2) (ReplayFast.packedGroup 6 0xc944f2801b0c562a5c0548eed026e0d0200dc019001224fc000800f064a279402d889b0e32006c4ac85cf0022003c00083a915ca02fc05e89b9018d006e00c802d001224fc000800f064a279402d89d909ba226c38c801107ce25643a383a9149e2b942e2806f13720acc08e811f0af2269c38985230c52174c20985e1144e157c32288168013006c00c800f079a001c00480b31f010026004805300fe0c94000873b0e32003c2e786f3002201b44f28123161a1cf4011866b023e3d6426c8cc7049626fa004c00f003a002400f855d0ad21d7c31480010e760004007832513ca016c38c8011142203cc5098a270bca1e044018406803f0c944f2802301e62842004c01d0002003c19289e502461c6400f80090042008e000800f07061cec0068b0d0e7a19ac04f4009801e0004004811f010a0ebc53b401f864a003c4f2801f004315743af80da803f0004007832513ca0e0c39d8719001a2c3439e866b013e0d8c079811f105205541548a76803b02cc007401b80020064007862b152e001c0598f81162602a43e6855d0ad21d7c00f40198032008c00d81d5067e0004008820106d607e401089cd0202253c3a38c7d072a00741ed401b9c5a006c011c019001a00040118029115211dc4608ec9115500a600c8023001e00040088021126a025c0328ec9129d008e716801900460004390800d001e0804329802b006a016c0148325120a27641b784b10a520e5461e4035801a00d2014c001001e0804329805b070600a40e885291ed100a601488ec805700640158097127d00ae00c8c97012e19847c04023802222e449a8097005500661e68011001e000400c803900620754100836b006e00844a788fb110e27347a880230e8e34a4692801d1a1a0f6c1ca83b912da0eec677877d016a271c66481ed046225341864039803238b400dc00d053d006600780010032006c01088a900b622ec1f3807c80431c5400682010ca6051408880210e2e2c8c281870907a5008632987150a6a121c0e281188037006401880a7001e000438c800d002222e449a89cd0402016c4e38325004223ec1b784b1072a05444dc8a7f0472006c4ce802500aa2d540ba4025801e129c21981db08360ff42824021802224d40078001003200c44e6848d00b6271c44380a70e3228446868021133a129c2c4802500c201d428b87a70182078a010c011000201bc4a740199c5a003400c8021006b01ac47540218002003c02d802b1ed20804329800f00420002015c011001a01ac47d40198c5609947168019001e000400882010056273c01a89d88057080400c8011001e00040158935126e00d632980218a5200840e8402b805a0e0c3298201005610944a8852903a100ae0008719001e18ac0158383064a1cec01a82c70cba19ac3af80790af2252444a8950806b14d4294899e805b00447bf402b80021cec0078661091a34340d181c111c233240244019801e000402d8f1c8023003400c800109ce0c8c0088971006a032a008c019006a0034008899108ee2632008c0430056000438c800f09ce006401a802d0c56004444d8897073e00e2008c001001e139c00c8035005a0c8c020803d002200043a38719001e139c00c8035005a18ac1918561064e00fc19e8a5117f2050c27785a109e9004618c8035000200444ab40418002003c2738019006a00b41918041007a230a020c00d006a00644f581210056003c273802d04020dac1ed896d010e263c39a89a68057010c000800f09ce006401a802d1f0200ac44d88970c360042015c00f09ce006401a802d00020c8c7c0803d001e139c00c8035005a000402d871900821d1c59f8a4f07522b946de89b9030e00ac32687ea80832844000800f00b61c642738019006a00b43158323001a158407b83930fde1f14027879c806b003c0208e75000201042738019029625fc01a832310e601a201ac057006a01040008719001e0144023804b0132218c6338a911c5e1aac02f887c80af010402b8051183e21aa02bc0410296139c4bf40518082003c73a804100020064273832300d101363da805d05e609d201ac043006901060208043809a003a020c041067e000400784e70646003401a8603008623bc5b78197012625844a1843b054601da021c04100321814006829f008100d63118561007e079413280430069013e11e832f1a69010e56c800f0c46000406f87470e3203dc0838d0d17f213d40b4404180021c6400786230ac2001c0f28d0d01be00fc0b4803508061d1c04a8d27141900fe19580ce806b003c000862303ca037c686801909ce0c8c00681690806066a00ec00d05ba11ec05b8e3e803300645ee8c77001d00663ac8d810722003c000873b1d76139c191800d04020e0c0b18312801f0064007894f0032003c1a1803f003a18ac13481330032003c3c88649001a00d43b489cd053e116c32c835907d624d437c86f512be014405d403f803a04cc00c800f0f221924290401d8032003c47d81330f22192400680410032003c47d88b91efe04cc00c800f0f2219240068001006a12bc3b489cd08b603e449a835907d61bdc37d839512be11d4666894f138e0f2c7648a4f0b8a164405280d709921702007c01d0eb2003c6c0402b801a00045c88a4f19121faa00ec133003a080c007802b0002006419183fb001a250c193800110e6)) (q (ReplayFast.packedGroup 6 0x72c23b89cc800f000438c8019001e002c31580110012221c003833f000600c44e680131b06238400a8d2903222a3c3d18cb1152e1e7200ac013001618ac0088009110e000c3ac80210031004e0088009000600c44e6800b0c5600644438015129d002e0088009000e006c47d40098032003c0008003001a1c5423b80a70012099400585cf0396255c1938d43149a0cf42668e3a80170034003800308ee029c00087190032003c0048265067e002c69480131b06005c0c888e1009a2a3c6588a970f31005e0538715001a030c63785e718b203c42aa4013801600340018477014e006400482650e2a196400a876b0e121d443a98012802b196c33180010e32003c0c88d290e8e01344148f310a8e00a2009c0010e8e1c6400780a70022225c6b48327152e11bc4f2833d00763e0a005c007003200240008719001e000c0068477014e1c5419f8759079a255c1328d0d003e196433181b10ed6252439c80f5090e0e4c4a880f10fe2020c55d8bf70c3a1e82004c0010e3200640078003001a11dc0538759079a0044009800b0e8e064469480090b9e1a2c1128d15053a14e406286630cb6377c664879703ce2dca004c0010e3200640078003001a11dc053800b1a52004c0c88747000e052c1e680150a0e16046778dc716be0e54342801d002e0024057854313c21a4c17b400985460c241b4825b0011005e00382a30006003423b87150ed61c1c38587090ea21d4c00b8d1b044202342048487091613ec08b810f088a17ec426401d8006004c000800b0e8e003c38c8019001a11dc00a8dc70d121a1467783950b022d7c2838007054634a40c887150eb2004432c86630d6a1dac61b85b90e0e1c2c3cb81e7002e2f145128220802b000438c800f0006003423b80a7001634a40098191000e0f3400e8659002a218c05788fd018a150c07a868913c223d417b8e6f00490056001800d001600741f583590cb2001c15180010e3200640078477014e34a40098191079a0da412d802319360054022888b01ea2cc443e4015801e003400080c505ee1a144f085430029008e05a81e71cde25b40ac401d8ed2000a00bc369101d002e0018715001a37ea003c0030eb20064008800f00021c64003862b0016221c49a8a97142219e405484631dda1f341a08833129a0d144dc85768017001c3158003001a1c5400b80c3005e179c1fc850312ee1c0c384800b013a1daa00bc003001a11dc38a80010e3200640078007002219643b587390ea21d4c00b801d0cc6196c01181b1005e2a5c563848713ca24bc4be85c48047011c572886a803b000438c800f000e3e046b485c51b7a293c59f846f0afa205200bc001001e21bc4ab89270362072c02d8949084e2542003c019001e000400183cd0022004c3118007110e24d4091832513ca005c01382d1003a2e442c68712803b006400180130c4600440038935002e0f344438759003d005e00c801100021c64007832513ca221c331865b129e1d1c2e28ae5023e25f2003c0010e32006400780030026188c00683cd002e001c00e8023032234a4062868b00020c9c4f280070e2a003463785e10bce03c42e983f90e262c8c281848f1529008e0018013002e00740118018803b000438c8019001e001c00187150eb200341e686590cc6196c798876b0f421ce43f88899072606444ee89be802f000438c8019001e000c0098623079a003400e8007002e00ac3a38327032234a4062868900021c64007862313ca0044637894d0bc2179c079897d0ba6389c71e402b8032000c00980238c46001c3ac8021879a007e0068c7318de17844f2839301e6174c6a2401d80061c5400087190032003c00987590022196423e865b0ed61e5c39c857d0a8e14e479086b50a2e079c0ec8007158e1e8c4f286f30ba621c2009c00d020900261ed81f50065000e00c83cd001e00340008719003a226c011862b00061f3400481cb1932293423c801308ae1d142be866f104e0502009cc990b9e2a5c007800d0002020444c84590d2217d46e38243047e08cc3d1801f0f39002600780230c56006400e80090002000c3e6889b0e320cfc1e680210026115c3a2857d0a720b2479085b30c3a1ef401488510dda1a5435a85e0804318ac00889cf001e000423885b31b9615e44ec8895134e018c1fe84348027003c011862b00320074008800100061f3454b889b0e320f340408899004217442f086450ef6371c4ac8d430756004a010c829001e18ac00087cd113600444e78719113205044df85790b0236c44ec877b112a0af458789a6800700740068009004618ac000800f0032226c38c833f079a253400184570e8a15f44dc85470056345479085cf193219bc01086f31316210a001c001001e18ac4a68a97002215dc3cb882f0ba21d0c3e285e10c8a086c6e385850b5a000c513402b8002003c00c801d004618ac4a6889b0e321d142be85471e422564014ca970022003c0008d29064e35046a189e50f32013401d4023803a003400480a112090076000873b0032003c38c8009067e0f3400e862b152e0e0c13280b300521d8439e88990f9a008c335861d137e35dc15d8cb0805318ac00782650aba1d7c0554021801e18ac00680591aee0f1404d4003800601646cd401f839e279200ec00917be006e00680a08013006400780010e3200b4004889b127e) (ReplayFast.packedGroup 1 0x26600440008791001a000c38a80051221000e6c0800180060fbc1f680011a862512001c00300320044007800d00020024443800b000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2289809 : (runProg 6 (evenMask 217) (s2289809,get4 s2289809 0) p2289809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h18 h26 h28 h30 h44 h50 h58 h60 h64 h90 h93 h110 h128 h188
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2289809 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R u1 Z3 1),(R u1 Z3 1)⟩,Z796,(R u50 Z1728 50),Z2641⟩,⟨⟨Z247,Z3918,Z247,Z247⟩,Z1010,(R u101 Z1934 101),(R Z2802 u114 114)⟩,⟨⟨Z455,Z3994,Z455,Z455⟩,Z1212,Z2167,(R u121 Z2936 121)⟩,⟨⟨Z599,Z4086,Z599,Z599⟩,(R u30 (R u26 Z1506 26) 30),Z2388,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3691,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z843 65),Z1814,Z2657⟩,⟨⟨(R u71 Z319 71),Z3938,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1072 u69 69),Z2022,Z2839⟩,⟨⟨Z497,Z4013,Z497,Z497⟩,Z1233,Z2221,(R u57 Z3010 57)⟩,⟨⟨(R Z699 u94 94),Z4107,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1562,Z2427,Z3324⟩⟩,⟨⟨⟨Z87,Z3811,Z87,Z87⟩,Z922,Z1857,(R (R Z2699 u114 114) u124 124)⟩,⟨⟨(R u7 Z342 7),Z3956,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1145 7),Z2056,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z535,Z4049,Z535,Z535⟩,Z1352,(R Z2275 u124 124),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z736 71),Z4129,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1589,(R (R Z2482 u110 110) u128 128),Z3413⟩⟩,⟨⟨⟨Z160,Z3898,Z160,Z160⟩,Z961,(R u101 Z1892 101),(R u50 Z2764 50)⟩,⟨⟨(R u1 Z398 1),Z3975,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1187,(R u121 Z2100 121),(R u57 Z2920 57)⟩,⟨⟨Z575,Z4067,Z575,Z575⟩,Z1390,Z2335,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z773,Z4151,Z773,Z773⟩,(R (R Z1656 u94 94) u128 128),(R (R (R u50 (R Z2563 u18 18) 50) u58 58) u178 178),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R u1 Z15 1),(R u1 Z15 1)⟩,Z800,Z1749,Z2645⟩,⟨⟨Z290,Z3922,Z290,Z290⟩,Z1018,(R u101 Z1941 101),Z2808⟩,⟨⟨Z462,Z4000,Z462,Z462⟩,Z1219,Z2181,(R u121 Z2940 121)⟩,⟨⟨(R Z623 u5 5),Z4090,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u30 (R u26 Z1512 26) 30),Z2401,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3706,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u65 Z853 65),Z1822,(R u60 (R u50 Z2661 50) 60)⟩,⟨⟨(R u71 Z327 71),Z3943,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1076,Z2029,Z2850⟩,⟨⟨Z505,Z4035,Z505,Z505⟩,(R u57 (R u26 Z1244 26) 57),Z2253,(R u57 Z3014 57)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4113,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z1566,Z2435,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3820,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z932,Z1865,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z363 71),Z3961,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1161 71),Z2060,Z2889⟩,⟨⟨Z545,(R Z4053 u93 93),Z545,Z545⟩,(R (R Z1363 u28 28) u155 155),(R u37 Z2287 37),(R u57 Z3123 57)⟩,⟨⟨(R u71 Z745 71),Z4133,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1603 u93 93),(R Z2486 u128 128),Z3430⟩⟩,⟨⟨⟨Z164,Z3902,Z164,Z164⟩,Z970,(R u101 Z1899 101),Z2768⟩,⟨⟨(R u65 Z415 65),Z3980,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1194,Z2124,(R u57 Z2924 57)⟩,⟨⟨Z581,Z4071,Z581,Z581⟩,Z1425,Z2343,(R (R (R Z3208 u94 94) u110 110) u128 128)⟩,⟨⟨Z777,Z4161,Z777,Z777⟩,(R u37 (R u1 Z1666 1) 37),Z2594,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R u65 Z21 65),(R u65 Z21 65)⟩,Z804,(R Z1763 u114 114),(R u60 (R u50 Z2649 50) 60)⟩,⟨⟨(R Z296 u69 69),Z3926,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1022,(R u37 (R u7 Z1971 7) 37),Z2817⟩,⟨⟨Z477,Z4004,Z477,Z477⟩,Z1223,(R (R Z2193 u44 44) u171 171),(R u121 Z2944 121)⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z4099,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,(R u30 (R u26 Z1519 26) 30),Z2409,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3746,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z912 u90 90) u114 114),(R (R Z1842 u44 44) u164 164),(R u60 Z2665 60)⟩,⟨⟨(R u71 Z332 71),Z3947,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1121,Z2034,Z2858⟩,⟨⟨Z515,Z4039,Z515,Z515⟩,(R u57 Z1251 57),Z2260,(R u121 Z3038 121)⟩,⟨⟨(R u7 Z713 7),Z4117,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1572,Z2450,Z3380⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3825,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z943,Z1869,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z367 71),Z3966,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1169 71),(R u57 Z2070 57),Z2901⟩,⟨⟨Z551,(R Z4057 u93 93),Z551,Z551⟩,Z1368,(R u101 Z2313 101),(R u121 Z3136 121)⟩,⟨⟨(R u71 Z751 71),Z4139,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u30 Z1609 30),(R u57 (R u50 Z2493 50) 57),Z3470⟩⟩,⟨⟨⟨Z182,(R Z3908 u93 93),Z182,Z182⟩,(R (R (R Z994 u18 18) u28 28) u148 148),(R u37 Z1906 37),Z2781⟩,⟨⟨Z440,Z3985,Z440,Z440⟩,Z1200,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨⟨Z591,Z4077,Z591,Z591⟩,(R (R Z1444 u90 90) u124 124),Z2348,Z3225⟩,⟨Z782,(R u101 (R u65 Z1692 65) 101),Z2613,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3666,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z823 1),Z1788,Z2653⟩,⟨⟨(R u7 Z311 7),Z3932,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1050,(R u101 (R u71 Z1997 71) 101),Z2832⟩,⟨⟨(R Z487 u90 90),Z4008,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1227,Z2217,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u30 Z664 30),Z4103,(R u30 Z664 30),(R u30 Z664 30)⟩,Z1557,Z2418,Z3319⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3754,(R u65 Z68 65),(R u65 Z68 65)⟩,Z917,Z1849,Z2680⟩,⟨⟨(R u7 Z338 7),Z3951,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1128 u94 94),Z2052,Z2869⟩,⟨⟨Z525,Z4043,Z525,Z525⟩,(R u121 Z1277 121),(R Z2270 u124 124),Z3105⟩,⟨⟨(R u7 Z722 7),Z4123,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1584,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3386⟩⟩,⟨⟨⟨Z155,Z3869,Z155,Z155⟩,Z950,(R u37 (R Z1888 u5 5) 37),Z2753⟩,⟨⟨Z386,Z3970,Z386,Z386⟩,(R u71 Z1175 71),(R u57 Z2083 57),(R Z2909 u128 128)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z4063 u93 93),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1379,(R Z2325 u110 110),Z3158⟩,⟨⟨Z765,Z4145,Z765,Z765⟩,Z1638,(R u121 Z2525 121),Z3500⟩⟩,⟨⟨⟨Z186,Z3913,Z186,Z186⟩,Z1000,(R u37 Z1911 37),Z2794⟩,⟨⟨Z451,Z3989,Z451,Z451⟩,Z1205,Z2157,(R u121 Z2932 121)⟩,⟨⟨Z595,Z4082,Z595,Z595⟩,(R u30 Z1456 30),Z2382,(R (R Z3232 u64 64) u191 191)⟩,⟨Z790,Z1712,(R Z2619 u179 179),Z3612⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3637,(R u1 Z5 1),(R u1 Z5 1)⟩,Z797,(R u50 Z1729 50),Z2642⟩,⟨⟨Z264,Z3919,Z264,Z264⟩,Z1011,(R u101 Z1935 101),(R Z2804 u114 114)⟩,⟨⟨(R u26 Z456 26),Z3995,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1213,(R Z2168 u110 110),(R u121 Z2937 121)⟩,⟨⟨Z615,Z4087,Z615,Z615⟩,(R u30 (R u26 Z1507 26) 30),Z2389,Z3251⟩⟩,⟨⟨⟨Z35,Z3696,Z35,Z35⟩,(R u65 Z845 65),Z1817,(R u60 (R u50 Z2658 50) 60)⟩,⟨⟨(R u71 Z320 71),Z3939,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1073 u69 69) u93 93),Z2025,Z2841⟩,⟨⟨Z499,Z4015,Z499,Z499⟩,Z1235,Z2222,(R u57 Z3011 57)⟩,⟨⟨(R Z700 u110 110),Z4109,(R Z700 u110 110),(R Z700 u110 110)⟩,Z1563,Z2430,Z3325⟩⟩,⟨⟨⟨Z88,Z3813,Z88,Z88⟩,Z924,Z1858,Z2700⟩,⟨⟨(R u7 Z343 7),Z3958,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1146 7),Z2057,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z538,(R Z4050 u93 93),Z538,Z538⟩,Z1353,Z2276,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z739 71),Z4130,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1597,(R Z2483 u110 110),Z3424⟩⟩,⟨⟨⟨Z161,Z3899,Z161,Z161⟩,Z964,(R u101 Z1895 101),(R u50 Z2765 50)⟩,⟨⟨(R u1 Z401 1),Z3976,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1189,(R u121 Z2102 121),(R u57 Z2921 57)⟩,⟨⟨Z576,Z4068,Z576,Z576⟩,Z1391,Z2340,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z774,Z4152,Z774,Z774⟩,(R Z1657 u128 128),(R (R (R u50 (R Z2565 u18 18) 50) u58 58) u178 178),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3645,(R u1 Z17 1),(R u1 Z17 1)⟩,Z801,Z1751,Z2646⟩,⟨⟨Z291,Z3923,Z291,Z291⟩,Z1019,(R Z1957 u110 110),Z2811⟩,⟨⟨Z467,(R Z4001 u93 93),Z467,Z467⟩,Z1220,Z2185,(R u121 Z2941 121)⟩,⟨⟨Z626,Z4094,Z626,Z626⟩,(R u30 (R u26 Z1513 26) 30),Z2404,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R (R Z61 u18 18) u130 130),Z3742,(R (R Z61 u18 18) u130 130),(R (R Z61 u18 18) u130 130)⟩,Z859,Z1825,(R u60 (R u50 Z2662 50) 60)⟩,⟨⟨(R u71 Z328 71),(R Z3944 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u30 Z1085 30),Z2030,Z2853⟩,⟨⟨Z509,Z4036,Z509,Z509⟩,(R u57 (R u26 Z1245 26) 57),Z2254,(R u57 Z3015 57)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4114,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z1568,Z2437,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3821,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z935,Z1866,(R u37 Z2714 37)⟩,⟨⟨(R u71 Z364 71),Z3963,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1163 71),Z2061,Z2892⟩,⟨⟨Z546,(R Z4054 u93 93),Z546,Z546⟩,(R (R Z1364 u28 28) u155 155),(R u37 Z2290 37),(R u57 Z3124 57)⟩,⟨⟨(R u71 Z746 71),Z4135,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1605 u93 93),(R (R Z2487 u110 110) u128 128),Z3443⟩⟩,⟨⟨⟨Z165,Z3905,Z165,Z165⟩,Z976,(R u101 Z1901 101),(R u50 Z2770 50)⟩,⟨⟨(R u65 Z418 65),Z3982,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1195,Z2126,(R u57 Z2925 57)⟩,⟨⟨Z587,Z4072,Z587,Z587⟩,Z1426,Z2344,(R (R Z3209 u94 94) u110 110)⟩,⟨⟨Z778,Z4163,Z778,Z778⟩,(R u37 (R u1 Z1672 1) 37),Z2600,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R u65 Z22 65),(R u65 Z22 65)⟩,Z806,Z1765,(R u50 Z2650 50)⟩,⟨⟨(R u7 Z303 7),Z3929,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1023,(R u37 (R u7 Z1973 7) 37),Z2824⟩,⟨⟨Z479,Z4005,Z479,Z479⟩,Z1224,(R (R Z2194 u44 44) u171 171),(R u121 Z2945 121)⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z4100,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R u30 Z1524 30),Z2411,Z3263⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3749,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z914 u90 90) u114 114),(R (R Z1843 u44 44) u164 164),Z2666⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3948,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1123 u94 94),Z2048,Z2859⟩,⟨⟨Z519,Z4040,Z519,Z519⟩,(R u57 Z1253 57),Z2262,(R u121 Z3039 121)⟩,⟨⟨(R u7 Z714 7),Z4118,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1574,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3854,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z945,Z1870,(R u101 Z2740 101)⟩,⟨⟨(R u71 Z368 71),Z3967,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1171 71),(R u57 Z2074 57),(R Z2906 u128 128)⟩,⟨⟨Z557,(R Z4058 u93 93),Z557,Z557⟩,Z1372,(R u101 Z2317 101),(R u121 Z3137 121)⟩,⟨⟨Z758,Z4140,Z758,Z758⟩,(R u30 Z1620 30),(R u57 (R u50 Z2497 50) 57),Z3471⟩⟩,⟨⟨⟨Z183,Z3909,Z183,Z183⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1907 37),Z2783⟩,⟨⟨(R u26 Z443 26),Z3986,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1201,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z592,Z4078,Z592,Z592⟩,(R (R Z1446 u90 90) u124 124),Z2351,Z3226⟩,⟨Z785,(R u101 (R u65 Z1698 65) 101),(R Z2615 u179 179),Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3668,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z827 1),Z1791,Z2654⟩,⟨⟨(R u7 Z312 7),Z3935,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1053,(R u101 (R u71 Z1999 71) 101),Z2833⟩,⟨⟨(R Z490 u90 90),Z4009,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1228,Z2218,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u30 Z668 30),Z4104,(R u30 Z668 30),(R u30 Z668 30)⟩,Z1558,Z2420,Z3321⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R u65 Z69 65),(R u65 Z69 65)⟩,Z918,Z1851,Z2683⟩,⟨⟨(R u7 Z339 7),Z3952,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1135 7),Z2053,Z2875⟩,⟨⟨Z526,Z4045,Z526,Z526⟩,(R u30 (R u26 Z1294 26) 30),(R Z2272 u124 124),(R u57 Z3106 57)⟩,⟨⟨(R u7 Z723 7),Z4124,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1585,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3388⟩⟩,⟨⟨⟨Z157,Z3895,Z157,Z157⟩,Z952,(R u101 Z1889 101),(R u50 Z2754 50)⟩,⟨⟨Z387,Z3971,Z387,Z387⟩,Z1177,Z2086,(R Z2910 u128 128)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z4064 u93 93),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,Z1384,Z2330,Z3166⟩,⟨⟨Z768,Z4146,Z768,Z768⟩,(R Z1653 u94 94),(R u121 Z2529 121),Z3501⟩⟩,⟨⟨⟨Z187,Z3914,Z187,Z187⟩,Z1004,(R u37 Z1912 37),Z2795⟩,⟨⟨(R u26 Z452 26),Z3990,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1206,(R Z2164 u110 110),(R u121 Z2933 121)⟩,⟨⟨Z596,Z4083,Z596,Z596⟩,(R Z1473 u157 157),Z2383,(R (R Z3233 u64 64) u191 191)⟩,⟨Z791,Z1723,Z2636,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3639,(R u1 Z6 1),(R u1 Z6 1)⟩,Z798,(R u50 Z1732 50),Z2643⟩,⟨⟨(R Z272 u5 5),Z3920,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1012,(R u101 Z1937 101),Z2806⟩,⟨⟨(R u26 Z459 26),Z3997,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1215,(R Z2169 u110 110),(R u121 Z2938 121)⟩,⟨⟨(R Z620 u5 5),Z4088,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u30 Z1510 30),Z2392,Z3256⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3701,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z847 65),Z1818,(R u50 Z2659 50)⟩,⟨⟨(R u71 Z321 71),Z3940,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1074 u69 69) u93 93),Z2026,Z2843⟩,⟨⟨Z500,Z4016,Z500,Z500⟩,(R u57 (R u26 Z1239 26) 57),Z2250,(R u57 Z3012 57)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4110,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,Z1564,Z2432,Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3816,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z926,Z1861,(R u37 Z2703 37)⟩,⟨⟨(R u7 Z344 7),Z3959,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1148 7),Z2058,Z2886⟩,⟨⟨Z540,(R Z4051 u93 93),Z540,Z540⟩,Z1358,(R u37 Z2278 37),(R u57 Z3117 57)⟩,⟨⟨(R u71 Z740 71),Z4131,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1598,(R (R Z2484 u110 110) u128 128),Z3425⟩⟩,⟨⟨⟨Z162,Z3900,Z162,Z162⟩,Z966,(R u101 Z1896 101),(R u50 Z2766 50)⟩,⟨⟨(R u1 Z402 1),Z3978,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1191,(R u121 Z2106 121),(R u57 Z2922 57)⟩,⟨⟨Z577,Z4069,Z577,Z577⟩,Z1392,Z2341,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨Z775,Z4158,Z775,Z775⟩,(R (R Z1658 u94 94) u128 128),(R (R (R u50 (R Z2566 u18 18) 50) u58 58) u178 178),Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3647,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z802,Z1753,Z2647⟩,⟨⟨Z293,Z3924,Z293,Z293⟩,Z1020,Z1958,Z2813⟩,⟨⟨Z470,Z4002,Z470,Z470⟩,Z1221,Z2188,(R u121 Z2942 121)⟩,⟨⟨Z629,Z4095,Z629,Z629⟩,(R u30 (R u26 Z1517 26) 30),Z2406,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3743,(R u65 Z62 65),(R u65 Z62 65)⟩,Z891,Z1831,(R u50 Z2663 50)⟩,⟨⟨(R u71 Z330 71),Z3945,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u30 Z1091 30),Z2031,Z2855⟩,⟨⟨Z512,Z4037,Z512,Z512⟩,(R u57 Z1248 57),Z2256,(R u121 Z3036 121)⟩,⟨⟨Z705,Z4115,Z705,Z705⟩,Z1569,Z2439,Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3823,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z938,Z1867,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z365 71),(R Z3964 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1165 71),Z2064,Z2897⟩,⟨⟨Z547,(R Z4055 u93 93),Z547,Z547⟩,(R (R Z1365 u28 28) u155 155),(R u37 Z2291 37),Z3129⟩,⟨⟨(R u71 Z748 71),Z4136,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1606,Z2488,Z3445⟩⟩,⟨⟨⟨Z179,Z3906,Z179,Z179⟩,(R (R (R Z991 u18 18) u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),(R u50 Z2772 50)⟩,⟨⟨(R u65 Z424 65),(R Z3983 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1198,Z2135,(R u57 Z2926 57)⟩,⟨⟨Z588,Z4074,Z588,Z588⟩,Z1428,Z2345,(R (R (R Z3210 u94 94) u110 110) u128 128)⟩,⟨⟨Z779,Z4164,Z779,Z779⟩,(R u37 (R u1 Z1677 1) 37),Z2604,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R u65 Z23 65),(R u65 Z23 65)⟩,Z808,Z1773,(R u50 Z2651 50)⟩,⟨⟨(R u7 Z304 7),Z3930,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1974 7) 37),Z2829⟩,⟨⟨Z481,Z4006,Z481,Z481⟩,Z1225,(R (R Z2195 u44 44) u171 171),(R u121 Z2978 121)⟩,⟨⟨Z652,Z4101,Z652,Z652⟩,Z1553,Z2412,Z3317⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3752,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z915 u90 90) u114 114),(R (R Z1844 u44 44) u164 164),(R u60 Z2667 60)⟩,⟨⟨Z334,Z3949,Z334,Z334⟩,(R Z1124 u94 94),Z2049,Z2862⟩,⟨⟨Z522,Z4041,Z522,Z522⟩,(R u57 Z1254 57),Z2264,(R u121 Z3040 121)⟩,⟨⟨(R u7 Z716 7),Z4119,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1577,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3384⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,Z947,(R u37 Z1876 37),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z369 71),Z3968,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1172 71),(R u57 Z2076 57),(R Z2907 u128 128)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z4060 u93 93),(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1375,(R u101 Z2320 101),(R u121 Z3142 121)⟩,⟨⟨Z762,Z4142,Z762,Z762⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2499 57),Z3472⟩⟩,⟨⟨⟨Z184,Z3910,Z184,Z184⟩,(R (R (R Z996 u18 18) u28 28) u148 148),(R u37 Z1908 37),Z2788⟩,⟨⟨Z444,Z3987,Z444,Z444⟩,Z1202,(R (R Z2142 u58 58) u170 170),(R u121 Z2930 121)⟩,⟨⟨Z593,Z4079,Z593,Z593⟩,(R u30 Z1449 30),Z2353,Z3227⟩,⟨Z787,(R u101 (R u65 Z1703 65) 101),(R Z2616 u179 179),Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3670,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z833 u18 18) u145 145),Z1799,(R u60 Z2655 60)⟩,⟨⟨(R u7 Z314 7),Z3936,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1056,(R u101 (R u71 Z2000 71) 101),Z2834⟩,⟨⟨Z493,Z4010,Z493,Z493⟩,Z1229,Z2219,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u30 Z671 30),Z4105,(R u30 Z671 30),(R u30 Z671 30)⟩,Z1559,Z2421,Z3322⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3757,(R u65 Z70 65),(R u65 Z70 65)⟩,Z919,Z1852,Z2692⟩,⟨⟨(R u7 Z340 7),Z3953,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1137 7),Z2054,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z529,Z4046,Z529,Z529⟩,(R (R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58) u154 154),(R Z2273 u124 124),(R u57 Z3110 57)⟩,⟨⟨(R u7 Z725 7),Z4125,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1586,Z2466,Z3390⟩⟩,⟨⟨⟨Z158,Z3896,Z158,Z158⟩,Z954,(R u101 Z1890 101),(R u50 Z2758 50)⟩,⟨⟨(R u1 Z389 1),Z3972,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1182,(R u121 Z2093 121),(R Z2911 u128 128)⟩,⟨⟨Z573,Z4065,Z573,Z573⟩,Z1388,Z2332,(R u30 Z3167 30)⟩,⟨⟨Z769,Z4148,Z769,Z769⟩,(R (R Z1654 u94 94) u128 128),(R u50 Z2547 50),Z3505⟩⟩,⟨⟨⟨Z188,Z3915,Z188,Z188⟩,Z1008,(R u37 Z1913 37),Z2799⟩,⟨⟨Z453,Z3991,Z453,Z453⟩,Z1209,(R Z2165 u110 110),(R u121 Z2934 121)⟩,⟨⟨Z597,Z4084,Z597,Z597⟩,(R u30 (R u26 Z1501 26) 30),Z2385,(R (R Z3234 u64 64) u191 191)⟩,⟨Z794,(R u50 Z1724 50),Z2639,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3642,(R u1 Z10 1),(R u1 Z10 1)⟩,Z799,Z1734,Z2644⟩,⟨⟨Z287,Z3921,Z287,Z287⟩,Z1017,(R u101 Z1938 101),Z2807⟩,⟨⟨(R u26 Z460 26),Z3998,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1217,Z2170,(R u121 Z2939 121)⟩,⟨⟨(R Z621 u5 5),Z4089,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u30 (R u26 Z1511 26) 30),Z2394,Z3257⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3703,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z849 65),Z1819,(R u50 Z2660 50)⟩,⟨⟨(R u71 Z322 71),Z3941,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1075 u69 69) u93 93),Z2028,Z2847⟩,⟨⟨Z503,(R Z4034 u93 93),Z503,Z503⟩,(R u57 (R u26 Z1242 26) 57),Z2251,(R u57 Z3013 57)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4112,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1565,Z2434,Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3818,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z928,Z1864,(R u37 Z2708 37)⟩,⟨⟨(R Z360 u136 136),Z3960,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u7 Z1149 7),Z2059,Z2888⟩,⟨⟨Z541,(R Z4052 u93 93),Z541,Z541⟩,(R (R Z1362 u28 28) u155 155),(R u37 Z2281 37),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z742 71),Z4132,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1600 u93 93),(R (R Z2485 u110 110) u128 128),Z3427⟩⟩,⟨⟨⟨Z163,Z3901,Z163,Z163⟩,Z969,(R u101 Z1898 101),Z2767⟩,⟨⟨(R Z410 u137 137),Z3979,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1193,Z2117,(R u57 Z2923 57)⟩,⟨⟨Z579,Z4070,Z579,Z579⟩,Z1393,Z2342,(R (R (R Z3207 u94 94) u110 110) u128 128)⟩,⟨⟨Z776,Z4160,Z776,Z776⟩,Z1659,(R (R (R u50 (R Z2567 u18 18) 50) u58 58) u178 178),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R u65 Z19 65),(R u65 Z19 65)⟩,Z803,(R Z1761 u114 114),(R u50 Z2648 50)⟩,⟨⟨(R Z295 u69 69),Z3925,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1021,(R u37 (R u7 Z1962 7) 37),Z2815⟩,⟨⟨Z473,Z4003,Z473,Z473⟩,Z1222,(R (R Z2191 u44 44) u171 171),(R u121 Z2943 121)⟩,⟨⟨Z632,Z4096,Z632,Z632⟩,(R u30 (R u26 Z1518 26) 30),Z2408,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3745,(R u65 Z63 65),(R u65 Z63 65)⟩,Z902,(R (R Z1839 u44 44) u164 164),(R u60 Z2664 60)⟩,⟨⟨(R u71 Z331 71),Z3946,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1118,Z2033,Z2856⟩,⟨⟨Z514,Z4038,Z514,Z514⟩,(R u57 Z1250 57),Z2258,(R u121 Z3037 121)⟩,⟨⟨(R u7 Z710 7),Z4116,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1571,Z2444,Z3359⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3824,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z940,Z1868,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z366 71),Z3965,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1167 71),(R u57 Z2067 57),Z2898⟩,⟨⟨Z548,(R Z4056 u93 93),Z548,Z548⟩,(R (R Z1366 u28 28) u155 155),(R Z2299 u173 173),(R u121 Z3132 121)⟩,⟨⟨(R u71 Z749 71),Z4138,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u30 Z1608 30),(R u57 (R u50 Z2490 50) 57),Z3469⟩⟩,⟨⟨⟨Z181,(R Z3907 u93 93),Z181,Z181⟩,(R (R (R Z992 u18 18) u28 28) u148 148),Z1905,Z2777⟩,⟨⟨Z436,Z3984,Z436,Z436⟩,Z1199,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨⟨Z589,Z4075,Z589,Z589⟩,Z1437,Z2346,Z3211⟩,⟨⟨Z780,Z4167,Z780,Z780⟩,(R u37 (R u1 Z1678 1) 37),Z2606,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,(R u65 Z25 65),(R u65 Z25 65)⟩,Z811,Z1787,(R u60 Z2652 60)⟩,⟨⟨(R u7 Z305 7),Z3931,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1047 u5 5),(R u101 (R u71 Z1988 71) 101),Z2830⟩,⟨⟨Z484,Z4007,Z484,Z484⟩,Z1226,Z2203,Z2999⟩,⟨⟨Z653,Z4102,Z653,Z653⟩,Z1554,Z2414,Z3318⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3753,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z916 u90 90) u114 114),Z1848,Z2679⟩,⟨⟨(R u7 Z336 7),Z3950,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1126 u94 94),Z2051,Z2863⟩,⟨⟨Z523,Z4042,Z523,Z523⟩,(R u121 Z1276 121),Z2267,(R u121 Z3041 121)⟩,⟨⟨(R u7 Z720 7),Z4122,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1579,(R (R Z2459 u64 64) u176 176),Z3385⟩⟩,⟨⟨⟨Z153,Z3868,Z153,Z153⟩,Z948,(R u37 Z1885 37),Z2748⟩,⟨⟨(R u71 Z370 71),Z3969,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1174 71),(R u57 Z2080 57),Z2908⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z4061 u93 93),(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1378,(R u101 Z2322 101),(R u121 Z3143 121)⟩,⟨⟨Z764,Z4143,Z764,Z764⟩,Z1637,(R u57 Z2503 57),Z3475⟩⟩,⟨⟨⟨Z185,Z3912,Z185,Z185⟩,Z999,(R u37 Z1910 37),Z2793⟩,⟨⟨(R u26 Z450 26),Z3988,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1203,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2931 121)⟩,⟨⟨Z594,Z4080,Z594,Z594⟩,(R u30 Z1451 30),Z2354,Z3231⟩,⟨Z788,(R u101 (R u65 Z1704 65) 101),(R Z2618 u179 179),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3689,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z840 65),Z1813,(R u60 Z2656 60)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3937,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1070 u69 69) u93 93),Z2011,Z2837⟩,⟨⟨Z496,Z4012,Z496,Z496⟩,Z1231,Z2220,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z689,Z4106,Z689,Z689⟩,Z1560,Z2424,Z3323⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3810,(R u65 Z71 65),(R u65 Z71 65)⟩,Z921,Z1854,(R (R Z2694 u114 114) u124 124)⟩,⟨⟨(R u7 Z341 7),Z3955,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1139 7),Z2055,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z531,Z4048,Z531,Z531⟩,Z1341,(R Z2274 u124 124),(R u57 Z3111 57)⟩,⟨⟨(R Z728 u143 143),Z4128,(R Z728 u143 143),(R Z728 u143 143)⟩,Z1588,Z2470,Z3412⟩⟩,⟨⟨⟨Z159,Z3897,Z159,Z159⟩,Z958,(R u101 Z1891 101),(R u50 Z2760 50)⟩,⟨⟨(R u1 Z392 1),Z3973,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1183,(R u121 Z2096 121),(R u57 Z2919 57)⟩,⟨⟨Z574,Z4066,Z574,Z574⟩,Z1389,Z2333,(R u30 Z3178 30)⟩,⟨⟨Z771,Z4149,Z771,Z771⟩,(R (R Z1655 u94 94) u128 128),(R (R (R u50 Z2562 50) u58 58) u178 178),Z3506⟩⟩,⟨⟨⟨Z190,Z3916,Z190,Z190⟩,Z1009,(R u101 Z1932 101),(R Z2800 u114 114)⟩,⟨⟨(R u26 Z454 26),Z3992,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1210,(R Z2166 u110 110),(R u121 Z2935 121)⟩,⟨⟨Z598,Z4085,Z598,Z598⟩,(R u30 (R u26 Z1505 26) 30),Z2386,(R (R Z3235 u64 64) u191 191)⟩,⟨Z795,(R u50 Z1726 50),Z2640,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2289809 ok2289809)
