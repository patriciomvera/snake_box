import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2479641 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304224686305) (lf 155653) (lf 155653)) (node (lf 3422855203) (lf 126458065109076) (lf 3422855203) (lf 3422855203)) (lf 565315) (lf 9445746397715736690848)) (node (node (lf 112710479093893) (lf 3293511) (lf 112710479093893) (lf 112710479093893)) (lf 129205167038635) (lf 745551) (lf 16175145189)) (node (node (lf 10182981046450943836164) (lf 125354526933016) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 132503030849709) (lf 6107619411) (lf 69826572574823)) (node (node (lf 10805813403) (lf 131953878499386) (lf 10805813403) (lf 10805813403)) (lf 9224227823600260169882) (lf 1794259) (lf 1126035161941164210))) (node (node (node (lf 1409359877) (lf 3326211) (lf 1409359877) (lf 1409359877)) (node (lf 12148056227) (lf 138553766936676) (lf 12148056227) (lf 12148056227)) (lf 55530505150469) (lf 55531981545509)) (node (node (lf 1433735) (lf 3211615) (lf 1433735) (lf 1433735)) (lf 216197523944275980) (lf 5436448837) (lf 16040943787)) (node (node (lf 7822230218758660702340) (lf 123155772080156) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 417827) (lf 5704810516) (lf 140203773485287)) (node (node (lf 4228112407) (lf 13422362691) (lf 4228112407) (lf 4228112407)) (lf 139101174472861) (lf 15101173917) (lf 16980599003))) (node (node (node (lf 7231862348606289805445) (lf 3227925) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3154436131) (lf 1630279) (lf 495453140528414790)) (node (node (lf 11879456909) (lf 10201653272) (lf 11879456909) (lf 11879456909)) (lf 8707709974640019669132) (lf 647239) (lf 68726792429645)) (node (node (lf 1253401) (lf 123156845821996) (lf 1253401) (lf 1253401)) (lf 846776247694688404) (lf 122610110881943) (lf 132507192107217)) (node (node (lf 35736342749209) (lf 16107724912) (lf 35736342749209) (lf 35736342749209)) (lf 4228341807) (lf 69825498701911) (lf 141304224653501))) (node (node (node (lf 110511187435657) (lf 3326247) (lf 110511187435657) (lf 110511187435657)) (lf 1908913) (lf 468418346611163144) (lf 7047274597)) (node (node (lf 10403094675) (lf 16107233392) (lf 10403094675) (lf 10403094675)) (lf 16040452267) (lf 101553901283135817486237712) (lf 139104396091597)) (node (node (lf 10404369013426501156891) (lf 15302295652) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 279255615845777434) (lf 123709622493385) (lf 1007699)) (node (node (lf 123705863954589) (lf 14362992726) (lf 123705863954589) (lf 123705863954589)) (lf 1144019871287591070) (lf 8265145767599913156766) (lf 141304358887615)))) (node (node (node (node (lf 1161964990027153412) (lf 1157564759124345024) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 11476967587) (lf 123159664394326) (lf 11476967587) (lf 11476967587)) (lf 1614019) (lf 6778806307)) (node (node (lf 918828891648401540) (lf 3244363) (lf 918828891648401540) (lf 918828891648401540)) (lf 837765199746654370) (lf 12175328519692063703106) (lf 7449976939)) (node (node (lf 117108525670547) (lf 139648178307096) (lf 117108525670547) (lf 117108525670547)) (lf 12953460909) (lf 14430150867) (lf 61030076833839)) (node (node (lf 10805813397) (lf 13087801408) (lf 10805813397) (lf 10805813397)) (lf 139101174472891) (lf 14698569883) (lf 2056315))) (node (node (node (lf 2483134469) (lf 3227913) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436579) (lf 139653412798566) (lf 125906229436579) (lf 125906229436579)) (lf 117111747322053) (lf 468429893160960036)) (node (node (lf 927837191354318982) (lf 3342687) (lf 927837191354318982) (lf 927837191354318982)) (lf 486413501586505740) (lf 14027432133) (lf 62129722712165)) (node (node (lf 2080579607) (lf 138548935098396) (lf 2080579607) (lf 2080579607)) (lf 12550840499) (lf 119311307415701) (lf 9372022478413690945710)) (node (node (lf 10805829783) (lf 1695939) (lf 10805829783) (lf 10805829783)) (lf 139100905906333) (lf 16980287645) (lf 17114816699))) (node (node (node (lf 1630343) (lf 3277079) (lf 1630343) (lf 1630343)) (lf 11745419427) (lf 12027736550504854511682) (lf 131407277777123)) (node (node (lf 11879587985) (lf 12483354682) (lf 11879587985) (lf 11879587985)) (lf 3288719399) (lf 1695943) (lf 110016382146554406048989228)) (node (node (lf 13745371906056) (lf 138550008840236) (lf 13745371906056) (lf 13745371906056)) (lf 4228177943) (lf 9076798002144061571270) (lf 141303419363505)) (node (node (lf 35736342732825) (lf 17047249022) (lf 35736342732825) (lf 35736342732825)) (lf 69823216705567) (lf 52232909938719) (lf 2089087))) (node (node (node (lf 1155085) (lf 3326251) (lf 1155085) (lf 1155085)) (lf 32438747504683) (lf 128107668906183) (lf 7047274569)) (node (node (lf 12013723795) (lf 94568200896536) (lf 12013723795) (lf 12013723795)) (lf 8781505959783715651750) (lf 132505178579089) (lf 139104127590573)) (node (node (lf 120409073885339) (lf 17047126142) (lf 120409073885339) (lf 120409073885339)) (lf 549471593488007194) (lf 1008925627905638600) (lf 679987)) (node (node (lf 106113677893785) (lf 15302516836) (lf 106113677893785) (lf 106113677893785)) (lf 4362584112) (lf 6510329936) (lf 9445881521099734106334)))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 139652339056726) (lf 15235113123) (lf 15235113123)) (lf 1613893) (lf 15772459235)) (node (node (lf 647199) (lf 3178833) (lf 647199) (lf 647199)) (lf 1053944579064422562) (lf 1925325) (lf 8255299691)) (node (node (lf 117108525703317) (lf 105563585773596) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607917) (lf 14430134419) (lf 110621361578709332567638062)) (node (node (lf 1302559) (lf 116561118134336) (lf 1302559) (lf 1302559)) (lf 103916399599773) (lf 15101288605) (lf 8389615675))) (node (node (node (lf 2508919334607006007301) (lf 3162383) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 12148056197) (lf 117111478853765) (lf 1062977070778040516)) (node (node (lf 2214731785) (lf 3211631) (lf 2214731785) (lf 2214731785)) (lf 95119232770189) (lf 1679557) (lf 59930565189677)) (node (node (lf 5838725143) (lf 105564659515436) (lf 5838725143) (lf 5838725143)) (lf 12550824083) (lf 52232641470487) (lf 62129856716849)) (node (node (lf 12819095707) (lf 14362894422) (lf 12819095707) (lf 12819095707)) (lf 4362592315) (lf 1135030266031145116) (lf 8389607532))) (node (node (node (lf 1188963496839159812) (lf 3277083) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 1368229) (lf 8486466157489704943750) (lf 9076870068535266394310)) (node (node (lf 1543675923) (lf 13422878792) (lf 1543675923) (lf 1543675923)) (lf 4228243495) (lf 53331750395977) (lf 139104396091627)) (node (node (lf 10805780617) (lf 1474627) (lf 10805780617) (lf 10805780617)) (lf 4161060886) (lf 9076798002144061472918) (lf 141303419314353)) (node (node (lf 53330676293661) (lf 117661166649416) (lf 53330676293661) (lf 53330676293661)) (lf 106115691405487) (lf 105785658223678075989245982) (lf 69826438225983))) (node (node (node (lf 9887797112474236461060) (lf 3326257) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10994520702001000833058) (lf 7969930299079227113608) (lf 7584161865)) (node (node (lf 15944596496403) (lf 10201096216) (lf 15944596496403) (lf 15944596496403)) (lf 62126769446959) (lf 132506252353681) (lf 8855504637150434525356)) (node (node (lf 981871590655615122) (lf 109963645616186) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911276699) (lf 1008925627771322520) (lf 2023635)) (node (node (lf 123708011454621) (lf 16107823216) (lf 123708011454621) (lf 123708011454621)) (lf 4362469408) (lf 6510215200) (lf 9445881518900173848766)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 55528357404677) (lf 138553498501216) (lf 55528357404677) (lf 55528357404677)) (lf 46734143692805) (lf 15772442787)) (node (node (lf 1302673) (lf 3227987) (lf 1302673) (lf 1302673)) (lf 26941055082509) (lf 1925315) (lf 15906726115)) (node (node (lf 117108525670533) (lf 10469629980) (lf 117108525670533) (lf 117108525670533)) (lf 16174686353) (lf 46734814781461) (lf 132507192090799)) (node (node (lf 6375612447) (lf 126456722931776) (lf 6375612447) (lf 6375612447)) (lf 106115557138589) (lf 15101239501) (lf 8255266875))) (node (node (node (lf 13221601413) (lf 3293455) (lf 13221601413) (lf 13221601413)) (lf 125906229502117) (lf 8412670172896167502018) (lf 1062975421309026468)) (node (node (lf 5436088337) (lf 3342703) (lf 5436088337) (lf 5436088337)) (lf 6936768500368374268044) (lf 1679501) (lf 62129722662957)) (node (node (lf 118208171532435) (lf 11543371820) (lf 118208171532435) (lf 118208171532435)) (lf 103915996995749) (lf 47834259308566) (lf 508967238280806448)) (node (node (lf 14966841503) (lf 15302418532) (lf 14966841503) (lf 14966841503)) (lf 4362592287) (lf 1826911) (lf 1024108))) (node (node (node (lf 10268778629) (lf 3227941) (lf 10268778629) (lf 10268778629)) (lf 1908903) (lf 44535120437257) (lf 9076870068535266164902)) (node (node (lf 5570224147) (lf 14362402902) (lf 5570224147) (lf 5570224147)) (lf 12819243183) (lf 53331750363153) (lf 139104127639725)) (node (node (lf 32437539397651) (lf 1695924) (lf 32437539397651) (lf 32437539397651)) (lf 1581209) (lf 119311441764505) (lf 9445818464107209818288)) (node (node (lf 53330676293649) (lf 138551887888456) (lf 53330676293649) (lf 53330676293649)) (lf 140200686117023) (lf 123710025162911) (lf 69826371108926))) (node (node (node (lf 95118293082253) (lf 3195205) (lf 95118293082253) (lf 95118293082253)) (lf 102816082665643) (lf 8560262142083443753096) (lf 132506789404873)) (node (node (lf 46731190542357) (lf 13892780056) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446929) (lf 1728595) (lf 1957999)) (node (node (lf 144131132739452940) (lf 117660227125306) (lf 144131132739452940) (lf 144131132739452940)) (lf 9224227824150620029098) (lf 6376087579) (lf 2056371)) (node (node (lf 8265006124671624741008) (lf 17047347326) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 17248559295) (lf 15101321377) (lf 141304359002305))))) (node (node (node (node (node (lf 286725) (lf 141304224686273) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 131955623329876) (lf 2886000675) (lf 2886000675)) (lf 581699) (lf 1859683)) (node (node (lf 112711552835717) (lf 3342663) (lf 112711552835717) (lf 112711552835717)) (lf 102816082649251) (lf 876623) (lf 15638241481)) (node (node (lf 86321931657363) (lf 126454038577176) (lf 86321931657363) (lf 86321931657363)) (lf 12953460911) (lf 5839151123) (lf 62129856897071)) (node (node (lf 86322065875085) (lf 138550948364346) (lf 86322065875085) (lf 86322065875085)) (lf 106115557187765) (lf 2056411) (lf 17114783975))) (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (node (lf 15369281699) (lf 139653278580836) (lf 15369281699) (lf 15369281699)) (lf 55531042021381) (lf 59930162274341)) (node (node (lf 1433759) (lf 3244383) (lf 1433759) (lf 1433759)) (lf 486415151055323172) (lf 7315529805) (lf 15772442795)) (node (node (lf 1237015) (lf 125354795368476) (lf 1237015) (lf 1237015)) (lf 417811) (lf 14295916741) (lf 140203773452463)) (node (node (lf 6375596055) (lf 13423370312) (lf 6375596055) (lf 6375596055)) (lf 103915996946589) (lf 16980385949) (lf 16980598971))) (node (node (node (lf 1122439) (lf 3277077) (lf 1122439) (lf 1122439)) (lf 6912532515) (lf 56630687899719) (lf 495453140528414758)) (node (node (lf 14026940557) (lf 10470088732) (lf 14026940557) (lf 14026940557)) (lf 8707709976289488437388) (lf 778319) (lf 68726792429613)) (node (node (lf 18143619768341) (lf 125355869110316) (lf 18143619768341) (lf 18143619768341)) (lf 4228276263) (lf 135804250415255) (lf 132507192107185)) (node (node (lf 53328528793625) (lf 16912449603) (lf 53328528793625) (lf 53328528793625)) (lf 4228341791) (lf 53332690001951) (lf 17249050813))) (node (node (node (lf 13490069641) (lf 3195179) (lf 13490069641) (lf 13490069641)) (lf 1908873) (lf 468418346611146760) (lf 57731273498697)) (node (node (lf 12013707411) (lf 16912539772) (lf 12013707411) (lf 12013707411)) (lf 12819226791) (lf 101553901350691461298487312) (lf 139104396091565)) (node (node (lf 10404369013426501148690) (lf 15436513382) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 549473243359494186) (lf 123709622493337) (lf 1007667)) (node (node (lf 123705863954585) (lf 15033172047) (lf 123705863954585) (lf 123705863954585)) (lf 1581121) (lf 9371954918371161129118) (lf 141304358756543)))) (node (node (node (node (lf 1106053) (lf 1157564759124213952) (lf 1106053) (lf 1106053)) (node (lf 15235063971) (lf 125358687682646) (lf 15235063971) (lf 15235063971)) (lf 1630403) (lf 7181492323)) (node (node (lf 918828892453707908) (lf 3260747) (lf 918828892453707908) (lf 918828892453707908)) (lf 1053937981860438178) (lf 1695949) (lf 8255283307)) (node (node (lf 117110136283283) (lf 94568469331996) (lf 117110136283283) (lf 117110136283283)) (lf 11879686289) (lf 14698586323) (lf 69826438324271)) (node (node (lf 12684894365) (lf 109964048269376) (lf 12684894365) (lf 12684894365)) (lf 103916399665325) (lf 16846119067) (lf 8523849851))) (node (node (node (lf 2483200005) (lf 3326217) (lf 2483200005) (lf 2483200005)) (node (lf 12148121765) (lf 138554572243056) (lf 12148121765) (lf 12148121765)) (lf 125907840344261) (lf 486445941139210276)) (node (node (lf 1187857) (lf 3178861) (lf 1187857) (lf 1187857)) (lf 486415151055273996) (lf 1712333) (lf 68727060930667)) (node (node (lf 47830836387863) (lf 139648446742556) (lf 47830836387863) (lf 47830836387863)) (lf 12148170915) (lf 14295802005) (lf 1974385)) (node (node (lf 12819112095) (lf 14227767363) (lf 12819112095) (lf 12819112095)) (lf 7084401006900703232156) (lf 16980222109) (lf 16846250171))) (node (node (node (lf 1122313) (lf 3326231) (lf 1122313) (lf 1122313)) (lf 15503515811) (lf 127008023060679) (lf 131407277777095)) (node (node (lf 14027202705) (lf 12886007872) (lf 14027202705) (lf 14027202705)) (lf 4228259887) (lf 1827023) (lf 110016824881924623630434348)) (node (node (lf 17593863946248) (lf 139649520484396) (lf 17593863946248) (lf 17593863946248)) (lf 4161159206) (lf 8191327264458147414166) (lf 141303419347177)) (node (node (lf 53328528777241) (lf 13422420040) (lf 53328528777241) (lf 53328528777241)) (lf 8523341871) (lf 69825364418591) (lf 69827243663455))) (node (node (node (lf 24740957921293) (lf 3178801) (lf 24740957921293) (lf 24740957921293)) (lf 58827026571307) (lf 119310502125705) (lf 7584161893)) (node (node (lf 14161240211) (lf 12080840728) (lf 14161240211) (lf 14161240211)) (lf 1450033) (lf 132506252353737) (lf 130307497500845)) (node (node (lf 102815008776339) (lf 105565599039546) (lf 102815008776339) (lf 102815008776339)) (lf 4501284809600976371738) (lf 1008925627905638552) (lf 67076786634802)) (node (node (lf 123705863938201) (lf 15435874383) (lf 123705863938201) (lf 123705863938201)) (lf 4362584096) (lf 53332622835744) (lf 9445881521099734106302)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 125359358771296) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 46734412161093) (lf 15369789603)) (node (node (lf 647215) (lf 3211601) (lf 647215) (lf 647215)) (lf 1417261) (lf 1794255) (lf 7449960491)) (node (node (lf 117108257235077) (lf 10469531676) (lf 117108257235077) (lf 117108257235077)) (lf 132503030833297) (lf 14698569875) (lf 110621361574202983892762670)) (node (node (lf 2214846491) (lf 117660629778496) (lf 2214846491) (lf 2214846491)) (lf 139100906021037) (lf 16980336853) (lf 8523833451))) (node (node (node (lf 13221568645) (lf 3211535) (lf 13221568645) (lf 13221568645)) (lf 15369412773) (lf 125907571875973) (lf 1062977070778040484)) (node (node (lf 3288473609) (lf 3244399) (lf 3288473609) (lf 3288473609)) (lf 130303739125901) (lf 15906480325) (lf 68726792478765)) (node (node (lf 10256777031044749778962) (lf 11543273516) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 837768498751226002) (lf 52232641372183) (lf 62129722499121)) (node (node (lf 14966579355) (lf 15033172035) (lf 14966579355) (lf 14966579355)) (lf 35738356244511) (lf 1135030266031079580) (lf 8389607532))) (node (node (node (lf 1188989885118226436) (lf 3178785) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 1450151) (lf 1646665) (lf 9076870068535266394278)) (node (node (lf 1812111379) (lf 1105999) (lf 1812111379) (lf 1812111379)) (lf 7449468967) (lf 62128917192781) (lf 132507057873069)) (node (node (lf 7969714099905612644488) (lf 1597620) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1581237) (lf 9076798001593970114710) (lf 9445818464107210014928)) (node (node (lf 35736342700049) (lf 123158724870216) (lf 35736342700049) (lf 35736342700049)) (lf 106115691405471) (lf 123710025195735) (lf 69827176546398))) (node (node (node (lf 9887797121270329483268) (lf 3277119) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10994736874783114616866) (lf 8560226109437932765320) (lf 132506789404901)) (node (node (lf 46730922074131) (lf 13087473688) (lf 46730922074131) (lf 46730922074131)) (lf 35737416605713) (lf 8265082710607389065360) (lf 9298240007368015970476)) (node (node (lf 981886983952621714) (lf 12482895930) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015911211163) (lf 1794139) (lf 2023603)) (node (node (lf 123705863905425) (lf 16912449615) (lf 123705863905425) (lf 123705863905425)) (lf 12953575613) (lf 15101321433) (lf 9408965512754617893054)))) (node (node (node (node (lf 1597603) (lf 3260675) (lf 1597603) (lf 1597603)) (node (lf 1315075282931302404) (lf 139653010145376) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 55530236715013) (lf 8634112179769926238370)) (node (node (lf 1433745) (lf 3277139) (lf 1433745) (lf 1433745)) (lf 59926672416805) (lf 1925339) (lf 16846266603)) (node (node (lf 117110136348821) (lf 13892812828) (lf 117110136348821) (lf 117110136348821)) (lf 132504104607889) (lf 5704925252) (lf 140203907735783)) (node (node (lf 2080595991) (lf 131954281152576) (lf 2080595991) (lf 2080595991)) (lf 139101174472885) (lf 16980386005) (lf 8255135803))) (node (node (node (lf 11074183301) (lf 3326223) (lf 11074183301) (lf 11074183301)) (lf 125905692565637) (lf 7822338331541218279556) (lf 1062977070777794724)) (node (node (lf 5436219409) (lf 3252619) (lf 5436219409) (lf 5436219409)) (lf 8707709976289488486564) (lf 15906480269) (lf 68727060930637)) (node (node (lf 711652314142883974) (lf 13892943916) (lf 711652314142883974) (lf 711652314142883974)) (lf 12685058213) (lf 51682885550102) (lf 508967238012370992)) (node (node (lf 1318945) (lf 15435874371) (lf 1318945) (lf 1318945)) (lf 8523358271) (lf 53332690034775) (lf 141304224768237))) (node (node (node (lf 110511187370117) (lf 3309861) (lf 110511187370117) (lf 110511187370117)) (lf 1450149) (lf 57729796874249) (lf 9076870067985174806694)) (node (node (lf 5570256915) (lf 15033491552) (lf 5570256915) (lf 5570256915)) (lf 16040468655) (lf 62127843385361) (lf 139104396091621)) (node (node (lf 50031738724379) (lf 14228553812) (lf 50031738724379) (lf 50031738724379)) (lf 12886376600) (lf 123709622509769) (lf 9445818464106941382832)) (node (node (lf 87046200935750735069642768) (lf 14227767375) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200551866543) (lf 140202833862815) (lf 141304358985967))) (node (node (node (lf 112710479126669) (lf 3227973) (lf 112710479126669) (lf 112710479126669)) (lf 129204361732267) (lf 647245) (lf 16175145191)) (node (node (lf 46730922074117) (lf 116558433779736) (lf 46730922074117) (lf 46730922074117)) (lf 11215908654132681342992) (lf 5839167571) (lf 62129856929895)) (node (node (lf 17594132414484) (lf 123157785346106) (lf 17594132414484) (lf 17594132414484)) (lf 9224227824150620029082) (lf 6107586587) (lf 1859795)) (node (node (lf 8265006124671490523280) (lf 117661971955796) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 12953559201) (lf 123710025113761) (lf 141304358904033))))) (node (node (node (node (node (lf 286739) (lf 141304224555201) (lf 286739) (lf 286739)) (node (lf 6644097059) (lf 138552693194836) (lf 6644097059) (lf 6644097059)) (lf 680003) (lf 6913040483)) (node (node (lf 112711552966797) (lf 3162443) (lf 112711552966797) (lf 112711552966797)) (lf 129205167055019) (lf 745539) (lf 16175145161)) (node (node (lf 117108257235091) (lf 131951596797976) (lf 117108257235091) (lf 117108257235091)) (lf 16174686383) (lf 6107586579) (lf 69826572574767)) (node (node (lf 10537361557) (lf 139650460008506) (lf 10537361557) (lf 10537361557)) (lf 106115557187757) (lf 1794203) (lf 17114783959))) (node (node (node (lf 4630585349) (lf 3178761) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499043) (lf 131956831289446) (lf 99517413499043) (lf 99517413499043)) (lf 97926090784102505085681668) (lf 486445941139456068)) (node (node (lf 1695903) (lf 3277151) (lf 1695903) (lf 1695903)) (lf 3984712917445207425036) (lf 7315497029) (lf 9224444023324234498218)) (node (node (lf 1677910035) (lf 126454307012636) (lf 1677910035) (lf 1677910035)) (lf 3959840803) (lf 117112149942421) (lf 8855513644349823500462)) (node (node (lf 6375858207) (lf 1695811) (lf 6375858207) (lf 6375858207)) (lf 139100905971885) (lf 16980287693) (lf 17114816747))) (node (node (node (lf 1237127) (lf 3211543) (lf 1237127) (lf 1237127)) (lf 6912598055) (lf 12027664488512367419458) (lf 468430992672604198)) (node (node (lf 11879456905) (lf 11543830572) (lf 11879456905) (lf 11879456905)) (lf 1433647) (lf 909391) (lf 59930162339885)) (node (node (lf 18143619751945) (lf 126455380754476) (lf 18143619751945) (lf 18143619751945)) (lf 4228276247) (lf 122609976631495) (lf 141303419363561)) (node (node (lf 53330676293663) (lf 16913031292) (lf 53330676293663) (lf 53330676293663)) (lf 8523341883) (lf 69825498701855) (lf 16980484285))) (node (node (node (lf 13490135177) (lf 3260715) (lf 13490135177) (lf 13490135177)) (lf 1044931881714614408) (lf 114912455614661) (lf 7584161895)) (node (node (lf 14161191059) (lf 17046757502) (lf 14161191059) (lf 14161191059)) (lf 16040452263) (lf 132505178579145) (lf 132507057627309)) (node (node (lf 102815008792731) (lf 16107602032) (lf 102815008792731) (lf 102815008792731)) (lf 549473243359494170) (lf 119311307448473) (lf 811091)) (node (node (lf 123708011454623) (lf 15034081376) (lf 123708011454623) (lf 123708011454623)) (lf 35738356162593) (lf 1843297) (lf 140204310388959)))) (node (node (node (node (lf 1204357) (lf 1157564758318907584) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 131955757547606) (lf 11476983971) (lf 11476983971)) (lf 1728707) (lf 6913024035)) (node (node (lf 647185) (lf 3293515) (lf 647185) (lf 647185)) (lf 1053944579064430763) (lf 1679555) (lf 7315742763)) (node (node (lf 86321931657349) (lf 12080873500) (lf 86321931657349) (lf 86321931657349)) (lf 16174686381) (lf 14295916691) (lf 69826438291503)) (node (node (lf 10537312397) (lf 12885549120) (lf 10537312397) (lf 10537312397)) (lf 103916399665309) (lf 15101288661) (lf 8389615723))) (node (node (node (lf 4630683653) (lf 3178765) (lf 4630683653) (lf 4630683653)) (node (lf 11611185285) (lf 139654083887216) (lf 11611185285) (lf 11611185285)) (lf 112713432342661) (lf 130307497681093)) (node (node (lf 2214731789) (lf 3309933) (lf 2214731789) (lf 2214731789)) (lf 103915728511147) (lf 15906513101) (lf 62129722712109)) (node (node (lf 5838675991) (lf 12081004588) (lf 5838675991) (lf 5838675991)) (lf 12148170899) (lf 972894631594852500) (lf 62129856946257)) (node (node (lf 14966595743) (lf 14228676692) (lf 14966595743) (lf 14966595743)) (lf 9298023808194401632412) (lf 1135030266031145164) (lf 16846119099))) (node (node (node (lf 40133852209157) (lf 3195163) (lf 40133852209157) (lf 40133852209157)) (lf 15503581351) (lf 7896134315035445444742) (lf 131407143526599)) (node (node (lf 7674638256168252833928) (lf 1105987) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449485359) (lf 1958095) (lf 110016824868412175078228012)) (node (node (lf 17593863929864) (lf 12483723322) (lf 17593863929864) (lf 17593863929864)) (lf 4161159190) (lf 9076798002144061571222) (lf 141303419347153)) (node (node (lf 35736342732817) (lf 13893173320) (lf 35736342732817) (lf 35736342732817)) (lf 8523341855) (lf 105784551419033653416149022) (lf 69827243663423))) (node (node (node (lf 24740957888517) (lf 3260721) (lf 24740957888517) (lf 24740957888517)) (lf 32438613270563) (lf 114912455598217) (lf 62129454227529)) (node (node (lf 7748434236364146507923) (lf 102264782405656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416622125) (lf 123709085524113) (lf 139104127393965)) (node (node (lf 120409073901723) (lf 12482797626) (lf 120409073901723) (lf 120409073901723)) (lf 105016045559987) (lf 977398781112287384) (lf 2056439)) (node (node (lf 106113677893777) (lf 15436734566) (lf 106113677893777) (lf 106113677893777)) (lf 35738289045536) (lf 6510329888) (lf 9445881521099733975230)))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 126458870415456) (lf 1351717) (lf 1351717)) (lf 55530505183301) (lf 15772475619)) (node (node (lf 1216014783430770704) (lf 3244369) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 26941055131685) (lf 1925327) (lf 4501501009324950700074)) (node (node (lf 117110136316053) (lf 13087506460) (lf 117110136316053) (lf 117110136316053)) (lf 12953460881) (lf 8043744303020015894674) (lf 132507192090855)) (node (node (lf 2214846487) (lf 123158187999296) (lf 2214846487) (lf 2214846487)) (lf 139100906021021) (lf 14698586269) (lf 8523833435))) (node (node (node (lf 10000375941) (lf 3244303) (lf 10000375941) (lf 10000375941)) (lf 15369281669) (lf 125908377247941) (lf 8707908163813707907236)) (node (node (lf 5435957257) (lf 3285391) (lf 5435957257) (lf 5435957257)) (lf 130303739076749) (lf 13758931085) (lf 68727060930661)) (node (node (lf 118207768879251) (lf 13087637548) (lf 118207768879251) (lf 118207768879251)) (lf 12685058227) (lf 51682885648454) (lf 508967238281003088)) (node (node (lf 12819095703) (lf 15033983072) (lf 12819095703) (lf 12819095703)) (lf 69823350956091) (lf 1135026967093543068) (lf 1024122))) (node (node (node (lf 84122371432581) (lf 3277089) (lf 84122371432581) (lf 84122371432581)) (lf 15637815463) (lf 44535120453701) (lf 8781695141208057757862)) (node (node (lf 5570207763) (lf 1695879) (lf 5570207763) (lf 5570207763)) (lf 7449600047) (lf 53331750395921) (lf 139104127639781)) (node (node (lf 1269787) (lf 13423247432) (lf 1269787) (lf 1269787)) (lf 12953493657) (lf 123709622509781) (lf 9445818464107210014896)) (node (node (lf 53328528744465) (lf 125357748158536) (lf 53328528744465) (lf 53328528744465)) (lf 140200686117051) (lf 140202833862875) (lf 69827176546366))) (node (node (node (lf 86321394720901) (lf 3350935) (lf 86321394720901) (lf 86321394720901)) (lf 10994736881380318609451) (lf 8560262138234951729288) (lf 128108608659657)) (node (node (lf 46731190509587) (lf 109961363914776) (lf 46731190509587) (lf 46731190509587)) (lf 62126769446957) (lf 8855378520966094717072) (lf 9298226494919463764140)) (node (node (lf 1286173) (lf 13893058618) (lf 1286173) (lf 1286173)) (lf 102816351084699) (lf 6376087635) (lf 2056419)) (node (node (lf 123708011454609) (lf 16913129596) (lf 123708011454609) (lf 123708011454609)) (lf 106115691421873) (lf 15101321425) (lf 141304359002353)))) (node (node (node (node (lf 873787397950718084) (lf 3285391) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10773348923200854310916) (lf 126459138850916) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 55531042086981) (lf 1876069)) (node (node (lf 1695889) (lf 3342675) (lf 1695889) (lf 1695889)) (lf 59926672416781) (lf 1053962173398220994) (lf 15906726059)) (node (node (lf 117110136283269) (lf 116558702215196) (lf 117110136283269) (lf 117110136283269)) (lf 1466419) (lf 5704925204) (lf 132507192058031)) (node (node (lf 4228112411) (lf 138551351017536) (lf 4228112411) (lf 4228112411)) (lf 106115557073053) (lf 15101239453) (lf 17114833147))) (node (node (node (lf 13221666949) (lf 3178773) (lf 13221666949) (lf 13221666949)) (lf 125906229436549) (lf 8412634141899923931268) (lf 1892455)) (node (node (lf 2951695242168969035784) (lf 3187075) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 8707655931444491223180) (lf 1695823) (lf 68727060930605)) (node (node (lf 963857191877664902) (lf 116559775957036) (lf 963857191877664902) (lf 963857191877664902)) (lf 12685058197) (lf 122610110882003) (lf 508966138500743216)) (node (node (lf 18144022470681) (lf 15436636262) (lf 18144022470681) (lf 18144022470681)) (lf 69823350956079) (lf 69825498701915) (lf 16980599021))) (node (node (node (lf 13490004101) (lf 3227943) (lf 13490004101) (lf 13490004101)) (lf 1908901) (lf 468418346611163204) (lf 1908841)) (node (node (lf 3025491222364862709779) (lf 15301927012) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11745452199) (lf 62128917192721) (lf 132507057823949)) (node (node (lf 10404224882845128286226) (lf 14362771542) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1531963) (lf 123709622509721) (lf 9445818463007429755056)) (node (node (lf 88521357631641) (lf 14228774996) (lf 88521357631641) (lf 88521357631641)) (lf 140200551866527) (lf 140202699612375) (lf 141304358953151))) (node (node (node (lf 112711552868493) (lf 3211591) (lf 112711552868493) (lf 112711552868493)) (lf 102815948431523) (lf 745549) (lf 15638257865)) (node (node (lf 46731190509573) (lf 117657945423896) (lf 46731190509573) (lf 46731190509573)) (lf 11216124826914795126800) (lf 6107603027) (lf 69826572574827)) (node (node (lf 17594132414476) (lf 125356808634426) (lf 17594132414476) (lf 17594132414476)) (lf 9224227824150619963546) (lf 549490837693284378) (lf 1859763)) (node (node (lf 1335331) (lf 123159530176596) (lf 1335331) (lf 1335331)) (lf 9445602264933595480224) (lf 15101272273) (lf 141304358904001))))) (node (node (node (node (node (lf 548899) (lf 141303419248833) (lf 548899) (lf 548899)) (node (lf 3615787041520735256611) (lf 139652204838996) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 811075) (lf 7181475939)) (node (node (lf 918820095555379332) (lf 3195211) (lf 918820095555379332) (lf 918820095555379332)) (lf 129205167022243) (lf 876635) (lf 1925227)) (node (node (lf 99516339626131) (lf 138548666662936) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607919) (lf 102157552558725185994768402) (lf 69826438324327)) (node (node (lf 10537361549) (lf 12885450816) (lf 10537361549) (lf 10537361549)) (lf 106115557187741) (lf 14967070875) (lf 16577781975))) (node (node (node (lf 1409392645) (lf 3211529) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565667) (lf 138553901154406) (lf 125905692565667) (lf 125905692565667)) (lf 97926681079912863791333380) (lf 486445941139456036)) (node (node (lf 1695919) (lf 3318163) (lf 1695919) (lf 1695919)) (lf 486415151055323148) (lf 486432745389064204) (lf 1941613)) (node (node (lf 47830433718291) (lf 131951865233436) (lf 47830433718291) (lf 47830433718291)) (lf 3959840787) (lf 14564368581) (lf 9372026984762365821102)) (node (node (lf 3468267126628559306774) (lf 1597519) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 139100905971869) (lf 14295867549) (lf 17114816731))) (node (node (node (lf 1368199) (lf 3227927) (lf 1368199) (lf 1368199)) (lf 1324114368627269666) (lf 12027736546106405347394) (lf 495452590436827174)) (node (node (lf 14026940553) (lf 1474695) (lf 14026940553) (lf 14026940553)) (lf 3288719403) (lf 1712335) (lf 68726792233005)) (node (node (lf 17593863946260) (lf 131952938975276) (lf 17593863946260) (lf 17593863946260)) (lf 3422871575) (lf 122609976631447) (lf 132507192074449)) (node (node (lf 18143888220177) (lf 17046683715) (lf 18143888220177) (lf 18143888220177)) (lf 69823216705583) (lf 69825364451415) (lf 1153060609606910140))) (node (node (node (lf 7379382255801213173892) (lf 3309867) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1400875) (lf 119310502125765) (lf 62129454243913)) (node (node (lf 10403111059) (lf 85772107743256) (lf 10403111059) (lf 10403111059)) (lf 16040583343) (lf 132506252353741) (lf 139104127590605)) (node (node (lf 102814874558611) (lf 16912908412) (lf 102814874558611) (lf 102814874558611)) (lf 549473243359428634) (lf 123709622395033) (lf 811059)) (node (node (lf 88521223381137) (lf 15301640271) (lf 88521223381137) (lf 88521223381137)) (lf 35738289045536) (lf 53332689952801) (lf 140203773386943)))) (node (node (node (node (lf 1335429) (lf 1157563658807279808) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 138552827412566) (lf 12013887651) (lf 12013887651)) (lf 1859779) (lf 15504023779)) (node (node (lf 385055) (lf 3342667) (lf 385055) (lf 385055)) (lf 1053944578930204834) (lf 1794253) (lf 7449960547)) (node (node (lf 99516339658901) (lf 102265050841116) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766673) (lf 14698602707) (lf 110620845065368920025317422)) (node (node (lf 6936696433977169445004) (lf 13893107776) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100906021045) (lf 16980386011) (lf 8389615707))) (node (node (node (lf 4630814725) (lf 3195149) (lf 4630814725) (lf 4630814725)) (node (lf 15369347237) (lf 139654889193596) (lf 15369347237) (lf 15369347237)) (lf 125908377215173) (lf 130307766132933)) (node (node (lf 5435957261) (lf 3162479) (lf 5435957261) (lf 5435957261)) (lf 130304007577771) (lf 14027432077) (lf 68726792478821)) (node (node (lf 5838659603) (lf 102266124582956) (lf 5838659603) (lf 5838659603)) (lf 12550824099) (lf 1761367) (lf 62129856946225)) (node (node (lf 10671579287) (lf 14362001475) (lf 10671579287) (lf 10671579287)) (lf 1564735) (lf 1008926177527169180) (lf 2072701))) (node (node (node (lf 40133852274697) (lf 3244315) (lf 40133852274697) (lf 40133852274697)) (lf 1035923583015338118) (lf 8486430125394151096454) (lf 127008828350631)) (node (node (lf 1204243) (lf 1597575) (lf 1204243) (lf 1204243)) (lf 7449468971) (lf 1712209) (lf 132507057873125)) (node (node (lf 14563877015) (lf 12886376512) (lf 14563877015) (lf 14563877015)) (lf 3355754518) (lf 9076770979996205891734) (lf 141303419314385)) (node (node (lf 53328528777233) (lf 116561655005256) (lf 53328528777233) (lf 53328528777233)) (lf 96114251527134608856825886) (lf 105785658228184424664121374) (lf 69827243532351))) (node (node (node (lf 42334217805837) (lf 3309873) (lf 42334217805837) (lf 42334217805837)) (lf 58827831877675) (lf 8560262142083443769540) (lf 7047258185)) (node (node (lf 1220629) (lf 105563317338136) (lf 1220629) (lf 1220629)) (lf 62125695688749) (lf 132505178546321) (lf 9298240007368016167084)) (node (node (lf 120409073868947) (lf 13087752250) (lf 120409073868947) (lf 120409073868947)) (lf 105016045559979) (lf 1008925627905540248) (lf 2023651)) (node (node (lf 123705863938193) (lf 16107044943) (lf 123705863938193) (lf 123705863938193)) (lf 35738289045536) (lf 53332622835744) (lf 9445881521099197104318)))) (node (node (node (node (lf 1335443) (lf 3227907) (lf 1335443) (lf 1335443)) (node (lf 55528357404707) (lf 131956428636256) (lf 55528357404707) (lf 55528357404707)) (lf 55531042054213) (lf 15504007331)) (node (node (lf 1187975) (lf 3342673) (lf 1187975) (lf 1187975)) (lf 59926672416811) (lf 1794243) (lf 16040960235)) (node (node (lf 99516339626117) (lf 109961632350236) (lf 99516339626117) (lf 99516339626117)) (lf 16174817457) (lf 1744981) (lf 140203907735787)) (node (node (lf 4228128799) (lf 125357211287616) (lf 4228128799) (lf 4228128799)) (lf 106115557138605) (lf 16980336797) (lf 8523833403))) (node (node (node (lf 11074117765) (lf 3260687) (lf 11074117765) (lf 11074117765)) (lf 99517413499013) (lf 125908377182341) (lf 1044961022799544484)) (node (node (lf 3288604689) (lf 3309935) (lf 3288604689) (lf 3288604689)) (lf 130304812884109) (lf 1941709) (lf 62129722662989)) (node (node (lf 118208171548823) (lf 109962706092076) (lf 118208171548823) (lf 118208171548823)) (lf 12148170901) (lf 51682885648406) (lf 508967238281003056)) (node (node (lf 14966579351) (lf 15301640259) (lf 14966579351) (lf 14966579351)) (lf 4362592303) (lf 1135030265628426396) (lf 8389607532))) (node (node (node (lf 9731907717) (lf 3178789) (lf 9731907717) (lf 9731907717)) (lf 1368201) (lf 44535120453641) (lf 9076843046387410583718)) (node (node (lf 1812127763) (lf 14228185172) (lf 1812127763) (lf 1812127763)) (lf 11879702699) (lf 62128917192777) (lf 130307900350637)) (node (node (lf 32437673631771) (lf 1474639) (lf 32437673631771) (lf 32437673631771)) (lf 1482905) (lf 119311441764553) (lf 8892402629997261095088)) (node (node (lf 53330676293657) (lf 131954818023496) (lf 53330676293657) (lf 53330676293657)) (lf 140200686117039) (lf 140202833862871) (lf 69827176415294))) (node (node (node (lf 95117487743109) (lf 3178821) (lf 95117487743109) (lf 95117487743109)) (lf 10994736881380318601250) (lf 8560262142083443769480) (lf 15638257893)) (node (node (lf 15944596496389) (lf 10201194520) (lf 15944596496389) (lf 15944596496389)) (lf 62125695672337) (lf 8855446076609906966672) (lf 9298240007367613317292)) (node (node (lf 18143888236565) (lf 116560715481146) (lf 18143888236565) (lf 18143888236565)) (lf 7010609527555859234970) (lf 8255168603) (lf 2056403)) (node (node (lf 8265006124671624773784) (lf 17046683727) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 12953575601) (lf 17248821471) (lf 141304359002337)))) (node (node (node (node (lf 1089541) (lf 3293443) (lf 1089541) (lf 1089541)) (node (lf 11611185315) (lf 131956697071716) (lf 11611185315) (lf 11611185315)) (lf 46734412128261) (lf 59930162520133)) (node (node (lf 1302663) (lf 3162463) (lf 1302663) (lf 1302663)) (lf 59926403915789) (lf 1679437) (lf 16040943843)) (node (node (lf 6641530511650192507012) (lf 117658213859356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 483379) (lf 46734747664404) (lf 140203907735727)) (node (node (lf 6375596059) (lf 139650862661696) (lf 6375596059) (lf 6375596059)) (lf 139101174472877) (lf 16980385997) (lf 16980599019))) (node (node (node (lf 13221798021) (lf 3195157) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 8412670172895966150788) (lf 61029808136231)) (node (node (lf 9731940489) (lf 3219847) (lf 9731940489) (lf 9731940489)) (lf 8707709976289488486540) (lf 663631) (lf 62129722466349)) (node (node (lf 963857191810515078) (lf 117659287601196) (lf 963857191810515078) (lf 963857191810515078)) (lf 12148056213) (lf 122610110881991) (lf 141303419363565)) (node (node (lf 35736342749213) (lf 16107044931) (lf 35736342749213) (lf 35736342749213)) (lf 69823350956063) (lf 53332690034719) (lf 17249050861))) (node (node (node (lf 10268844169) (lf 3309863) (lf 10268844169) (lf 10268844169)) (lf 1450121) (lf 468414498119122952) (lf 62129454243941)) (node (node (lf 10134659219) (lf 15436144742) (lf 10134659219) (lf 10134659219)) (lf 12819226795) (lf 101553310987325458780586000) (lf 132507057823917)) (node (node (lf 10404368998033204142098) (lf 15033860192) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638576050203) (lf 119311441666201) (lf 1007715)) (node (node (lf 106113677910173) (lf 14362001487) (lf 106113677910173) (lf 106113677910173)) (lf 864796144299262110) (lf 140202699579551) (lf 141304358887647))) (node (node (node (lf 95118293049477) (lf 3227975) (lf 95118293049477) (lf 95118293049477)) (lf 129204227498147) (lf 876621) (lf 132506789388489)) (node (node (lf 10182728842672787832836) (lf 123155503644696) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11879702701) (lf 5704933395) (lf 62129856929839)) (node (node (lf 17594132365324) (lf 126456320278586) (lf 17594132365324) (lf 17594132365324)) (lf 9224218816401005428890) (lf 1827035) (lf 1728691)) (node (node (lf 2617548835) (lf 125358553464916) (lf 2617548835) (lf 2617548835)) (lf 1597507) (lf 17248821465) (lf 141304358772929))))))
set_option maxRecDepth 524288 in
private def p2479641 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a0431d4c1d8eb61d7425b86970939306e2c0857f0a91306625884ab08dd305e33e8650952b1be454a4c158eee1fa23f8c409081611ba181c3150605017e02f80cc8fdf1fc43b687ee98271a04608c6cf181f18443194c0d899a131c3ad4c0b8d7a1ee2604c7b5180f1d8428d4c0589f614e2601c6c30d7a287a600c4d70e7916de33f86308b6316dc24785b097ff12ac3ae4bfd8f161ed25fdc1230a992fe63078be4919323240544bf7824616e42a64bf58d420a2a5f9c2350c652fc610f827d05712fbe13e821297db14042dd853497d71e2c3eb4811917a2044004487b917621ea5f4c2c906952f9e0968148905322ec4144be58f061c6c3284be38f06185c3c0488f911e12225f0c32907160d025efc3b117852f7626c846097b71a843ab4bd98a5a1dfc1a04bd78ef6196a5eac3eb17a70ec44c24bd18d6a1ee25e7c60b0c1a29725e6c7610a392f2e094812514cd2e8620b8ba09793135c2314bc788221a9c31c4bc58ed214725e1c12d06992f06221864494970bec5258094977f072c2f84833906602525dec2f5171d2eee3028640977304d40764bb7863e0ec41a54bb589ca1d725d9c3eb03ae0d5c4844b8f83a20fc2445c79d1766267c5c787a3130a0d5c48483b111152ece1a98b8e976308e41a04baf8ce618ca5d6c4d70be12eae1d88a74975303e4290488b9746222c4954ba78eca146a444c88909112e961d88ba383920faa5d0c6050c492e7e20b866d0c552e760eb8146973704b40a34ad395a618a25ccc3b107d52e5e20b8520972b0bd41f84b93845e18ca5c8c7750d0618ca5c7c79d12d12e361d883e897170c5c3ae4b89886a18e251fc353133d222e4e4879f13f228fa40ec489103a222a5c3c0850585298e3088a62970b10cc31b4b838ebe189a5c0c39305020b025b2c60f0cee2d925bfc60f0f0e112c33a865696fb1af45284b7b8c4e2de63af87b2961f1f1c2588b0e96ef03842c2817090e720dc45a887296eb1ad43d94b2f87362cba5b9c60f085e19d431b4b71846a10dc31b4b6f8e2e2db6368875296d71c5430a865096d306ec1f54b6787760fa25b2c2230c652d8e18280a896c31b3c5afc6110c612d76089852c96b7016c218847496b31dd43f54b5788222b6257cc79d15f12d56342875c96a70c6c18380a896a313bc054488581920b6c0544813902622142444b4f85f22d3626e873c9697114433e844c96931e2c3d941fb85c20de20fbc1f7013207ea5a3c0b301620fba5a2c6890d1e18925a1c4fb0a6d2d0622f80b508b92cfe3cb8362967b1d8c3eb4b3b940620044fe4b39878a0d3259bc80115b92cd627c854c966710bc3184b318e021cd2597c7f915492cb622585529657184c3194b29910e1222593c31f07620d92592c23306812c8e1c5837a96430f6c1ee80a8963f1fdc58ec5d70f0a1fb258dc27d06fd2c661d783bb06f62c5e3d187a9145d2c561f0837a95c30f445704b138b821f5a155c2ff015109de15082ab0d1a09da588c3af07d92c3e3cf87a109392c361eb83d901512c2e13e82ba96131fd43e34b078c1e18c2582c3a5044a0d02581c23916031ba43194aff8c1e18da57ec6db0c652bee18686e30eb92be638d87ea95ef0d5c4634af587620f9a579c44b0f0e153a578c78b15df1b0c3d94aed8ede18ca575c76d06f52ba6572899695cf10bc31b4ae58c0a19843144ae3803a1024205847489770ae415d84bb010d2b861e980a895bf0b640d580a886070c0c0544add8dc61f1a56dc42f0c712b1e3bd8613158e14b256cc4fb0a3d2b5e3c2854c909b22fc4264ad582162b12569c7650a3d2b465688309061a266a568c931062e251a567c6e90f8d2b36117868304c9218e45f8862959708ac4a149ad935a0072551caa312a92b2646b89dd01512b1e082801c958b14340764ac392de232400e4ac18fee2652432c851116a219255fc9610cfe259255ecab715770d5c55cc359129d2ade4778ab586a623aa559c7850fd12ac618b875a955f06cc0b84aad878a1f5a555c7030df62aa604a8489106622fc4434aa78a1210442964aa58f3a1f1a551c23313a92a86284854e953f07442f64a9d8f461e0254dc60f0cee194a0d7c1af01ce04ea54cc5c10bd92a5e0e483f0952b16e43e94a938a12153253fc5a114fd2a462848548951f0d5c4aa4a8d89f61472545c04b0295209604a8053106222f44124a8982360d02543c6430ece0d3a542c7630f692a0e03c82c29077220c411c095104620ea540c20d049d29fe2c8849c94fb0d8c3d9829707d129ee208851e94f31b7c11c863294ef0b0c15f8209052129d60eb83ea94e70ec45364a718a261e02537c3af14db07441f54a6b8416186a534c17f02f601b40ac815714cf002404a8815117e20ca40cc009102f206440b4a658c0a189a531c58f0b3e1272530c09901360f7a52fc0ef068129760048489102e22ec4444a5b87361f1a52cc7910f69295e35387b294ab1a9c3dc4a538d861ee2410c00910462082063c0c704c929463c887b2949f0c343aa4a4d812a0bf4525c831117a21aa524c22b0585291e1c88373057d2916104828b0933126400e4a438ece0d2a520c12d0a7128fe2cb85ab093928f612287030c8528ee09885c3077228e629b8769069928de26985f0946b16ec2f64a1d946a28743328a1e946b19ac3308a2494670ec4518c2f507d1) (ReplayFast.packedGroup 6 0x446494cd3877a0efc40f4cd189c2204c4484ccf8dce1b54653c959194d33360eb81c91241332e07c851c999308f45c24cc78f2e32e2662c4170c51330e1da83e8998313642688cb2997f1bf444d4cbd8c1e1cf439d86a70df218c432884111977110422e4cb98e021f5265bc81f10fe111a65ac6050c8932560088c94996716f42e28aa897af2f5c2a94cb184da18341034caf89fe049406e4cad9276251c3708c9b8022326a655c019116932a627f851c994f006c00c801111a1329600d80190022235a651c57902bd21960af886504e52e7e35c8b9e9943025445b870e993f0cac4794c9d89a62aa264dc0190036229a64cc77b0a91325e00d801911bd325600d80191585324e00d80191175262600d8988992309bc4364c8f8b721fb2646c4190a4120ee260883b0891322e17a873c99131a9c3134c878c6e18cc259843a990b1e0c390865094cf26cc4f18a6699070bc43558aa895070e445414c5d904622a2618c7210c2a1a925dcc27d110e006a5a5c33118ba0062594c331186e169c0b380190f560dea575c54b0a9a1e1c2274ac58c221e02540c331065e125a53fc06109de03324e4c105177127163d689a706f527063d48378937b181c3b549b98ee62baa4dac6090ed526c61988ac4935316143d689a9135b0cbc1bf49a98f5a125c4d3833106fd195632a876f0cb1269e0b784969347277413e82810022262600c88c292a709e413e889d01510876408881910ae2224360821c926b263c1408011131e09f4140801911ad23863fe8a7e803b238400e491591b62622479c8e312a5237e46088f291af232c49a48d1918e2452461c8d7135922fe46c88be917b237c45e48bb918622ea45ac8dd116922be47288ae914f2314453489f91a2227a467c4c91695127646a849c90eb234c43a440b8092102a1ffc8cd07fd011e0238a8088a31324228444d89921132227c4c9089d227646a889c8893130422444478982111a222c4c1088911262018448888f100c22344458806111224ec8cf0939006e00d849c8023004424e40198032127200ec9c1003926264da801c92a7271400e48f391e6007249ac989003924564a9801c917f26c400e48bd937a007245dc915003922d64dc801c915f272400e48a7926a007244fc9a3003922764d4801c90eb269c00e4497892e0072205c40b00390ffe1ff801c881b103400e448d891a0072204c4090039103e207801c90e321d4438486990ea21a2430c87510c1212e43a884a905721d44154489914e122204ac8a70129002645380089103229c440481b916a206a283c8bb0a0d217645d885c90b322ec42c48479176211a420c8bb108121fe45d887e913722fc5944815917e205243cc8bf10f120fe45f883e905f22fc4174831917a20c244cc8bd115d223645e889e8a0f22642834839913a141a41ac89b0a0d12264468488812b20e404a48319062025240fc8350129002640f80089037206c0044a7f986229fa3f8cc0d0fe121b6262886c979f101c5e74b0f88122c3a563c40f158d298e2078a6298630c4461846358cee18d24b7c97512dd2d6e2b28b5a97031b645c04b6f8fea2dba640c66114c92d2e2058b4a960b0cac5824b39863e2ce2283c4050a0d1c46262871089c312fc27044278802109a387c4c50e1d1c4e26287128ba3130c2e845cd898617322e7c4c30b9d1096200842489bf12fc26f44e3897e138a442c4cd110910ee204843a80cf010c03344f5898e13d2279c4c709e513de26384f6827f011409f413b808a04ea09ec04502792a0616e8a808e4b1334392424f808e093a2f1c4cb0bc5145620685148873102421c443d881210f2393c4cd0e4d29ae2078a6a8c37103c30d45e189961782228c40b08a11136205844c8e531334394444f8816113a5fac2e117e92dde0c28b76835f01140d74c7f92fe19a44b84c7d979a1ed263dc7870896194263cc4fb18ef04b429b4c75909220de41b809498631ff46184c73825a0d3a57fc67715fd31c63b7863898df183c31942e9849a0ba2636c12d12f1205640a800898d71be43214c698b721fca56fc41708b903260648ade85570c2c1554c678c26084a632c7670c4d0c4e18983010151318e13e8378910f1eac1bc484f84fe084a40bc15f0012205c427486d89121c3c44388bf1161215643688b510a931862c1857f0fd9317e25b84b9057d23264ba88c898bb1eac140837898b712ac62cc4b70eb1315e3ba863898ab03140204c5394b225aa628c6df0c7531263d586970d3a31443f54a7f870e312453f4c518ee60de2627c6810eb931362e585c71551312e28c851a98931ea41ea8387060e1ff45a9816506ee0dec3b9832f17ea1faa623c7fd0e361d52429c853012931163c287f290a720c445e885298871b7c117863a8aa31c843f5454b8a961dc42a84c41847e0d2a439c787089615421e7c3cf10e6025241bc8b5106d30fe1a48538987b1a9c161437d8e362d645f2437786fa1de41bb4c3b842a0b0a61cc44108e530de2c1858506f530d603c818e983b0ebc5f588e515c226123f8c7f1183910fe204843e98672ff44a54c31870a29fe1ea83fc92df25bc53f890e985f19e438d875a8b6b05d42da4c2d80c60332615c04b08ed30a6091834e984f13ec28d4c258ec21ec228cc7650a3218a2611c1350a9930861178afe8c6b08bc3078634983f)) (q (ReplayFast.packedGroup 6 0x1d943124e838b7a17b2740c4d70bd136063038d809cef1e0c73b4e7f8ec61eca73ec5bd0bd139ee20b8ad29cf3204443b84249cef1c8c1eb87ea9ceb02ec2f84e7387762faa738c2cb0be217b405d81a5103d39be42e881e9cdb0b34164864297cb19ec5f24af98fea1e0c57c4e6b8ce62c1a6c8c6731b2139a616182b90da60a420efc1ed03bd399e38a861518f5399638a86150ca539764ba85971cb9398e1868b8683bf077c0544b938c1e1b7c5c94b51985e39645a84e6186a6253272fc0b3016a1cf272ec5ab19292fe63398bf89cb7175c3fd87e89c631ed43dc878d0d8e38c272cc71b0f061fa40dc87ea816302d405885ee9caf1a143ad4e5580c611ca729cc250a3521ae1db83b910d5320e3c686b30f6521ae418886b0f6a1ee43c6878f19062aa436382fc9ca311643124c6d98da052a727c6b51691393649786c312f9392e17c8c838d76320a724c4430a75391e45085ce9c8b06dc09d4e43825a110c29c8769069d3906195832d158538fe3b485389c7b04b42218c049c7704b40a54e39829238de07980fb102938d607888189c6712845544e319c56389a717c60f0c26093a716c7710a5938ae3c787b49c531aec3dc4e2787d20fc46e383b703b22aa2712c5c30b762aa26d1c5b91b45388e221853896f32de43124e21877a0efc5544e1d8d56387270fc2f119062aa470ec78d0f65386e38286fd1551386626b86671661385e116807f05860ae434e82909c2b072c2f64e1381de2fda708c66708861182707c65f0e022eea5acc7830e361fec5ac865a9c1b12c421d4e0b8a9e15240db8e0981be04ea703c4b1087d38162f3873a9c0732e43af86409c031cc464e87930fa937fe418882d00e137f626b85ee9bf70be41f84df18f2637c26fcc4fb0a6937de59e834a9beb0ef417883ee99e71aa46794df38e0232e43ec8793196537c63ca8aa89bdf012c2304ded8246152a6f5c7650c8137a630a87809bcf1e543e94de588622d7264ec4dd1939378e20886db0c7537863ae875305b61ca26efc6b90e6d37762e085e89bb71d846d04dd981f22e5a6ebca3d1795375636d87c7161e1dd43184dd3896218ea6d1cda30fd13746113823b0931373e30786569b9b048c2dc8aea9b971a0457e4dc98aca14b2013c57902fa05ec01380729b8f0ee46e2c1c507d536fe16e8dbe9b8737044798c63865e318a6e0c33102ce0dea6dfc20d05152d8e18c8b629b7b06d409d4dbb888a36e643f888897ef051c5fb85ec982f1dcc3be8c169b6f1d8c3ea4db58a02140c52e4db38a7214ec28188191b6322242e4881e9b5f0c8419188149b5b109443c88269b5704545f04da9885e369431b4da78bae2a426d2c77b0a590e661cc890e9b471be43204d9f97f21c6c6cf4da18b821f4a6cfc53f0fdd2e9e5d386249b3b0e8c08383409b3707542f8468f8d1e1daa555c73d0e6e13742698aaa9b3303bc28f43c387860f0440f4d978a260cb43c04d9588ca1d4a6c9c3af0fdd35b64f18d6c9b23183c53c4d8f832a068c2f641938766064c1f54d8d822e041c46149b5864a26d26c5c3271b1313fc3b5419383260d926c3c6070c4934fe18f81291a7d361638b87a50fd1360e26284c10c06183c32089ea9b03222430488189aff244c5544d7d8882154a6bdc89b1a4e33e45544d798252051a6bbc31f115935d61e287d4915b0f141b546c98d92122624488ac9ae713f428d470b8e161f526b8c9c7155135be4df8aa89adb26cc5544d6b83a60fc26b4ca1f14261fec5114d67838604a40a54d658dfa1f526b1c921020e045c48a4d618d761ec26afc4bf098617a26aec4050802146a6adc4bf098a1cd26acc60f0cea18ca6abcd071551355649c89331551354e4f389b71551354628787809a9f07245ca4d4d809e0532596c7871659352e37d86409a93074c40f4d478c2618e26a2c67f0875350e0e083ea9a83072c0a34d3f87860d3267bcceb19ee1adc44d4d3d81e6147a69dc9f50036004400c88f2931327744c44c978f421e7c47c8011192d34e63cf87a1194932ae6998caa9a6f3294370899a9a6b1b8c3768d309a671b6c3738d3193e2006c0088019003932ae50f89e90dc2006c0088caa9a5f259436d89609a5b1e7c3d08ca69a57075c1f84d29925a1bb436c8ca69a4f0f341e588329a4b06840a34c9791f21e7c3d08c96839f073c2f84cbf8e7a32fc26e88329a47041c08b88de9a430b343ea4cfd863e33f268fc39b074e244268ec7f9100a286a560cac1133d346e68c8a2d1002286a68cc7f70fea285a68bc4bf098a1cea68ac4a10a41344e1d283a712153446206840f0f01343e25f84c30bdd343626985e89a17339c41b88a5151a1732684cce70b99341e20284010a3d3416682899f0fea266a682c7f9100628b22bec4fd0b7a15f240bc579102d340e4198ca9102934060cb81990fad205e06b881699ff131426187d299fb1014203876a99c31e5c2e28ce0997f1cf439b84d3197d33ee3cb83c719f31c143ea4cf799d618ac20e889a99eb1be43294cf38d6e2222678c3b5198d33be14a8b3e99db1c043e94ceb8d52181c3134ce98246051a673c4fd0a39339639d85e70fb1338e37e86a90e6d33861e487d68b6f10ac2db4cdf885619d43184cdd8c06189a66dc04b02992626008898899b30ed45d14cd782b20da2652c98f1949335627d8cca9927) (ReplayFast.packedGroup 6 0x21aa12fc9f10dee30347a5825f14aa27d43fa87bb0f8208fc4fc898f0926029c052849509160f841dd834b063a0c7c1bc8c949e9b0bcc5544f4b8ffa27e44018eb513e9303637b89f104b2094c60646f792761bdc7a54f47875e0ec470f87f29e7b226c17682f3106530563f789f88def27c437b89ed04be1a9c2498495195630544ba8f43131e3d1c1d8831f0d4e1fd479e4f4792ea263c05380a50996133418f83b107be1fbc79ec9f90f2e0d8c1f48295190130563538c15071e256260ac7a30c0a19844ac832906fe3cf40528b7706811d2e3e483e084bf27c424980a7092a3d2c6998cab051a0a2c6df820f04123d1c00b87a3014e029412f874b0d0a27344ac838f06820d4c5bb835706f623e409d83af07c230544f08e93978604b47a7425f898e1334749898f0c0a005c3d187af0d4e132405380a50cc218942088959071e0d041ab88f902763d341bd8b1907c21fd46068c1504be27842398bc3025a27347a7c7691c453d360528b769e9729544fa489d86520d04085811d11393d261918125069d2f5e3c38bd69e8f27b437bc67b0ded3d162d5859700353d0e1a989589e7f0bd45b34b1b875e0fa24d6c4d70e690ad64d6839104fa0ad410f84b7058126b61c88015001e2c6c13e82b500363cfc4d64bb98ec60d2a155c39104fa0ad45dc832f055605941bf84b71d213d0627d8a4099cb33941f74bb9872209f415a821f05810ad600a800f16360e4404282b517712fbe1258bee9e7f0594155c01505562fc279ec2150c4d2e2611386eb17113cee3c58b129e731b5c79c42b584fa00540078b1b07220cbc042807900362b845908619135a1eac0d883e11d1e0b9c15a86a49e731bac00d4f3792ca32e44b14f35896e1f1a799c3c506952c6e1c881690f5a2a0458d4ca981e632a2798c7950b7a1f4c39685e893830f544e043d187a20dda797c4f90a393cb66dd86409cd71ea473544ad8eb612b43aa4f2b850e26b2794c6cf0e2e1d62793c66f1e4b105c7424f2384520d02790c31707f93c7e38b87ee9e3b01fc1614f1b8fae0b543e94f1986520d0278bc095116d3c563d583d1050a0de2789c7750fd9351631c8633096235124d6c7ab13593c4613c82b89e1f1eb4786c16906f5221e34e88869e1703440a54f0988720102783c6d10f8d308e2888c229e0b0eec5144f038d821ee2780c6dd0d9e34ea77fc82b1105214e42981da9dfb089411b88f297df0cbc30b821f17dd33d611f8cf49df71b943698d3a9df30a0436987150d493bde3bd86309d9736943184e01897e38025eec04f17b936ee2018dba995f03cc65749c58026271270fc7a90f4a1e9c64a46f78992133432a46ef8dde124437b4d7b85f2387a681cd071a05345e67f8d7a98af12fc62b4d0b8986342a54ac78715292aae68b8aaa9ce3343c7384ea388023b2a660c4c31981386e2628e1a993b12fc64e4e25898638926d8c4c31b6131362618c4c9967130c6594dbb898636ea5c9c673172539e62008e789c2f003c70b4d9f8ce6367a6e1c3911b8536d62028db49ae327dc6b84d6f93de35ba6bfc9191afd2ee61978bb89cc71b94731437d8f060df2658c325196132be1918cae938b1eb44e24ba18cc62e82735c7fd1d45396e3c28e5a975f183c5d74d9d865a36722bec7950af9337e3078cde8b6f1b742db49c98a222722656cd331959399e33c8e669b1b1b6c7354d3582363632691c10f1a4534ce36c8d349a3b1b546994ac19a3a2b02618c7a51861321630a8c84993724ec64d4c9592ea3252748c7ab1d2139061948e40919f0124467445180921142227c049089d3bd63b6876f05be0b9c3524ee193f200447704d4b89fa13fc4108883111e11146a54ef385020dfa778c42f0a593bbe0e88bac9ddb1b643e34d41825a3502775c30d0ead3ba626b866708b93b9e26b845c9dcb16342cc801a9dc7208c45485ce9dc327e400d8019115d315e3998c569d4b0f441bf8209051527160b78331002e003424d89c51d4a0dfa76fc667088637aa76ec0b9016e1ce26f5cdeb0a7136ee2e085bd1b753b6e34186309db31ae417787369daf10bc5afc68316bd373e33b8dce9dab1e7c36a87c69da7180c3b28a7b0c6d1136024844c9da31dfc2a44ecf8c2e092c3294cb58cc632d2662c6630c0a3312766c4d903b217c25e0c6630c0a2f02765c41508362972764c5c116261d8429a4ec7807a10ea762c78b0fa53b0e30282430c893b0603a818e9d7f0884118840c9d7b059c4d8443d8a5a12c421e4ebb8d7a2d2254ac44b18f62a542a44eb9877a1c343ea4eb783a2239a75ac6a716913ace1108231115d3ac65fa87f29d5f1e8c194838f06f52bf61198afc9d5b12cc21f4eab93260bd449f4ea993220bd449e4ea793320bd44a24cc7878a331a752c2df05153a8e1eb8ea18e3e1faa693cd27106617143eb4e9f8c0a197c3134e9d865a235a74dc6050cbe190a74cc2f511d1315e64e87310d292c3e36d8b0f18ae1f1a74bc5d50f4e1fb2019c033087d2c8e1948b229927246c6494e9587761f5a749c803156119663c3867d08961962748c7a30f5a34ea747c2df05c6084a6a8c7a70f0a354260ac4c9099613343c28c150aa53a3624e80190036103420588bf0bae1e142a985490aba04ea199c01b0032004424e83331a213a2e5e687b09d130e8c5444e878f1a1abc3d94e858a3e))) (q (q (ReplayFast.packedGroup 6 0x1ea46e04f7d886e3dee11d8638949f19ec5274f798f4e17743f440cb819613ca7bbc3af07d52c061178b009eeb006446f44c9876e13227b9c1e7015122d60088019003622d27b8c28118613dbe2ca8c1c9edb0e4c3e349dd802227727b5c9410db237527b4c42b00353d9e3a98b4b81961d52232cbf90db63634226846516953d7e5628c1c9ebb0ebc37c85b90fdd018603080a89eb31e743fb87e89eab05041ad48cf8cb6233c32949e58b1a27927a5c7210c2a196a4d6c67113593d1636a86389e8716946ea4f398a2e060c12f4ef9983a18da772c39506f53a362d285931dc13916288878093cb16642aa89e5002200642058a909c47004400c801b117d375600c80110036245269bc4e10bd1307621b8435093a305600c801b08112f5e00c801b002222f25bbc6130f012d8e21a86eb0c752d4e38d8e5a96a31fdc3fd8a2a910b11bc3ae8753009222125a5c71b0cf21d4a44fc01b113d2ca64cd86d11a6d2c8602280490a9d2c564fe85a312392c462d1892a961f1b642cb8988961b1c6c3294ae187522b3a559c3af1639298e2d28ca493f322a42e849f59c8a15224f8ca410ba1027604e8f44856b027415a4303813a0c0a4f6c09d1e71279604e8ee48557027415549e1813a2c3a4eec09d1d190cce04e8332931f02745a841df813a077a4bac09d1ba9256604e8b62802302740084019813a006249dc09d1651246e04e8b4a8037027400d40c9813a0322470c09d1641227604e8b0c90b7027447047bb813a3072189c09d0625199e04e8b52899b027453144cb813a2b82054c09d0151132617883e8892b1ea41978be282e7063c2c281728927027461b801900221274688448b8c2a1eac77c425f940a24a42d385951a75060e2d485930b4a324a053c3bb14e902963338443025a37aa04ec95904be3d0c4c7818312ea0274519893a813b3d0c4ac818312ea263c42d89f504be02744458e2319e227b47a5831f188102767a18959030625d44c7825f0992029c05284cb099a02743be831d0ee60f7c1d8834b0fe608fc4fc865b091502764ac822b10b627d41d28f43030625d404e89dd131e097c05380a5068203bc1ef8a8d07620c7c4f0834d069627c4091823f13f22f5c245ccf113d9060e04e89dd10b627d44c780a7014a132c24584cd1d220ca41c78493127608ac0c18be10f7e03bc5bb8a8d06f6278455983e08927097c17a84948307216c4fa838f09163a443e383290926029c052822b03062f842d78b770fee2c5224ac85b13ea0e3c2458e9105262c6c7af409d90b627d412f898f091616a42cd891b13ca074444e809d1d220e3c3dd409d90b627d412f80a7013a1254245897515ea0bac17a893b074a08ac53b82bb010e003c148489d90b627d42d4891b131e166c4f287bf113a25d453684cb099a0ebc1da8c14913b216c4fa87bd0f8a16a448d898f0b3627940e8825f0f771eec49d8f5f05ea2c423ddc0a504562f8444e8b7704fa1eea7a3c1d71729388e42d89f50f3a1e8c4fc83b512e937ee208847295b30be46b549f18996133462249e985f20fba4e6c1d91bf5073e26e81ce92a7135c6ee48f99042220a42dc85b12b123563c88b7490b723541a9898e8013002442d821a91ab23e44f4418384560ca446a80a5013a36741a0811712a61eec0c182c091f3097c47c8c0b127523e67ac895906ae23e41198f470ede2f841c589f11eba1a9c3d98b4915b21d844fc84110f061e1431b89ed13c21a0c0968e23139927c63b6877305d609841f48aed075e27c256ccbe101de0e2c3b687b316921d8c4fc878513c22b645e189dd075e318c44e4f4794b225d412f895904663d547a382eb05ea24ec52a8f5c9e8f2d9c1f48f4713f13d761c588d5014a027424582c305763d3c4a98d9d010d3d567aa8f5994b225d27aacf550f1627e47a38f5913d327a45e8825e9eb3256412f8f5b146224ea7aac95904be3d544f48f5b1d4a24ea7aacb7504bd3d4622185349dd710743124ea58d7a1eca718cea506f52f5e26484cb099a2f5a4f8c2af06f1269671b8d0a898f08a411e850d081912f61198dca84bf1334263825f13e23d443a984bd100e1fec4c789f9099a131c12f8f5513e112f67ac89f5099a131c12f89f11ea21d5c77584bd062e263a25ec93b13ca0bac4d284bd1c613bae4f88f5104be131c2668eea9e8f132c24584cd1e8d3d667a889f1099a131c12f87530fea27e4401898f1eab1d5c1758b669ea33d447aa89f51eb2131c12f84cd13e220043ac82eb1eba0fa27b2cb771ec708ac5f04f61877629b27afc329014e029424a837906f60a2c5bb820906813d664f28f511eaa27d44ac8f5903ae0d5c47c4f5984be27c426384cd07e20fac17587590fea0eec4fc4f559ea23d547ac89e49ebb132c26683af077627e43fd87ee9eb708e45f04c999932196a7accf5917fa27e27acc25f13e2131c26584cd0ff61d643f782eb16353d567aa8f509eaf07644114f5593e21974340867b0d0a27a44f689cd1b8e3a1c30289a5097a1ee43da8ecd0d821e3c5548e6d1c4d3d4e20b8c089ea3097c4f884c7099a263c18b87590ffa200c4fc8bfd13e93c761168f1c9e9f08b401a82c29e97132426687750eda196a799c31f1e6530362ac8a908f83105c31547bb87160ca405380a506fe0ddc3d483e084bf27c412f84931a66295477d46f785e6) (ReplayFast.packedGroup 6 0x10bc5ec84c70a59407e0898ac6a00f401c602501980ca10b4020500790fa111a000c0011fd9380e3808e029fef2fcc21d4fef85ea330a7a2c6111e893fb61ab895e80030d5c000894e9f4706ec2f64df78cde2d1241cc8211071378e36c839305022e0415d830b010d00061ab8fc706ae0eec00090189b730d5c48640018b520002650c357194d2bf633d8afc800300046034c9987760faa603c3571f8d2ee65fe88f28cdb19b435c84d719150006155800115752bf63078afc90df1c1c34a486d8b2e329241fc661177500061ab80008f970eec3e58dc5087229b441f47cb90da10046134001800205044a8886d12ba301c149895712a20eec6e287cb12c22ee43b18323167a1f5463a85bd03a221ba5dcc3bb087237141a5883f03a23a0c1f78c990be11f2e6e2829312ae25441dd901f0f9624342de81d107de21bc2f887d519322ee2436c3bb0b8221b46fb4c078a5e0eec4968ff714da25440a08dc5107e0c8c63a8c0712c120fe1a5883f069931d63b483210a3a146c2118fec980f301c29783bb203224b44ab895102821a0c3e585b910e631d459c834d20421d8c3b48f371bc6146a437c3ef0be20b344374c99859221ba63ac3e91b8e0bcc1768c75026521b61dd901d0b8221b46dc8a3b1f461f640ec844305a6401c650443983b239d41f7400180020aae1ab895a80032aec813835707764074811829312a2000448681d1153e0fbc7418c990be100062af895512a214bc8118141203e25846258001129a0aac086843880030eec80e87971e6633843ea81ff05a60002155c7af05563fbc468501f875208bc2cb85ab1a5a407c6535023a046409e2b484531b7240961ab895c9b730eec2e08db91f461f6459e863f0695408e2af8c078776301c1ab901994da2432603c52f028205d481183bb1aba363c603883f06961da419083230a3614740169018980f076476683ef05e624da41fd01d107e14743b090050faa21241698836907f40740688133108a212441f883701fe0b4c0168c06a0470eec80e852f06a20d343b18321167a1f542e282d3028235740008a8ea04308cc11a8223129a3e54468501f8c222b3c6e5880ca03b131426187d8887301641168438a03708b41325019903621246c78132989719bc6254f1185fe3c4280bc84702650ac60c78085056226a42d6501596e611326e6cdcd0fad40061bc900106fd404e30b832f153921b62e083bb1d2a1d8c3b087930f2a0d2c51d85350fb217bc169863f09ab3274387886d1172135441140cb81961d52808c2370931403e2c98c1c8913128c244500d886618ea56fc66d15bd402e70d8df10fa940263ec87d70f2a386a803c7d90fae1c146868df0a00b13ec27f8132a00732742f85001836205c209bc1370a953ffe1988a709ffb1b444c44ffb874e0ea44964fef8f460e54081833102ce37041bf828104f23fbc0c780850b2e00627fcc33102ce3bcc00c4e018b2e16ac03f823b1702004264cc5c510de2c2e16482cd1b6e0d2a437c0bb012a380443782fc844b089458547cb87761f642628c988d97181433085bd15ca105c20e87cb0faa32e47dc87070d963fde0ec8f2d85e60fba3e5c7930f963cb27fac77317f532661dd87d7167a1f643b087930f2a0d2c16985e90bda146c2508f57111d2fee18e877f17f60d32439c44b10e6048c64c4419846e0d02000cecd000220cc1a68daf0ed210627f9c2d3069532663c38351069a08fc3b18b3d0faa16e437c8c988d973204572841d091312243654ed18ee63b427cac1031f293d0e2c98f42960719d43078b029eaf07147ab4c07980e1f527cac331026a3e5247cc8f9088d3fc61988f949fdf06ac1f04fed9036210c07f4fe38f121f52000cecd1b1e20cc40f8fe3108e00040994feb883a309a7f4c0b910a53f9e1948a9c9fcb1ba47b64fcb816e3f2a764c6f9047e19526dcc52f1d923e8c2608db8887301fc21c4ca19d2a1f643c984c519413f8e6ae88151b5e13fc1a680d10a393f861d28bb09f2b14447ca443d887a00fc2964fdf907e21127ebcb431fad3f760328fdb885e1a0c23a4fd997e610ec3184fd78a76110c4e74fd38d0a3f4a7eac39312593f4e277847694c7164c5314fd18b1214527e7c38b12913ebe0b28fae9f9b10bc33f846e9f9702ec2f74fc9830624727e3cbfd12cd3f1626785f09f8722c43884fc18a06034429c4fbf844208c448a4fbd87d60fa405b82ed10a53eee110823111ad3dce0ee8f729f731f5475c870719653ede14b86269f6b0c4c1614f6d8f463db27d9cbfd14093ec62018405135e170429a4faf83ba063a7c4c5971f113eb6221891680c30bcc1f84043808601827d5c01302ce30d40544fa98dc2329a7d3c10d11a13e960df81cd103d2206440885e9b8b0efc6e24fa38b8237e265bc4c1196d3b262018ec9135d36e62e08b131d92309c2f487930f2a111c2508db89f432ff44944f9f89623e72625c41718962e5a20cc4190a353e766c686db087600fc5d74f9b8f461f1a21cc0410b5610e27ccc79f1bd13e5e085811d1a213e560b380ec88bf117c5a080509f2716947ba4f9192920e744944f8f807a18da7c6c39f159d3dd6008801b1ee93e2e3d287a700353e262d580109f0f043402a81e702a511963fa84649f0b133c22e4f838dae18e25aec43716b915463d285509f031e9c2ee87f29eff)) (q (ReplayFast.packedGroup 6 0x168c2998db900561cac70185330b46239a6f1cfe90e792b7e0ca8d010ec60d32299c53307760fac2648de315be25326f1c3bb203a3e9442e8cf1033d2b7e1ab88ec833f0c7c3cb90511e65066e0cf819b167a0d32439c9630cb2255201acb81006a378a397c41d0d6e3a12299c3bb07d20fac17582f5037e14cc82e45c7a0fe24b2299c72b1c060bd417882f900560d5c496907f12a240742f28823115214cc4b1907d12c2171c3eb87d920121d7c3978eea8b8f25442f28feb0b8e1e5439887d48b8f16e42f2901d104622a4299896312a23fac2e3895d107615744398adf12a93fae80e88231152402c7f585cc8a671c042998cb8a0bb1cac701802b11d623a4115839320b941f633b907ca0ff1974332866b20fd352e27d8d4a806303dc01850818cde1f0269bcd5f1a6d402e80e900a8063106c01844d5898a13527f4c4bf1fd1417e400905e891312fc2444de38922378a6c0c4071b013eae1c88faaa0970ed453650318722412a1c9c393206137962b28de49fa7018c7e94225871608927fcc3911ff13b963d18ee4984319dc6104b898c262e227d3c10f1f4d3d0e2cd8f429f031e147c04f798f0a3de22a8c7830aa13d2e3c18f4a9df71b8c77d4f018db63c0283fc96112c641f63078b009fab0e3c7ea505d8b3e417283dc2f920f307341f84e0397fa380c51589c313e60eec6bc80fb07d61324795814320e336bc1a649e993d200ac2f281c901f241dc6fa812d025220dc4528d09179a1f5a6bcc9e90056179483881c11af141c65e69070a0ef072407c81469c072ff44b38bfd20e914ce3ec8e030ec61e541a685330b9941d61ab8906a0a70eec8294c6f8cee31ba4f4c1d313d141ce70e89331aaa35ec6b550538f161f5482987b2978b2f1447550718faa1f5c3828d0aa0df348c4a3506d84b61d72538c7ad118e23445408a70a0d71bac36b8ca6a0d318cc64386eb0dae0042833c6e31ed9419634c861a9e57070479550638dce326a44fc0190022227a830c59f0f3e1e84649505f8f460e3c3e38f350da241762c78f74a0b70e9459b859f192d41662c78c92a0af01540665055846e2f826a4c1c11a913ae649481071d71348e1c682b51a45414e39783e8a0a30d8c827c203048d413620084070c493c367488f0d1a75348e6918be1046e0074825c5910b423fe67fc87ab003141262d08010806301b410c804d0061411e1198f4c9bbf0bd46ef50458d021b6c26686309f4f040c7d35043844223ca820c41d0a353cb60e68f2ca057100c20386409f9f13ec7a84f4d899a372a75bc6bd124d15ee2bd84ff02c533be1c78fce978b23b41c588e88f9708ac1108231114d00ae3e5802b0f920f8c4af8bfd1432000447f83a708d70eec234441f85da3d32015c7cb0f920f8c01583bb17fa286420f846b12f60c7c6778b8c88d71f2c1f187c9000223fc1dd895f17fa286420f821506520d040778c990382074c5e68e95178a1f52234cccd07d500ae3e587c907c6145c4af800111fe26cc4a0822b07762ff450c841f08d63adc4bd8797063e2ce47998d3f0faa1f5c5e18123024a08fc0ff82d314120024234802b1f73074c6854f2b83a620ca681c1851e5533d67998cf50fa92cae1148b2a8f971f241f1800120560eec53a83bb17fa3ee410a87c907c600044838d03208203bc28e87690f953ae675c8928a057029c4755029807210ea7dcc7c907c63ee2808c6df0eb93ee6000841f20513ae608b88f298b73f143ac4bfb98be12e462d8a7785c229da5edc1c9193111ae0e480f9028e05344f1851d179a2a343b484fd077604a474a834b168e1f542e682d318b9107e5ed841f077632640e981c108d62f343ea87d7178b342c1698bc5069511ae07d80f302860d341a8876306421f541698a6688d316e41f782eb08d20d04077814d168e342a234c7730efe2fec2a9857108d211ac1324eb78652248446d87a3056a16ac6b18597068237547fc90109d3308c4110801c9a47041c08b801c9a4303bc66dccdb04c9339636d86810ead31d66908a4c988314840a6802510552f6e053841e8d971b445ed441f8002339448288eb11fe31d41dd80ef11e223dc3d784390a3a107c3b4876109f624043eb87d511fa312c36586f911ea240c620865898eb0eec00088ff11d631d4681c3a71d6e0faa63ac8f111d6410c8208901044208c446f8a6d019e31d43e5441f81de14743b087d70a4210446e288f111ee36344818fb91d72345420f85f11a0607440fe8d2311cd339600088ff077623ac47884391d323394673851d0a421d8427d87d5197240ac47e86f912061074209890111ea183c33e8c7a99cb10e46e288f101de410c480866b0a3233ac28d841d201216f46598e1b19c9410e475823320813a661d28e9907d141064758341063a1f2a69bc8231966225c69b42d185a2190a81fc6ed194940f637c8756905714842f8814d016a345422c84e100a620ac44b486d8b5621b2815c7d520561f5a7a6cc831e9940ee058814aa07313a43ab503780960992672c2f119c93e7e7cf8d8ca06b13f427f815ea05f3cd481750338f460ad446d8dd51ff22e0403f8498a0631b6414082baa05f30dc2d7502d883a1482815c5c51c3540a6053902797fa241a811c4fb0ed53cf63ca85bd0fad2f666e38f3d1c4d00060008bd8a043371c6418f4d1c4d2f661ab8968898f) (q (ReplayFast.packedGroup 6 0xbd435e8738955f161c5574ca3856a1064457822b1b39106608b841885471b947a6400786520ebc01580070392075c6b890a305460de477e8d71000e075c0e981c1075e00ac1db8e2b10ae3b8c63c48579c5600ac0e481d70546428c0e981c10652398c42b8ccd1226247c67c8b1d12461fec5d8892701de328a42bc3290546428c1bc828106f63c3c0b28857093e27746ea485786520a8c851837b02ca3c3c1bc828118c638ac7d289b31ada358c67c8e1d10ad398e715802b064a38a48394d71800e074c0e0802b1ae21ea43d587ad138e3b8424f83b7106638ac641889a9ae3001c0eb8d711c56320c5858e62a03b045c11e83409ae3001c0eb81d30382072419483af00560edc7158c83161635b46bf8d71208e0e34787837b06f2059480e5047935e2aa280ec7850bae1fcc3508fa58b422772151c7a90f561eb450d82a312553bf650d894b12560a0478782a38b423b82038c7a91e1e37043f583790a2a2fd4108878080530a9c151802900e1398e01583b918f204b42e78c051142100c44d4b0b8d8e1ee2102c205069d001e1f88b0b000d35a64d989c7135e09d44df4cff86ba0e34854892b124e09d44904b0b877238ac6048d5d0f72129420f4007800e33fc5854d498f6a1d846654b0b81f20ee45854007800e33fe16583f099f338ac74388211551328e70e8e291aad001e0038d25000e2c2e1f8814d1a0e38ac0598a4d144738a46bd48699c561ed43dc8c091aba1e34252881c800f0ee4003485786520c945d88a0b144635a450987a91639208620e8c08864b252c4a08947127e1ea413ac7fb1639001e13a90a306520fc4715883110ae03ec0778a4d1c5235ec83980071762086c828427587e20be4059814b1c560c946048d5d0f72129413a43258f1a1ed213ac0fb01e60d744478869104209d41a4832118121ed43dc875f0d92188c103402b97fa0eec1f581c103920fa405b8cf916162cdc01585e51306270c3cb87d50fae0b348238d491e5603cc07d8819109a0c94651836499f32c2c7e38b0b07760fac0e48bfd138607041f480b7166e380c01585e519f2252417690a099f324a41c6822b1cc63e94818849b0da63bf259bccff0f1627ca2bdc51d0af605ea585c02b166e33f459b8b0b19b2253259bcb0b17b60eec1f489e900560fac05b81c10bca33e459b82ed203a3cac82381431aba416a63ac32504da2cfa59bd01d1a262cdc497879718e92cde59b85a320c133e605b89810f2e1f541668cf9208d2c2e0158b0b17b633f2585c02b0bca27a41c78b0b17b641144df89ef128e0eec1f483eb05da02dc0e090a19e56411c0a1905b9c6e0c841a65047979a342c3eb4b0b871e1e8c1498b371a460eec5858926a08b20043d187c71e6a168c857502986563fde1158340849309241094fbd84420d027dac7ab21413bce3d58ef29f4b164469d4efd856a34ec77e88f3050201fc1604f4d801601fc11b8fb4980f12d48144be982ee1472266c86113d2417c6038be903b613348554c0790c227a485581db17d2417c36d880109d619fc7a644cd8db613342cf90450d023fda5f4cc0710c3409c0ed89e9120a42ac82388ea90ab2bc44ff41db83b6214e15588fa83b7076c4b081db06ae24020edc855077642ac2f2886113d240741f483eb016e076c56f876317d2214a430c855077642ac2f2901d07d62b7c7de4855877627a45858fa520b60eec43090ab0bca21545478685216142ce4b1844b12b942c62758567100242c242ac9e907d2407442a50b187d20bac2c787f09f4b0eec4f4905f10c121561f588551f49417e1ab8964a0b70eec603886083b702dc3ea8d01059a076a585d01d07d20fac0e681bf161629327dbc35712cd218685588eb13d22414813905f20b623b44748797063e218459f86050cc20fa414a8fb69f4b06fc0e684170cde0bf41768fa5107620a422e845f212603f468a50af8da2416242ac417184d0bf65d0829b1989076e17e885503b542b6009800b11bd42ae3e483e3000200ac47d50a992f20e3448f50a786960d341228243179541b605982ed104936a62178683046618dc6d4876f0eea184c7cb4a85950a0d327a6d06d1e994296851890d072224b2851c38d0716242a84dc79702ae171459e8364a027404c84d50a18d3a0dfa84fc6d51311427618f8bc2a1372a74198840aa1331b7431d509586524252359c6c70d66223a84bc7ab158942561c68a88a12720c444884e2a1231b74318508f823a042c48a508d8c16190271fc12d1c7d422e15a8d351eb537363cb8dcd167138fe71f8bc2803b0474085801ca1131674493508785e23522764c12d1b6e3b241a85085856a34d280fc42f0d062b9c80f8da8a107058c0be403f807e102283fc7ad0035410e2d385951ff1402e08e810b11bd3fa6334866113a935e6118904290c30c7c7998b3f0faa0b4c349819f0e1e218445c4cf982862ce24f4ccf91fd227a40158cfd8b46243267cc53320160eec6bc8cf912da1e5c67e505d9462344a805cfe906520e3c1dd8d7901de0d0410a8233201641462008407136e19ac314500b877635e42998cf981f60fac80e8143069a36bc3b18cf91e5535e66bc85329fa31a8c108861a93d314cc1dd901d13d136de6db8bc281d703ac7e84d118022006c6884feb86823e3c6434fe98e56380a775c04308e114ce015872b1c06) (ReplayFast.packedGroup 6 0x12762d19077121908160b984b303f604b4015888b075e12745a185b90fda1fd41028964893b00ac44587f709390be679a87c70d2e09c20fdc1fb0fee0be4102cad91c6613ec01583b7025a33e463c8c051066208c20188a90af6075c51b8b9d0296389407d8205104a1a2c34889ac8af704b427d8d0b0b9e03ec2bb820485f31fd427d83af1a32075c66583b1025a051c493898101de0e9c1948f7f1d320d020fdc02b111614bc1d782f90af61dcc3c183b1025a315c1d38b1f1e6a1f1c2cb872b168616e43f786970e4a07ec64a4c578056222c27d851718ae332c4874c57871e40ba58fc3a70f8e165c6998b1f13021b4472e4b1f8b2e0e9c3e38eaf06f2221c0b2809d0bc22fd43f742f98056222c1d785a30af61dcc3c182f90e560ec40968c7920ee16e448787ef071e0de4170c6a105c21c9217cc57b0b1e0ec43b9802b11160ebc58f8981071e0de479a87c70d3a0be258fc12d07620ebc2cf886718f232542dc8f1e90cf0e3c83b90448af700ac44583af093b1fb42dc8c7884e31274138451f874a2b3a259c173000e259c00383b113060ca409683b9076e0ebc25985e5168641dc494838d1efe35e41a080ef1f72051a259c0070762260c194812d075e286483b8b9d125203bc674445b8832370a0b9c3b102e50be668e8d330de109c600c8d1082e705cc1d7800710d2259c4ae8b1f12be075c22d894d12ae00ac1db83b907e20bac17a82f91faa24b4631827101f224347bf88d100fe08b478e8b810dda07e62cb8ca682e7116c0038869075e12cc4c18979163e25ec0eb8007130625cc01583e302820edc1dc89cd1e8e34ac49782eb074a08ac13880ef01f20d04487832d1c82385c03f809b014607e40b94271812a219c41b88a5103e20a40a68ce70a3e17441388dfd0006014a259c45b0af60ca40038869075e12cc5078a09071e0edc1dc837904ce075c4ef802b07c60fc417c8eab04560d04077851e8967116c2bd83af09663abc1c78c5703ae33347bf8fbf071e0ca40c2834098af116c25983af000e21a475781550af635c41d78329071e0de413381411d5e06bc677832900560edc1dc8cf907e20bd417c851f01de0d0411587cb1fe2242a28fc837114a339c0a68d070ba217bc6fe8825004a147c3b0876518ad33be1c7832912420fc47bf8f0f05ea3efc4a085ab206512ce2bd800710d228642598f4719dd12ce0038a1903ae0ca41d783790e562864471878507c6203c3f687eb07e216e42ee85df0d420b8417582f51a7602a4392894900fa08ac6fe85ef0586276426784b30cfa018c22584728af7001c43483af0af60ca450787f7071e3cd43e383790d3a3bf22bdc00710d20ebc58e87f70af633bc1c68cdb85ea2a5c494457b800e0ebc4348b1d0fee1e142eb87f306520de4350857b01f2336a2bdc3af000e21a458e87f70bae0ca43c287f306f21a840038869075e0ca42bd81c919b724a42d08f0c8af70ee41db800713e60ca41d783f1172a0be44a4883718c608ac42883410af63ae222dc3af000e3d3422d8a2b12ca26041db83b906520e3c50b8cdb01de03e41a089271efe3a6266dc1d707e227bc015814d19ce02cc41b88a50ba217b222dc3af000e336c3c288691e4a260c4b987f508b61fac07c87171cba243a792c3af000e336c3c28f4d10d233e422d80ef01f23c944b3890d0fea1fb43f585dd0e2e3e962d58ca69e4b1e1400383af0a2e0ca479287f5071e1fb43f58f35208d3c96194892919d30e347bf8d790681336e4348a0f12ba25e43fa838f06523cd43e38c370da2388a22dc3af000e3d34434878508b625ec4c181d70fea1fb45ffc5b90bd9116e68383b9076e1e1400383af19b6259c4af87f508b6075c3f687eb1a5e25841f885dd0e2e1a041758bff194d336e1dc83b7000e0ebc7d28cdb08b740b40eb802b07e2053467380b3106e20c45548a4d114a224435885d10bde138422d8f2499b70ebc0038fa503ae0ca43c2851719d2336c51087f5071e1fb43f590478bba1c5c249809d0b5d336e194823319b61fd41c789e099b71a046088007075e34ec1f88f811aa20bac38f871b0c26093c66d4ce98f0a33a451087f5071e3cd2674c48f028208cc3408f01175e18cc31d877b085615c42278ce90a9d3e963c28a190fea0e3c3f687eb1e6a177438b8dd49e9b21a45a88b1d141e25745068979071e3cd43e386d11dfb163c71148698f3a1ea44c14007800e00ac43489689dc71c6c3f94d25832e3492719c1a1034a2d0a434c00710d20edc1dc895712a238cc4af48698bca001c1d7802b07620edc1dc8e2b12ae25444a68df90f5225943fd8b1d12ba04b45a185cf10d22292102ce371b5e08143b54e6393be411a003c00717a71e243da4007800e00ac5e983b11cc6001c4b9896d12f60edc1dc8e3383ae17c46958e2b0f6a302405d878d1c65398e1d88e629ad7320c20f8d6a9cc73b8c00383af12f235247318c790b721fec3f7896f8e2e25ba771c3af163a1fec1d88e63800e26044b9896d076e0ee46fcce291c5638746bd8d6b9ad62aa2616c9591859001e00383af0e7233e64f181d71a1d1ce601589f70982130c6fc89df0f0a1ea4241848108f6024c048808d098a12fc2eb8b1d0fe61fec4f787391aaa33e4591891902aa36760e48d7181f205ea67cc329071a3c3c6e083790d42318c82488748e73))))) (q (q (q (ReplayFast.packedGroup 6 0x348c4fe87fb1567302c50147398dba1d72038c00700e2256a192c7a9156501c60038a05127a26ac4ed8d231816001c4fe8a0300e225dc18f83b1178627ec3c285d71b0a2e8c48e85a10b222622038c007140627f4502893d064a27ec0968c831a66072448e838d127a281419489fd00e21dbc2c8873918ae1ee239cc2330d020d0431b8c111fd63da469a407193f61ea403883af147216e439c4d33800e27ec0968a031356276c3e483f107d6051c0a582f305da0ebc1dc80211066208c2bd8daf1172114c1a78711089a08fc5ac8a01088619a46f54d2383ae0fc4179886b14e90c9629787a9000e2c7472d83af07ba0c945d1891c961f3db42c98d3287530ea42d58b0f0f8d342e7b7852c981f1b5c6074cfd845e3d1267cc263019933be11587a906522f845f78f9699d340dc0a54cdd983a4242656c4ab0fe1328e25b86f298bb090c40c473f97ea1cfc1c0863b086e269c60e4c57940a1b0c4ff4b87880610044d08ee913752d4e7158888962334ac4e6886a95bb08cc84a4a838aaa369a524c2611655291e81c80a8936b26d421349dd93da18e24d2c6b91e4d219619180088d1b34cc65686d1128d119e56b84670aa507ee3fa8adc830b090c00441438a1e17742a6402b80ae08b402040078056050c0038a2f13ba219450d81c91621001e0a1802b12d2050c01581fb1256271c4fb80070d1a21944c281c106520e341f481851946252a4b7c0a911c23a820a1c1fb0285215e2778b5484eb1a145b741fb839221920a1c14310ae050c67e81fa828709d40a18ccd10c9050e13a800714ea001c0fd896f134a0e9c4f1814312f6165c1f482f5128216ac1159032934b001c53a8d1892df0e9c015888b000e1f1c79a859712de0fa41f582f503ae3daa4b7c02b11163cd43e3800714ea219e6ea86d1142d0be668e8cab0da2287a0d5c1ab07bd09d601581fb0fee168c48c89131116001c13a892720ba25bc0a1891f121e163c3c285d706520be47ac427583f61fdc2d18275123e1e142eb8d850b3e416213ac5a3000e04b45e18867063e243a0fdc1fb04ea259a103cbcf0c861a4c103427583f609d2158c8a50b9d09d642b8275000e0fac0e082b090af27744af42b1800e0fa44ab895119ba259213ac5e5000e00ac13a885712b909d6486852f0b420ac429787fb0f52164458e8e5b07ba09d2432c00707d507ee0fd886512520e344f98143130521960038865122624641f5868d0382243c62b90a490cb2774003802b10ca215e1f583e91c5607040e9885690cb0e3415889dd0d1a25ea158c2b10d1a168470f42b18d1a0ac239cc5910e7107ee0fd886513e6270c4b7c12d000e2d0c5e1835107d60fa419082c90382074c0eb89a51e5521960fd800700560fac1f48e2b0382074c0eb8857825a38fc63c83510982173c1648c5c83f707ec42b81fb0d1b1e44003831f0d19215e4f98143863e001c1a6834b1a7e0fac1f4814305923cac4268bcd06ca40d428e468d9a7e0d341a5836506c60fa471587b3024a0b24101868d052e21920fdc00703f61ea470f8a75121e16844bd41fb800e0ac419481fb0d4e215c3dc892907d60fa40eb8a1916a20bd44a482b504563ae41a048578652001c52a8929141e215c53a8a1890af1e142eb87e90b221a5c25b82708563001c4c1897912da25cc4ee897b07d60fa40e08cdd13021fec3c285d712de1fa20fdc1fb000e291c15888e3125223841f583e903ae0bac50c8a8316a10ac6003885708d20ca4003851719f227744d988db11c20fac1f481bb03820bac0c282b093bb001c53a4857800e1fec42b891312320fac49381c1099237e242bc7fb07ba001c1f583e91c5607040e982eb10ae41bc2648e291c3a35541158591170e0aec14089dc948f0f6c1ee800707d60fa40e082eb148e24a448f8913123233347158185121629245118926949308943c285d70fd20ca45a98717049e29244ee8d510c362ec411c82c30d023d3c04380bf04c9292625c8a48948f001c1f482eb07d6075c1ee8a4711c6283c50c88e10f0a175c3f4832514562a0e17a894904562a0a523c00707d20bac1f581d7038206ec194851719d233e44d988db030a2384158c941056a106403c8a831ac6291c1584ce9800e0fa41f581c107ba0ca467489df135e061449f82b5083240c445f4ce99c56001c1f482eb07d6074c0e083290f0a175c3f485910e72215c8378e29099238746aa822b170e0aec35089dc90af38ac17a8b0b19060bb46b747398fd21c5c2d08270864b16442d082758e2e27720fdc1fb000e24a448f891907d607040e981d7199a2c743fd83e90e72249c178885683f70ca46e08f0f06f2001c19281fb18c6106414083ff10ea22fc3c28271093e0fac1f48e2b0382075c6bd891504ea348a192c00700560fac1f481c103a6075c39c894912660c9449c8cdd9c5238ac6bd473980560bb417a8d690e723d3450c4739961638ac6418d6d0e7235aa62bc3e9030b2c2c715841e82e7012c6fd400782e600ac4b481730056001c517888b075e0ec44c28eaf071e0ca40aa8d9d125637040c28eb306812e765ca8a2c963f12c43738b06935b0ec44bd44b389f2332a24ec6b919ba1e0222dc2190c4d081630d878083f70ca422d417382e612cc0fd8957076e0ee409682050f06258c24e895f03ae0fc471e8b9d029603ec2bdc0b31049) (ReplayFast.packedGroup 6 0xca410882a9941e04b46a080f101ee36bc40c8243069d084660887850a121e04309873f1f0229ac13842059432075c15483eb0762260c1948a1903ae0fac1d8886913060ebc62b8a271442198430285090f0a0504102878116b208443f983810df206bc6be8640840b0f8c40784690fb61c5c10242a98f0a25241f182a90a7f203c24ac71b08d328640eb8468890b19ec3c2871b1d9e08cc3078baf16e23c04479832d1aa111a61f585ed075e0ec42dc88690fe50aa62ce8cdb16a1070615882a9038224fc09689390f922c4468585e50ff6251c56c84c91849070615482b100e21f2454387fb03810aa603885090f0a0ac41f182a9126624e4234880f12821cac0eb83f114ea2c741d783b110d6048c4978fcb0f5216e456b85530aae14fa234c7fb128e342c6998939126607247158a2307e10aa603882b107c60aa44078469176a323c1dc83b700c214bc3e4895f1a1e348c41b8485114a174437b44698552125453a8a7d08d1125615483af092a075c6668add135912561d883af1906342c48c80610e560aa428487850f9205041f882eb12e61ea419487810c8e12542ab89e50af614fc46d81af0a820e043f982110d461c7c145453f8f0a14fc771844e91b70ec44b989190a121e142a985b90fbe17742ef88db1c2a26ec6878d229377244c08d90951fe2088411883fe91b71e141d889730f52142419487810c061cac29787c911b62a0c4dd867b190a1954138824d096e291a541c329075e190c1a482430296051c01080ef14ce033c0788fbf19fe0d024f2c9d31342272c691457b8cd219bc4dd860f142626dc4f38d22892b1e143d4850906521e040a08495024606bc0a3838101de08443518da517ea12c47c08270892b1f2439580611232342c64186470f0a1ea428483290f02180c5508495088226ec227857b0c81191e2628f170e2115ee19485090f0a2c846d489e50cc2343c4db8d22892b1e140a18aa10a122c843d483290f0219ec24a864f1cca3e5c13884b11b490aa63fd85550a12175c56b81230b3a0aa40e48a828553342c48c8061172a052c0a389bf13de422401080f11066208c7158daf102a35ac359834f040607fc03782a8856301c41588647129228640eb896718fe283c0968b951456270c4f9806107e20bb451d83eb0296051c41983af18ae00844948daf0af603c41a78453102a11341218a270cf60df263fcb9514560fac2848785075e0ec462b898310d20ca43f587ed0f021c5c2ee8b5904e21e1428487810d3e1c6c30d82330d0229aa323c2b10f92191c588ca8718fe24cc49c8941162229d263fca87127224fc4a0812d03ae2c72543cd0b1232018463f8a869a170ee46a14c7f83ae343c6918403080a29044d74a87941204b42e7406183a60182323c2b10c8e1e145438c8f076231fc3d48972991f29d44af4c7f875e1fb42dc86f7176b075c4af46f78bda257a323c2b10c8e01c43c28a8718fe0ec437b8bb503ae25ea63fca751462285a5dac3af0dee075c6668add871a42547bf8fbe8def2e541f889bf13de1bda323c2b10c8d2796284878516420ca46d489e48c8f01c43c28647150f250449c893314ea34ac1d783b110d624bc7e587a9191d191e32381d7199a29f653e897b15ba27965298a128c8f2464284878507e20fac17582f3075e0ec41dc89730f520ca43f587ed0f021be438d87170bba180c138849f1376191c0a58147004212dc4f28a87205619041a18243098220cc20f88150f1e03543b549e58f520ca43c287eb0e2e1fb42ee82710cba2ed44f246478f0a1ea428483290f02180c1d787eb0df2048c1a486470c8611044f28557154126ee50a89bb13d6348a4f2c7a906521e143f587170fda1774138871b0a121e0432e89e516b2186c1198a6a96b3005c1088aaf070129ae7af909893cb1e143d487eb0e2e1c6c28483290f022794535909492e725ec4b689731a45279608d865d0a1208cc6088add1a16367c63f42b18562259c158894900e20f8c4f28b59039216744944c57875e0ec44c1838d212a3dfc6bc4b59941e04b44e189f3172a0fc40a5814707d628ac17982ed00420ebc1dc881f106615ec6d78453069e113411f8b59144e110c12185390a0620624f2cc5713c90ac61588d5587c63d522e7cc250982130c29d43258806101429c42b180e20c942f287c9056207044a3893f025a2b646b184c9127224cc1f883eb077220dc45285cf0f6638ac72541c18bca1f240e0891907e20fac17a82f3077227bc6aa8a0c85631cac1588939127e04b458e8d63839234ca5efc31f17bd2c760a583f107d602cc1db83b9149929f63c8831f076229f2158cb1d038307240e081d30bca1f242ce82b09aab04b4612c837114a1ed42e7c7610f1e173c29b42b1856224661db82ed07d10ac6641891908fa1b1c61282b0963b3ddc03083eb076e0ee464187b90d4e1b0c3638e2b1aa608cc3408c1115da18ec74b8c1c923338ac6bf42b1923e24640968837056214da192cc57064a35541d783b1163a1ea44974d55974634ce2ce890a864b34cc5cc83249a6707242ce8a839d6e1ee2192cc0b13020c941f549e58aaa175c2848ad70f0a2c845418d3313ca1e9458e87e914c206d417380a89a67175c3c287a906522c743f4878107b61a7c326872498af175c3c28d8513c901c60038a0500e2001c49e89ab13b6)) (q (ReplayFast.packedGroup 6 0x2f5c02288d9012e028404f88d3159223342f280150016004c0968bdf1192166c4718049071a0e2c68588bb118a072448c80610b9e0faa024c8cd012e028404f88d315922f5c02288d9025a2f7c0058e410b36238c2f280150026012445d81c907e2052c1f58d0b059602cc2e7c3bb0b9d012647180970142027c56480151a6a2a247fb88c5038208cc4728af111b9011604b80a1013e234c56488cd00920114009859d0a121554590854b0f0a16e455788e51532232c2cd88e3155a23243dd838313712a6646680970142027c4698ac90aaa1424590878511ca004c2ce8049008a152c55785b907c63a541f0878b0f2e238c75788c891a70054009800b06a6235c00388c186ae23020c0c18106ed23364638357118e00540058013215a23346ba88c2919b231c4698353119a236400a800b0026245400a80130016235c28490ad009201142f685b90aa61e1405388e4945308e43088f8291a7231c00a90ad0016004c4698914919b00544664881888e22041234a2783aa40ea512cc81005e1892469c1d717ad2336856800b00262454050809f012e2334469812d14522b2451381d714762a640a3814b0bda17c401085bb016a28941a8907107de0b244194a258142027c04b83af07620edc464873f11c6164c2d48a249453005457b8a29215935d60038bd786a6232a514c007144f232c1a988c6944b027c00981711d5e231a50ac6b50e69280609481c3028d277626688c29333006c148405780ae406a4bfc7a90fd61fb44bf8bf506f20ddc1988aae92ff005c1978aaf06f51d363a7874d0c65258e1738728928b0e7c77649258aca3f72435ce1b10d61cda481c1651dc922f62c9868c840b258c1a989991aea25fc1028a270f460e3c19483531332166c2c985a50b5228545eb892503a225143e38903023a042c8008287117925164bf8205144e0e3c1a9899906521b6444386d1075e289475383ee920725fc1948205144e0e3c1a0859b142a0d4c4cc85a9124a07441158945172a28943fa8f0507d508161ab897f13ba24941c68353133235fc3d783291206001c50090951fee08145fe8a2893bb0d4c4cc8d7506a626643d7897f06520d5c48181c907d60ebc1dd8a290f5207041c5822b1fee21a463189dc93d70ebc1a6497f86a626644bf8d9d142a27ac6bacd9f140127ae1a9899913d635d26cec353133225fc1d88a6d1b392b561968ad49b3b36744bf4d9f800e367a6cec353133227ac6ce89249b871e3c3d84aad8f2e2ab24e0c329138106f609481bd028d22363b78f128e17386c76c445981f205340a3852119ce2f342f68bbf08b202d409480250942109c43b888d1062204c2e883cb0e15369e3c287ea93bb047445e44cd800e1332292c50b0a4a277237bc6f714d90f261e4909a93d727ac0c9c79107620c7c5c683eb06960d8c0c982c9016e39bc8274d7f8236043c6bf4d9d9b3a367e1ab89029b3b289c4cc80070b5228026bfca01000e240a58ec791171a2c743d94d7d8d9e1b7400849ed93da351a4eec77b0a1a27742064d758b36289a669ccd307d6421c1f44d7190061f1a432c6610c0a3204312802f10ca429a5a1c66908862d0a6b7c78309292d4e6418b0b16a535b6341900c896b00e425a843e826b144409a854e9ad71a9c7ec41a1869e0d2c0d081329ac7003c1148d4494d713247148c15077229aa60ace1d1c5638a45548d7b20f110a621884291829350e80f86831fba2dc4111840a9a67250c5728944987b30f44984d0f878a373267fc6f919b71e5c6ba4c8f85be1a92646c7910ed531fe2dc8e4898af013c0ea814a987b1b6481f4c258cfe25d25dac0fb19192d6669c85ab122121b648886d110d92d461bd82ad07012d0e0968e3f1bd63d7429d4b1d85d630f2588c0e106f52c361c68910912b21ec44a4add89de1d6a56cc7ab0f012b5e7b088e690c3218447d4aa187123e6a543c5931f252a0e84a88e694fb1bec8464a6b9c560fa41f581bf1af5291e1438378878f0dbc16f8288859f0f1c1b182cf0fa9288e33d89f18f062c324f2c681133526ee37586d700310a3e3ba8611051e0a2c16f837a92e71eac80048f989f62d0c29a812f11f1236e29b8535026232da435c7d30fb20b2c6f8486982162f823edc68120211cfe0eb85ed034a343c41b88a50be217443dc87b509461e34554812d06491bde0eb8bfd1a560b2c71587b90f6a38542f88d0f09461d843c681a501762aa441b8403114a27c2108c1c104220ac2102c1c1040a0ac22bdc23d045210322a0ce871906250a29fc7b50f721e4472644958f4a37a2242c7910f660d8c0c983e9058e0a5c52642a9888619a43224205855235e41968007140a14341198a210456252410a820516a219ac35c8a330c4e21a43018780840b081451382a907c614fa102c233144208ac4a48215000e081450242a9846628841158949042a001c5028783144e081664086b916a20812108c21100e225242428b51092a289c102ca1903ae0fac4a483f105da0bcc4e189f31a16315c1028833103e0aa4494449594561e0c24a448585ea336c234d095171a260a108c0711292084417a8b95039224a462b83e8842308cc0388a2b04222fe4242901484232d4450c81d700e2289c119894911c6270c4f98d0b07e20fac17a82f305da0ebc1d88c5714562d44419881f130621a449486811432) (ReplayFast.packedGroup 6 0x112c09a48678c2a1fa2001cfed1c2e265450c88ff000e27f42d48e17132a23fc4908003052f26b45d140039c2e26544af8a190006250411588ff000e27f45f080351e85000e0018e17132a23fc5448ccd1729055617883b707dd000e47f895f0006282450b8e17132a001c4fe8a1902aa286c3ce8867071e2f7c4bd4155825a0eec71f8db706a2110437c823f0c7e032e33c86528007257c47f8e17132a286454489211a360e3c4bd80030f3a336450d400392be286468d838f12f6385c4ca8a89124223fc66c895f1432346c1c7897b063e0e944a08e17132a26b447f8a8912422b54666800713fa0a5c2848a1713c6286c065878514261e0430183e705e60bb469f834b012a08fc42f89d31366007c0018219122a055412349b3869a04944d989e314ce429c10b8c891a31274e330866f0c2a19644e94e338aae1c8a68dc8ff1512385c4ca8ccd000e27f450c8c991116219e4338a1895ab257c70b8995000e27f450c877906520cd44bd8cd910cf346c3e38f350b26219a544ce17132a23fc00389fd0b52286214bce17132a23fc00389fd12be28641958221052e0e9c54442979432257c1958e17132a23fc00389fd0a122b544bd8297153a1e14235c46b14352b564908e17132a001c4fe8cd915aa286a70fc61309792b5650c879d12be0cac28487850f020a5e30c8f4282ab0c7c1a683e71902048c14b8ad502aa0d8270bc35312bd37ee3cf844f0e2a1a926fcc6d51dad378633c8de09bd3088c7a24de190060c5c36887150ea9350e2b28d4281971cac68d8a1b0db61a042d28f4316de1c5c76b80ca9a331cac68c879d0cfa37426eac3b3037e0faa6e8c6150cf2373e3f587e90eaa3d9c0dc88e105b20f7a6e6c13b1b5306d40d483fc9b3f132c1bd453d8a7a3e1a6cec12d1671092619782830491364600b827d056a4002377c2930ddd34c6284867b0f0114962d285931a61002e00585248af7002c2bd4429801610a26c6c00b1ee5343e0058d0e807f002c01f4d438016350a4b7c00b12dd31ee0058c7a9aff002c6d44d1180163442616c00b185935d6005901e898f002c2634d6f80163e5a6acc00b1d7d263e005898e83bf002c0ef4d33801637424acc00b12b1269e00589a69503002c540440980161022207c00b081d125e005849695c7002c571449980161262206c00b081926a600589a8891b002c2464aeb80162baa064c00b0191238600588e0913b002c44e485b8016216a189c00b0625199e00586668997002c2654ac780162b1a054c00b015129160058a448607002c1814d0185c219f267ac99b19df0d4c4b24cdf8496194a5dcc5c51a0217b24eec5570a91058e06b88df06ae2342090c00b09323ce2000c00b07c6035c46f87c90002126467789dc81af04844798bb901ad04865dc88d1000e05040b18d35117607241f583b10241058e5dc8a5901ae22bc468800b0932123424b8c9511e63d8c0e040d7915e058c07780d682c7002c00388c311a21e742468497093216a40b18c951c820e3c80083411fee291405183db02e23aba0b1c00b0932001c4618f4314e6060a06bc00b10ea126400388c317723d0c0eb85ed115e0fac0d283f1059617c405d8837114a20cc426818302f6051c06b85790ba2058c66f8cf49773002c5dc8007118612640538f4299eb002c206840f11a23f9c5ef8ac28243002c46f80071186048407788af091a387c67a88bb023e07247cb8785173622fa67ac8df000e33d44614121824233d419b811e99eb046c4684121866e0482677c5e51e85337e3c28bdf117d27d634284ef1ca9258e4fa854e8c7b18f44b14be58c7a3f42170c63d05c108165f2820498df31bc1024cbd9ade0812511ca230409125624a8204990b18f469949f193e208125c3c63d170d31ee6778204963f2c7c1024c4fa0260812623ccf504092dae5b5820498633b241024c2f9d9e0812610c63d20c9305e83e820495ff2bfc1024bf99f3e081257ecafd04092c0e581820497df3e741024be39f32081254dca9b04092f5e7b88204949f293c10245518aa208125d7cf4b0409119623282049727308410248cf919e0812245c48b04092cb6596820496ff18f479b4b7397de081254aca950409196632c820496cb373c1024b219cee0812583cd9104092be631e8de095ef2e4c102498f931e0812579cc7b04090df61be820495932c1c1024aaf9cce081254cce65040928765d7820491cb2be410248e39b1a081246ece59040923665fc820491a7305c10248cd99be0812465cd59040923266238204918f30c410248c5990a0812460ccbd04090ba617482048c6b18d410247bb985e08123c3cbe304091e0e5b282048e532dcc102472596fe0812391caf30409093612682048497092c102444b8896081238ec71d04091c8639182048e371c8410247158e2a0812326c64d0409185e30b82048c97192c102467d8f06081233dc787040919e633d82048cef19dc10246758cfa0812339c6750409196e33c8204808f18f402346578c7a1c92127c63d049d195632d82048ca7195410246518ca60812327c6570409192632882048c3718f450e46158e360812307c64f0409173e324820488a318f430d444f8c2a0812050c60f0409027e31e8450812f18f439440618c7a113a024c6730409011618b8c4e802b0c241fe401389b61cea005c8c71182))) (q (q (ReplayFast.packedGroup 6 0x19da2c5c7750dce12c431c4001994a006400d80110001047e0ba811e868f1d9c1a382a88b1316242c58780898b0c4c16144c391d2001c49844c184662b2a25fc70305de1cea241c5d10903023445188a110fe226c2228a7c811b21ac046447b89da07d400144298ab61522158c5db0fdd02364ab898d011a33744ed4093814208cc33b86328123155c33d844b155e306c214408d9abe0ac473589f70ff627bc4ab8483090211ec0498091011a131425f84c11aa639dc39a8d830d4e2cdc1198adb1395130658e89f3098a12fc35a8e4c856321d415889e7163a130432e8e890cde19844f789cb09d6130c38a875b12b2176c56244c391ee21d2260c8751ab6130c26089df0f76158c49c47bb93be0ac44f387bb1396398c73747bb942a27bc43a82b113ce13ac73589f70bb6286c4ac87ba942b2c744f982b1142a279a158c875056227bc7448957178e272c7338d5b199a277a6adcb1d13e6175c6db89f6978f255c59bc233098a130425f8d8308ba2f1c39a48f78afe166472a42b18d02255c1198c11163a21d41a98357131a23dc59b89f70baa0ac460e880e988f08cc60848759ab6272c43a85991cd627dc2c68e551b0a19f43c28c469ab7356c43a8599085e19fc5b0858d1ca9356e6ad89e71cc7198450dc6051435356e58e88751ab61664731865b09d6000c2c68e550fe21c5406487ef1589398e4e589e70906120423d80930122023474b8e630cf621d42cc8b1d0b1a39546c28ac49d2f356c3378e6f92ae2c7426184c1097e14d459b845d09f239bc4fb4d5b898613042aa856313be24e66ba88f690eb2c744f989ef10ea356c4ef8e89098a12fc39a86a70d7a24e46668e409cdf10447374d5b93ce2c744f989ef0d6a356c744ce770cd6279a73bc66512ae399c33889ca9ccf08cc3944e178ce602845994875963a21d43c28ac5966e27da43ac9ef12ae15542848483090211ec0498091011a2a447338e1700c239dc6a9842f0b3216342968e55023a042c3088875065608a4562869b0c7139de58e89f3142b131425f8a149c2f27bc73389570aaa142422589cb1cd627dc70b8e6f8a5a047408585990b1a21d472a832b197939ae58e8b3693bb112c4ee4e678cca19c422589ca9ccb1e142eb8d84999b130c2608ccc9cbb13ac3ae4c4793be19a42618c471ea12c7658e89569cb7185c1258e48963b2c744ed886b131a3376003835711ed2c7626184bf1639310e2eb87e890d70d4c4ab42079ab621aa002c005040d11660e58458833f0f140cf42cf8f2e0b3a56fc19715bd30b62478cdc83bf0f540ef4b15813230b24d6c55f1359203e3408c429017166c58a45e58bca202a2b4c5e50ad115c62f285708ad717942b545b38bca16ca2d7c5e50b5d16b62f285ac8adf17942b7480d8bca2032300c5e5101d13ce2f284f289ef179427b41f78bca07da2f1c5e50bc517862f285e08b6317942d840038c02000a0f9c1f3000507d60fa800283c3078400141e383c6000a0f2c1e50005174e2e980028b231644001458f8b1e000a2c6c58d000515562aa80028abb1574001455b8ab6000a2b3c567000517f62fe800289e313c400145fb8bf6000a276c4ed000513ae27580028bf317e400145f58bea000a2ecc5d90005176e2ed80028bab175400145d78bae000a2fbc5f70005139e27380028b33166400145a18b42000a2cfc59f00051fee3fd80028b3b167400141eb83d6000a0f7c1ef0005168e2d180028be717cc0014807900e000a2ffc5ff0005158e2b180028b37166c00148019002000a3fbc7f700051ffe3ff800283e307c40014805900a000a2b0c5610005374e25b8dd296db1c545b64e598dce233272ac01b0032004443a4e4d8cd61cd2724c67b0896193a720c22f18dd385e20884c1097e117258ec59b163936de26184c51d8935d6096853a999b14d4623c76514352c762f48002924b15944924a1b898213143204a178f1e1cfa509cea9140527f62f885ed017638924d9c4d10be126561e28c4692ff16a4473497b97fa24aa4afc42f0aca2b1a48ac38b18c523fe3be843714ae18e217fc11d20a90a5e18582ff0151000e0018e171329025e33d844b1c15000e0018fed11fd000e04b8003000e27f414b895f045a25fc04b82b5208624524afc297000e27f44af809700060e8c84a8e8912f626cc03f8b1c92ff29644bd492185021b5c1604297852e257a235c3af17450a5e2358297000e27f404b822b199a0e2c5f087a9211e3ddc6314297852e248204bcfed11fe385c4ca80030f5e285c04b895f000625fc509894184663ad4637409780061ebc70b89951fda23fc4a0809714262bc450bc1c11435025e4af8fed11fe385c4ca800713fa285c00187af04661a046088d751436202c6db86a70c762be4217843509e6026c04b8f669b6f2d240014d759fda23fc70b89950006346e3d781c092ff000c578894083bf1ff473581df12fd288e30b824b144532362a487ef00c2185244ac4a1084a225426f46558df21952644c68317092a5618f8c8c931f199c4c7485b8cea2a520efc1df10b52b5634086cf0c22425c60886310a1a088c01f4a8985aa1c42533c2850151286625884ab08f1249621780651aea24941118235013e2b8c28481050a59285e00189411816285a504c613081d278e33e86150fd5274e050878093670cac1968914935b) (ReplayFast.packedGroup 6 0x1cac3e38d811cc615c40eb857f1bda052a680c3e311161e7c1dd8a751b05315649e87af15e207045034c3b874e0e3c61ac91d19b225da591c9ff1646281c72a8b9b8886114c330812d1c7e37ac3e88fd696472d0c72a498d8432106c31446fb8886198430286c30c4a1ecc74387610f1e286c097c12f0a7116c64ff8189127a280c4c689770b62281c1a98f3f132116c650185b10cd6062449e86b90df606ec50187a90652062449e82f5171e2c6c39b891d16460dec37c8f0f03662da66d385e08b6326ac1c7838d070628142d8891c8df7280c3d4866b031224f435c83531322284c39e873716361be43358189127a1ae43f787eb1be216e433e89fb06ae18146408a250df623ec3128217025a12844ef8536931b0d4c4c64b5582b2056c52e498d8752280c4c8898d06ae23ec0c4893d1fde281c4058070931b062449e8d4f1ca90ea61ab8189127a280c47d8f4703750abe24d85ae831326ac0c48977055e1a9c4c68a05074a1f1c3cf87a10b16222c4c489ff0b56167c48e83a914061aa41ab88fb0396338467d8f3120050ea64c68a05074a0abc35387c70f3e1e844c4818907512bee11c88ca954b1bdc72a4a77861a2d524c6c1890fcf29644bb44858bae152220cc3a515490abe0c48977055e294450242b394ee0afa157c2af074a1f1c2c5879f0f4227fc4c484ab056619743358afb14050ace1d282af0f8e222c3cf87a11312167c2d5891d0972162c4ff818912ee26ac1ab88fb0566280c1d4c30d17f50ace0e58ce119f617c47418c9d131a33ac1758c3a855f0abc50286ed0db226243d083a9123a163c0c4897714e606ea157c18914a225da0fbc67b0896306a0c4c18903770d4c4c841898456062450383bb17c24214157418983120ca41c587a903761fb4631878513f60d4c4c881f7083224720fbc22b06ae2f8447d80ef03922e6a0ddc1bb075e0f544c881f7055f24741f581c91ca907de470807907aa26441ee838b04560d5c2428e5d11f506ee0c4832907160a4c59183af07ba0f6c47083d5132207dc48e82b500f242141f583e903760bac61a8fab06e61f2c15c41f794060e2c194818916460f544c888e10f5205d43f38a051c223db42c7858503a22eb41bf89cf055e0acc1ab806303ee3f140664b238f521fb41bc8d010fdd1f9e4d583d50b6329ac4c84189871631542d88e730f520ca40c485d51b222c8c4708c35123a1f9c1a98e7716d2348c4c84e73940e0d4c73b85b918aa2fac5b4c99106520e2c5b445b186a6264462a8329071616c45b4c3af06f61ea41dd8a068b630d4c5b48990831339dc739838b06521ebc2d881891fed39de2bf8e109ce731541a9899106520e2c73987a906fe2c8c13e83af11c230d4536891c86270c4c3ac4c359a6a30d2739c5b9140e39cc4c84e6f83ca07d40544e11871628143d18e1098ab06cc7b247e78fce1f7c115838b0f520ca41bd858706f20a044c481b304f202a403e8c631cee05c44618d351cde12c462a4e7787161ea4194837b0b0e06cc1bc8281131209e4054807d090a280c7088353132226ac0b384c594d62472242c485098939be1c58f7f096e230c11b82c29c2328143e38f350db22622691c9ab14d6280c5368d23090a384220cc4191efe230a28fc88b0a3d39ae1d78a749cc71b847fe4e5d875e39726c0ca0316761f1c79a86d11b01397653a85909cab0d5c47d4e4d8d0a1d52725c4eb08ed389e27384f10152262438c86d10ea9388627880029c2313c43ac4dff9b0a2622242c6e50da6262205bc31f07622e341f580b7090937ce3428e5c9be31e142eb87ec9baf018c1324db789d6256405487db00e223ec2b381f3000536d62ed87e71b6725643ad4dad8d9e1b744c44d938f1632e26c1c58f0b3e00026c0c58f131135ee4ad838f138a2c942d74d5f82b203c40bd4d5b83ea0c6c1fe48678cfa219a4eec67b0a1227726abc4251aa721ec4444d4b9b5a014a693c27f0db20aea691c7fb05d60c4c1f485db1b25340e572867c964b256c4c4838d06522c9467bc38d1a0634d22e1c44309ae384429c853b009a140c2e18cf39032207a66ec6f90c91334e208852099a308cc266895a811b02346694a6b811a29aa432c08d10c911660468458832702340c94b53811a2d4a666c08d19e532fe0468cd0890b02342424c15811a3052002c08d000932ae046906c97b3023469146b3811a1aca52ec08d14b92f3e0469092979702348534bc7811a388259bc08d1e55107e046841e949b02345264b1d811a2f6256dc08d20412b2e0468df0958b02346c04aa9811a3d5a534c08d1a95292e0468a4a943702347514a15811a349a4fbc08d1af527ce0468df293df02346ff49e7811a389a4efc08d1b69276e0468db2879f02341e749cb811a375a4c6c08d197d0f0e04683c292af023455446c9811a1b2249cc08d19ed23de0468d5690270234409481d811a207244dc08d1135223e046888e904702344114837811a20da419c08d106502560468094906302344184889811a222240fc08d103d0876046821c90eb0234725486b811a2f3a412c08d17951ef604688248e070234534458b8e06162a3ddc42b1db5162e3de858b0f421e7c3ba8019003600fc3b3c25d0c611c0e3de858b0eea097425886308b17222c3d0879f0f461dd430e858b0032006c0088c95081218dc31c8cab198e)) (q (ReplayFast.packedGroup 6 0x243257ac8071e412af64058928944f3e845138db911ce02bc003880a954b05b41bb4a8389d61d4a344c359133902be057868892a72a0c47d434588aa17a2057c345015e0eec5fe895287330d4c4cd438387320e0c5864399873225aa513c3531221254e1a9899c8d130d147e345c192ca34bc6b843458b8202bc1d783bb078a0d143448abb11de23b44a989048d132af405783cb079a1704387868892a70e2440183171f460ff2071c0e316211d9611a8c888e1f2a942f646898b8214bc7d88953196e236c5f68ddb0dfa32742f443458b8204b429d8441015e0d141a7823f157a14dc3b08da10df2194c1e583cd144e025445b885f196e1d9412381ff12a6197438786890c4e19dc33c8a1e957b02bc2e08abd025a0d1429b853b069e1d8431f8da0868b1da41a28536957b02bc1dd8abc8fb32ae4475453586a60d5c47744d5871e0e6c4b540af8b8214bc7d88a3916261f6459e81310ec21e543c9834b0a6a0b4c31f84d50bd102b605680af0bdd2a9605c85e8914b20744524a4f89ce10ea51fc6df149d28be1968e44938f0cc46cf816b0151267e20e8a5c931f209471c8832930b1dfc1968962915f18443408fd8867b0cf44b448098d062b9a25dc7b50f1a27f2157c491055d0cf651f84bb138e0f8c19e87af0bca263c2ce8a0689770f8c19e87af138e202439583571212267c4c78a0712562bd45d18d0b07e226141db82eb16422a944a58a4d05fe08ac43480ab097622ba4cfc98f140e0d5c4848a2f12560d4c4cf81d70b3928be1ab8909039228fa19ec98f140e28bc2cd83571212271c517898f140e0d4c4cf81d7101a2d145ce898506522c5c5d983af06f22f2c19e8e8d0be20d0435084cf04ba096c3ab4bcb8f7e271a5d9c3531766267a5cec353133e0d5c5d58908968b0e3c5ea49c786a6271a592c233085e028431b44bb84fa12ea590c38b071a252c552892a938f267c4c78a07067a271c4c283b1164229645174b2186ae24242d48b20938f263c503835712123d8c4a589c7145e2c5c1c78e8d0b361f1c0eb86d11739271e4c78a0706ae24244e38bd9154a1674495433d86ae24244c78a07066e0cf408d810b023a24ac06b8af5130a2c945178aa50dee252c2cc858d1b221eac7704b259d1a164c143897296432e8c4954af587622e8c4844aa586ae24240e483f11a1624641798823138e0d267158348931f0d5c4848007147d1cb62218605082e3f3c6028bc10c822e845a0845d03460b4c5a2872d0c8d12a636286b10951221633785b7882e2e9a2a6c51b0a4213f427f80fd0a3212a610b8a5c88cf226c7e143a992b21d620efc669088619020d4c14312b506266058a04828706240ef814303520ea42338a050b42164459289770f22280c49e8ea5140911ae0f780a888cf05d440543a986ae23ec48e814303120d4c4c88a13152d06a61d4814383be1a040c4846b0952281c1a989910b6e27ec0a1846703be263c3c285d71b0a2a942a4854d00c213ac00181a9110a3de438f8db6910b36b44c484b111092a963bd850f0a2236b42bd8632931f28142ae81c111f5119e0a18a0506a626440c4893d13562f6472a43498d661ee20a1c4a9140e16dc4fd878506a6077c36d858b0f8e0e9c42a834904661a046e583570c76374c6e7877b0b5e1c7c2bf8c6107be06d40a184670ae10d263c2858f0bae0d222dbc5b71ca9215636d898e8b6f0d4c4c884a9140e077c0c48d1b140a1b6c4c78bdf12ed12a61a98991095225dc1da85b703be215433f846b0f9233446088af909d629d472a44a98b6e077c42a867f165626443e4846b0312263c50282331ada304431d88c315f212a42758989138a0e34552891c931f162c1c787c690ab264423581df0b6e1f2411986810c7630443198af90efa12a421d803d06ae0d0447d8c3b1f6516de0ef86db1d6a2812235c46b1ca916c62ea886688d7077c1198c6f1b5a2bf40c485b1140e236430a80711ef22644235844c8b63077c57e8941140911ae0ef80a10b6e0fd436789890f4e2374590898e87eb185446c80491b2a2b220efc189127a11ac0ef899110aa281c3d780711ca9077e23589ff031224f40ef8af1140d077e23581bb0b62062433e81df12ee1e444ff8aef12790ac633383f50561077e1c181de88d7395450285b108d62bd42d881bb140a2f2c503839b074e0e3c61a8990979719e43ce88e510ce23742ea8db512b2389a235ca05037616c41a9899117960e9c1c7891d12ee412c503846b11c92f2e1a9899103ae16c450281bb179632645034bcb8f3a219c3e3857f1cc52bd63958bca8693167c6ff41bb83760d5c47d8c5503ae3f141ab88fb18aa075c2d889ff0cc20fac6808af5139e1a14302875d0eb61a9c37c8c810c86085411f826500960d240a54c5598aa1f241ab88fb031201c44458d010b622bd44e7872b1be61f146c04d0198aa0d5c47d85b103120bac18b899100e20fc40eb81c9101531561ab88fb140e31541a980a71321315650381bb06ae23ec4ff85b10e56062449e83e315e2281461d8d830f3e360257acaf5037520e641c876a979736043cf87a10b3e2622591c0ab17952bd659189fb08a601844ff86610c0a16c43958189127a0d5c47d8c55140a2bd46808d231b021f1c0eb86a71ca217c257ac9ab074e0e3c48e8977039200c418f83b115ea0bcc5e54d2391f6) (q (ReplayFast.packedGroup 6 0x13040e88b8f14da26cc25dc3b7097513060cd8949126624b4291894b108224bc535894709820ebc2b78aa68a47066c5fe894889831fec4f18b43154d053e0a7893a84131fec732414f829e130430e819b129224cc10489370b3a16643da8bfd1216326c3c6878f129629ac3dc89470d921fec732893f089a25cc46c4209885e053c260859919362d7c0cd8a551291053e0cd89491266371c3dc87b5029e1a2c3c7894710ea1aec4f3414f8e56053c49b819b12922b5449e84c10c3a210449789330f722ff43da86a70d16252c3c4878f0d92127c4d98c9b0b66075c38b86110d4a23a41048691086e148c45383311f2a32f449f89738cd226c2348c68116c1053e0cd894915aa24f4260861d126610bc0a789470cfe2d8464d849f1c561ed43dc878d0d91053e0cd894915aa24f4420892f126629ac0a7890a8983066c4a48ad5127a29544b986910ae618740cd89491266130449b85950f6a1ee4485878d03a226cc36444c18d22251c30e842f098125ce56a858d12791a460cd8949126629ac485859512751a3e348868e8bcf0edc7f94545838a0ee41f744c789f619ac5a7841d0846131c0aa83b705e21cdc39e82d30bce0d2c19088f8898f389446d44c3947a09141db8a42841f363c0d3c3b90699066e261893d041e131c4a38801108224bc49687f512960eec2a88a6d121504a6094819b0b8a069a263c93d0a8a131c474820f0b26166c2d287bf03ae326c5d68ed7126d131e420892f125a3f5408a85a91216166c0e88bad126e159426345458a8a24f2350c425005a00940a64545928619ac395820f108224bc1f189330b52242c49683290b26166c2d2880d03a2326c0aa8bad0d0e24dc2a283ef0be228dc2f6873113fa16e449f85090f0a155c65e8b1115211516420892f12661e8c2d4890b125a164c2d28c9b0d0e166c0e88155041e1cac1f1880d06523f541d783790d4217c451b85ed09ba38942dc8c45127d083e420892f0f46083c7ea87c6841f083c49b85450b52242c777859a841f1a9c2a28841125e16a448587a31266164c1078943125a3f54194859b1e6a074464d81550d0e221c34e8697075e25cc1f7810b068228dc10a825113fa320432c893e8a8b15144a583bb0b52242c536859a8a8b21044978fd50a8936267668a4c95b303240014841908229644a4493b95aa24f2420cad914e6242c2d483e31275130e1f184c28873001c21c8d8f103e210442390050a36147401680d101fd2b661f1859b127724f4261cad909851f2e00381da829f24b40ba9095214a053c1d7893b0f95360638d87f29ae31cd41668a4a9ab3013402788249a47217440f4cdd8c260cbc3c0493186a624c2317c6711dcd15ee2bd83408c5b1a9c317862d19ba1cd268dc6251b0e18143894d038b723d42660c58d193532163c285d70ff6361430a85991ef2326a1bec7fb0c2a19e43f7837d0bae113260fc78d0f1e22224e0c73713821cd25f5c3231b112b5656a8baf91d22b661ab892c95ab050426183531259130649684c1183d274e2c589d28dbb201c6f94209850e082460e8c9b0dba18e24e0c0bb149526c622181f2917b1c4416a82cd07d11e1e34087710a163bdc56a8c1c8adf2e8c4858551829e42522a2c79d128e1fd445e87c68a8719d472d44958c26202221ec7fb1be1082e27585611cce027c7e6414f82360ca42ca8545087a082c114823d114e14340b389b1029e16742d3856f1936150c84b420b887a151449b8595065208544a185510a1215642aa88e90416252c24a867b0f0e1c362278ad8892b24cc5728c81082a16a44a4878b17d61f543578bb90b7a1c344ab8cc11b35082e474850902ea429419487a90f0a12543c08be5041627041bf893102ce08c406b45518a8a24dc194893f1a4615444a58495088638fc553c35711d112562ca867d09291e1e2d38c9a887b08cc2a2811b1a4610f22a2c175214a046c10a85450f0e131c716894308223214681867b0aa2252a3c3c787129605d485285a912922ebc7bf87ca8f0f155c2a8cd1b127d15162a885610aae24fc05785570ac205d48528595065215144a545518aa205d4852811b0b2a0ca410a84c7154e252c2d4859d12923214208852d0a122ebc3c34d238a1a3562553cd1b127e2a9c64245518b2a15444a58d1b127e155c284844b0e462a440db85e30b39346e2d4859d1e7625225d7c3d512620d5c68d88e88a8b15143c3c7a906f60de40b282090bc23ac22a8c3290b2a154428484958b4e125464d45518f5205d485283290a8a0dec1bc816504122fd43f98b450b39151608d83dd06ae04f475e87ca841f1b54831420d8f8a1e7c24d867d0aa21c6c46387e903720f1c10780170f0e08345d78545168a166c28a4d0181b204b42834c8988f2155c04f4b1589de2c522b6c0030b3615b2630c44f0d490d9e3428366804f009c2f64c558dce1b5400c4c3b9a2624a261ac41115c92f562088f849797226c723436780ca159c725436186c21d8c1b34bbb92b613344b44bb3882a1b143124b9d92ca1a044b04b458afe178259ec1a50bd912162aa85090f0a12120f9c4a5094611720f1c1f303c602a22a3c50d081914f62a3853c9643001c28b888b0b16076a1d5c29307552c5e0f98b1389da000a588c44117752c3617982ed103d040e3d483910206370447083db07ba079c7d54a27944e) (ReplayFast.packedGroup 6 0x110c3378b411782110c33786050c820b4c10b802904ee1ae431242778886181433786410c4a11746fb86c513be24f45e741bb8052181433782f505da06ec10c82170536189433784430802105413b8461179e0a7c27181a5034641c444942778cde181420084430c8209dc14f82a10d1e0d1c29c42a18ed2140c2988819069a0ee440f429f88863d4429d8503103204c440f4277882a100422189df04ee36c47a842779052206402881270a7106ee13b81bb0836105420082ed05ea110c302866f0c82320423086b1053e01440958c4d117a191c45885c901b104ae2218f510a7614040958956853f1ac420a8401104e20a406c8db10a023d4213bc6050cde18a20ddc02905ea105427188911132224c20082ed08861814337864119022f3c35880d90e2217243ca83bf0fad036e06d866f02f206ec0148277052b166c4b342778cde1b0c5bd82170df506ee0148277140e06ec3fb87fb156628120ddc61d0376256a13bc61d1736076a0bcc517099a1cb206dc0db05fa0fc206dc02908a60fc41f582f501b605e44fd827714222bc42cd8a0e84ef00a4149859b0382283a0bcc3af05ea00a42298061052605e43c285d70406280c03887fb0f3a37c2101c5551521036e03080db075e05e4812855d0f0a175c548854914061ddc21e417987760cf206dc3af11f623f406d89050776142448487850bae1fec64640db91f6155447e40d98d621b1444d40bd8cde2632014c02914da09dc176802903a20a7c33680bd1b8e036205ec66f0c0a17c405e820281b31814337829f0802106c13b82ed05e6207c419802903a203646d78823115210544ab86b11902085c14c881912860eec2e885ef08aa190434780d501b605e206cc6050cde09dc17982ed104622a401481d1053e32d45e0864308aa03642f787d10ba109de5c780288407115432040298cde00a41768605128d00a601480b107e2371c1798832805319bc302829f0802105c20a85050052190422a8203083636bc3b5827711361ac434a8c81052a08546418d2b08d1080e101889b0f2617c42f481c5155227e213bc5750bd1080e2bb85e883b316f46f340298cda0a7c20084150a82106c20b8029090e03640e281d903ae02c432389ef10c616f43ca87d707ca0ed4101821508d1080e13b82a104060d1465a40d98cda0fac05ececd090e0ee41dd8646816307140ec8832815b208c4fc40298cda0a7c200841507da1ac4336829f080210541f686930e0e141420d8c81042e02b44178ecd0052371c7668401102a1c1c41188a90ba217b41f28daf20e2036434740ad9142371c2e88833015a0bcc0ec84d9016202f21f6c89b07da22c417987111b8a255a2a0c2930c3a1b0c5788dc30a82119a282c66f17821814221864105a62fb414f841b082a100428282f3128607fc64086b1111e389455485ec9287110c32082d317da28ec58e8833102a36bc281868e927b14e40d18f508a0b19bc5e08605088619041698bed053e106c20a84010cda0fb43588693054e28ec1f881d913dd0fb644d888f11622aa438883ed1d9a2f1a14fc6050cde18a431282150432085c14d86c30d621b1414f893d03a2075c4a4889b102a141428d8469928636e415585a908d2259a4a4c1d9038a20cc4a3c2d107d1250e483897f11f524fe28d84ff09fa2972168c2d505a124f6302866f0c4a18a449dc29b07e10a7e36189c3053e357448985a913550a7e3378ecd0d62181433681d10be217b414f8403080240ac65a862905a60a6c1f681a50fa2191a14fc6c50d62181433785bf08aa18a410c829f02fa05fc2bc80d3095116fe3028cb50c820b4c65987110c8e22c42df889a926f1b14358866f082e35742a648e596d21fba46ec8dd0cfa18543aa86671b9d232646e867d0c2a19e46e883030ea90fde3fa867d0f3a23946e883f7119124ce2aa8d0e92631e5c1b28c7516a911ae0f0846a925f13ac5274845908a0682485c92f0f8a16a4485492f8f8a3b5c531490b9222242c119894e925b2d2c279490b94c618442cd8633129e27944c584bb0a6923e61a9895491d30bdc5a648a784461252420c701088a220c43f884116621cdc05d84d310460f344f948418d5a1afc6dd8de711111fc635f87348d23162c2d587c70b2e427a345c0af12b9161e3cb899489b7136c39e456f8f560cbc52345518b7623e2260c775089e1f1c79a86f08253070c1e681288977072c5d644a389d6163433f87f0886310c408e852c8367161c0d985e0829f24b40a7893083371cac5688e4c829f066c4a484bb029e150456a893d0946250c49987b50f721e3c36089e70b3912ee25d8ad5127a128c1f284c1017617c42ce44c1833625240a7894317a212ec1db83b9149912ee56a893d0946210449785511259128e0cd89491866066c4a4893b097624cc4858a6b128e210449787a90f0a128c49b84c114da155464285d700c22a42260ca6b075e0ee41db843d1b122e3a251c19b1292242c0a785411c5624ec25d893314d6251c22984c103a217c43dc83f10946148e05d8cbe898308242cc8cc0897724ec49f8841125e12ec3d587a90f5a252c64d80af0b3112ee485893f098224dc0cd8949029e250c49984bb0a462e8c5d74523833625244998a6b128e0ebc1dd894b0ff6278c0e0809f06ce23a225dc1d10f7229b41f886c1097513060cd89491266)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1104618415990f2259482f89050c960e3c194800714060f8c00e880d0cfa05645f1852482b3192c194905f120a056449385090a1a283474c8a5f1a8121e63258965071e0ca482f8905000e280c3d18159124e166c3e388870a491c3e27a8002803b007482f8904803b259443c870f1456192c0ac892706a6266c0e483eb003a0e2c0a78c030f7100760038a03075e28ac32583bb145a1ea40e08c63003a3d8a43cc159124e259443c81c9073121e61cc870f1456192c0038a0310f200747b181c1193228b243cc70f1456192c1f583af10f21db45fe8a2d122a0702112c225029d21e61d780071406192c5158879077628b243cc3290f5227ec0e0470f99ea056449381c91eee21e4516864b19ea056449381c9000e280c4b2838f0e1e0ca43d189bf06f2149434382810ade1a8c0a7801d0682085474c82330a1a287c54e8c81171e1e143628a0d05da27f2455c3af1646132a43cccf502b22f6c493464b99de192a427c2e70cad192e4cd864b1302056453989268e1f25942cd8a03000e0d5c482464b933625941ab8905000e280c2cd899b0c962602382c619109d192e05b8a2a82b333bc82f8905137e266c00389651406046c0ac864b14562f640a780b71ec62602325c99b20be241400385a91405056682f8905000e167450140dd864e0564078850301b915f6325814e8aeb162c7c6427984f2053a27ec68312490ae615c814e88fb19ec4d6844b00ca19d42a18b5b15c505de204852c82bb13f42de879508fa1f4c382857d177215d4673851b1d021c3c2f6881f10f22134016817701a620644da815c8d9b204c45586cc94331e4c6b248a3951a339c28e90051092211c41b88a30ba21c3a4afc8e7025a247a425c4fd200a212c447485589d619fc3ae451f8ef637944af43c78c22200444587170d4a215428f8d6305120f1c16b87ef0bea3ca24f6c9ed029d27e65288c94921310b470348dd89be225e411889690e30cac791484186523f9c5f2837e85f718143808e0f147a07642228841110621fc4388ccd0e6a1cdc26e82fa8a9b19bc20b854d126e361a32acf330faa08fc32a441990c223ba1d2c3a5029d083647588dd073623bc1c788ed076208344828419029e23ac46e839b146223ba46ec419029e23ac106890511ba23bc17a8b1b041a241439688eb114a24244458419029e1f1c4fc88dd11de312451988ec91bb0f8c29a44198e5a229448488eb08321b644fc48a5914a2ada396c7f7100a242445288ee89b70bdc26d420d93f21b442cf8c970412242445288ef10021f1c1cd88ea841320043e4879d041a167c2cd89f911f61b441048b6f11ba23f427585f511ea36143b78fd90cd21cb44804a1189ce0ea2106c8010cba166c47d89f90da2082447e868511ea1e743e488eb08321f1c106872d0d022402503c5d71be2156c56c470987e20bac38449fb9eb60e2c6318d6e93f3163c2cf8f7493e31fec2eb886693df196c57949e58d4e1af431c82398472053a4f1c23d0ce62e124d8cf7f07ba3eaa4cac4390699221e537888690c32ff448388a510c216a456b498d8da21b8400048a5a04e166c43047c39452053a384c7c318b51b7e36f814e84b309f412c8c66859b1cf416687348d2b13ac452426b8e1209ac34a43d387a62a924bfc58f11690e160968e37200d0c46188838507f9238e471900f17f125ce18d875692971e7c783494995f6053a113c227029d0c3e778877f0a1a142c25b8d1085670c3c06683fb0565251e00d80110032102a4a1c007120124f653c814e9267185c20748bd91fa001c4fd464b8b162b3a117c22f029d0fd6221899286fb12c450c864b08e1066635e8736832b25444a7837d12320fd41f583490332065451c434987d20bcc411834887eb25444a7837d105e0fd44aa8c0b12ca0ebc1d883bb129a25a43d487fb13c61bee3da85c988861d7c3b08c3f05510fd64a78c8312a20df4417852f0f5e24645fe87b90b9225a435386c30d7a1b1c3c7896112ca226c37d87fb166e0fd44758899813e0d9a37dc3eb07e20ee420f437d929e25741be89190f5e25445fe87b90b9225a435386c30d7a1b1c3c4878f0f0a2afc4b28adb0ff613ac2ad85d70fda000c064875c86fb253c48c895106fa38ac37d437d929e25441be8a59129a2ff44b487a912ba1e1403085d7090a256c003889911d625942ae87fb0a961fb409183af15090df65298961129e0a4c3d78bfd12d20df40e088ea86fb05044a8894f17fa25a44aa88bd075e0ee4499837d12c924ce48c86bd05ea19c453583f11802378a1bec94f12a220bc1be48bd814218741f483eb05ea2e744b289f1047e0d441a581950646405c58648a583c6000a44cc2f50d7a24641f483f1190638a471583af07721fcc4ab86f91db920be71589190df72c2c56d45c98f6a259a2e1ca8d184e00b407f457799ce229468442c7863e0f1459f4273858e09ca2bacf1b0e1e20ca2a0cc51029d14c67bd814e8a0b110c6d18fce8a03110c5ee8e43025a090c12285c28257110c53e8e6d1c4a04aa271c00711d511a6188814e88c31b447d44455870a053a21ecfa7031d106e68d873687db0f6c1bc43e585b21faa1cfc70f1e3634da16ecbf505120b743284345873e053a17ec605082e107453442a18a1224ca14fca210b52248a05cc04f08c202e40a542778c0a02f4302866f0c52) (ReplayFast.packedGroup 6 0x134601891d125608c4513890d123e08e406b85090c7218cc1958259085e14a4687890e84b308e412c423184162444601891d0c26035c4864229939a255a105c20b121905be198837906f609e40b7816b0152246c14b807d0585082e0268c03123a2a444878a59125230ec4438ad50c962fec45d877d16c501364868c33009a2444486820b122608cc5ec8929093a0d043be8329097a243c5198926809b2444486820b0382300c48e891301de045406b88e703fa08a40eb8bd9092a05340a38929122e387c334804d009e249c26188248417317c494890d0382302c4938bfd180624744958bd30ff6082c242855500c213ac50384a28417320c601891d1226247c1058fad0f6a1ee43b0878f0d8e08c419dcc170a7108c6601891d123e082c7a889168383070448642118dbe28720e0c9111806247411881c10c2e0cac33c8a231256267c1dd8a27185e247c37c8fe31a6107064cf8231038208443718d131806247448880d718a219e4588890f07ee1df42c3892a84230704118872b1222300c48e892918a231120e0c91104620d5c47381c106761274494821112f51276601838f121e0ec424e41c186ae239c60181c10652243c0c983b11252127653a880a8383267c1ab88e70cf2300c48e80d7068209441198a991246127449481c115e224aa24ecc031f9108c6601891d1222249c62d8a33121e302c494838f0f462a7419480d70682085459282310466151c491899f09392a76488892718b628cc4878c0b12520e3c1958fbd125224444938c5b1806247408a88e7153a03bc62f81d712be051a62fcc0310152a7619586171806247433d85091a622a744458fef121d316e4888927180624741ab88e718a2243c0c983b1063e2f7c494834d123e048c2848e33122e202c0eb8bac98a32e1459f80d7822a042c08e80d7201531362848e32988b02dc4874b259806247432e866b0ce2248c59289169807300c488800715c736e447349bd8cea01942a189ad15c5267e33e867b1256289c48f45518aa2297202bc16d134e0a5c02b80a88f331e644de46298ebe1e6c4cf862898871fcc3f68657055e1fda61fc30d1be530ce1ab88e6982f068c5e54c0f8f7e1a0c6e98d6d0b5e2a0461b4c0386a624325c9c6e3074a1f1c3cf87a111160d4c000830d172527b611389ec980304745b1877d15092fee196810b15092b1e0d185d08e73049c07881468d67139c39c41a790461aca01dc6df0a8218c4765803b158d04c609881a697eb241c0038a0497e323d400389ce97db09ec05440d581aa20d25d8c01b176109fe30c827f0d492f8679a8ed517bb163c6524bd789fe03d428e4bcf939a33ac0aa8e24872f0e2c1cb896a978f08e432586389287250c4ff42fd88460bf2569c42301f62b4a5d8c01900222ebe06b88de8a0b181428249b19ade24924a1c943132d25163cf89448aeb1dec0728f8f0819053e2ba814e862326c40a7425984b2053a16ec311029d0ace159814e85270a4c16e4b9ba0d6053a260c29309812e4e5fd814e9713422c0a74b859ec6053a51fca3f029d0c4e189814e97030a4c6bd41038206053a5b9d085029d29de53b814e96d3349c0a74b639efa053a5add067029d01c61498070924324840a742ff85fe053a5a8cd91029d2d365a8814e94270a4c5094297852e053a5a5ce41029d2d065c9814e8c6b18d40a7405780ae053a005c00b029d2cfe5b9814e928b25140a74b3797ae053a245c48b029d2c1e583814e96072c0c0a74015802a053a598c2931945084614982108a7f0a4c29f428f85260a3a4ddc9bb029d1c16382814e8fb71f6c0a741c185260702434c869029d2c76814814e96233fdc0a7402b8056053a587cf11029d2c1667e814e83f707ec0a74b01961e053a57dcc0f029d203e407814e95ef3bcc0a74ae19e3a053a151c2a3029d00d601a814e95b73f940a74ad9a0d2053a56bcc17029d2b567f0814e87270e4c0a74acf9c02053a566cff9029d2afe5b1814e95672b840a74aa79602053a552caf7029d0ad615a814e95233d6c0a74a859762053a53ecefb029d29e6631814e94d30a4c7184a4f9712053a4e2c2931389291e1498eaa948b39a40a74a39852636fa516cd33029d28a66d5814e9347268c0a74935926a053a48dc91b029d27f662f814e93f72fc40a749b585262fd2492cbe1029d24565c0814e910f2c140a74879959a053a03cc079029d01de03b814e84f709ec0a742ad855a053a180c301029d022e149808a85030a040a7427f84fe053a379c2930de50ade15b814e8db31b640a746d78dae053a37ac2930de91bc614986f080ff01fc0a7427d84fa053a184c309029d0226149808885170a4c145428985260a22146c29305191bb61498a4485830b040a742bd857a053a15fc2bf029d0216042814e8107020c0a7407d80fa053a375c6eb029d1ba6376814e85770aec0a742c38586053a1d6c29307591b4e369814e8dcb1b940a746e38dc6053a325c6e9029d0e2e1c5814e845b08b40a7421f843e053a11bc237029d08ee11d814e86170c2c0a7430d861a053a115c22b029d0e761ce814e87230e440a743a38746053a1cbc397029d0e663c28c4282b31e8c1bc401d92ca0e6482f8905000e280c4b2815914560074325887917fa28b243cc67d18f607020acc9650732417c4828007140605642cd45259c7e)) (q (ReplayFast.packedGroup 6 0xe443428a8f03eb2fc44c541538e2e20041ba87ef02a607d444e4209882e09da0a9c79d10020dd443387170da2166c3f787c70fd21dbc352836f035209d477a81ab000613ac1048a8f0886133c1ef81b50cd22a340778def02a5082638b88010f3a166c1ba81a904ea219c10480071686262a1bac71706e90e463ce88010da21d6422983990fd21fbc3e3876f01920ac4352856d06de0ab42d1835707550db65cb899684eb20043ce839904ea27441c8836c84eb13ac13a88010f3a0e641b843c7917a264a1c8c5d50bb620043ce839906ea388c3708a1086eb1b4440085db0bea0ea21b6c8010f3a0e642d1837100160db44ae43718b1e167c711436d8f3a20041f0886707321f2428b86d10f8e0f1c5058937174107a61948331065e23440c0c69307220ca41f1818b0b4607a42d481e90b2e0e542d5801107c60dd4194877f0ee60c740a08181067a076c76a880d015e0eec4ae8ff5069a157c0918bef00c2154a0c0c329030207a42cb810d072a16ac008837507221de43b9877d06da0dc46c087f30fea1be44b282f50cca377c39d84d712c21d944aa41e987c607a41c8437586ea0ca434983e303160e421bac6930ef21df40a083950b2e16ac00883750da216a43e387f5067a076c3408bf286eb1a4c1ca8141003a0dd419e8533067a0f8c2d185a9101a1a440ed4375821a060400e8597072a16ac00887790efa0db41b887df105e21340c787bf06ea1a92426c395021a06041b686930722165c2d58011065201a401b803900ea3d14054816506ee099c17a89610d720a9a417c395021a06041b685970b5600441b887df0ef21df414287bf0d491a4e1ac8329129d0dc63bc8c490f8d0db6470836d06e23b021c8c39100fe04340c0818f06ea3ebc174c297045a0ae20c0cd8d03021a4a0f4c329031506060f483290302062a0f5ca05135620ba0c0c1811f11079e5ca801c83bb1de43b987f512dd06563758988831706544b341819b1a062c0c081dd0ee61df412686790ca107760ee81811b1a0a143bc877d03161a943b9824d153621320eecd8d050a1de43be818b0d4a1b540c081e703d20ca43b98141049a19442d481dd03d60cf20eec8e104c20ba20c0cd8d050a079c0ee833d11c20602426c6ef0d270e4403f822d161d07766c682850ef21df40c586a50d4e126c0f4832902820774349884d1afa076c409484d8d261a9c4098e0303b628145018c0b0dad204e5a4899c8d271b540f5c1db129d077624d81dd03d61f242f18d8d050a1de43be818b0d4a1dfc3b98de500c230342d486a7015e2d24507418b9b1a0a1417381818316060208dc11b0015173618f85cd1142213444d815f0d2622b220fc81307720fc47158b0b083d09a628485571de1069e217858d13d9056e2378477121200ca0abc79106c60d943db826902b6055c0d3483d926e2212409c91907d606fc1a445b18b620cf2408c9f50151202e2cf858f1a7230f43e3470983d6002a088c11100150e761ce800a82931ef40a4470594d61272316c42f1a8604142868dc88b3b165c00545298abe19ec4de425b84b62152251c5a9001512762ce800a892b168c00543f7979220120f8c1f100150f865ad8b92867f25a4556894c866f241c507909d130507d60fa8e2084631a1456e41c1882232ec316400b921a0d4c005410186562dda005c23112560704005892302022bc462f892883832444118892b0202002c49181c10c0a198448980291b72239c0eb83370c4e289410b833f05da0bcc6e288330f7a2054785814c867f24446dc8d2b11cd0cde4888db911ce075c080800b124607040148c030d8a0cdc350893b15c90cde005892302021ac43628911046224ac489887710261e542de8e948463040400589231222300c48e823114a624a43ce83370d4e1ae44938f390fea1c5c3e38ae303ae1c2219bcc03123a24440058923020208c452981c10052245c30286611226189c312890d0432104479c868707c20cfc48f8557066d0f860eb8c32867f17c42f684a10b76355a19bcc03123a14243c2852d01de045447381d717ed08c6080800b1246300c5298abc8307189c3128219042e39e2080c90d020224a40c1838b07c1060e08089290016248c0c186b5124e1a9c4868c03123a244452c890f04560c34492822501ad060e4868c03123a244408089290016248c0e089131902294410a890f07ee249447380d703fa060c49587a914f20ebc47080ab10c9060e0808b491251040662f8911121a300c48e8231125230ec08080d7067e0cdc0c1848596d2094c3824101890a243c48882311b72239c0eb890d180630ec58e81c10016248c302866112262c4418f83b1065a0d341f7834b117604947368243003e20944088b47107a04040a64485970a24321fbc90d1806247451483e194b2243a118c7b912222434601891d0d4e08c408a80d711ce075c3da83f10f220bac112890e846324343da8791170a243a105c1d70be1013641188a88017243402682310c9624a4601891d0dd61b5c64986a70416244411c80d70656184c528890f0f5a0e2c13e8a7906fe084c1d78e8f036208fc1f0800b06a108c6105804d1222300c48e8231121e243406b8a49044908c611889110416013418f83b1069a08bc486800b9806247408a811d01ae257c005832b0c26293c7c582598f0a1e02118c9110416) (ReplayFast.packedGroup 6 0xaaa174c035067a1ea404a858b01771f9c5024095817600d419e8095055701c44294095812a007401a82ab0679025605d818912b6395405d89ff0d720bd43358035067a06a43fb81d71916135c26e84d30a8a0554418809510ee22dc350841a851f09e41f640bb90a627fc01a833d0176281414782ab8fea06a2147ca05051e00d419e82a38fee06a2147ca05003a0a3c4ad82a31faa00d419e879d139a0ebc53c832903ae05541dc8b1101de038c0a688c30be2007c26b87bc8547256c33589cd03ae0fbc1788b8501de28040a68831146e21dc2f884d70e661ef435080230c550a3e502828f006a0cf40d487f703ae17c43998d2a851f19ac01a833d03521fdc0eb8977169e2f7c1d8831f02aa34fc1f7834b1062208c04a88771106217c2f8873109a6135c35084450c4a20fc3048246817727fc05d801d051e23544bb428f8f5e06a41f18601003a256c01a833d06521ea41c5828f06f20a8c78785a113450a8e00e89ab09890a3e4ad838b006a0cf44d588e107b60f74535800b16e60ad40f780790b22168418889a305d2230a05dc1a912b61ebc01a833d0ff61bdc00580bb12ee39ac15a87a906520e8c7bf8c3706f6230c2d68165054502ee0d48035067a2eac3fd403597fa0eec01a8a05051e02360a98a31003900f61a58a4308b636ba01ac3e3140a0a3c0a9801d007a02344bb846d0016124c4ad83bb06ae08ac5c28861055600d40e489ff13120fbc335857301761cc439987d514321d8c3af834b069a189c312812503fe00bc50d889489272814147859e88db281414785a2876b2c6c787428f92b6082e1dd835714ea218201eca0507c62d9c01e81db051e284c1058152851f2d9c01e81db011a25dc4ad8b8516e6002c0e485f116ce02344bb895b140a0bac115839307c6360a01eca0505d602344bb87c907c6256c0d4838f065208cc1a0803d0e560bd440682aa807b256c119838f06520d040d487a3003a2cec36d84bd15fa387c3408c4715da34d46e9863b092616bc01e863d135216147068ce5008e0a3c236887885830b041f842ab84662e2401a8d8283a70a04630419f8f92168c2cb85ab101a304c000408d876a023453a85fd12b50236502808d03520aac396408d940a06a459d83b50f2e32e41f581d319f6023442e819e8bfb0d5c43045ef8ff60cf22ecc58d0ac210bc275867f1f9a2d842cc89468baf155c284865b13ba112c39185b9024617bc0a584cf1855174e2eb833c8b530a5c570447d8aca11f2158c78b100e356c1d787d50df22d2435382b0864f207c4ab881904de0c9c66b4595925a1d4a160c1d1001503063d4827d14f2089416080c111c115b63bc83408a6709f41bf4531912e1382282c55b0ba6000a277cc8908e512a636b8b6285f30be47808a2a886702bc50743df89de25ca1d5c15313b10e662ca800a87231dc43bd87970ca90dc63d2871b07310dbe13c8e6f00290db6219853085af2fd44ce42b189e20c6c3ac41538b1e054a136c71d0ea9096e07c895a81b7255406d8960840b09b41378a5c82a7054c19e8205131a166c12d42ad8496084a12dc153067a08146c1880104b61e7c3e38679040a0ac40a9880104b60dbc0d487151bf61d5416b82ad07220e3c1448c2f19be0c1633d844c8563096c1028153067a1b6c05080490b3e166c6c1836f1fb1096e0a9833d040a200415886db0b36360c1b8825b18250ac62cd83ab10020db42758153067a081439581430f962ca41ef8153067a20040a187cb05621814330879f0f8e347c1828cd51326156c40084eb0d0a1d4c37c815b08821902182c20d113220042b38df3060a25642ec869487cb261c302866115d2189410c84a88757054c102859b07550f7e3428af88757256c1c8c33d0f96253a1b6c153067a08146c18153067a2004368879f0b3606a43e5898b129e1f1c68f836d01f214d2158c9970f9627fa102c153067a200410286d10f3e166c2d1800b06b2229415883710b3620041588a5b035225546ec896086df20041b743758e32323a1b8c6d1092222ba1b7c4eb0cb62db2158c3171be509de30386b10c4d082607c8ce6840b0d4c1024163878a0c7c163826f1261054e10486e102c6054c2c78353194d08260b1858f165e054c102c59f194d05e62c78ca682c7167c0b18d1902a6163c0bc8ca51762006400d80110812102c10285db0bea20043ce8163041209dc775889f0b3626242eb8e2309f6340a13bc71f07ca1d62104c2050bea058c2ed88010fca0ea2102c1530b1e1e742cd8ca51002219c102878506e20824158889e841320044c48ca707c2006c0088019081e12f410442058f3a200443381530b1e058c2cd89890022006c00c840b081e10242068ca5176205e43f485490e3e0dc434a81e3113e000c33485050e8e18c445a416382a609d410282770dc21a9c0a9836f06ea006c008801902c50dd640085930352001c5d08a8f04190dbe0a9858f0563006c00880191762102c1b342778dc21b6c0a9897e840b1b840a9879d1002219c2ea801b00220064207840b040905e62f981788413082445a4179900205e42cd81a882f31e74400886702a61cac28b8277000e08342b3855d151e163c2cf83710036004400c8669081e23440bc88b505f208cc6a2427782a609d62cf8bdc82a71e7440087170da2166c1ba87c702a617f45b787590562))) (q (q (ReplayFast.packedGroup 6 0x16e40e88b2100f6192c56d8075047601a42d7858501020b0c17583ef075e2d343be836d0c6625543a88eef0039020611d800b007218e43be8a6f06f501ee03889670c3a002c01a8b21171e0bd45dd801d1a5e2c2203ac61d00aa002c54f85b903a201c44b3864b15b608bc03485af150230dc4d483af04fa0fbc17582c315ae021c12780bf10f209944aa8eef173901a601a8b210c96002c0e883e3096212e46e9863918e20b0c05082eb0ea20fbc40683af1885015601a807112ce2c8400388eb07c6015403480750b5601ec2cb8ca7010224545668a2c81030e542d58d8d0b2e329c3088ccf0f8e07a4044880d0182104431c809301621f840404093872a05647bf86ec811318441ca87c70b5607a46a2808902b2370437640898c2236340f480b106fe02040d887450e9202a453f8fd880f72c841ca85ab000e23ac0f4809b00f6238416f82e7067a27a42cb8d1d0102329a03dc39502b23c3c1428ca680eb015401a800711d607a40388967072a076c19e807b00ea0f6c044407b856a040c4684075806a001c0ed833d00ea01c44b388eb03d201ec04c80691b1a165c4b08055072a2c8404a843f194e02c405d86d10126027205dc035000e076c19e8081118e1be438b861b1bbe0072058c373050e10f204ec68700d2015401a800711d607a40388967072a254435386d11f6a1a7434c801d02ce0bd4336866b11a2255439e81fd099e134c06680b1042a0864109893f047e092c12a86211872191204ac0710b56259a03ac07112ce00d400388eb03d2076c19e8055072a05647bf807511a1024e00e80430cda255203dc0a911c2240a034c05500e2259c0498069013201ea049c09b00f502260ac8f7f0506234203dc5ab01120ad42cb8acd11a101a601a800711d607a40388967072a2c84054807900d2024c0388967006a001c475805500f6234414585971f2a3154308895d184e10443b38f4480f701c44b38075850e0272034c0a900f601c44b381f9006a001c054807911d601a40f4807112ce0e5459080750127061c1bf408186fe1a940b38619081d01d601a800703b60cf44b0805500e2259c1ca8175164223ac4a882670d3a0a1c46880cf1f2a25743e384fb0fea147428d8093003a00b442182f50d72206c10b82a480ab00d400388eb03d201c44b383950b2e0154040803700ea00e46538f4503b60cf44708ee502b20594533405580e2259c1ca8035000e23ac0f4810d0b2e2c847d78055067a27a43e5801d1a3a16ac3e38ca70c2202541ba828502b10256308800f001a36340548095007e18c43a8874f20ad02563088c110e9a1d4482b405580e2259c7c48687006a001c475810d072a3ebc04a81e90b2e003c0068b21017605644da86a3050a239405487f500aa007406084110082085407f813f1f0e15a43b280b112c103fe3c287f30a7a1e02060cc270a36257427c8258817701c44b38f89006a001c475810d072a3ebc04a8597003e05d41d788e100aa02ec02084110a42309c28d876909fe083c1a680ff1fbe04ca05dc035000e23ac02a8687001e00340388967042a00fc11a89610162312c00e89550fea11844ac88568163254417a86b9173e19ac39e8a650c56255426784c70cea42cc2394095872a00d400388eb021a01fc7d78f890db216a2049c8eb0016033c7ca85c312b901c601a87b50f1a357471587b91812129444780711b8e0edc4f38aa91cea208a038c7b51c561ee460487630f1a100425283eb07d2226c1a582c9016100d605d803512ee0ec453a8852806b00d4502895b017602541ab88fb0dee01c45c4800a806b00d419e895b02861fd400e838f065202543d480bb012608a40f58239051e192c060800b049e07445d689cf181e025401a833d075e23841f782eb0d06375a114c035067a256c0a187f5003a0e3c19480bb012a0bd45c7800b0b5608a41da898884530ca41c7901d19ee2e0443888c283d70ad456785970b562b3446141959c5238747158dc70451060602382bc80e300d4038833c817702ec04a8035067a26ac4ad81a90ff61fdc00e8a0518162e24535800a817700d419e81a90fee02ea075cd23048d024e1748095006a0cf40c0895b032a024c0754189871a002a075c0a10cfa0ca43c0867304722a441c581890aea16242994093806a0cf404a82e90302256c0d48195012601c472a4093814219f419487810ce62c0c72c838f054603ac757837f0fc2194451c86d5012506564ad8181012a25dc0ca801d03d628145198b02854702844f186730cfa112c51788c511862624287810083d7065400e8977012a06044ad87910f662df43538948832b06a44ad8181012a028401a833d0c2a27bc583846503d61fea0c4c1890476089c46189bb119a2cdc4c441898ce6232c57d81948303273c1f18035067a025417482ab07da007433880a10cfa19dc0c0844d0c921be41518a1303121cdc2cf8d6a85470c4404a4181806a0cf404a867701420aac15188fb05d20fb400e89ab06e228140c48a59045e29ac4bb8ad9190e002c0c08d5086e31fdc2cf858f06e226221f6c8d913e21132151c095006a0cf4151801d17f201c455242a3812a0aac1518311845e2b5c6378a5514090a8e01a833d05460622155c9cf006a0cf433e80950cee0aac00e84d70ce2230417a822f1682070463742ab812a00d419e8aa517f2) (ReplayFast.packedGroup 6 0x5c229ec6a70d7a08bc319453380e2124a27bc47508de018c27b451fa14a09f40c2816906fd0ed65f18a62836f31344ee81b70b260ed228ac6f90b720e52289c54f09ff06dc1da44e18a92264a242c3d90909133637c8374898f059c57b44c58622124a066c06309da01e406644b189da0332254c0850585129608b810711ad124e1ca884f071912162ce8ca488db11042258f41132511ae2dc85d31f9e264a232cbc31325116e4ac8e56887b1b4c18944398cf21922216c2d906f90eb637c82c50c0a077a0bac1750759106e0ba85ae831f05d42d9408b82ea022a043c175010d05c60ba81708017063c00543a38746002a1f7cffb001507860f0800a83df07bc00543ed8b42002a1eec591001501e603c800a831b0634005407f80fe002a086c10d0015046608c800a822f045c00541ed83da002a1c3c38700150e9e1d3800a87430e8400541098212002a083c1070015043e087800a810b021400543db8b4e002a1ecc5ab001505a60b4800a82cb0594005416782ce002a1ebc7c910190f563e485e4876b1f242f143b38f921c9a19ec7f306790e563f4833c871b1fb419e437d8fd60cf21bac7ef06790dce2ed833c86e31ffc19e436d8e360cf21aec3db06790cfe1ee833c864b0f6419e431987ae0cf2188c5dd06790c062ef833c85f31c8419e42f187aa0cf2174c7dd06790b6e3f1833c85b31c7c19e42c98e2e0cf2162c61506790b063fe833c856b1fd419e42af8ff20cf2155c67d06790a963d3833c85471e9419e428f8f0a0cf2142c7a9067909ae2ab8a9284b3198c2df4255864a276a123cd070aed09066ae893e8477181451242318f462102114c21f0909049e2c58be081bb049c06e41bb85e606ea0fdc671179107e62008d5683d7182c13541e98ace1a520eec77f0af5076e3bf878683a700946a541c58ee626120d0c78b0fa9067e3d68ffe83231eac0e94187863208c20c2c32f16a105ee05089e282db0c5c36e416b8ace2c5a0a1c681188d04fe18687da8267184425441038c3a0be207fc6d11bf5030611a8d6c817f0d147c840bb8f9600d2058c4cd0069027601a89908137267404ac1530039024e3e38f350db205e2044c6050d720bd45ca8ba10c4a1cf40df841d11b9020e28f862c810311ac005407b800e00d40a0806d16c501de37c8c69067901d640c8b0c80e3175419e406d8dd61b5c5d84069806a001c00b820c80ab1fdc19e404382f605fc0368b54805703e40e5817e804f1244616401780e200d41f189671642005c4a6802714e6002c7fd802b008600740fd833d0f9633440cf8ab280870ec418f834b069a29cc2e38439059205542f38e048057009c0388967002e253401a8a7307620c7c1a5834d067e010c00e802b05e210e2021ca7307622c8437187f51192091421c402b87620c7c1a68a731a1a10e42e380070762010c539800b063e0d2c1a689510bce130c120873715ae00ac4b0884b0a3a146c01680d10c3e188c314876a808707141d983ee806f0c7c1d8899480571a1c2cb8fa4804f00d400b894d173207445c6831f07620bb44ca4017806a01c44b38b21000e015400581d1153e17c42dc803703b6258419e8017171e29b441e82f305ea0bb41d781a5003a20c43fa88910fda22342708773083a030200bc07112ce01d436c86e9194e15cc3538035000e23ac0348027013201540058b21153e16e401b81db067a3f540fd801d1dde255402181d1146e258433585f1099e2f5c4a8815500562a0403989a711a22c6400b873107dd01ce33581fd167e181474f8a25001100ae003801f00ee2b1431386250012104419081ff0056083c1a780ef1145005e36c86e9194e1a9c4b08951001a005c19885131d5a1efc039876f0cfa030474d8e9f08460612039c7810fd230840394075806a001c4758069004e026402a800b00e2259c5908a9f006e076c19e8fd503f6007477789550086074451b89610cd617c44a887c7055e01d4653807d05820bac39982c300b627ec10a88d1179e32044ae867d135901d62c2807507de0ebc1bd805b150101d601a800703b60cf44b084cf05d61ccc02d8a811c0e26a461b827d0fba29c430184510c4e19d410a8dd70c1e11ca02dc099052e01dc11682c2804f01c44b38fd5006a001c01b81db067a2c840fd807112ce3f5401a8b21000e00dc0ed833d11c229e403480a912c2015400581d10be2133c54f85b911d6254400e866b1dde28dc4aa802702b20dec140816b02da2344653805b010610b403a878512ba2f3c546821501de406203ac7f318860df42af85150f0201ce32685cf08e5009e01a80550016074400e8a37139a00dc4b0807112ce3f54590800703b60cf44708a7900d202a40c88bd706ba254418e833111a2007c0aa88371062207c419884910a220b440c8073004e068451a9082804f002c0e88a37139a19ac4a881ff004e24e2034c07112ce3f5401a8007006e076c19e896100aa002c54f85b917ae2c844a882c50136028c1ed828f14f20c743b9833103ba083c3f988d1003a1be4390801f139a3a6c62e881e806f00d402a800b03a217c42678a9f0b7201c44b38b2107c6187403a807b00d209e43258adb013600dc18082db05b220343f9877302b100de15f89fd057600dc04340759faa2eec1f882eb05ea00746978b9d0fea1d72034c07112ce00d402a800b153e)) (q (ReplayFast.packedGroup 6 0x1554284852d022a035c0e2821282a319e40658305153103d675a801a8193006c3538b490192163400d815301621a22064c58d00361a9c0a980c908362d24068c35312cd03265a48a04818b218401ac0070069006e0a985ef01a2006c16c80c90afe16340f480c514aa2fd2062c5ef00360b6406880c90afe07a41ee858d087213ac4a780c50a0a06a44ae8cd511d5032600d84390d2e12dc653401b8bde12dc00d833b0eee0a9415180f4803703442f786a702a6006c2bf85830b1a16c404f8257019202746138411034613ac2b3800302a211c212bc257132611f44ae4257813e0d9c45e412f83921272064c39b01a1006e06884eb0bde006c097875b01920c6c33383d306e60dd2064c69b0bde0c1c06884eb0bde1d6c353809f06ce054c27585ef08b60dcc1ba80c9000615840d1c7b905ad04be34280d0818b39bc18c828a8037054c06280d10bde12dc37a8685003600640088409128e13ac3ad846f08d2159c13640c581a213ac2f784b70d9e19fc6be8947003600643ad840908de11cc2f98567018a0dd41e9826c81eb00644a385d3051e15242a9855d1b7a0dd2068c0d10d9e12dc07a815314aa34ea07ac257025e17bc35381530ae6160c1ee85b106761ee44e189d9141e2a3427d8c27088600b407a8f51082621ac60281df03460d1c3478bca84af03440a9872b14aa040c2c68a04825f054c21c8a5512cd0346068812f08722582097c4b701a2095c09789ff13aa054c35383ff136e17bc353833b14162a3427d8c27005a104c2478fcf088616e429c8fc106ea0ebc1a3834b0486206460f87b081a317bc25b80d10cba3fa4162815b060d0346253895502a604bc25b84e5093616d43698687094e17bc25a84b9067627444e78c27151a1a9c1ff8b7b083a00b407785ef0676274427d89a1042a188410b84e90b7214dc0688dc314b913a62f783950ee60d0454a818912e113960a9812f094e17bc25b84b509720cec4e889cf151a03bc27d86a707fe1bd444f85b10c0a32044aa8215152a24944b844b9894e10e44aa44b5854a0a8c44f44a782a61a9c09783ff0bde129c20b81a8894f1a9c5bc43ff93b228844428a048677174c1478394825f16342f784b70d4e04bc3698a7d116a251c008801b0032227c24f83ff117e19bc3db87890ebe1d843c6878f0c4a0cec1628306825f054c353812f0f722882097c153096e1bd4343869b0d2e2954097433b8886105419d8f50825f17bc35381530e56270c4ec830700c2181424f8a0f1782110c0ef8c8103fe0b4c388821911662064281812e893f174c1478202891f17bc183448d8d2e0e6a145c8070bf20a2c737447d88720e6a21fc2ab06f910e61a983570d2e12dc0a9826d0b1a295416b441b8832001c409440b84661bd411543d3864a0c64054439b8d0a13ac4038ab0860f19e4155839506fa17d40dc8db285170b641ba426d9762329212bc2a5054622d20adc2ab0eea0a9415189470c9103fe401800d058a0aac44583950afe200c00682c50556222c1be83250cce0c6405480ff1bc200444a38019126610e207fc6e109d21d6204cc9f507f612d458a400d801a127c32d88030f8a0264183826c8133054c24f80990b2613fc2d2800d068a0e240ad828901fe129a0adc0990b2616946f0801a827b0d644754099893e02640a9865b001a0e8433d844b02b6157c1cd813d11d5056e60d8c19083504f600683a102a6072c3e288031f8a12e204cc00d07361a2c0a9400d893e003422580988273126c051828b07a50036006867b0133054c1a9868a806711bc0198476801b04e420588030afe160423e849f184a196c126800d0aa616740a9835904ae15ac23b84cf0be2072c55a400d862e003404c8da90151026604c83590279003618b848f1836157c00641398816200c3d0857f0b021f1c247847d093e309432d81530ca61c743a1874102b60d642b58b2d001b37340068139087e2042205c4e50816127c401894b091a0062272c49f1006252c246801a8817127c401840b12960044246c4e50dc212e2205c49f1006103424c89330816102424685950cf627bc38e89f5062e14a40548dcd0aa606e40d683fc8b2b129c0a9447d893e054c40185930b4a11f43e386d1094e13fe62684ff13b911f6401849f0b4a164c0a9879f0032004400d80af062e22fc626847d1b99129e0578e22893f200c24f84a706a615362d285931a5a11843e344a7893e200c1c4839b129a164c230854c80df1b140378415094d153633c831719fe1d52024c15311c61b6c0248b1f0e2a165224fc49f11f2200c0d48bf906a62e5c4b0449f900606a424f859d07c603e41a987d8893f37841a9849e897319e45c5449f97f2127a061c0c309e5127e4a8895b194e25544b08461093e0f541a2854d07410f5624f84b907b2312c2a6821508d20b0a1dec65b15b908461178abf15f6329c2c9822f157e2bec653895112ce0ef459f80a104222dc44b28a710cf6257453580af09390ef64b3822f157e2bec653895107c60ef400e86df061a165c37c875507aa16322cbc967077606821dec78b19720efc1de8c15073116461f18adb07ae166a2c4c66b1bbd0dae3cb836b102e1f5a2bdc993025a262c2268e3f06a2110c11f82c5019515de2848555051e174c1358aea8aeb16e40918b2c8ad3196c54141b18502126c57b83790362) (q (ReplayFast.packedGroup 6 0x25ac3c8831f1a7e0da481a8d3d02bd168619485a08c37105c729461997a2043a30ac4a514b2176c4b5460f850a314a305c51f094a2e12303c2a505462ec2245c2850b62122c2cc8ca68bfb0a1429445fb874a202a2fcc5990be6163413645f385460b2419d443d85920dcc2fa843c8bcf051c28e81231669179635a8e8a8bc7083448345df822e2eba2eec36d0d4916861d185a08bb70a1428f45a18b42157c054433f85ce0cfc054442d850a0d7421645d58582196c1de84ad08e1173e353816c8b8f03d461f45c3825a2f0c2218a891bd5165e18b86790b2d16fe0f882f1070e2bd22cbc3710b2d16d625180168a3f0cbc28f44a98dd212a21d9c44b0cf619d43278649049a1a5c1d945b3848632c22d7c2f106f916ae178838c821f25840878353132d16a607a87588b4f0ff42fd87588b470a141ba8379071a0b8415545a1865209e20d9c28506ea0df414781b283331994380819882cb367c0b280a88b2f0b143ad84ad09e211c22c1c3af0a7637ac2c0c5b9099915ae0f680a8860f1a5c1ca837d064a2d12087c3e3021e15aa14fc3af0719043e1ab83070b362884087829f136e24040e4841e860f043c14f835712021bdc510828b1116164c2d288b5060e160415a8f068b03353c50f4307853e1bdc51081d1060d0a7e1f1835712860a7c1ab890107c6250c08789b717b21272087c3e3045616041d1810f06ae0d0403d89008b03160c4be8581136e29ac05b45838456160c514890103920fac2cac3af0776082a2c1c3e30ad5157e142833f0abd09e6142835d04f116061f1856b0b0228841d285a501ae0cac11485931169160651083a506ae240403d8b108ad70d5c4a1410f821e046c4a14567856a0f822afd0a502ca0dea29fcbfd051514e60a98fc68a0b336c4a644e786ea01c41b9866709ce1d6c25684eb194e2554151850489cf139c342895489cf0dd41b9866700e214141518ca709ce3162286c4430a0514161ba85d312ba16e41be82ab08860d64281cd7511d51376151838c873f2ee41cf447185560b141e9815b08e50f0e3be8cc9078504de2ae8373026d08864ec83af1386241c5fa807b12ce14a41dd83b9076e0a1410584dd0442140c51088a70d06374c238818f0b0a15fc1c089b50679140e0eb83f108a3001c1798b0d10f607a410b8219104a32ac0a542219af20884119850d0f022f9422883790922126c0c7818889bb0a3c507812d03ae051c0a5802119560fc21c5c52904170a141c5820a891f17bc2e9849f06ea110437c883f05890f0e1968c9e80df1344037436594ba2d543cd836485130f041e18e350e0508f61b9830282a300f4377412f8ba60e3203dcd55065204bc03d823d02a20a2429f85290a050a261f883eb05e60bb41dd8529142e1ed20a8c23d00f604bc1f18007013a35540a0832b065a2ebc19487790ee61df43d7859b0b4a164c25181510022123c26e86a505120b7c5ff833c89bb0b2425bcd4f0039123e3bc87730f7e1a5c7bb837c847b01ec0a08d5506560cb45d783e3000e02743be8437047a18e4247859b0b26128c5de8d1c891f35540a0832b065a2ebc11e877d07c6001c04e84370c7201ec0978329172a123c2c6803d020602dc4c0448f86560cb45d7823d0efa10dc31c84b7073235f400e407b87c6001c04e8d5502820cac1968baf06521df4247843700f62f1c1cc858d0dee29cc4c1448f82823554195832d175e04bc1f18007013a0ca43bf8779091e1ebc2cd85a50b26128c1d2815100221a1c36c87c7056a00741f18007013a2e945d6896d12e210c42f8855709ba134c4bc81551c4a17b2247c12f07c6001c04e8d5502820cac1968baf06521de43b98505075e0eec1f882cb0a521ed43dc878f0f22342c4be896d091e21d42c68599130200442f782c906f914a61d889828a0b0fac097c3e3000e02740eb812e8a070f8c003809d1746127225bc77d086e08f431c8637096e063c24d8681166113a652886b5016d1396164826c8973111441f44b594b22532253c331065e2342247ce871e06226c4ab88a11f9602cc71d85d0891b0b141be447d866e260c1d8899c88e70b14160837c84f309e41bc44719012184479c441b944227647db841a887310e44b3445b8a221d9420644398cca3edc33889d90cd62884733835305ad106e06882d70e5208cc4b343ff99aa116205fc0bf00f201fc2658a7911e60cc40b38d9e86cf075426c85f085170544145896680031f1c2c9879f00010a2e05d828b0b350c1625081f8851702ec1dd8a6d094500062d28000811b29b4046420b85162e120a8c15104160c121a3c35708310c661958fbc860f0e3c5cc897c860b166c05d41f783ee13fa145ca7901ad095e2ab85d7186a14b2109c0ef01ae05340a381fd1ab105460a880ba83d32b9464086c50d41068e0c4834082a30eec1f5815106ae241c0eb849c82a3072483a40c98a563b1a01ec1530e56006c06480f5020600f44ce80bb093a05445ed841882a303d40a98fb6807b00f40a984b7019203d42468d3a807b054c25b80c901ea34ec34e86990d2e1cac0818a2114fa006c35383ff093a03440a989d90cde270c4ce8151047e0eec01e83e907d63cb41768adf106505460a989d90cde1a1c0a880610c0a320411d8625042a085c208841503d2283c0d1896683d318140dd89df1ea2077c3e883e88347) (ReplayFast.packedGroup 6 0x23ac12d8955172e06a200dc003062e0dc41a9807d06ea006c10e407d8006165c1a9835906e200542dc807d02a22554286895c80fb0dcc0018597013e0d4c18b8371021e02a4278807d03ca08742b08098843b043c4aa81e7875a25720f2c3130eb60adc67c407d89e201c41b98597013e0c5c1b88fd3007a10f4189875d04c60acc03e8e23075a227a09bc371062e05ac1a98359026e0a142cb81e506ea0e3437c828f107e2574221833e83cb23ac2dc85d312ba04b429b876115dd078e0f78003021e079c0f18c0b026f0a141b8845506de00541bc81e50ee6087409b41e386e20974184830306e605c40f1425d82d6078c07a41ef83de043c00182f103c507be00183d3064a0c0c178837103de13c401e875d007a0ebc1f98e6104ba1e4415d8267063e0d8a0f7c00305e2043c00e81e791aa39820f1c3530d8606ee528894c82e30dc414283870b7e0e343b985a282d707c41c383fc82a30b641cd413786e20a1422a836f06f20ddc198817081eb07c41ce83fc81970aac151836d06f902de14285aa8007000c2cd80cb016e0504087800301ea078c0b581c903ce17bc2fc8a0f025a04dc2b0868509d6054404f8a8b08ed04de507812d03ce17bc03d814113b211341d6847d050a04dc1f383af06fa0dd463f82aa826f17bc17581bb026d078e06580b701ea259c03d800300b607240d5c3eb0b2a14a207ac0cb016e043c0018a5301e905462f782c502a215a20afc01d0bde072403d844d07e20bac17682f31746342c64187b3075e107c32387890ebe26846b481df026d03d60af8bd1003a0c342f780f482bf050424e81c91746342c1f883b70762057c2ca897112da29ac00e8a4d0bde17e40278c6c82bf12740e4814112a22554535801d149a17bc2fc804f1c76257205bc15f120e043c52980cb02be241c478810f000623ac11581ab14d602dc4768bc5050a2e1406b858d030906ae28b895309d223b20afc3570316259c087815f019605ac087800312a229ac00e80b70b8e25344aa848b1e061814030849f12ba0aa47438e2b03be0914233416b893a000a09bc5b105560b1433c8b6b095a09c2044cc510b2a3a4a02dc3a302362c42001c1ef021e000c065809d02a6007402a888b092a19ac6ef86f905ea0fa4264907b075e022421f400383de032c087809d000e08341b480550aba174c445833b051e0e3417381e30006133c37c852f02a6007433587350d4e016c0b580a9026e0d5c220883f2165016e02a855d0ba6222c19d828f071a0b9c0f180030b3e163c6118153035613d47ea8357030a016c4684369819602740f78007041a0da41ab80cb013a001c0f7820d021e054c00e902509f641044a884c920f613b47ea894d063e0ec46ea879907d6255c5f4879b164d13b602a888b01250da602a888b07de0d5c0494351848629720f7c0cb013a043c0f78351000e294c2f1435183de0c2e1ab818a83df043c0f780ca82bf17bc0af40f581ea37ca0f7c09d061617bc00e8351000e23c42f18a6b03dd0d465e88fb686170d4404e800711e2178c0f78a6b1ea61ee400e8bf10d4e30fa0f7c0070bc623ac115830b003a02dc18688ed214a16840f78079162a0b0c5f886a70c350c2e00385e30d6a13a430d88eb11da2fc42d081ef061603321a8c09d06a23eda00dc01b1be50d461ab8bd1003a0c347a9833f8f7225543538df284f342942af82790151017e85287090abe09e414b80a900f213b402f40cb821e032c02a85ef133a057e5e8801c81970cfc2cd833f157623bc087899d17a2266c2fc80cb0d0a13ac0af85990b1a187a065c993025a262c22683ad06d20dd41d78e3f06a2110c11f80ca86d316e41b980710a7625642218368867f027455d88ef02be043c19f860f133a025402a810f157623bc07c866b02be1ae47428423083a15ec4c58621151a264a310c88b0ab60cec2e9828f01f219ac0de82751952339c2f3868706da2b140e38a3d11ed183e07c86c31d150cfe55d835b021e057c477809d130e0cfc02a85ef133a007433588210d8632a45d38b7b1d0e1ec421182170f1e297219fc495021e057c55d88ef013a15ec4c5899d0d860cfc4c9860f13361a14275815f07ba0fb430fc151194a0b243a9460f8d861cac5288c7912d60e0c2dc83290b460ebc73f8bc2867f174c2ad860f067e29444b5460f83de2c4a2bdc57b133a2e5c07c84948af7105c33786c3174d1466335801c8357054c02a888b051e174c2ae833b071a167c17381ab14c21c3a19fc5d3051e0a1419d833f07190da61558679058a2dac2568ca486470d5c4a7415f82be267402a85fb129d0876038838c82bf253c0af810f06ae23bc039899b0bde17e41b48453089a264c1d6812d06460c7c5e1821d18e50c8e229822b12d60e5c14282ff10d2235c53c83af0af501ce35a822b130e29444b58397050a0bfc43488d700e629e4191812513d50a7e14f8bc2843b0ebc11f837518fe032a0afc15f0bde186400e415f813a057c087861913360da420b821d175223ba10ec66f082e309c4c381410c36146c2908d7317ae1abc360876901fa146410e889b03fe21122f2c0f90bc9057e087815f0bde00744a7860f0c1623544b5415f821e18644cd8ad1129e057c1b4c5c71315057e04e822b07460d5c4778987082e186c6b986a70d5e1b0440e82bb0586214413380790b42))))) (q (q (q (ReplayFast.packedGroup 6 0x18143138ba1042e086447481b1947a272c0a4c1491c6e209c41980531acd0526500814880e7039c08780690012000c039818501ea128c0c2801d05ea1ae41d3809d000e23c42a28c8b09ae2fc45c6858911da1be419481b1055619d461781910682085412886270cb2180c46741b19d3e2aac10a8a5f19cd06161d3888b056a3cd43e3859d0da209b2073c357129e0d5c039c0030b6a01a60048003021e01a40398a53120e039c5fa415984420faa073c9670236075c03d809787d614a40c483411632059c6bc40918a12155c048852c80e70c2c00440698012043c00dca5313390026001801b001201a400e8567056a01cc0e88017160225341f583f11baa0b2c12c4073803a0ad404b40698012000c00d806903a201cc1d28fd517322532039c009000601a40e8801b111605545398073015a1694073815904560614476807b068208a406b418589360bfc43481850931039e2d28a7303a20554475894d01ce05662c9826c81cf01ec4a8888b0d0e1b641408af703621f1c0ac80e705d20b6c25d825312aa09ac4ae40ad813a005c003822b153e073c476892501de2a34673851d0ed2083c056407394e607440aa81f90b4a0d5c4a6807306ae25440e8888b09361a1c36c8281030a1f1c5d689550aca094c812828f0a123794253849902b20b6c611425383a228d451d900280e7164c65040698012006c0348007052101a600d80090006043c03982df0946197c261809d00d200de1158253006e23b216fc01b09460d5c004801700050afe19884c682e301fc116891480e7006c251801b0012000c00b835700e60f640b842638556143c188844b0aa5094e2ed8191124901ce1ab822b05560fbc44584910db2113c1b6807304fe23b40c88bb7068208fc196865111be19d4131807f1e1105c62ce826c8013006c004801d0ace253a04bc88b02e1002615f810f0006097404b81cb146e094c04e866b130e006c445894f05be25ac18f82e7132614046398d410e72090c07b80091cf22ba2173c3a504560a3c2848bad1316155c2188e1305650b7e4a783a5045621a419481b114c5025e001825d04a6027400d8097057e264c1558d41129e03bc11583a506821df418e8c73047e233c1b68a62812f000c12e8253013a006c25181cb0a1205044a7822b074a2eb44c585570862025c15942bf8036094c148c4a30139094e087866b0006261c00d825d04a6072c6ec80f91a82332c0de8a371c2a339c4c58147132613e424185b908da048c147855284a719ac4a789871116182c4b5831f1a7e094c63c812d178613ec63985b90b7630141d783c10f323274148863f0e76366c525429191160aac19e836d0909094e4a7866b1116182c4b58d3f074a261c1298605147a0a4415f84a5065608a424242bf931619ac4a78605147a0e941158987056601fc02e8041082235cc31286a90d6e327424185e88523105c5d08d7303f61aa435b804f12ad094e4c9822b130e06ac4c586750a8612941a082b30efa01fc7248af304a609341b68291057106ae335841709ae35cc0fd845d009e112441d887f199a0b320b5c41d174d01ce36c816a8037000c00d8073000e027415f896703ae06aa15fc01b000601cc003809d00f61bdc02d8f54856f135c6fe85150e6901ce039823d9f6e241a0fcc357002d01ce00d8003021e186403981f904f608f20fcc01d03f209ee0e883f114da0b2c6e382599cea29320fcc7b90d4e0d5c0fc423d91d608ac01141f9861a29644a68285214a0f6c1cc8ca705920a0411e4073813a005c3dc86a70d5e1b04115801d061a29647a9807306ae0e8c47682c300f21682039cd5d03a22e3c2f88e2b0a45008e28b895314b223b200dc003021e267412e82b700e600740fc822b0036197433082ab058a30bc52c896b050a0ca44d8401b84562b4400e85170282261c13d81cb14b238545df8e8712d60bfc434892511ae03bc59f8225029a1a9c12c8b7b0046006a12cc9b309b2115c12c427b8456046c02d83a30ada2e1458e82b30ee601fc52282b90586028c16c827b05be1b9419e826d06222d12039c99d021e097415b807303f33d5412e402f8d6a370c3358b7916f63a1c01781f90036134c0ea81c31ae21cf215bc09d0c323524568894f074608ac3dc86150d4e0b0c03f82b386323a741a0425d864623ba11ec2bf0d4a01e43be8278843b07445c782ed05e620f45d3808d083a2a7c2f881a50a6107be3e38593165107961f787c70b3a30f20f1c2ab0919064608385de82f30b144f7417187de1f1c2ce868c82d70db40c840939a3e222c4cd8d0510da1f1a00dcdc30be23a1c1828b788007006c2cd800306e2006c445809307e602641d08359041a0d4c0b540938036000c1ac820d06a6222c1b8859b0126026424a816b84b6257454681a882a30c0c1b9838c826f0dc40b8823d02d5024e00182f1075e0d4c00d888b06e2024c1ac820d02a639840a881370675054684e895c8127006c001888b06e20d141a98092826f1f1c79a86970de104be2cf817881eb1464087401b803603440014099851e04ba03ec30901e9006e087800303c600740f7801b0d860d4c09b81ba8037000c1a9831706e2006c73783fb05b20dd42d380710da61b94653401b80060dc418b80f5021e04dc1ac83530b2e006c14785d3091e0e341ba87770df220fc22085490ab6) (ReplayFast.packedGroup 6 0xadc4aa867501a6256c06c8147029603dc07880530306209c304881481b3048c0968c4d12b9034e0e580f9177e33545d3814d099e42cc0b940918122259c05aca53021d024601580050006043c15780ff074203d426082af1116128c0d480ff12ca1ae44a882ab06b223ac0488217043202d420b82b7134a05140fd40b58d7223a44a889550cea05241668ed909a61be416986ff15e63d242a8895c81231ae44748c652102189c569860901223b6416982d5148502464128229069a065c59e408d850a16ba035c2c5062e1752034c353000900ae0028353021e00ac032ca5312cd00c618b82c105e20a141c3801b07fa1dcc4dc81ed06f206cc0b28283136900ae4458005055e043c33080090c0a000c034895111d6072c015801d0d72023426b806f056e23a439e828f02562572015c0030012043c002806911d60abc01586a700622a844a640318d8a1a9c18b81cb12a20abc69f806512b61694021868512aa00c403582170b6501960e58dd919aa03e42908209029a108c06c80728057043c0018005001201a447581cb12a20abc6408217043200ac4a683890a9a06a412d8dd919aa2f5c673814d037a2054039402b821e000c004800500d223ac3308c810432085c302862512a20abc69f802b12b61534002810f00060024034895111d6198430286251902085c10c8d3f0056256c2d2831703960abc032895500de01ae18f89510b26329c3438d5f16aa0d940be806b0511019634287c500871d542c980648057072c01580f9083a08240218bcd00d607ac1934069855e1984302895111d601a400e86b91d3e23a411d8217094606a45d081b080d30e8444582af005101961648ca680531f1c2ce846080370b0414282f1070e10b41fe838d035a15aa004c359000b000c0348029000a262c0048abb097623ba004c029021e0024032801b003a0b1433c82ab11160ad40f18395037225643aa857f16510196014810f001201a4002898b00ca23bc001803101221b1435880b51326110c302866f03be2f04169812d1d86315c12a40b5803a00a40878003001201a4002898b14a6267415a80910d4e01944778dd9013a253c44585a514c60b240f7838f051e0df41ca81b90752298427940918052043c0048069000a262c032894f0006294c4ce801d056a222c4778dd9013a07bc26a8031039602444c980dd14c61a1c337860513262ecc6408625042e286c4ef85bb1ea102464a788ef003a0ad444581ef0cde181431284151902085c26a82b500620c7c284828f09aa222c4c383350f02298c34f8d5f0d0e0df41d78364800b00a403480090006043c00280910167302c4ce409181220aac33586b908a62aec47781cb016602744a780b5132628dc51a87391a82060c07b8ac4816b14242ab844b038a0ed2059cabb11de0244054c0f90396335470a8147132616e409184b316590246229898704ba0236302866b0d72072c64082170c4a28dc474808d0306074c078814c811b0bf4665407586561022002c10f0052002403288ef000a006c00e82c50556222c15a81e3030e0e541d781b901520d74171896b0cb20c7c23240058052043c004801b00520024034845300ca23bc001894f003a0ad44458005013a07bc26a808d13260cd403a408d821e198469f831f0c0a072c096909d1a8231cc39c814b05a203dc12187bd00d602cc05a81cb021e05f42f5857906be0f9415386c51cf101d615a888b0d0a0a3c284878114c61f1434f837d072a1d540dc8958800b00a4087800900d2114c03288ef000603e433081cb130e3354290841d084605340de8bd70a3a339c3b48073102a226c10b8243000901ce41388a100a6174405a85ea80cb0d5c4a7802980d200240018bbd00ca000c034800903a2043c00e807300ea02340148679058a02443538b8f05d63f143ab409180520562046c9d90dee23d203ac07300ca000c087806900120744046802900ea2fc447a83f107d6145c14d81e910f639c2046c01d056a222c034800903c60ebc0464065800601a40048bbd0006043c03280690012074400e809100e6036c36180d3058a039a06dc0db058a05663dc80e78556074453685ed075e16e42fe833c81b707443dc80d388a60562048c01d0d0a074415a835701b60274048807507e21a9c17585930eaa16942724091856a222c34282ab058a078c617839501ae06e404885930bc101d60e883f10cc207441f58c81042e086414c817d02fe41340ce80d300e9036e15a888b03a20fac1f885f1075e0bac26781e30eba1984353821c80e70d5c032c0690012000c5de818b1116000c08780690012074400e82b500ca23ac4a88a97011a0ebc0f1802905da342c2284065803a0ad4445800300d207440328f7703c5019600e8003002e145c08780690012074401486050cc2036c1f583f100ca1a141db83b905d60bcc586882310f622e4039821504320a6c1328625047e1094321847f0e2101ce01481d119022b94362829d084a00b40bf406980d20a440348073129e0e9c04980e711de0024001810f03f20aac33586b911d2083c10a8217043216dc128c6b90cd623a44c3898b08da09440a4c8250291094633a8ed90df2337c46984a5068108a63de898e841f19ac35c898718ca2e7c3138ad31316180c304867508da193c324823f0df20d3c76c882483f319ac35c88ef130e)) (q (ReplayFast.packedGroup 6 0x43c35c862b0c4e2e0c2088603011d014e1ab802a804b0094028c353005500ce7998cfb01d5009600180af00560a2c00d872b01ea043c4ce89871316264c1ab841905f606dc225809d01da009405484d5042a085c10c8250805700ac4b380030516253c01980510b36256a028c01b0e5603d408786b90b6d00ce00d80030e5603d426b810f0d721cd437e82cd11d238644a880af06b223ac094883b08ba105465985e8805f006c001872b01ea135c08786b90e6a1bf447487c102ba00bc20b8f27042e08644448a5d08c620a40798050805700ac019829512b500ce28b80030516253c4aa896712a200ac00d872b01ea043c35c8ab90bc601a433a8091042e0864019895d025a0e146028be7088e397c77f80528067201400d80030e5603d408786b90ab6112c076894d0712130457986f90b3e1cd4267803281232544034801b0006043c4aa872b01ea1ae45c18c650c56189c20886030c12023c4ae8bc318e604b41e588811809023e33a855b0896150c42d84750a22017420640698036000c087872b01ea1ae43808605190208ec51e87370e6a189410b82f70942137c4e5822911260f34838402b92aa000c057828b00361cac07a810f0056256c4a8896712ba0bec0db402b8006006c39580f5021e1ae4017904d11d20574012821704322aec47581290e160522012c10f00361ae439580f5000641340ae88e9005e2e0c67589391a2e023c50a401b816a006c001828b0056026a00dc01d00ae006c1a98003051626744c38069013a024408281cb0036043c05789930a12009433d85d7131601bc07b896b06521c3453140258006072c0878e83015e264c4c3809d0c0a19840898025009e262c05e806f02c625ac1948341042a3eec5748277019e286c44483210486141c2f6876b0f9e0d2a027c5090aae095c21882150565009600181cb021e3a0c0578993130e0274077810b023a051c0a688d7024a012c0fe83e5004a2054095898b1436013c358879303d62852095c4110d0a155c7e284788227043c3028987000613543cb831f078a2ce4163876b18ea04941378507106a0f9444484211035041600d8003051614d207bcaad063e0b1c66d85bd059e3242034c02b012201a4078c0f90396310206cc44b01d9024605a801b06a6006c001828b133a02441488003021e02bc4c983a701b219ec33c80f1042a085c10c80f706821df4194858712d503de00180af132619ec0878129130e03bc2528ce7205a150c30b898b0b0e3c9c35880f681e30364001810f015e264c0788c4b131503c6557848481db0f145568b39072215d206cc003021e04a41d389870c0a198401780d901da085410b821906820ca44b583c51e7a03c2076c0d9021e000c330802f0c0a02bc4c983a7130e320413b8ad30d4e04144b58329068212147dd851102ce3abc07682311dea06d43a541058f2e0f146c58f331e7a0d4206cc10f00061984017860502520e9c4c380ef094a339c0fe832b01b20864078896b0f4603dc3c987070faa0ebc1bc86b104ce21ba07bc81d14ba21440b08cae81e31e5c18f83c51b162ce4102836a81b3000c087827715a6207452e8851195e2fac3cb8160812301a455a801b06aa01a60018347003500ae1a9801b8006043c00d896502a62bc44b3401b8006043c578810f00060a2c4a7896512ce03fc330802b00d223ac0e58e830c0a200c4a88091190209dc00d86a70d8a02f4550894d078a0c7c4984091800602bc087828b129e25944b380ff005601a447581cb1d0618144018951042e0864048895b0a9a0e244a6879716720c7c09288388123072c07c882a8037043c001828b129e259c07f866112a2320413b801b03d21b146a940698006050414587d880af2ff4001402b821e00ac3618b49000500ae001828b129e25944b388030742043c07f86610a9a256c017801b042e08640158219042e105c5d086b1048100be362816a8057000c4b2896702a6254401584870f2a16f41cf402b8006259c0a980af021e0a2c4a780ff0742200c2a6895b0c0a25440158beb102a297443e8707097100ae1d088030f1200a200dc3170006043c07f866102a6200c6408cc504ee1a9c36289550d0a1d743aa84cf0df217a46dd883e80130e6427f4005851e0a94188838c800701a4004800300360244015800507c6043c02b896503962eb42f2802e80af001416080090006006c048810f00ae255452c8e15129a16e414282f1071a0dd414781e680af0014160802b0612000c048801b0396002434280d914b217c44a684cf050a0bc422a8a7914ee1d6c70a86e50da60b642dc8ca7071a093c02b89b88037043c002802b00122f444b28469003612d2073c45506f50376082811311a1006e178839d0582006c00a877303da09e2048c13d00090026034800912ce00ac00282af128a01ce2d28593194d00264b380910012256c0018005021e01cc475825b039633546ec8ccb1c2a051c4ae895509f215d2039c88b055e18143308d5d17ae23ac12d81cb19aa05346ec8ccb037a1484673895d004a1da4039828f01b620541be824318d50246048896681b70ebc59183d281b30b1423485d481a706ac11f88728123001401582af11160e744a28f3500cb1674653402b80d2043c032809112a200ac15580050006043c157888b01fe259407a86b906b223ac0e58a3711d2) (q (ReplayFast.packedGroup 6 0x2b0c09983db0175009e00080a106520a146984009804e002402880a906a600041b882ab014219dc5b8853d14a2253414282f1094e02641c6878112ba16e427c8c7681530d4c00084bb12aa10bc6058b4080a3000405086770a7a2d22004c0270012014424e4091929a015e178813680a3000415580a100a22df433b8b7106a6253414282f1070e129c1bd878106f205a42a3828704463be2028c00106a600342178b40801312740578ebb00120d4c4ae867b001b00044aa8b4b168219c426b81c08013000470b872900121bac36b800c804f000400e80a10cee009c5fe82ab058a0b04238808d02b6192418d8f67077a0e5422686a70d9e0c444fc404f8f5a329a014caa500010036205895c80071874000c00300022544001800106a6261a001c53f00050006000800d0645006e13e821f057500361ac8001805200044ad802901210006087800300a2003420c812900ae006c4a783a50456030c330804f0e5602d41eb86a70001013e08786610c0a253c00d822b000601440578993074a266c56880d30dc6320411d86250576099c023804f13161054054879310dd02a608786610c0a014405581cb00063a0c05780290036222440e88590152086c10081ff0ed6190c3e6834a809f006c115810f00a202ac0e586851a42013a061c00300a202bc4c98419015606dc4c584bb00a2006c4cd8ad10dc619e416182bb01aa12bc06140d58d96298a069c7af01a61a1c53140d380a202ac0e580031d06006c24485f0801b2ad41a980510156006c02b834501a6003406a84bb00390356401854c801b043c330800300a202bc00682fb0039034e0018051015e257407f81b7003a255405584bb00a1015e02b80d1133902ae01480ab013a128c055805700060a2c4ce40ab805202ac1a9895a8157128c05540bb87323252055c05701a102a668080d5028d00ae35382c28053014428b802b005203d4001810f00a219ac395802b0a2e02ec00d80ab130e26741eb80af01a637644c582fb0151034e5ac81e4815702ac1a98950815703d400180510156072c07c81cf179a28dc5dc80510006043c335815d1c361f5428b80bb0036345c1e58a4b19c502ae05583530006043c0288ce101ea02bc66d8f3312ba1be438080d281570d4c00d80f7068a03d4001810f00a219ac28b80bb129a02bc09487a312ba147c07980ef205a041410a822d1cf6234425382fb12aa039407080df01c6367c59683af015616e4804410580360c2408240f38f460c241a280f3045a05c4254806481e7147c46884a701e504161a284a90726019207bc02b01a103ce0b38d9f00f203ca07ac0030a2e02ec55b80030a2e02ec55d40f383da002a015c0030f16145c028810f16ea00aa05ec03d02d902461a9809c80a3000c0488051017a3eca076c2b1099502f605e849481d708dc08b8340817f01fc468408f810a023a048c00301d6014405d894f000603b43c580bd03e2006c1ce80eb021e03cc00e8469100e0ff44a88359075e23ac41081a10df20e6c2d4895509e2105c0488d73017e2532079c61901db03ac05e849512cd03ae0018353017a006c02880bb06ae106408780eb013620843c58ad10456261c1d187b10d4e0aec1618267010a03b44b583dd126903b655680bf0af235da075c00306a6043c7278003017a014405d8495133902fe6ce8d3f16722ab466d81250b9902f605f805112b60d4c05e40bf817a0d4c05e80bf01d6186400e800301da173c5a440ed821e23ac6ec895481d7006c05e8967100a0d142c7859f1a5234b43e340cf812a259a05fc359017b000c02880bb0646000c02880bb129e014400184190176006c02b809b133a17ec2ff8051013a03e4001810f003602ec0de85fb0cd6261c13a85f7151a339c5e685210e5e1a1c4c98d17082e226c0e3887d0bce1114707867a816b006c001810f0c0a1c0451e89c08123132c16e40698756275a028c0510006043c0348e4f051501a603480910b362672048c3530529023e74880be80df042408c88f280d31864028c05700a1014e06b88d680a30074001828b01360d4c0a989668057015c014c01d005200ac502402f8a261522015c09d100606a2014c003017600740178abb00560344087841700360d14371880307c214846ae88eb07aa03e46968028805f007455d802b01a20036001801b021e1b8c401800d07c2181433088eb12aa066c53b86f9099e20fc3218ddd0be211140ea81c310fe091440f402b80362b4400e8003133a253c20c83a50dc608ac16180f100fe0634159401b816a006a012c983078a0a8419b401b80a2000c145802b133a01a4087801b004a1ae4442402b80560d5c00184190516267400d872b07ae043c35c80251c32014c26080f509ae1cd437e82cd0e7a23a44c3802f013a00ac0578129148e20ec284867b08ba3f9c20a896b19662ab2029c01b00061cac07a802509ae043c35c87350dfa0b34474828b130e26740158d1f09aa01bc73e83c91966081a012c05100060a2c4ce802500a601a62cd809c80a7043c00d80030e5603d402980250bc60a2c4c58987133a1ae4034867508da023c4c98c79025a30c42e587d1180a0f2c39b82f7196d023e33a810f0036000c39580f500560a2c35c855b0a8619ec07681c509aa023c10a834101de382c7428511081a104402e8474811f006c001872b01ea) (ReplayFast.packedGroup 6 0x3a44b14027845a06da004c0090b36009c1ab8235005e00240fc804912ca045422682ab049a08b4050820f02ba07f4324824b06da151c11b81770366081408c8121066505de2c98008822b00bc1558009045a009c05085590a1206e40fb8115145e04040bb41f7804e0024050802f0556164c0fc80490ab214240dc822d1a6208d4126896502421694199814d06da1a94050820f04020a4a090c7af065e0cc40908bbd11ad00be004859b004e0d5c3458009005e009c2ac81f70a120d5c16acd0f129900be01380a10ab219ec28482d5037200ba126c277001100be01380a10ab219ec627802e8413093410442d58a16067c11d81b9092d08d61ac802683f3020c01340098012009c1ab8950836f04640a682708207047400e4027804e07e44e1810303f2009c4e1859b03f223c401389c3045a100420180a1015e26bc0db8d31134201ec4c380ff0c5e26fa0fcc2d50012040e081859a823b135c33882ce82070aac081822d0142083c0ae80bb040e07b40a681b30a16365c08e410383f2040c13b895509ae19c415580a1041e057416781370a8e234411b84a703fe0a4c16d822d0142164c2ee801883f307e405d823505b7164c0b94103804e040c00e8049856a0122081c2350b26040a169c2af029d097e13e825f05a60a22167c20f01420b3a16ac0090b36002416a80af026e02ec050820f02ba08b4468895d0cf634c4198858712990b5600481ed041e0284082814d0b2606ca0e0c955015e19c426b895d0cf60702169c3a5052210242958886804f0b4c4788407080a100c54a8a4112da26bc5fe802712a10b4e3d7800881ab035400e419589920652168c4d70ce20702167c20703820522166c38713890b2e75d801c84771eb411d42c7873206ca08ec1010811014e08e8052821706cc136812501ed014e0858052800338bc00042b78a7a0002024c04900010ac65048000854f0f0c00042a588b60002001c00308350a8600183fe853b1644000429b8bb20002081c1030001011602280008383070400042999826000214acc0100010a465fd80008107020c0004127824e000201dc03b00010a2e359800084d309a400041a7834e0002080c10100010a265e38000850f2c14000422f845e0002141cdf9000109f6325800084ef2b5c00042758afa00020a7c14f000109be31a800084cf2d2c000425f96c6000212ecabf0001096656d800084af000c36642558f860002129cef1000109465a0800082f705ec00042419736000211ecc55000108ee66e800083bb07740004239914e000211bc9d3000108d670b800084673b5400041db83b60002118c90b000108b62c58000845328fc000422790120002111c0030b81050e0a18000843b2484000421b8eca000210ccde90001085e27e8000842b374c00042118f760002107c6770001082654d8000840f31bc00040a181420002102cac9000108063c1800083ff2c7c00041fd96ca00020fdc00308b107e6394800083df1c9400041ed95fe0002060c0c1000104fe09f800083d7351c00041e995f600020f3c80f000107966bf800083c73f6400041d3965600020e7cfdb0001070e7a2800083732d7400041b5954e00020d9cc1d000106c676b8000835b3c0400041ab949e00020d4caed000106765af800083373b4c000418d95ce00020c4c9e10001061e25e800083072ccc000417f92ea00020bec0030d9105ce667800082e33474000416b800634ba0b1c541000105865f9800082bb2dc4000415b972200020acc0031545055636b8000829b1b5400041498c6e000209bc223000104ce11a8000825719fc00041298006109a092c6eb000104663738000822710d4000410f886e0002084c63100010416319800081ef18e400040f58c760002079c61300010386308800081bf24f400040dd8dbe000206ac6810001034636d8000817708cc00040758856000201ec42f0001003634180008013002411e8009001a00f41ab841911de034400080a10cee2dc411980bb0c6e0cb403a40d1883203ca061c3390f0100f61a9800d801223ac1ac818b018600340008b4b0b1a2e6a006c18b007a0aac0008aa5001a2592061c0011d6a2d2a055c2a50546329a01ec0010556385c39485650dae2e6c11382a501ba0c3a004c1410012259c068899d00f602ac01e80bb8002028433b823301c218dc394844d086a035201ec0ab000226741dd807b014219dc1198c6f0c6e1ca421a803d0de61a6c6988a0f089a30c201ec001046631bc01e80a7133902ae000899d02822c1c11c80c314561ca40e489d902aa084c548898319b203ca036c00117f6145c08d8b1d11e604cc12f4009801201b405d80df01ea000473380a10cee08cc0708637089a10d40138175019202aa07ac14101e7000411c82ab014219dc5b88b41157e2bec13682a50a16365c080840881cb1bdc0e580e3975a262a06fc0c301be1272070c0010556028433b823318de18dc3248435058a0db437940df8002046c1198c6f01561a9c0c480d281ab181c69840d394a22f644b540c382360e8c05540bb801201b405ac941000102ae00080a10cee2dc411982b300f60d02054c3a3015101b60a0894f14b2062c4a68001014219dc5b8821116962cfc46882ab033e01b2054c001023621c411c8bfb150a01443c888ff081227943d840518002046c5488bfb10e2)))) (q (q (ReplayFast.packedGroup 6 0x2372003c003001a07c41f18007073a0334184822f003a364c3808665075e0f2c1e283cd129a270435380c102b6006c0b788d080230d4c008406f868202d408381170561017e020877d01e603ac207401181fe017c008806f12ce04cc09b806b001a0e1c46884a702ce01d46538a690eea1e2452b821080eb000c1c387ab1e2a3ed40b2837f06f626d41d782f107be1e2c5bf406f80d6003428b80ae80d70b3403581370266125a035c00302d20b3424d800d070e01ac09c849706060174132824f14720f42035c1690f5a126c006838701e609241978165062a375c51c837e80bf0e1c02f808f00060034184822f006627ec5878e91049e09946eb805d138e23ca02fc011061208bc0198003001a0e1c05a876f0eea1df4013816900bd00461a9801112b5017e1bf8d9f008e375a019c22f001a049403a401186a60042016c76f004f1dd43be80e104e100464b38011004e1dbc006815d03061dcc5fe86a7047223440dd83870062059c7da8b30804f08e4013802d00de09a43458f3903621a6c183402d804e2ff41ed8399194e06c43538697011a06ea013c96700222ff41608c0b00390046006822f031a09740f4876f0eea1df41cc827080130e9c0b04003805a000c00480a104ee02ec0b181ed0232053401982ab022a009c146805f00d610242c7801080d708b46cb823c80bf02ec050832b0559009e194858f004d00ce001802d00120d4c0b1814d1b05002601680030066022c10780090b3e028402f80ed03c5017e02f845300aa12540a9801d04ee002404e82ab045a253c035902505ea13ec1f483f1075e0edc0e6838d0b72236a045c02d000600cc24a82d3055608b400480a1041e04540ff8e6f01b2032c19283d30606022c0f1814d0b1e0cca045c21b0116018c25840cb80aa0aac116838d019601c4199410d98f216e414f405f8a86017a06cc055045a0e24178815107f900ce004802d0006054c019809d003a27a44a7403386b200b40018277041a0364004849504b6054c00e820f03fe02840f186a7037a040c4aa894d0ce2136c1e28c75006503661068103129a367406c4103900a2a84076c58f02e500ae402814e800700ac001800906a60d5c16b40e983221292020c32d020e2c42015c00900060d4c04e820f014202ec05a4029970a23b200ac0dd01d1000e7e3896712a2000c0168015129e062c0148a6b00390056004895b06b223ac12d8c7c80270f741f68ca6800f201c275846901ba1d72001c02d0006001c00a801301d900a616285ef0451004e4a7818b12ce2554014801d0ce229644a68b3f12a238a471584c91c3a222444d88b10e2600ac020895d026227dc0098956808320a443f822f02820aac297855d0ba6112461188d1003e01fc08680590082104422f402ba14a08bc18e87630abe09e43d9829700f200aa076c0150012020604e806b89c6253a00ac02d000e165c00e8003002a259c5be8090802b00b402b8371022a0204184822f073a005409083d3024a055403c82b907ba2662003c0070316002404e80291c06253a003c359000e083c05088eb129a0f1429285870cf62572003c02d0006001c1c381f112ce0b2c0768af4800f0e1c0818120800700b408e8003000d017e15580a10ba6112c1528428800f002404e80a1129e062c4b3800711d6064c4a6805f0436129a001c02d023a0454040845300d6000c02b801d019a1af40dd40cd86e20c2403e80cd07a5047608e8009016302c44a740d981b2257208ec11d0d4e114c5a48002823b00b4229811d02da007475d8002823b099c081c3dd048102be10a85ac805b04a4081802d015e0aac0bc80bb03da104400480a1030e007404e822d023a146c27c8101046e3f9c196840902f6262c539897082f304a4081802d015e0aac00480a1030e007405d820f029210440b1814d023209dc1d3822d013a04740bc800714660d5c47683291fce0d0427c8d9882f302841ab8ca5131623bc6cb8009013a05ec23688d7049607f2094c103005a083c05d83570012027405080b505ad040e01681ac816b052408284110d4e394a016c353015e02d40164065845a0e8479a8064816b00244ad8951055e083c0ff8065054204f2032c3a10466019203ac07501e900b605781b7016a00b4081411585560be4104410392ba309c2088250805b259c4a8810316a62c2c6048c7d08a621ec016812881ff253452c8966816b02d407f81038556259c4aa8a59129a0a141788473003a1af433884d70e6a01de03b85e881ff02842298179003a302c00140b5845e0aac4b380b512aa00a408140b583de08fc13386a704821ec41318763185102be05a80ff033e002404e80a1041e061c05d81630292007405789e9132619ec08a82d11315067e00480ff02ed0586119848481ff0d4c07f41458a4205141fb40ff8d1602d407f8161022a19ec050820f003a161c33d80b5014205cc0e0894d0a1e07b40cf823b026623420b0c0b5041e080410280a102c2102434580a10cf614442c38237066225320dbc00912b506b60048177802e253a05acfc702ee02d421941779f8e19ec0bb81f703f219ec0508679035a161c28781b7130507e600e81150872276426b80bb059d07de75a8176836f1eb4194878082ef3f1c0b1c0bb040d0486004822f06120124137411581420eca074c1630093301c161402f8a9e) (ReplayFast.packedGroup 6 0x50c53140478002253a016c00106b5007e001849b0a6500560018669088642740968582801f04b47218e3f0a7602e412281a5079d001e1a080ef18f900061a98000800b283c0a98a0c80030d6400a8001001e178c00289670006040c4a6831f06e2167c116800712aa25443958061005a0ebc06d834d1786007c091895d0aee174c147843b0aa6124c2888219081900b6001809912ba110c09685030b023b7a00ac001019e003e001800f000e0004002837100c22554475801500ba256c24f895d088604b471f8503008e3b7a00ac00311d6001c4aa8951001e0004002837101222df418f807d093a036c5da895a801f000c00e8001000a0dc4003895511d619a406a8317051602ac0078015005a2574221812d1c7e140c6f58047875e1602016c003000e25544a8837100c2127c2e9828f0132096c05b83af0032253418f8156802b000c00389550cd20dc4048801512ba110c096909d1bd60ebc37c84e6802b0dc42f983dd194d003e000800f002900161ac8005005a00740008538805b000c380800712aa0294475402b80061c043e98cb91a120f2c0264019838e3532007c00308d2037440380d503ce04fc11787550516104426784f108c6012c132804705ca093c15e800f010d001600080050032023c75d896680330004016895d000a0d6400180010056259c3c5800700c223ac65c8ced00320ebc2dc895b0aaa1424101854b1da21db40d780e705a900b6002849512ce3aec24a89670f16000c1ce8309045e1c0400389550cd20f8c65c8ced075e06941e283cb129a270435382bb0586018c1408085009d001629c801c800300b400282af0002001c4aa806506b212ec4754063873a29e4184822f058605bc03f82b1081203da022c399113d00164b3835900060004003895509ae2544332802d11d62efc280895d051e0114001802d051e0004395822f0612001403181250482055405584c480c7000c1ce82c3057601e404282e107a602ac1be40458006001c4aa84d70cca1af40dd873505e20a1403b4005800600b41478001000e1cac03080050482143c1888549073215c2002c003061208bc1ce828f05860aec1fc8079010a0b84055833d06220c045f68ca680030d6400e88eb000208b401682af01a21f1c03980d5062e01143aa83f309560b240218ca700c600144ae4031836603d2000c359005a0004001800712ce255447580a1051e1ed44ae87630b922f0a000c001005a259c0018965058223ac4a88031129a06ec18f8d3f1c56320c35386c7008a133c2f881d512ae0f04122834a8003000428b807500cd02864b3896511d60b0452c8e15129a16e405b4001800e00b44ad801d058211a406e80d5045e04fc12e8755020a13cc16c8001018d019e00e8015873a03540338014813f000c38081d909ae386439d84bf0d7e1ab417b89f312ae32cc0cb8dfc805b00b47e3809f00061c040ec86652056001c4aa84d71c321cec09e8003000e255426b86650f5e2efc03283d90b3a3a042f88367194e17140a286870826255c1778256813f3f1c116801d044605ac40183a1027a2efc2678044802b001c00e831700290256079821f020900b61ac8fc7012a001c4ad895511d61a2c25d8509045a001c111801d01aa0e24016852705a902567e384a312b50056117801d01aa0052033c003062e001c1ce80dd03ce08bc161810f057601e4023806704c9001e1ac800680e708b41d087c70b3a05c2003c353000d00fe68a87f0800f001c01f820d092a01cc12d809512b6027c546895c813f001c402822d0ab6174c04c847b07a5025604a808f8206000c380850480e7166c003403f86a600fa035c27d04be0a4414a82b0807f23ac003803f00d601cc12d895b1a0e0a82039c007050601ca035c2af00c9018e12d8a8d12b500fe345852f00c6023c00187010cca40ac003822d11d6256c0fd8cdb001a0e844a6809f00d605cc1ec80c1194e129c070819d020a104409b803f0a3614840b3876901f622ac1bd409f801a001c0da80330ede1674013408f803a018c0038803025605fc1d088eb01e2256a031c03d000e0034016868b0506003401e85570b2616944a384f6805b03442d281090b2600b2003c353000d006e0018665197233b46928ce709023422003c96706b20d4c003401980061e2c65c8ced1692069435586bb01f23354123400780362ff400c800712b601761b88a5911d6253466a82f1050a02644ae401986a6000c047809f17fa006c2cc83710ac2163401e8007001a08e40e7846f00c601742fa83d30a8e0dd4129811f00321a5c0d8408f80362ff42b085990b1a0dc424f85d3051e11ec4a383d309b902362b2803d025600ea00dc35906a6001c00d807592b6254415088ea80370034003801b00ea23aa045c6a701e901d6001803d03962efc4ae84cf025a2a2c277401b8036241c4b389c30a5e001c00682a700ea155c0f2407583f6281200dc3530035015e05d82268037001c297801b12a223ac0fd895a8037006c00e8bfd1816000c147800d04d2001c1178033044e07a40c78775062209ac2498e0907f2028c32b833c803700341348557000e0c5c5fe828f0582006c0028311064a3824135401b995a063a003c353000d00466638002800f259c0018011000e114c05e801d0cca1af40dd80570f16364c38081991ac21cd41e583cd05ee)) (q (ReplayFast.packedGroup 6 0xb45c782f5120a050c543400b800e007c012802311e2074400588f50f6a38ac1f885f114da1e3417682f309a22cf44ab400b805a02ec52a800a804b008c016804d120e007c003801114b229b447683af0415008e00f802d000e008c5de801d017603540a1802501a2164c0184025800e007c0118bbd003a00b437b814301aa00940e889c313b22e3c17582ed05e6084c000800714da0ebc01680bb00f60744008834102ea342c1428823115208540c785ed0ae616142e88381025a28e467440258006114c003801f0dee01ec01680bb0472002c06b83410f8a08845364023800e00b4026801f0dee074400883eb075e0e2a00fc01f0046128c4834023803e00b405d8022803f00b408d800703ae128c00f800700f600b404b8006803f001c0eb8015002229d471583f105da0bcc39f4015805a046c003822b009a0e8c588806d00f6008a007c2b50b4a010a005c03d001a03d2004c1e717aa04fa003c001001e1cac4778011000e0024016800b013a03e463e899d045a2b04093859f002a007c65280270a42147420884f90186070a00ac00111de002c04e800901f200441478a8d078d002e0008015000e003c00580b2803715840f24015800200b40038011002a267456085fa802b00044778015013a35240044019800208ac01e858d0ac2069c12a80531b4a042a00ac003000200b4026899d001e199400388ef00220054030898b093e264c0018443025a390c71f80b90a7609140d28a59079d00560008033007a163412a8ca4801700040088ac10462049a004c001000e003c02380bb092a267400486bd16fa25ac1c1832900560d0404e80ef1d1500260018001001e004424a899d017623bc1d1805f008202a404e861500362c4415981dd03ea01843b9807f08d638f41e38553035e04ec0f0800a800f0004001800f0cca23bc4c380110012027400381cb01f2335451b8bad19ce051c2408ac71c29001e001800100120274477800f0cca261c0088007008e02ec00a899d074e00640fa80610ae214041e3828f038a0d040778f2f1c1500660008011001e002404e8007008e02ec00a899d074e003400d80ef01d20064079828f02922d5c1e3401b800202ec1a082b30efa086a00cc001001e002404e8007008e02ec00a899d045a03bc07480f30202052427c8a7a802b000435e8b7d1d1625ac1c180ef1e31001e0008009045e253c1d1805f000e09f40da8289001a098402440078006000400888ef001e002404e894f0746010402f822f0e5618044ce8615000e02d40ee856d063a1dcc006810d00c215c401783c680130004477800f001200040e58015181626744a7805701c50056000822f129e01344ce801b01ca296411c896b05fe235a004c001001e23bc4c38015008e02ec00c8009133a1af401f40198002003c39584a30c010056000800f0946267401680a90efa016a007c00113360044477800f013a00546a4899d01a203e406a80470176334c07a40158002035402380930176267405a8a590efa0e0c037400f800600044cd88ef002200642f7829b00c2262c24f89930006110c3348015001d00660008011003223bc01280011336013c4ce804b008d013e001800101aa266c4c3804714b21ed471580bb12d61d8c3c687b91c2a1a9c36385b901ea06a40ed889b007a22c4030898b0cd2170c29384e0804b000400c899b0946267406a800111de261c023814301760094353803f81a600ae1948062804b0b1c07a4019800200644cd88ef03ce10440128ba901390096000899b03ce08bc06a80dd04ba043c0f4809511ae09b42c9899d0037000452c896b10d2253a00cc0011336035402e894e8023000420c8025009e004425b80010006019c012899b0e0200443328065013a106402780f9007e014405d8987037a006c0fa8e3d003200ac3af8a3d1595006e00187010cca00fc229800d03362f3400187010cca190c65c801b0686408a033c0010832019404e804f130e0a82032c0010006013c008802513363aec4ce89870cca106402880571316027c2cd4057800202ec11c805700a61df4118834080a325946a7804680230004027841900220724012801d00a2414c0018001014e00d402689c319e237d44c18b8500a6069c10989d880a30004001804f083200440e48035004a25446788df5129a0a744b38c15077e364a008c001004a013c20c80470022027407c8d4905ae0e9402882748023000c000899b0e02004466d83968023000c000804d133a364c1d7801112d62e1402981ab14f215bc83f405187ae360c2908411050d013e000800300a2009420c801d009e02ec032803500f60bd408d806306820eec1d38d931986260a032c001009e009400e805100ca3aec16b800907ae1252032c00117fa128c4ce404f8002013c04040518006000402880c5129e0e8c02f8025003a1c0403282d7034219943c587d3034a00441e5896b13822e1435382b701d209841124065800212541f783d704e9014600180250946013c1d18051003a01b41e28d92809f128c7e3402580021cac01280c5009e2ff404d405d81be0e8c02f404f800200945fe82d7018a027420c802d0e56050c078800109090096027805d0536054c01680bb17fa000420c807b004a0eec5d180638236068a02ec0010832029c027c00117fa00b4025899c809b0e94035404b8002) (q (ReplayFast.packedGroup 5 0x44b38047000a27a400b818b001a08bc52c894d214a176c009821d057e02fa002c00900020074008800103160012008c17702a500160008009003a037406a830d03ce0044002892f027e02c42f74005800a000c1178059007206041324011800200240bb400f8012000404e400980160022006c95114d6259a004c011008e003400489510e0a259a006c00912ca163406a800d001d0046004859a801f00140048563007608bc14c81b28013002c00280030022011c0e88009042e2eb44aa400992ca00240688011008e03545c782eb14da0eec0074011894600264b3800900170d5c00240098012011c001800b170e0652005c08300090026002800b02221ebc006896504f60022005c7af00160036000818a8017011c13d8bfd003a002c4ae800d0006110c33480dd01aa0c340f3822f0822041422e8603099e40f40ef400d800a007404681e7045e044c14c80448017000c002808d00c2037414785090ab206e409a83990a5a10240d982c9054609fa004c0050002000c10b898b0cd203544c380dd03ce08bc12e81e9012a043c0828ca511ae1df42b98a590f6a1ee44b5878d134e05f44e483f503e5001e0a08005800200140038035005a004400485e305ae002c0068b8f14e60bd447680bb120a0e3c15a8188801b000c000800b000a027400380350012178c00882d711e200b40c289050cca0bd451988ed06521514001800705ea00b41d380bb068203bc0c88ce715561a9c0e981eb07b20034064400b800600040028007006a00242f1801105ae00b42b389050cca130c0058a730159002e0018001000a002416b802d013a001c01a85e30022159c4828665098600da004c0010012001404e802d0176302c60487b901aa10440454009800a00040038035013a00b463e8a5901de00a2002c003000e001400585e311e200440048c0b120a0a6c03088f5093e23f40118003083e24640df86fb06910026001800b000a00b400c801511ea19a4001802d003223d40088061093e23f422180070bc623c453589050bde0022002c003000e008c00f802500f6002c01680110036018424f800303922e5400e8069000a054c3348443138604b47218e3f0296051c05c8243048a0ee439c802119e50096000800b0046001c0e4801f172a007414d80110bde17e45d183af07e20bac01680bb01aa050c145860704da01c41c681a90d4e057a00fc003005a01340058019004a27640088061093e283c0038089003d009600180070046002c008802d00322e8c1d781c900c2127c105802514b2000c37d8978804b2e644b840238016127200fc9830a524272005c0230016241c003801f004a) (ReplayFast.packedGroup 3 0x2c00080470012001400e8055045a001c17a800d002e0fa41d78099004204bc4ae801b0822070c00c8011001e25441f8819720f6000c40f8819033a0054009801f02b1008602a86a702e61cdc03884cc802f011c00484950001001e0238005001a00040048495003a015412c894d1baa167c2c78ca70d0e41ec5c68003176e0ec418f8833103e004c1a683eb10c6211c139800700420d82004c009002d003e5eb800e80432fa400740038986000a00fc2a9000500764f4800e800f001c802800e8037309c0074019951a003a00ac60d0005004e1218002802303f4007400d8cca000a000c009001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479641 : (runProg 6 (evenMask 217) (s2479641,get4 s2479641 0) p2479641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h26 h27 h30 h44 h58 h59 h60 h64 h84 h92 h110 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479641 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3304,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z819 1),Z4135,(R u1 Z819 1),(R u1 Z819 1)⟩,(R u37 (R u1 Z1666 1) 37),Z2486⟩,⟨⟨Z291,Z3649,Z291,Z291⟩,Z1058,(R u37 Z1879 37),(R u84 Z2686 84)⟩,⟨⟨(R Z465 u26 26),Z3954,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1212,(R u57 Z2076 57),Z2811⟩,⟨⟨(R u110 Z682 110),Z4061,(R u110 Z682 110),(R u110 Z682 110)⟩,Z1499,(R u110 (R u101 Z2307 101) 110),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3327,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z892 84),Z4156,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1731,Z2551⟩,⟨⟨(R u71 Z328 71),Z3752,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1097 u30 30) u150 150),(R u37 Z1906 37),(R u101 Z2742 101)⟩,⟨⟨Z490,Z3973,Z490,Z490⟩,(R u57 (R u27 Z1250 27) 57),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z2843⟩,⟨⟨(R u7 Z722 7),Z4079,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1542,(R u110 Z2370 110),(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z87,Z3415,Z87,Z87⟩,(R u27 Z928 27),Z1765,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u71 Z363 71),Z3896,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1127,(R u37 (R u7 Z1971 7) 37),Z2770⟩,⟨⟨Z546,Z4010,Z546,Z546⟩,(R Z1339 u122 122),Z2203,Z2888⟩,⟨⟨Z764,Z4096,Z764,Z764⟩,(R u27 Z1564 27),Z2388,Z3199⟩⟩,⟨⟨⟨Z185,Z3506,Z185,Z185⟩,(R u92 (R u84 Z1014 84) 92),(R (R Z1843 u44 44) u164 164),(R u60 Z2649 60)⟩,⟨⟨(R u65 Z418 65),Z3932,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1171 71),Z2034,Z2793⟩,⟨⟨(R Z623 u5 5),(R Z4028 u26 26),(R Z623 u5 5),(R Z623 u5 5)⟩,(R (R Z1468 u30 30) u157 157),Z2260,(R u57 Z2924 57)⟩,⟨⟨Z788,Z4117,Z788,Z788⟩,(R Z1604 u91 91),Z2430,Z3246⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z3312 u124 124),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u65 Z843 65),Z4140,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2497 57)⟩,⟨⟨(R Z296 u69 69),Z3665,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1070 u69 69),(R u37 (R Z1888 u5 5) 37),(R u37 Z2703 37)⟩,⟨⟨Z473,Z3959,Z473,Z473⟩,(R u84 Z1219 84),(R u121 Z2093 121),Z2819⟩,⟨⟨(R u110 Z691 110),Z4066,(R u110 Z691 110),(R u110 Z691 110)⟩,Z1530,(R u101 Z2320 101),Z3105⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3353,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z899,Z4161,Z899,Z899⟩,Z1749,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3757,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1101 u30 30) u150 150),(R u101 Z1932 101),Z2754⟩,⟨⟨(R u27 Z499 27),Z3978,(R u27 Z499 27),(R u27 Z499 27)⟩,(R u121 Z1268 121),Z2158,Z2858⟩,⟨⟨(R u71 Z736 71),Z4084,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1546,(R u110 Z2374 110),(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3427,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z944 84),(R Z1791 u3 3),Z2621⟩,⟨⟨(R u71 Z368 71),Z3908,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1135 7),(R u101 (R u71 Z1997 71) 101),Z2776⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4015,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u27 Z1358 27),Z2217,Z2894⟩,⟨⟨Z770,Z4102,Z770,Z770⟩,Z1569,Z2395,Z3211⟩⟩,⟨⟨⟨Z247,Z3525,Z247,Z247⟩,Z1025,Z1852,(R u60 Z2655 60)⟩,⟨⟨(R u65 Z427 65),Z3941,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1177,Z2053,Z2797⟩,⟨⟨Z635,(R Z4033 u26 26),Z635,Z635⟩,(R (R Z1472 u30 30) u157 157),(R Z2270 u124 124),(R u57 Z2928 57)⟩,⟨⟨Z796,Z4121,Z796,Z796⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),Z4146,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1712,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z315 7),Z3689,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1075 u69 69),(R u101 Z1892 101),(R u37 Z2714 37)⟩,⟨⟨Z479,Z3965,Z479,Z479⟩,Z1223,(R u121 Z2106 121),Z2830⟩,⟨⟨Z705,Z4070,Z705,Z705⟩,Z1534,(R u110 Z2359 110),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3382,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u84 Z904 84),Z1753,(R Z2588 u122 122)⟩,⟨⟨(R u7 Z339 7),Z3820,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1108,(R u110 (R u101 Z1936 101) 110),Z2760⟩,⟨⟨(R u27 Z512 27),Z4002,(R u27 Z512 27),(R u27 Z512 27)⟩,(R u121 Z1280 121),Z2183,Z2869⟩,⟨⟨(R u71 Z745 71),Z4088,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u27 Z1554 27),(R u110 Z2378 110),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3446,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u92 (R u84 Z998 84) 92),Z1817,Z2641⟩,⟨⟨(R u1 Z389 1),Z3916,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1146 7),Z2022,Z2781⟩,⟨⟨(R u92 Z589 92),(R Z4020 u26 26),(R u92 Z589 92),(R u92 Z589 92)⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2221,Z2903⟩,⟨⟨Z774,Z4106,Z774,Z774⟩,Z1581,Z2408,Z3231⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3551,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1044 u5 5),Z1866,(R u60 Z2664 60)⟩,⟨⟨Z441,Z3946,Z441,Z441⟩,Z1191,Z2057,Z2802⟩,⟨⟨(R Z647 u69 69),Z4053,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1485,(R Z2275 u124 124),(R u121 Z2937 121)⟩,⟨⟨Z800,Z4125,Z800,Z800⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3322,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z883,Z4151,Z883,Z883⟩,Z1727,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z320 71),Z3701,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1088,(R u101 Z1899 101),(R u101 Z2732 101)⟩,⟨⟨Z484,Z3969,Z484,Z484⟩,(R u84 Z1227 84),Z2126,Z2836⟩,⟨⟨(R u7 Z714 7),Z4074,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1538,(R u110 Z2366 110),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3388,(R u65 Z68 65),(R u65 Z68 65)⟩,Z908,Z1759,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z343 7),Z3825,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1123,(R u110 (R u101 Z1940 101) 110),Z2766⟩,⟨⟨Z532,Z4006,Z532,Z532⟩,Z1319,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u71 Z751 71),Z4092,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u27 Z1559 27),Z2382,(R (R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3491,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u92 (R u84 Z1005 84) 92),Z1831,Z2645⟩,⟨⟨(R u1 Z402 1),Z3924,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u71 Z1163 71),Z2029,Z2788⟩,⟨⟨Z605,(R Z4024 u26 26),Z605,Z605⟩,(R u92 (R u84 Z1437 84) 92),Z2253,Z2909⟩,⟨⟨Z778,Z4112,Z778,Z778⟩,Z1589,Z2415,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z287,Z3633,Z287,Z287⟩,Z1051,Z1870,Z2679⟩,⟨⟨Z453,Z3950,Z453,Z453⟩,Z1202,Z2064,Z2806⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z4057,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,Z1495,(R u37 Z2291 37),(R u121 Z2941 121)⟩,⟨⟨Z809,Z4131,Z809,Z809⟩,(R u92 Z1639 92),(R u110 Z2465 110),Z3294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3305,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),Z4136,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u37 (R u1 Z1672 1) 37),Z2488⟩,⟨⟨Z292,Z3651,Z292,Z292⟩,Z1060,(R u37 Z1880 37),(R u84 Z2689 84)⟩,⟨⟨Z467,Z3955,Z467,Z467⟩,(R u84 Z1213 84),(R u57 Z2080 57),Z2813⟩,⟨⟨Z683,Z4063,Z683,Z683⟩,Z1527,(R u110 (R u101 Z2310 101) 110),(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3328,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z894 84),Z4157,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1732,Z2560⟩,⟨⟨(R u71 Z330 71),Z3753,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1098 u30 30) u150 150),(R u37 Z1908 37),(R u101 Z2745 101)⟩,⟨⟨Z493,Z3974,Z493,Z493⟩,(R u57 (R u27 Z1251 27) 57),(R u110 Z2148 110),Z2850⟩,⟨⟨(R u7 Z723 7),Z4080,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1543,(R u110 Z2371 110),(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3417,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u27 Z932 27),Z1773,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u71 Z364 71),Z3898,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1128,(R u37 (R u7 Z1973 7) 37),Z2771⟩,⟨⟨Z547,Z4011,Z547,Z547⟩,(R u27 Z1352 27),Z2206,Z2889⟩,⟨⟨Z765,Z4099,Z765,Z765⟩,(R u27 Z1565 27),Z2389,(R u110 Z3200 110)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3519,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u92 (R u84 Z1016 84) 92),(R (R Z1844 u44 44) u164 164),Z2650⟩,⟨⟨(R u65 Z421 65),Z3936,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1172 71),Z2035,Z2794⟩,⟨⟨(R Z625 u5 5),(R Z4029 u26 26),(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1469 u30 30) u157 157),Z2262,(R u57 Z2925 57)⟩,⟨⟨Z791,Z4118,Z791,Z791⟩,Z1606,Z2432,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3313 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),Z4141,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2499 57)⟩,⟨⟨(R Z298 u69 69),Z3666,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1072 u69 69),(R u101 Z1889 101),(R u37 Z2708 37)⟩,⟨⟨Z476,Z3961,Z476,Z476⟩,(R u84 Z1220 84),(R u121 Z2096 121),Z2821⟩,⟨⟨(R u110 Z694 110),Z4067,(R u110 Z694 110),(R u110 Z694 110)⟩,Z1531,(R u101 Z2322 101),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3359,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z901 84),Z4163,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1750,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z334,Z3810,Z334,Z334⟩,(R (R Z1102 u30 30) u150 150),(R u110 (R u101 Z1933 101) 110),Z2755⟩,⟨⟨Z500,Z3979,Z500,Z500⟩,(R u121 Z1270 121),(R u110 Z2161 110),Z2859⟩,⟨⟨(R u71 Z739 71),Z4085,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1547,(R u110 Z2375 110),(R u121 Z3149 121)⟩⟩,⟨⟨⟨Z141,Z3430,Z141,Z141⟩,(R u84 Z947 84),Z1799,Z2626⟩,⟨⟨(R u71 Z370 71),Z3910,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1137 7),(R u101 (R u71 Z1999 71) 101),Z2777⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4016,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2218,Z2896⟩,⟨⟨Z771,Z4103,Z771,Z771⟩,(R u27 Z1571 27),Z2401,Z3225⟩⟩,⟨⟨⟨Z261,Z3545,Z261,Z261⟩,Z1027,Z1853,(R u60 Z2658 60)⟩,⟨⟨(R u65 Z431 65),(R Z3942 u26 26),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1182,Z2054,Z2798⟩,⟨⟨Z637,Z4050,Z637,Z637⟩,(R Z1473 u157 157),(R Z2272 u124 124),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z797,Z4122,Z797,Z797⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2457 u44 44) u46 46) u176 176),Z3259⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,Z4147,Z859,Z859⟩,Z1723,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z316 7),Z3690,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1076,(R u101 Z1895 101),(R u37 Z2716 37)⟩,⟨⟨Z481,Z3966,Z481,Z481⟩,Z1224,(R u121 Z2109 121),Z2832⟩,⟨⟨(R u7 Z707 7),Z4071,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1535,(R u110 Z2361 110),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3384,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z905 84),Z1754,(R Z2589 u122 122)⟩,⟨⟨(R u7 Z340 7),Z3821,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1112,(R u101 Z1937 101),Z2762⟩,⟨⟨(R Z515 u3 3),Z4003,(R Z515 u3 3),(R Z515 u3 3)⟩,(R Z1282 u91 91),Z2188,Z2875⟩,⟨⟨(R u71 Z746 71),Z4089,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1556,(R u110 Z2379 110),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3469,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u92 (R u84 Z1001 84) 92),Z1818,Z2642⟩,⟨⟨(R u1 Z392 1),Z3919,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1148 7),Z2025,Z2783⟩,⟨⟨Z594,(R Z4021 u26 26),Z594,Z594⟩,(R u92 (R u84 Z1431 84) 92),Z2222,Z2906⟩,⟨⟨Z775,Z4107,Z775,Z775⟩,Z1582,Z2409,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3610,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1046 u5 5),Z1867,Z2674⟩,⟨⟨Z444,Z3947,Z444,Z444⟩,Z1196,Z2059,Z2803⟩,⟨⟨(R Z651 u69 69),Z4054,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1487,Z2276,(R u121 Z2938 121)⟩,⟨⟨Z802,Z4128,Z802,Z802⟩,(R u92 Z1633 92),(R u110 Z2462 110),Z3263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3323,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z885 u20 20) u26 26),Z4152,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,Z1728,Z2537⟩,⟨⟨(R u71 Z321 71),Z3703,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1089,(R u101 Z1901 101),(R u101 Z2734 101)⟩,⟨⟨Z485,Z3970,Z485,Z485⟩,Z1228,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z2837⟩,⟨⟨(R u7 Z716 7),Z4075,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1539,(R u110 Z2367 110),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3390,(R u65 Z69 65),(R u65 Z69 65)⟩,Z909,Z1760,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z344 7),Z3854,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1124,(R u101 Z1941 101),Z2767⟩,⟨⟨(R Z540 u91 91),Z4007,(R Z540 u91 91),(R Z540 u91 91)⟩,(R u92 Z1325 92),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z758,Z4093,Z758,Z758⟩,(R u27 Z1560 27),Z2383,Z3186⟩⟩,⟨⟨⟨Z182,Z3495,Z182,Z182⟩,(R u92 (R u84 Z1007 84) 92),Z1837,Z2646⟩,⟨⟨(R u1 Z405 1),Z3926,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u71 Z1165 71),Z2030,Z2790⟩,⟨⟨Z609,(R Z4025 u26 26),Z609,Z609⟩,(R (R u92 (R Z1443 u91 91) 92) u124 124),Z2254,Z2910⟩,⟨⟨Z780,Z4114,Z780,Z780⟩,Z1594,Z2418,Z3239⟩⟩,⟨⟨⟨Z288,Z3635,Z288,Z288⟩,Z1053,(R u37 Z1873 37),(R u84 Z2680 84)⟩,⟨⟨Z455,Z3951,Z455,Z455⟩,(R Z1203 u20 20),(R u57 Z2067 57),Z2807⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4058,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,Z1496,(R u37 Z2294 37),(R u121 Z2942 121)⟩,⟨⟨Z810,Z4132,Z810,Z810⟩,(R u92 Z1644 92),Z2470,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3306,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z827 1),Z4138,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2490 57)⟩,⟨⟨Z293,Z3661,Z293,Z293⟩,Z1064,(R u37 Z1882 37),(R u84 Z2692 84)⟩,⟨⟨Z470,Z3956,Z470,Z470⟩,(R u84 Z1215 84),(R u57 Z2083 57),Z2815⟩,⟨⟨(R u110 Z685 110),Z4064,(R u110 Z685 110),(R u110 Z685 110)⟩,Z1528,(R u110 (R u101 Z2311 101) 110),(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3351,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z895,Z4158,Z895,Z895⟩,Z1734,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z331 71),Z3754,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1099 u150 150),(R u37 Z1911 37),Z2748⟩,⟨⟨(R u27 Z496 27),Z3975,(R u27 Z496 27),(R u27 Z496 27)⟩,(R u57 Z1253 57),Z2152,Z2855⟩,⟨⟨(R u7 Z725 7),Z4082,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1544,(R u110 Z2372 110),(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3424,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u27 Z935 27),(R Z1787 u3 3),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u71 Z366 71),Z3902,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1129,(R u37 (R u7 Z1974 7) 37),Z2772⟩,⟨⟨Z557,Z4012,Z557,Z557⟩,(R u27 Z1353 27),Z2207,Z2890⟩,⟨⟨Z768,Z4100,Z768,Z768⟩,(R u27 Z1566 27),Z2392,(R u110 Z3204 110)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3522,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1019 84),Z1845,(R u60 Z2652 60)⟩,⟨⟨(R u65 Z422 65),Z3938,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1174 71),Z2049,Z2795⟩,⟨⟨Z628,(R Z4030 u26 26),Z628,Z628⟩,(R (R Z1470 u30 30) u157 157),Z2264,(R u57 Z2926 57)⟩,⟨⟨Z794,Z4119,Z794,Z794⟩,Z1614,Z2435,Z3254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3315 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z4143,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u101 (R u65 Z1703 65) 101),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z306 7),Z3668,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1073 u69 69),(R u101 Z1890 101),(R u37 Z2710 37)⟩,⟨⟨Z477,(R Z3962 u26 26),Z477,Z477⟩,(R u84 Z1221 84),(R u121 Z2100 121),Z2824⟩,⟨⟨(R u110 Z696 110),Z4068,(R u110 Z696 110),(R u110 Z696 110)⟩,Z1532,(R u110 Z2356 110),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3372,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z902 84),Z4164,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1751,Z2573⟩,⟨⟨(R u7 Z336 7),Z3816,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1104,(R u101 Z1934 101),Z2757⟩,⟨⟨(R u27 Z503 27),(R Z3999 u26 26),(R u27 Z503 27),(R u27 Z503 27)⟩,(R u121 Z1271 121),(R Z2167 u122 122),Z2862⟩,⟨⟨(R u71 Z740 71),Z4086,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1550,(R u110 Z2376 110),(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z156,Z3443,Z156,Z156⟩,(R u84 Z950 84),Z1813,Z2632⟩,⟨⟨Z386,Z3913,Z386,Z386⟩,(R u7 Z1139 7),(R u101 (R u71 Z2000 71) 101),Z2778⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z4018 u26 26),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2219,Z2899⟩,⟨⟨Z772,Z4104,Z772,Z772⟩,(R u27 Z1572 27),Z2404,Z3226⟩⟩,⟨⟨⟨Z264,Z3548,Z264,Z264⟩,Z1028,Z1857,Z2659⟩,⟨⟨Z436,Z3944,Z436,Z436⟩,Z1184,Z2055,Z2799⟩,⟨⟨Z641,Z4051,Z641,Z641⟩,Z1474,(R Z2273 u124 124),(R u121 Z2935 121)⟩,⟨⟨Z798,Z4123,Z798,Z798⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,Z4148,Z864,Z864⟩,Z1724,(R u121 Z2525 121)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3691,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1077,(R u101 Z1896 101),(R Z2722 u181 181)⟩,⟨⟨Z482,Z3967,Z482,Z482⟩,(R u84 Z1225 84),Z2112,Z2833⟩,⟨⟨(R u7 Z710 7),Z4072,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1536,(R u110 Z2362 110),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3385,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z906 84),Z1755,Z2590⟩,⟨⟨(R u7 Z341 7),Z3823,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1121,(R u101 Z1938 101),Z2764⟩,⟨⟨Z523,Z4004,Z523,Z523⟩,(R u92 Z1315 92),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u71 Z748 71),Z4090,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1557,(R u110 Z2380 110),(R (R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z178,Z3472,Z178,Z178⟩,(R u84 Z1003 84),Z1819,Z2643⟩,⟨⟨(R u1 Z396 1),Z3920,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1149 7),Z2026,Z2784⟩,⟨⟨Z599,(R Z4022 u26 26),Z599,Z599⟩,(R u92 Z1432 92),Z2250,Z2907⟩,⟨⟨Z776,Z4108,Z776,Z776⟩,Z1583,Z2411,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z284,Z3613,Z284,Z284⟩,(R Z1047 u5 5),Z1868,Z2676⟩,⟨⟨Z447,Z3948,Z447,Z447⟩,Z1197,Z2060,Z2804⟩,⟨⟨Z652,Z4055,Z652,Z652⟩,Z1490,(R u37 Z2287 37),(R u121 Z2939 121)⟩,⟨⟨Z804,Z4129,Z804,Z804⟩,Z1634,(R u110 Z2463 110),Z3292⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3324,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z887 u20 20),Z4153,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1729,Z2541⟩,⟨⟨(R u71 Z322 71),Z3706,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1092,(R u101 (R Z1904 u69 69) 101),(R u101 Z2736 101)⟩,⟨⟨Z486,Z3971,Z486,Z486⟩,Z1235,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z2839⟩,⟨⟨(R u7 Z719 7),Z4077,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1540,(R u110 Z2368 110),(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3412,(R u65 Z70 65),(R u65 Z70 65)⟩,Z910,Z1761,Z2594⟩,⟨⟨(R Z360 u136 136),Z3866,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1125,Z1958,Z2768⟩,⟨⟨(R Z544 u91 91),Z4008,(R Z544 u91 91),(R Z544 u91 91)⟩,(R u92 Z1326 92),Z2197,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z759,Z4094,Z759,Z759⟩,Z1562,Z2385,(R u110 Z3192 110)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3501,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u92 (R u84 Z1011 84) 92),(R (R Z1839 u44 44) u164 164),Z2647⟩,⟨⟨(R Z410 u137 137),Z3928,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u71 Z1167 71),Z2031,Z2791⟩,⟨⟨(R Z620 u5 5),(R Z4026 u26 26),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1447,Z2256,Z2911⟩,⟨⟨Z785,Z4115,Z785,Z785⟩,Z1595,Z2420,Z3244⟩⟩,⟨⟨⟨Z289,Z3644,Z289,Z289⟩,Z1054,(R u37 Z1875 37),(R u84 Z2683 84)⟩,⟨⟨Z458,Z3952,Z458,Z458⟩,(R Z1205 u20 20),(R u57 Z2070 57),Z2808⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4059,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,Z1497,(R (R Z2299 u46 46) u173 173),(R u121 Z2943 121)⟩,⟨⟨Z811,Z4133,Z811,Z811⟩,Z1656,(R u110 Z2472 110),Z3299⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3310,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z833 u145 145),Z4139,(R Z833 u145 145),(R Z833 u145 145)⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2493 57)⟩,⟨⟨(R Z295 u69 69),Z3663,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1067,(R u37 Z1885 37),Z2700⟩,⟨⟨Z472,Z3958,Z472,Z472⟩,Z1217,Z2086,Z2817⟩,⟨⟨(R u110 Z687 110),Z4065,(R u110 Z687 110),(R u110 Z687 110)⟩,Z1529,(R u101 Z2317 101),(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3352,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z897,Z4160,Z897,Z897⟩,Z1735,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u71 Z332 71),Z3756,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1100 u30 30) u150 150),(R (R Z1931 u46 46) u166 166),Z2753⟩,⟨⟨Z497,Z3976,Z497,Z497⟩,(R u57 Z1254 57),(R u110 Z2154 110),Z2856⟩,⟨⟨(R Z728 u143 143),Z4083,(R Z728 u143 143),(R Z728 u143 143)⟩,Z1545,(R u110 Z2373 110),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3425,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z940 u3 3) u20 20),(R Z1788 u3 3),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u71 Z367 71),(R Z3904 u26 26),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1132 7),(R u101 (R u71 Z1988 71) 101),Z2773⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4013,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u27 Z1355 27),Z2209,Z2891⟩,⟨⟨Z769,Z4101,Z769,Z769⟩,Z1568,Z2394,(R Z3206 u122 122)⟩⟩,⟨⟨⟨Z189,Z3524,Z189,Z189⟩,Z1023,Z1846,Z2653⟩,⟨⟨(R u65 Z424 65),Z3939,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1175 71),Z2051,Z2796⟩,⟨⟨Z631,(R Z4032 u26 26),Z631,Z631⟩,(R (R Z1471 u30 30) u157 157),Z2267,(R u57 Z2927 57)⟩,⟨⟨Z795,Z4120,Z795,Z795⟩,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2444,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3316 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),Z4145,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2516 121)⟩,⟨⟨(R u7 Z314 7),Z3670,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1074 u69 69),(R u101 Z1891 101),(R u37 Z2712 37)⟩,⟨⟨Z478,Z3964,Z478,Z478⟩,Z1222,(R u121 Z2102 121),Z2829⟩,⟨⟨Z699,Z4069,Z699,Z699⟩,Z1533,(R u110 Z2358 110),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3373,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z903 84),Z4167,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1752,Z2579⟩,⟨⟨(R u7 Z338 7),Z3818,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1106,(R u101 Z1935 101),Z2758⟩,⟨⟨(R u27 Z509 27),Z4001,(R u27 Z509 27),(R u27 Z509 27)⟩,(R u121 Z1279 121),Z2170,Z2863⟩,⟨⟨(R u71 Z742 71),Z4087,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1553,(R u110 Z2377 110),Z3158⟩⟩,⟨⟨⟨Z159,Z3445,Z159,Z159⟩,(R Z969 u91 91),Z1814,Z2636⟩,⟨⟨Z387,Z3914,Z387,Z387⟩,(R u7 Z1145 7),Z2011,Z2780⟩,⟨⟨(R u92 Z582 92),(R Z4019 u26 26),(R u92 Z582 92),(R u92 Z582 92)⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2220,Z2902⟩,⟨⟨Z773,Z4105,Z773,Z773⟩,Z1577,Z2406,Z3227⟩⟩,⟨⟨⟨Z267,Z3550,Z267,Z267⟩,Z1032,Z1865,(R u60 Z2661 60)⟩,⟨⟨Z440,Z3945,Z440,Z440⟩,Z1186,Z2056,Z2801⟩,⟨⟨Z644,Z4052,Z644,Z644⟩,Z1475,(R Z2274 u124 124),(R u121 Z2936 121)⟩,⟨⟨Z799,Z4124,Z799,Z799⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3321,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z871,Z4149,Z871,Z871⟩,Z1726,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z319 71),Z3696,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1080,(R u101 Z1898 101),(R u101 Z2729 101)⟩,⟨⟨Z483,Z3968,Z483,Z483⟩,(R u84 Z1226 84),Z2117,Z2834⟩,⟨⟨(R u7 Z713 7),Z4073,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1537,(R u110 Z2365 110),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3386,(R u65 Z67 65),(R u65 Z67 65)⟩,Z907,Z1758,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z342 7),Z3824,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1122,(R u110 (R u101 Z1939 101) 110),Z2765⟩,⟨⟨Z526,Z4005,Z526,Z526⟩,(R u92 Z1317 92),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u71 Z749 71),Z4091,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u27 Z1558 27),(R u110 Z2381 110),(R (R (R (R Z3183 u30 30) u46 46) u58 58) u190 190)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3488,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u92 (R u84 Z1004 84) 92),Z1825,Z2644⟩,⟨⟨(R u1 Z398 1),Z3922,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1158 71),Z2028,Z2786⟩,⟨⟨Z602,(R Z4023 u26 26),Z602,Z602⟩,(R u92 (R u84 Z1434 84) 92),Z2251,Z2908⟩,⟨⟨Z777,Z4110,Z777,Z777⟩,Z1588,Z2414,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z285,Z3632,Z285,Z285⟩,(R Z1049 u5 5),Z1869,(R u84 Z2677 84)⟩,⟨⟨Z451,Z3949,Z451,Z451⟩,Z1198,Z2061,Z2805⟩,⟨⟨Z653,Z4056,Z653,Z653⟩,Z1494,(R u37 Z2290 37),(R u121 Z2940 121)⟩,⟨⟨Z807,Z4130,Z807,Z807⟩,(R u92 Z1637 92),(R u110 Z2464 110),Z3293⟩⟩⟩,⟨⟨⟨⟨Z35,Z3325,Z35,Z35⟩,⟨(R u84 Z891 84),Z4154,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1730,Z2547⟩,⟨⟨(R u71 Z327 71),Z3750,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1095,Z1905,(R u101 Z2738 101)⟩,⟨⟨Z487,Z3972,Z487,Z487⟩,(R u57 (R u27 Z1248 27) 57),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2841⟩,⟨⟨(R u7 Z720 7),Z4078,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1541,(R u110 Z2369 110),(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3413,(R u65 Z71 65),(R u65 Z71 65)⟩,Z917,Z1763,Z2613⟩,⟨⟨(R u71 Z361 71),Z3868,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1126,(R u37 (R u7 Z1962 7) 37),Z2769⟩,⟨⟨(R Z545 u91 91),Z4009,(R Z545 u91 91),(R Z545 u91 91)⟩,(R u92 Z1328 92),Z2201,Z2887⟩,⟨⟨Z761,Z4095,Z761,Z761⟩,Z1563,Z2386,(R u110 Z3198 110)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3505,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u92 (R u84 Z1013 84) 92),(R (R Z1842 u44 44) u164 164),Z2648⟩,⟨⟨(R u65 Z415 65),Z3930,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1169 71),Z2033,Z2792⟩,⟨⟨(R Z621 u5 5),(R Z4027 u26 26),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1461,Z2258,(R u57 Z2923 57)⟩,⟨⟨Z787,Z4116,Z787,Z787⟩,(R Z1600 u91 91),Z2427,Z3245⟩⟩,⟨⟨⟨Z290,Z3645,Z290,Z290⟩,Z1056,(R u37 Z1876 37),Z2685⟩,⟨⟨(R Z461 u26 26),Z3953,(R Z461 u26 26),(R Z461 u26 26)⟩,(R u84 Z1209 84),(R u57 Z2074 57),Z2810⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4060,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,Z1498,(R u110 (R u101 Z2304 101) 110),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z814 1),Z4134,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1659,(R u110 Z2473 110),Z3300⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479641 ok2479641)
