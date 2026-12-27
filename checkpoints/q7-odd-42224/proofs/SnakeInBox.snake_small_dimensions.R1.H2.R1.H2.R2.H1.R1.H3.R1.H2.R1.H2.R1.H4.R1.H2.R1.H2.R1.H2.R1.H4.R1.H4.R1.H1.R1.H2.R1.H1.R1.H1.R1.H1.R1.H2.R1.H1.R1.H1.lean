import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2446894 : Store4 := (node (node (node (node (node (lf 286739) (lf 11879653543) (lf 123709890978005) (lf 3490121)) (node (lf 7748434236364146507923) (lf 3557187619) (lf 1892455) (lf 85772107743256)) (node (lf 32437539397651) (lf 34638576148511) (lf 811091) (lf 139653010145376)) (node (lf 12013838499) (lf 53331750395921) (lf 3285391) (lf 12013838499))) (node (node (lf 7231862348606289805445) (lf 59926403964965) (lf 53332690034775) (lf 3408215)) (node (lf 117108257235091) (lf 93089501971846011145191444) (lf 8255299691) (lf 94569274638376)) (node (lf 121506572230805) (lf 140200551866551) (lf 8523800679) (lf 121506572230805)) (node (lf 29140078338053) (lf 1744981) (lf 3522835) (lf 29140078338053))) (node (node (lf 86321394720901) (lf 4228259887) (lf 70925010329693) (lf 3457381)) (node (lf 7822230220957885309060) (lf 93696104730989123407757334) (lf 68726792233005) (lf 100067638165556)) (node (lf 10805829783) (lf 55531042086981) (lf 17114816731) (lf 10805829783)) (node (lf 125905692565637) (lf 14430134423) (lf 3375401) (lf 125905692565637))) (node (node (lf 10805715085) (lf 8781505959783715651750) (lf 6913024035) (lf 3449251)) (node (lf 118209782210711) (lf 1126004372998078634) (lf 1648378493627318318) (lf 1523770)) (node (lf 10625756950164884652048) (lf 181426532859980) (lf 16980476124) (lf 10625756950164884652048)) (node (lf 100616656707747) (lf 14967070931) (lf 3359031) (lf 100616656707747)))) (node (node (node (lf 1335443) (lf 58827831877675) (lf 139103053766813) (lf 3260747)) (node (lf 46730922074131) (lf 3691405331) (lf 13208400242012120989734) (lf 116558433779736)) (node (lf 102814874558611) (lf 69823216672815) (lf 2056419) (lf 139653278580836)) (node (lf 1351717) (lf 5839167571) (lf 3449251) (lf 1351717))) (node (node (lf 22541666230281) (lf 97318390292645) (lf 69825498701855) (lf 3539287)) (node (lf 86321931657349) (lf 93091568025196665124454420) (lf 16846266603) (lf 126455112319016)) (node (lf 990879889489084556) (lf 12752126112) (lf 7986798647) (lf 990879889489084556)) (node (lf 99517145063587) (lf 12544200348022960848916) (lf 3408153) (lf 99517145063587))) (node (node (lf 112711552966797) (lf 7449468967) (lf 12987084341976450695200) (lf 3424615)) (node (lf 47830433718291) (lf 104465886920854) (lf 139104127590605) (lf 1474612)) (node (lf 12819095707) (lf 125908377182341) (lf 2072701) (lf 12819095707)) (node (lf 8412490009117514285188) (lf 1761493) (lf 3522857) (lf 8412490009117514285188))) (node (node (lf 11879587985) (lf 1369121227842879504) (lf 1876069) (lf 3391869)) (node (lf 10330320810210796666888) (lf 33539064504365) (lf 131407344877742) (lf 126458065109076)) (node (lf 15100813471) (lf 15705260236) (lf 115457138711704186634616894) (lf 15100813471)) (node (lf 127005875298467) (lf 53332555817045) (lf 3506487) (lf 127005875298467)))) (node (node (node (lf 10000343173) (lf 129205167038635) (lf 139103053717709) (lf 3277139)) (node (lf 46731190542357) (lf 12148170915) (lf 1071983720075411622) (lf 94568469331996)) (node (lf 981871590655615122) (lf 12819325103) (lf 1728691) (lf 2064508)) (node (lf 29140078338083) (lf 5839151123) (lf 3383707) (lf 29140078338083))) (node (node (lf 92918464454789) (lf 130303739125901) (lf 140202699612319) (lf 3375457)) (node (lf 117108257235077) (lf 99517749035156) (lf 9224444023324234498218) (lf 98967589650476)) (node (lf 4228128799) (lf 12752126112) (lf 8389615675) (lf 4228128799)) (node (lf 125906229436579) (lf 14832803989) (lf 3522841) (lf 125906229436579))) (node (node (lf 1433745) (lf 12819243183) (lf 123710025212065) (lf 3211631)) (node (lf 47832446984211) (lf 31339772715033) (lf 1135037413930598604) (lf 117659958689846)) (node (lf 14966841503) (lf 1753287) (lf 114852675792889672658288700) (lf 14966841503)) (node (lf 56627600613411) (lf 1745049) (lf 3522861) (lf 56627600613411))) (node (node (lf 5570256915) (lf 11879686313) (lf 13134568224772871192612) (lf 3506557)) (node (lf 10330428900450345582600) (lf 68723570860077) (lf 958547) (lf 123159664394326)) (node (lf 15100813469) (lf 15906513101) (lf 140204511707358) (lf 15100813469)) (node (lf 1035927981531652258) (lf 51133398294557) (lf 3277119) (lf 1035927981531652258)))) (node (node (node (lf 13221601413) (lf 1053944579064430763) (lf 9298167940976811344076) (lf 3473749)) (node (lf 46732801187861) (lf 12282388627) (lf 15436906664) (lf 125354795368476)) (node (lf 85837127663781805736280084) (lf 12819292319) (lf 8389566517) (lf 85837127663781805736280084)) (node (lf 55528357437477) (lf 14295916691) (lf 3260687) (lf 55528357437477))) (node (node (lf 92369178402948) (lf 1062946280693907596) (lf 1144037465621446814) (lf 3514795)) (node (lf 117110136283269) (lf 93694038668630720082395158) (lf 68726792478765) (lf 117659287601196)) (node (lf 4228112407) (lf 6778626117) (lf 16980599019) (lf 4228112407)) (node (lf 125906229469349) (lf 12618104419007622332438) (lf 3178785) (lf 125906229469349))) (node (node (lf 2214731785) (lf 16040452267) (lf 6913040483) (lf 3359091)) (node (lf 100615582834835) (lf 94905178124558541550665754) (lf 1135037413527748780) (lf 1490998)) (node (lf 53328528793625) (lf 180325276237892) (lf 139105067180253) (lf 53328528793625)) (node (lf 56628540137507) (lf 14967087323) (lf 3424565) (lf 56628540137507))) (node (node (lf 14161191059) (lf 797232803100295312) (lf 15369789605) (lf 3408255)) (node (lf 88520954912905) (lf 68723570810909) (lf 974899) (lf 138552827412566)) (node (lf 2617548835) (lf 15906611405) (lf 70927023841377) (lf 2617548835)) (node (lf 10920724715757726105608) (lf 68725987057741) (lf 3342663) (lf 10920724715757726105608))))) (node (node (node (node (lf 141839281831940) (lf 792726454291169416) (lf 139103322218715) (lf 3539273)) (node (lf 1220629) (lf 3557187603) (lf 13208400242012121219142) (lf 92369177608216)) (node (lf 50031738724379) (lf 69823216705591) (lf 811059) (lf 126459138850916)) (node (lf 15235063971) (lf 6510223377) (lf 3293443) (lf 15235063971))) (node (node (lf 22541666164741) (lf 90673421238059478307651620) (lf 69825498701915) (lf 3424599)) (node (lf 99516339626131) (lf 93091568025198314593337380) (lf 7449960491) (lf 100066832859176)) (node (lf 720662262378037388) (lf 140200551833775) (lf 8523800663) (lf 720662262378037388)) (node (lf 55528894341157) (lf 46734814781461) (lf 3211543) (lf 55528894341157))) (node (node (lf 95117487743109) (lf 7449485359) (lf 53332690051105) (lf 3506533)) (node (lf 1237015) (lf 104465887019174) (lf 139104127639781) (lf 116560312827956)) (node (lf 12819112095) (lf 55531042021381) (lf 17114816699) (lf 12819112095)) (node (lf 125906229436549) (lf 14967038151) (lf 3408169) (lf 125906229436549))) (node (node (lf 11879456909) (lf 1450033) (lf 15772475619) (lf 3187075)) (node (lf 963857191877664914) (lf 1126004372998078618) (lf 140203773485287) (lf 138550948364346)) (node (lf 88521357631641) (lf 1794253) (lf 2089087) (lf 88521357631641)) (node (lf 127004935774371) (lf 14967070875) (lf 3408183) (lf 127004935774371)))) (node (node (node (lf 10872832132) (lf 10994736874783114616866) (lf 123709890928797) (lf 3293515)) (node (lf 46732801122323) (lf 3959840803) (lf 16040911075) (lf 1245208)) (node (lf 120409073885339) (lf 69823216672799) (lf 2056403) (lf 1884262)) (node (lf 24741763391523) (lf 6107603027) (lf 3482023) (lf 24741763391523))) (node (node (lf 1677860873) (lf 97318390292621) (lf 123710025195735) (lf 3359067)) (node (lf 99516339658901) (lf 93091568025198314593222676) (lf 15906726059) (lf 1376296)) (node (lf 990878240020267148) (lf 1556656) (lf 7986667575) (lf 990878240020267148)) (node (lf 125905424130211) (lf 12544308438262509879316) (lf 3424537) (lf 125905424130211))) (node (node (lf 918828891648401540) (lf 7449600047) (lf 12987084341976450596896) (lf 3457383)) (node (lf 30238650343447) (lf 855784546461073558) (lf 139104127590573) (lf 138550545711156)) (node (lf 14966579355) (lf 125358017388676) (lf 68726792364093) (lf 14966579355)) (node (lf 8412526040113757855876) (lf 1843415) (lf 3309867) (lf 8412526040113757855876))) (node (node (lf 7674638256168252833928) (lf 97318524526761) (lf 59930162520101) (lf 3416479)) (node (lf 10330428900450345598996) (lf 33539064504349) (lf 974965) (lf 1736788)) (node (lf 88521223381137) (lf 5436448837) (lf 115457101795695841518534718) (lf 88521223381137)) (node (lf 127005875364007) (lf 68725987057755) (lf 3522871) (lf 127005875364007)))) (node (node (node (lf 11074084997) (lf 102816082649251) (lf 121510330736797) (lf 3375445)) (node (lf 29138736029701) (lf 12148170899) (lf 1892581) (lf 100066027552796)) (node (lf 981886983952621714) (lf 12819325087) (lf 137454121795762) (lf 2080894)) (node (lf 55528894275619) (lf 12470404365078758055954) (lf 3162383) (lf 55528894275619))) (node (node (lf 92919001325701) (lf 130304007577765) (lf 140202699579551) (lf 3408225)) (node (lf 99516339626117) (lf 99517749035156) (lf 1941613) (lf 100067101294636)) (node (lf 6375612447) (lf 1441952) (lf 8523833403) (lf 6375612447)) (node (lf 99517413531813) (lf 990909030104334484) (lf 3326235) (lf 99517413531813))) (node (node (lf 1433759) (lf 16040468655) (lf 15101321377) (lf 3285391)) (node (lf 10256632915856673923090) (lf 31339638497305) (lf 1135037413930598572) (lf 123157516910646)) (node (lf 1318945) (lf 1884359) (lf 114852675792889672121417788) (lf 1318945)) (node (lf 30239724216359) (lf 1843353) (lf 3309873) (lf 30239724216359))) (node (node (lf 82814444134824463330082835) (lf 97318390276241) (lf 13134604253569890156580) (lf 3539325)) (node (lf 10268893333) (lf 68723570860061) (lf 958515) (lf 125358687682646)) (node (lf 10805780625) (lf 14832738501) (lf 140204511707326) (lf 10805780625)) (node (lf 1384489) (lf 53332555767885) (lf 3350935) (lf 1384489)))) (node (node (node (lf 11074183301) (lf 1053944579064422562) (lf 8265136760400524181660) (lf 3490133)) (node (lf 46732801122309) (lf 12550824099) (lf 1925227) (lf 126454307012636)) (node (lf 85837127663781805736230924) (lf 17114325175) (lf 7852564565) (lf 85837127663781805736230924)) (node (lf 29139809902597) (lf 14698602707) (lf 3293455) (lf 29139809902597))) (node (node (lf 24740957921293) (lf 1062944631225090188) (lf 1144036915530088606) (lf 3375461)) (node (lf 7822122132367603810436) (lf 93696104730989123407855654) (lf 68726792429645) (lf 125355869110316)) (node (lf 6375596055) (lf 6778691653) (lf 16980599003) (lf 6375596055)) (node (lf 125905424130181) (lf 12618104422856248573974) (lf 3359011) (lf 125905424130181))) (node (node (lf 5435957257) (lf 12819226791) (lf 7181475939) (lf 3473779)) (node (lf 100615985504407) (lf 94905178115550791936065562) (lf 1957999) (lf 138550679928886)) (node (lf 53328528777241) (lf 180324605132808) (lf 139105000063196) (lf 53328528777241)) (node (lf 56628540203047) (lf 14832853203) (lf 3473717) (lf 56628540203047))) (node (node (lf 10403111059) (lf 1466419) (lf 15906676901) (lf 3441023)) (node (lf 10805780629) (lf 68723570745373) (lf 1007715) (lf 139652339056726)) (node (lf 87650737709102135901454371) (lf 14832738445) (lf 3195139) (lf 87650737709102135901454371)) (node (lf 10920724719606218145800) (lf 53332555702301) (lf 3375433) (lf 10920724719606218145800))))) (node (node (node (node (lf 1204357) (lf 32438747504683) (lf 139103053766869) (lf 3195211)) (node (lf 15944596496403) (lf 3959873587) (lf 13208400242012121219110) (lf 94568200896536)) (node (lf 10404368998033204142098) (lf 69823216705583) (lf 679987) (lf 1867876)) (node (lf 11476983971) (lf 1513262256791060496) (lf 3326211) (lf 11476983971))) (node (node (lf 1677795333) (lf 90673421238057828838834188) (lf 69825498701911) (lf 3473751)) (node (lf 117108525670547) (lf 93091568025198314593337364) (lf 16040960235) (lf 116559507521576)) (node (lf 8117288054694580748428) (lf 140200551833759) (lf 8523800631) (lf 8117288054694580748428)) (node (lf 55528894275589) (lf 51132995510293) (lf 3277079) (lf 55528894275589))) (node (node (lf 95118293082253) (lf 7449468971) (lf 12987084341976450695248) (lf 3539301)) (node (lf 17044108140563) (lf 104465887019158) (lf 130307900350637) (lf 117659824472116)) (node (lf 14966595743) (lf 125908377247941) (lf 16846250171) (lf 14966595743)) (node (lf 6641602578041397330052) (lf 14967038103) (lf 3457321) (lf 6641602578041397330052))) (node (node (lf 10805715081) (lf 26941189365801) (lf 15504007331) (lf 3219847)) (node (lf 963870386419851410) (lf 1126004372998013082) (lf 140203773452463) (lf 117661971955796)) (node (lf 10805829789) (lf 1925325) (lf 115457138711704186634747998) (lf 10805829789)) (node (lf 100617059377319) (lf 9224371956933029675162) (lf 3424567) (lf 100617059377319)))) (node (node (node (lf 1089541) (lf 102816082665643) (lf 139103322218701) (lf 3342667)) (node (lf 15944596496389) (lf 12282405043) (lf 15504007335) (lf 138548666662936)) (node (lf 120409073901723) (lf 11732412989545260630046) (lf 2056371) (lf 138553901154406)) (node (lf 29139809902627) (lf 5704933395) (lf 3514795) (lf 29139809902627))) (node (node (lf 2751602697) (lf 130304007577771) (lf 140202833862815) (lf 3391835)) (node (lf 117108525703317) (lf 12148162724) (lf 16846282987) (lf 138549740404776)) (node (lf 990879889489035404) (lf 1556640) (lf 2056315) (lf 990879889489035404)) (node (lf 99517413499043) (lf 12544308434414017740820) (lf 3473689) (lf 99517413499043))) (node (node (lf 148437157003280) (lf 11879702699) (lf 12987084341976316379168) (lf 3506535)) (node (lf 47830836387863) (lf 31339772813353) (lf 130307497500845) (lf 102266795671606)) (node (lf 12819095703) (lf 6912925767) (lf 114852675792889672658419804) (lf 12819095703)) (node (lf 1368103) (lf 1761433) (lf 3391789) (lf 1368103))) (node (node (lf 1543675923) (lf 11879702701) (lf 13134604257418382426180) (lf 3441021)) (node (lf 10330428896601853558792) (lf 68723570860085) (lf 1007733) (lf 138552693194836)) (node (lf 10805813401) (lf 7315497029) (lf 140204578824415) (lf 10805813401)) (node (lf 819750800968704162) (lf 53332555816989) (lf 3359035) (lf 819750800968704162)))) (node (node (node (lf 13221568645) (lf 129205167022243) (lf 139103053717661) (lf 3391829)) (node (lf 46730922074117) (lf 12550856883) (lf 1892521) (lf 116558702215196)) (node (lf 1286173) (lf 17114325179) (lf 8389566565) (lf 139654889193596)) (node (lf 29140078370853) (lf 14430150867) (lf 3211535) (lf 29140078370853))) (node (node (lf 92919001391241) (lf 792728653582860428) (lf 1008928926708973726) (lf 3440993)) (node (lf 117108525670533) (lf 12148048020) (lf 68726792478821) (lf 102266124582956)) (node (lf 2080595991) (lf 1613893) (lf 8255135803) (lf 2080595991)) (node (lf 95119098552453) (lf 12618104422856248672326) (lf 3522845) (lf 95119098552453))) (node (node (lf 11678236816) (lf 11745452199) (lf 15101304993) (lf 3342703)) (node (lf 10256777031044749778962) (lf 1531963) (lf 1067481769849749676) (lf 125356540198966)) (node (lf 18144022470681) (lf 5436399685) (lf 114852565098911132447113276) (lf 18144022470681)) (node (lf 56628003282983) (lf 123159665344664) (lf 3375413) (lf 56628003282983))) (node (node (lf 10134659219) (lf 11879686289) (lf 107598678076771388835266596) (lf 3359103)) (node (lf 88520954929289) (lf 33538661785629) (lf 974947) (lf 126458199326806)) (node (lf 15100813457) (lf 15906480325) (lf 140204511576254) (lf 15100813457)) (node (lf 22542605918217) (lf 68725987057749) (lf 3547567) (lf 22542605918217)))) (node (node (node (lf 13221666949) (lf 1417261) (lf 9298167940976811278492) (lf 3539285)) (node (lf 86321931657363) (lf 12550824083) (lf 7315742763) (lf 1277980)) (node (lf 88521223397525) (lf 17114325167) (lf 7852564533) (lf 88521223397525)) (node (lf 55528894308389) (lf 14430134419) (lf 3326223) (lf 55528894308389))) (node (node (lf 24740957888517) (lf 1062946280693858444) (lf 1843297) (lf 3391845)) (node (lf 7822230220957885309074) (lf 93696104730989123407855638) (lf 68726792429613) (lf 1409068)) (node (lf 86441664369572614550798358) (lf 5704818693) (lf 16980598971) (lf 86441664369572614550798358)) (node (lf 99517413499013) (lf 14967038163) (lf 3211559) (lf 99517413499013))) (node (node (lf 3288604689) (lf 16040452263) (lf 6778806307) (lf 3506547)) (node (lf 100615985488019) (lf 105015911276715) (lf 69826438324327) (lf 139650191573046)) (node (lf 53328528777233) (lf 180325276237832) (lf 16980590828) (lf 53328528777233)) (node (lf 10846928735012546469922) (lf 16846135515) (lf 3506485) (lf 10846928735012546469922))) (node (node (lf 12013723795) (lf 3691421747) (lf 15369543845) (lf 3473791)) (node (lf 720660063086346376) (lf 1564735) (lf 1007699) (lf 126458870415456)) (node (lf 11208532131) (lf 15906480269) (lf 3227907) (lf 11208532131)) (node (lf 10920724719606218129416) (lf 68725987057693) (lf 3408201) (lf 10920724719606218129416))))) (node (node (node (node (lf 1335429) (lf 32438613270563) (lf 121510733455517) (lf 3244363)) (node (lf 29138736029715) (lf 3691405347) (lf 13208400238163494748198) (lf 100065759117336)) (node (lf 102815008792731) (lf 69823216705567) (lf 111830139851395718072385586) (lf 138553766936676)) (node (lf 8338730055520019054755) (lf 1728595) (lf 3350935) (lf 8338730055520019054755))) (node (node (lf 2751537157) (lf 90673421238059478307602444) (lf 53332690001951) (lf 3490135)) (node (lf 117110136283283) (lf 93091568007182266614972436) (lf 15906726115) (lf 117659019165736)) (node (lf 990879889489084564) (lf 9371806279240076607646) (lf 7986798679) (lf 990879889489084564)) (node (lf 95119098552483) (lf 12544308438262509879364) (lf 3375385) (lf 95119098552483))) (node (node (lf 95118293049477) (lf 4228243495) (lf 12986944728738600452128) (lf 3359079)) (node (lf 30238247673875) (lf 100617260679318) (lf 139104127639725) (lf 125356405981236)) (node (lf 10671579287) (lf 117111747289221) (lf 16846119099) (lf 10671579287)) (node (lf 8412526040113757855906) (lf 999917328870719638) (lf 3506473) (lf 8412526040113757855906))) (node (node (lf 11879456905) (lf 26941055115281) (lf 15772442787) (lf 3375485)) (node (lf 1253401) (lf 1126002723126591642) (lf 139654017663206) (lf 125358553464916)) (node (lf 10805829785) (lf 1925339) (lf 115457138711704186634747966) (lf 10805829785)) (node (lf 127005875314855) (lf 1810525) (lf 3473719) (lf 127005875314855)))) (node (node (node (lf 2483200005) (lf 102815948431523) (lf 139103322218653) (lf 3178833)) (node (lf 29139004497941) (lf 12550840499) (lf 16040911015) (lf 92369446043676)) (node (lf 120409073868947) (lf 12819325111) (lf 1859763) (lf 139653412798566)) (node (lf 55528088969251) (lf 6107619411) (lf 3547567) (lf 55528088969251))) (node (node (lf 2751668233) (lf 130303739125925) (lf 140202699612375) (lf 3318163)) (node (lf 99516071190661) (lf 12148162708) (lf 16040943787) (lf 139649252048936)) (node (lf 2214846487) (lf 12752126112) (lf 8523849851) (lf 2214846487)) (node (lf 125905692565667) (lf 12544308438262509764628) (lf 3490073) (lf 125905692565667))) (node (node (lf 1302673) (lf 11879702695) (lf 15101321437) (lf 3539303)) (node (lf 47832447000599) (lf 31339772813337) (lf 139104127393965) (lf 116560447045686)) (node (lf 14966579351) (lf 179227241136199) (lf 114852675792889672658419772) (lf 14966579351)) (node (lf 30239321546787) (lf 1843413) (lf 3457325) (lf 30239321546787))) (node (node (lf 1812127763) (lf 11879702697) (lf 13134604257418382426148) (lf 3473789)) (node (lf 10330428900450345598984) (lf 33539064438813) (lf 958563) (lf 139652204838996)) (node (lf 10805813393) (lf 14832771277) (lf 140203773386943) (lf 10805813393)) (node (lf 1035923583082487970) (lf 68725718605909) (lf 3391803) (lf 1035923583082487970)))) (node (node (node (lf 10000375941) (lf 1053937981860438178) (lf 139103053652125) (lf 3424597)) (node (lf 46732801155093) (lf 12282388643) (lf 1876137) (lf 117658213859356)) (node (lf 51129505521677) (lf 12819292335) (lf 8389566549) (lf 51129505521677)) (node (lf 24741763391493) (lf 14698586323) (lf 3244303) (lf 24741763391493))) (node (node (lf 83572548509828) (lf 1062946280693907620) (lf 1144037465621479582) (lf 3490145)) (node (lf 117110136348821) (lf 1499191) (lf 59930565189677) (lf 116559775957036)) (node (lf 6375596059) (lf 5704884293) (lf 17114833147) (lf 6375596059)) (node (lf 99517145063557) (lf 12618104422856248672278) (lf 3440927) (lf 99517145063557))) (node (node (lf 1187857) (lf 12819226795) (lf 1013431976714698912) (lf 3482023)) (node (lf 10256777044239291965458) (lf 94905178124558541550665770) (lf 1135037413930401964) (lf 126456051843126)) (node (lf 53328528793629) (lf 4765294601) (lf 114852675792886373586534460) (lf 53328528793629)) (node (lf 56628540153895) (lf 104576584825608357357961242) (lf 3391797) (lf 56628540153895))) (node (node (lf 10403094675) (lf 11879653521) (lf 13134604257418382180388) (lf 3383707)) (node (lf 10805780631) (lf 68723570810925) (lf 974931) (lf 1753174)) (node (lf 8264866511433774596240) (lf 13758931085) (lf 140203706269886) (lf 8264866511433774596240)) (node (lf 10920724719606218145828) (lf 53332555767837) (lf 3227975) (lf 10920724719606218145828)))) (node (node (node (lf 13221798021) (lf 59926672416811) (lf 1826911) (lf 3359063)) (node (lf 99516071190675) (lf 1482805) (lf 7449960547) (lf 139648446742556)) (node (lf 88521223397517) (lf 17114325151) (lf 7852433461) (lf 88521223397517)) (node (lf 55528088969221) (lf 981902380739747986) (lf 3490067) (lf 55528088969221))) (node (node (lf 42334217805837) (lf 3288719399) (lf 53332690051153) (lf 3424613)) (node (lf 7822230220957683957892) (lf 93696104703966975552176150) (lf 59930162339885) (lf 139649520484396)) (node (lf 10805829787) (lf 6778560517) (lf 17114816747) (lf 10805829787)) (node (lf 125906229502117) (lf 14430134471) (lf 3309863) (lf 125906229502117))) (node (node (lf 5436219409) (lf 16040583343) (lf 7181492323) (lf 3252619)) (node (lf 118209782145171) (lf 855786745484361882) (lf 69826438291503) (lf 116560715481146)) (node (lf 53328528744465) (lf 180325276221448) (lf 16980590812) (lf 53328528744465)) (node (lf 10847144907794660253730) (lf 14832853147) (lf 3522869) (lf 10847144907794660253730))) (node (node (lf 14161240211) (lf 3959857203) (lf 1062975421309026468) (lf 3539327)) (node (lf 32437673631771) (lf 34638576148527) (lf 1007667) (lf 1835104)) (node (lf 11476967587) (lf 6510223437) (lf 3252619) (lf 11476967587)) (node (lf 92919941079177) (lf 68725718556701) (lf 3457353) (lf 92919941079177))))))
set_option maxRecDepth 524288 in
private def p2446894 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x160e2cb804c8007160c00145858b0a000a08dc2ef02351fce28d87f2908313ac42048238a36208a1d1c4f1074521f614a82c4904b146441247398a321ce23dac2850f691e8e14887a28e8309543a0483f84b220fa3e5c1210f9521ee40d855090f30c6c19848778712033c1db47c38b4a0b96172804c8ca703542d1c0030f86168a2ccc3ff0ca50c362cc830c8af715ec001487586760d6a2f6c6770bd91e26034878890e7037c16248718a060a9a32cc6770cb121be10782e090db1514170460586c2138430286650ca1038607082c490d714342ba43dd87ba0f642ba47858f0a0a92434c37906f608e23dbc7b70aa1219e14a88658a8a08441704863833a1c12430c545094a15ca42fc3a3074d16e62dc804c90bb11141aa83b48b73164c33185b890b7014402783268f7f138c2b946538a320be404c87be8be314bc2a845998be20132172c6530b310b7e172850d05bd216613e87da90af0f741ef82e2865f054c19748558f520154136832e90a717140fb43a38a020e8c239485187120eaa2ecc52f0bb116462c88666909f0cb4199814d0f05213618c831700a9212e13e8744909309dc3c144ad8aee15d428684ad0586079c274432586460c9402a484784ee0152422c3890771210e25e8704908313e427b88388f7f0a942ecc5d90f7e154241fc4af042d20f60d3820f046920ee107818688430e3c21083b48f9b14bc2bc856881f3142c2af855d07b61f3201bc27106550046032801101f200da417c51f105d20e615288378e920eaa41ac53110670ff42a84831811e20aa306c60d06c11ece27987b2905f025c415482d88b21f5c3fe846e905703c42eb82a48fcf147c3f3482987060d723c3c2c7058a096c3c348278a8a072a412c2ed0f3516c62d8846e90470e2419d83ad10431e44236481f88be1184391481d8a2e0fd41d5481b89fa0eaa40cc27d0f9d205e06580c70afd20560ce881384fa0a9a39cc2ed0e711fee19d87fa90230a9c3c2c505075517163c285c4901f145c2aa87b78f6e0eaa3c5c63f08d919be067852b057919861a684868c8309d413680548b6319bc32045af8f1616ba2d5c6610b55163e2c785b08b2b1654026480d8bae03c2405c2fd0661202605b82ae8b17162c2e24219849a0862399c50d001201d439982c704b60b12403c37106de1582402c50d055906e60dc82ac900702443f54801809e014c0a8827906551ffe1f383a88c0f181c1b0474b8b8a195c2d646158e9618523fec63d0b851fee22c846c8ff314dc38947f7888603aa3f1c07b0fc51fd604c87ee8fe711cc28083ac8fe30cec3bf47ef87ee1fb619d83a88fd7056c3f4c02f01e11f9e04b83ac81eb03d4101460983c20b0a2c0c3610b0218223f2c1d305fe0aea3f1c14702251f8631c85ae8fbf155427d846e8fbb0ba413f87448fb714a40eb82ba8fb311bc27d854e8f3b14543ce47d783ae07da3eac2e105be151c0a381108fa7075c0fc47d18a3e025c155461f8cee187a0e5c295061e0b8a0e3c1c7000e072a3e7c51905ee0a8a3e6c37909560da23e5c07707be04422f8c5990ca617c23e4c1450f8f01a402a46758cea19dc2ea47c580d2094c02a47c38cca15ea3e0c52f0a9d1efe330866c80b70d6c02d83588f7b14cc16b47bb89f213fc2b447b98e5a0a8a3dbc66d0c2f198430b47b58a4a0c0c15e47b389fe15423d8c20f05cd1e4e18887928f5f10942b447ad827e0b8c17387a582861e92135c26b00a91eae29c853b06d11ea618e831f00a91e9e18782c48f3f1d241d646c78f3e1b0c28d86c68f4b095c02a47a3835a0ab23d0c32505891e7e28e851f0dcd1e7629784bd0a9d1e6e29885508cdf195c337479983c20a5c1634797863615ca3cac72d08e51e4e18980548f23190432b86188f1f07943c6c31705911e2e31c86708f1309443c3c14300a91e162c585da8b6b163c2da45cf8cae173a3c1c26f00a918f6335863c835306a4156478185220ab23bfc38907591df617c83ff0aa9173633585cc8ef70a4c04f82ae8ef309c435e4777899615723bac28f055918fe330863e8ee7130c3a84771829604423b7c0eb0bc3178433b85a68edb01341b085950cca181220ec36708391dae16182c7029a038a3b4c4150abd1d9e29b855c8c6f18e431b4765889219a6334866b0c65029e14980a7055d192633086488ec70d241d945eb8b1e17aa3b0c6770ce91d7e14682c48ebb14f42894591884a164430f83b68eb71094224475983621d5e0e1800a8eab19ec2f2c6610bc91d4e33d86238cc2188a3a8c4c906d11d3e1cb85128bbf163c2ef474d81da175e2eb874b8cd616a23a4c58d0bb9196632c85068b3b17e42c3c04d0b0e16723a3c3fd08911d160ca82a28e87068c1514741830a07c239fc16902ea015239ec19d05451cee13f8555054a186e2c4866c8b1b163430d473984fe0a9210dc23d047205fc10d47378cd619a2323c6770c8d1cd633b85e08e67002c0f78075058d1cc600280090391046e08d8119007a040407f857f800601342bd86650b2915f6001857f0af91cbe237872d8bb61cae32b864087370e6c1e3472984fa0a92393c40508220da2392c66b0c291c8e00183610afa197c30345898b121762390c5310a9d1c7e33585d68e3b06a40db800a875f14ac06783b887530ea427883ae8e37102438cc41706d11c5e1f684210891) (q (ReplayFast.packedGroup 6 0x21ac19587c50f2e15dc2a0843490d705040a2886a906f05bc0b2884d0edd13f604b84fd0ce619b42ef86170f0913f604b87b30aa2224c27e8836818b0cec06247658eca15423a3c15b0e8d034e03680d2922715343348444922300bc13e852903ae1f4c47f819b031a205a435c86b058923be47783ba8edf1904195460b8ede182a482c5e90bca17fc33d8904921f0e241da490d876a1404241490b88c6144a484c0cf0cde14141db49078a0211d2458c09711611fae04787ea920b0edc27e87ae91bf09f439e474b8a7610142af46b5911e1ad22e0c0cf05a21d2c0fe81530b82170c19687350c7a0bf423785030cdd201618e84e88c93120c32686490bfe19ec1da84fd07450306402855c817b02f400280c08f07240c46f884d02ca1e0c195490382de240613b833291ff0afc2f080ec91fb0e241d588f9076923ee1a683b491f31c9431048f78f220e9a062c097018923d614881b1055923ce1ca851291e3056c07548ef8bfe19323a5c1fd0e9603ba476c50d055d207613e8517012e0b3c40e8749054923ae12d825d0ae523a628d833b0fda1e4423b486f84aa23a23abc29b10dd17ce33787570be523a60c2821691cf006c05d47a7851a0b0a3cfc2950f4d031628d82d3033a031428185010f3e0a9a472c4810931031628d819d0189236e14688e10ebe0b1c0be831703dd23662db85e681cb01f407240f1804602340784895896e236231ac28d058d0a261c783910e450a1e14382890af516ae2d586348b671d140ca85db0b161f4a1d1c523084a15920cfc3f50a2e1544336863f0c2e199c19d87ed0b66236c1d384bb096a141427b838d0746183444a819f0b09237617688dd11c7186c4124615875a185407645b3867612762368501074d041616c806f05ae0b6424e81050b66183246dc51707160fbc46d85508eaf17fc2f44733855e0ad414982910ead11e61468493114a22dc0e1847901761ccc28948e1851a0ac224fc49f0cb1237e426832c91bb0b4c46048b5851a229415781bd035a22d2180c30105fe160a1ebc10307ad236e3368617074d236622d88ae91af0cb419982750f51194632884e08fcb0a143f248c9850a032c46448d58a02121a22ec60708ba15f2469c1bf05591fce31e87250686067c3f948d181ae03ba2e9c3030acd09a62e98268919f0ca40708640919b0c6c1624135826a0b62465c02f06b922ee22e88ba91930c0415e48c7851a0c6c16148c58a7214ec3a8c7510e09230e13381fc918309fc44948bf85fa15ca45ec30b0612165245dc18f08dd22e605180b3001522de14682ae8997132c38248b58146002a459c7e101e10f5e1c583e908460f5a2dcc389071a168c06b4133826204cc2b441618b720582113c5330852089a44ac18f08ba0e8c32c403f807e1aaa33ec67d0b6e120a35dc1bd056900fe01f871084670c6c1964227860e15a201fc6eb112a1a2c11988b3007e065435e403f807e1b82062c4730c8a190c2ef858d054e14143f3403f807e0b4c13f86bb0bb6162c01781fc807f098c199403d832a0b4c3e885db0b9e177401d8227044600fc01e80c491671b642cbc333065a0c6432040c5812e09fc10382050412181c306857d0b0e0e3408080c50b2d22c63e885d70fd121fe2e281fc8fc716dc2ed4233912a08cc36446c181220fdc43f880284671b0411987e290ff16a439287ec8fc70a342b0855f114a0abc29c853b08f6006c26a81c906fa00240be80bb058e1f8c09446c18d8208cc43f48af833211ba456c4a509d122ae16182c7029a22a603a80e2914f002400380ba914b0a3415648a38aca22863a983b4913f094c27447af8a461eba44ac8950e211fde06783890baa177430f87e10b1a17cc3fb83aa913b0cec3f94327843a0ccc193832c913714ec2af48998052057c078417b840e11840bd403b84ce00ec11346bb812e147c3ee82a7033a15842af86bb112f14e429d8750846715842af850d066608cc15647558eaa159a44ac2b7111e21fa449c51f012e0a922d6c5a10b59224614980a3055d000e25180030b96082a443c3030a4a0a1416887b5110e0aea447c55f0ac2223629c853b1117133c1b4488783a6221a444c2050afd221e0e78816910b03b42f087b491070cf41d44881839e062c0fc459d8b3a0d3a43fc55f065a0ccc29b832784a20c9c43ec04f04f121de29282ba90cb051c03d80e48cef011411a466b861e0ca432080db10f919961a4801f09a208f2331c20f10da0da232fc29d10ca0da232ec27d0c160a9432dc71f0bc50f962a383e48caf0a7414d800a85030a04141857c8c9718e4434823906ee0eca31cc37906ea0eca317c54305c118b613682750c571e4c02a810705bd17de1ef85470bee189e14d82e68c2314441d9460b84fa0af2300c27d057517de2a3800b021e0a74173410f821e002a2f9c52b10ed16162f985848b6717cc2d943618c5e0d82026c62f0099000e31780028beb197c2fb457b8cca15ea2c9c6630b2501ce2fa80728b9317d42e445d18bea17422cdc66b0b3517be33585ee8b2f18e42cb45ff8c72189a2ddc6390c0116de32b864a8b43195c2ff43d78cee0f5a0bdc67702f5141e32d85068b3f197428343d78c560f5a2cdc62d07ad0e4e308839286c3182c1b0417b8b7605ea09ec5b7027901ce2d080728b2f167c039404d8b3601322c9c5930099) (ReplayFast.packedGroup 6 0xaea2d1c20f04e6119e316823881a714f42ae409b8136022c2d180d284e7001c3d8804908ce198a0f1c1e3107509ae41e827304d519de35588630d91192e29e876884770b34343411d835e069c11d403987a2001c3d880390cc61d5c10782df0a16041c320864b023a0ca2262c7130e220dc629787ae807300e41a8c20f0c59069e262897680a309f4337403988ce0a6c10780070f62069c01c8239046a11ec0be818309320d441b4879306e201441bd806a86a31514252851309220e541a84467808a1e4a0d3c20f000e1ec414d81a7107a19dc024836908ce189c499814900a925e6263836892ef13341b4497592a21b624b9c5790dfd255e13e89570fb525c629b896f8aba0de42af496d805a20a243bc30310ed1ece28c871f0e6e1ecc152496b851e0aba20ec36508391ec608585470cae1ec242ac129008a21524b4c09707551fce04a87f28c5f0c54317496786220b7a46ec3f511b9085610a862692cb0fd41d4424b8ad2092c2b2496382be00a40774961897a0cec24e495f8a1e12c2408c7251021189e2a2862692bb151c08582e290db12ac436495b82de010409642e58a7610242af40d785ca169406b4959835a06f4005483b853611940d3883a92370b340ce851d08b209f429481d7057e178c2f3863d0b1616dc48d847292af17ac32247e388b214a40eb88150fc6121a095c10b025519961fb8099071220e22d9c2cd0b650d1e1a38664925b00ac4ab43b58a820ed246fc51d1259217616688de902b147440a44d987ea145c2bc852f0aa2199c30f83890a4610943368617074e19c431b885c89a7134c1b284d892230b44488403d85ea00f24a6c527129911e624b8478893b145c24e45b384fa16ca332c0190cc9204628f8810876b0d9c1da460b859e182a484c52b121113f628b84fc91630b4c45846638536198a496c2d31259250628c8940906b0bcc41a474d859e1d3246fc51d11bd2056166881487af14d41eb417b851605ea48cc88b0d791eb602787ac9117131c44544cb89961af2143c18503dd008e0148023050d17162e282a2875b116428d8389069a0cec24389190759255e1c1815f06ba16b62d680ee92ab131c2ae4953819e23c24a8c2d103ae23624a7c51d067e0694239494d869a03ac2d385a90c3e1c7c1dc84f1054917ce22c846e89e70c44173817f042d0aae21285f285430a8427982aa92970c3c14a82c2807f152401f830f0659251e187853d128d038642680e100a925262088560928f0a540e5862b0589251620b856092870cac196826f06f524f616782d30d45198604887ee88db24f433c4441873a037c1e3435f88b219820f8c38306bd05de19c833f0e45050e19d851b08e5004600881430e2100464a2846d0d16125c0bb86ff0e0a250c00885150dc21af429884bd05e207c437b83c90dd60fd419d849c83e3250c37080110d7a0bc424b8705097a1b6429884950e1614a422c8515069a033c220846f031207c2220c63b0c7e187c33683bb0aaa11042a7446d8d16125c4a28495079605dc38283cf0e161bdc36c80110a2a1bac22c891f0d7a0cec31084bd08d925163458177127d07c624a81a912462514199805100ca07c24a1c3151285167e1dc85ff0b3d25163d4894392460caa191c33306560c741bd42778bfe190a100c26f065505160a2832c82ef0c6c19184ad04ee05dc1bd820106610c8e18d80530f1e0c8c28682990aea0f140714277879609dc029878f0646211e14c80e284ef0c6c2568453085a211c43c4177863609dc028805304de05da13bc31b095a24bc100c277040201540a782c8893b155433686170c7e12724a0c2f703460aa249dc0a70172002a3fdc51b0ff5050e29b849512461d9c2af833306560de422a81430f52240c49d83b506d124ee1bc8367094a106c2b883c908692356259855c8cd3056c1fe844d0cd2154a191c1e506460b0a304c2970c11209e1cc80750765155e46a83b88aa7155c27685528d630bb417886b08c5701ec49d41e1852a0c3c16282c303ca07844a0827104ee01543158147104e085a0d4c291035106de05981b705691ede28b87b692830dec19449378a3e24dc1544261865209841bd45af861e0caa074c5af01d124fe36c82cf0d9105de0bb8330927b1cdc3ce493b828e038a49cc29703d20b1a49bc5dd0b121634336887a91470ffc42846898132023c34448338a5e20ca324c34d0a46109432484fb0a02228a49ac13f0f8d24ce12b825b030d24c617782d89073147c41c492f86360caa496c19d0506021c153492b87da108c224445d88b61172494c4e5063a15ca242c14f0869090e121823f0909249e0c9857c924b067423b437b82de059402a404b824e048c1bd804a90d705b4199480586360cb4195886b0f890ed61ec83dd100a15c20d9c8d50769004624a827111ae06cc15682b506560a44008831d03e307c4101492384ee09bc3d4832d0f9215d42bb853f092a13a23a6c0cf04fa025c3a6889292430d341dd457f83a6073c2bf48d98a52033c1a689210772141428082bf11b2121a490c5290c5218942f585b7057e140c2434287850e16520f6c25b03d9247e29480cf069a2112236c63d08d9247614382be923714a40eb87d306ae121a197c2fd065d24662db86188503024c14049178b2a160c2bd8281010e0a923d0c7970aee14340a787a0922b))) (q (q (ReplayFast.packedGroup 6 0xff428c876483c714640f14135813214bc2cc85050f6d041609a81048b6314e448540e18012038227cc53f0f7d13de2ee858d0fe90c962d8854e809f05cc0b38054807f00fc02783cd130108ce0b68232809f00fc1e684f7007e25f41e9831b0d3214342a083250586013c24784350aed00fe01f868a89ef00fc27184eb879a1a2a271c7130a461bda261c68f12f21a8224cc5370ae50c9619282c3058a07ac06d80548923261429085230de9114e2718463092110c629b8698880b0b0c164850d0532038c0a7857486cb1cb423a425d84ba0b0a1a2c34506d1078e0f182a281c307a43b5403f911600fc1b286e7080a0f2c37e852901c21b4a202c88b007e0d9437386f1080a1b421b2c49509260d9432f4405863608cc22988050aed0d9601f8253879e1bfa01fc88b01ce101401f82d304a6255c008843084a7261400886a8807f00fc129840509320f2426180e10dae0d9436744c391161c541b286ee893310144c04365812e0fd4420403f84a61014073803f06ca125c008898107921adc2ee858d11161fe427b84eb0abe1a641f389690d9d0d9601f888b0ff210141b282d3127a0ed43544365880a0d9424c43b5863615d41e282c505920a5c47581ee86cb094c202888b07921aa401783650e021a6a1b2c4f909d6198a01fc88b0ff2094c202870f0a52149c36e86fb079200fc0f988d5098500fe44586ef012e039c27c86af05a600bc420882f07ce054c01f4253880a10f444583b50d3e1ae41b282528863038449e4365887a1ae407086d705da0be4370811d0d25094e445869f01c2222c34f86d705da1b8418a832d065601a42a1857304a609e427483650861038618d8233065601a434c850d0586093c07046b98df20bb417c86e10d36150c18a85750ae60cac196825302ca13a41b384348d3f1c54387885505f214a434f86dd090b20dc2cb43b5880a222c07387f90aba25bc2af84b3090a0ed416984c3002224f418d879707ba171625283688987222c27b86af092e17121dac88b080a12143fc855d0966157c4b7843d09ee13d427584c3093217141da841b0f061b3c41086d48b8b1c3c38486ef0ff61e443f344998932130e44587f90abe0f9c4b7855d092e1ddc26185c5076a0da22e2c88b0d5e1bbc35f81950e91121644580e707921c0434d82eb0dc2251c3684405892a124c32f8495080a0b4c3554405892a124c20283c9087a039c4ab84850d5600bc0ce85c504c624bc4be448593061ae418d850d0a820b14161848f090a15da35cc98306361e5c2ba848f05920b0c0a78846880b124c24a84050cbf21dc3554405892a124c21e83c9080a255c32f82ed05f20bdc37085430e061ae44b98315065a10c42ba816506c610d2381c2ed0dc2150c34cc8050f2d197e32f831b122a08ca202c88b01ce1fe42ae896f0abe1c0425984050e061a644c582d31209262e347836905ea131c350490589ea13e4275802f033a11bc32285df0b920a9c0fe808f04c624bc4b9469993061a644a389048e071a7c1b482f5098e1afa380c7f90ed11b9e380870f07961c0a35bc53709f213ac44982a505461b9c04781a30d2a1adc2ae897112f2157a4c4c40906d125e62048978930f04e407749858e061c3a386c0c3039a0bf416447038a4e1bea1cdc42f07351ba629b855e8daf1c3429486da8d9f1b3c29486e88dab1c0c29486d48da31b4436b469b8d2e149c34d49838daa14ac37949818e1625fe29386f68d531aa429386a68de31bf429386f08da314a436846d78dae14ac37a497d8db214ac37b46f992fa1be2368c5270da125f6293870c92f714dc3b449778e5e0a8a35cc6b30a561ae22c2c585069d1a4e34985290d35215635f82f70e29119e091812d07be044a218c9570aea119c1f1842f07ba10c416f820d0cbe0be44b9837b10a925ce349852b0d2d197e36d852b0df1119e2b9897305f2119c34983690a52138c34d44678cbe1d5c0058369008e0844430846692e71b6c1b4852909c61c324abc88b0e25241617586e091171484385849511161aaa3a4c4f909d6025c3a484f709d625a2410c7e706762082445c88b0a46239e1e486f68bb31764151488b8a42222a3a4c749054d222e385849310ef21dc38247fd8ffa11ca43bc0c50dd5171627c84eb0b8a07f2431c4cb0e211f9e19d87e683730a340dc45f9884a24122c2c5850bf1216604380930b0913f61fa84fc909715fc15f44f389e60b8a41ec0ab116d20c604182b48fb3124424c47b181560ad22ebc0ed0bae2052331c15b1061189e0ca82a088fb0ecc23e801f0695139e142887686a302dc45b432f914a239c45b42c1884a1ebc197844884e70b3442c426b859a212a08ec9030f26250a01cc0390239098609c80ea823b04741b2820f053618b431784e704d6083c139862d046a05f4130411d841e09cc08e846684d71e4c0b78332823b001c3d88369096609cc1078627020e09ac33182fd06a2047438286ab0a2a18b401c830f046a1c2c36c8189035a1164364846f059a255a15cc2c109f20ae20f1c5db0b121cac33687d8807300e4107862d066500e600387b1041e18b40f18273046a06b408e803902da1c1437586c90d56031434546cb92e61c4a2d1c5d701d50d4601c80070f62083c139811d0b46222c376870706a220f411a86ad035a1b2c435868d818a1a3241dc50309ea) (ReplayFast.packedGroup 6 0x1c2a38ac4810e29208624088208f771eec3854853890222b2143c481050d09562408254909724e438545b18b621c2a070c0e10e1512462408490876b12041da484792521c2a420c48111b507ae0f5870a83d307a4385448f891e1c2a272c4e50e151196232870a83cf079c3854495892a1c2a3a0c4810e8107be24081ee89d31204274448b89161c2a246c48d0e15118e231870a86a712041a9449389261c2a41bc3150a8615d222ec31508b9175e16885d687df020c1ab418b87de062a357c2eb0d5d20ce01787d2901b057c22647fd8d161aac4ba86f68e7f1cfc320833288bb150c2b9429d8a8615cc2ba87fd107e0b8416f829d08b91ff6004829b08ba0b8a349c2f907fe1a4a3f9c30f052a0b823cdc3f50f3503de02780f70f1d1f7e199832d04ea1e4a279c4f30abd1f2e13f82ed05451bd617c86f48c1f0c54195428185020a8216dc27f05b501ae017860e8027004c0354753851e18ba279c8970ac103ae065815501d50c4e147896b0eea0c4c3e5870f09e51b7625988e88b7f02e415a424d8452093410b459d86660cb418c88488237066408d455182fa0f243b5454f860e1b72260c80d02510afe2a884c10a9d09860ad860e848f18f439b87de81af16740eb80d683bf033c04b827d007e184c30e87350c3e177c2c78051057e211415380ed01d609841238059009a0d342df81de8cfb00fc13f85330cb105ce199832b02e61e4a036c06d0ad6140445045678a660b643de80ff02022222236c57908da0dc21abc2cd06ad0aee35e8753056903561e886ea80db19f42b5400f857e0aec09c80d48007091400783030f6a139c3de856700da05e400145038d9a0a8a192c7690ac2142c29d853903eb18e41b441df83ea077a0f1c51503c6141c28183248ba714cc2e947e388b20cec28d87fd0fa5109e0478952827b109c07f83bb0c4604f23a1c51d0e851e5614288c910950a2e3f9851b0c7a1c942b2889d01120a2a2ccc09511050d5e40a85db0e56162c0ce851d08b21f8c3e9835708e513e628e87950551064601f85f906120c2c0678425069a0eec31485df125a0642229c15b0b3107b622981ed09f120be28b87250e6e21ea410c54305c209642b947cf884a0eea2b4c19504fa0b340eb88530f9d04de18382d9026e15a235cc517097a1ae240dc27f03460ba415148198f2621b2408c005062a1ea40208466901b0dec10689668e2b0a3438a88aa848b0c1416b82450acd20161b1836709a9046e0ad83fd05de145425e85310aaa19cc2da85d10076046c111c20504ca088a3f8c5450da1044e29e853b02251efe0a080e28f7714fc485473982fa060416141318262261a327c6290c9e2432095c40702551c1e28c851d0e0d16b614c8872804b0cfc01285ac8c37209430d87388c170de426b43f3880e0da21f4c4bd0343068c2f941918a3220640c888190342245a1d2c1a5124d0a2e1f983e9074a0a2a0dac0cf0c1500c62d480ee804300c40da80208f23024428b88a28d9b09f413f86cc8f0b1dcc38247158e2a07ba2d6c5ad06b51dc613f88388b8b065445844af92de17142ae4259895e0964274418b87160eaa0bdc18b03a205ea371c5370a861b8a130c13104c11d762de88f90c01168e04b86f9019e168a22ec3e30ee10ac605982b08517117423942078516081c3de470f8a8a1c3a3a9c1bd0ef606b23a4c17d115511d628184748bf3033c21285f88e3f0a34448876a835b002c0d686bc8e2b0a34455805304b622a43af46f58a321b9c04786f48dbb14cc07f84290f7624c22fcc5f90cde1b74484470f89560b9a384c8f51171183e0478593901a0a82260c3eb0973130425c860c870b164c3078384850f0a54162862b050d1c0e06483b88e030ad4156829111711bf605280b500150ac60e182b08b3315e42cc46fb851e234a0d9c5270365166617c8598826b0be409a444b8a4e112a305c03f0c15197601f865c8cc7147c33146e78af220ca32fc5230cbd0d7e295835e81c30a5c07044c386f2130a1d6c5270759180629386e686e315e41b84377807e18021a5c46910c502be1bb834a813f02bc04f800a8df309f44494287852a0b0c12a82df0a8a0a1c43741fb805e07ea37ac61b05411bc614782ad055e224447a86ef8036002a373c38911f51b9645985e88dbb1d4c3dd45658a36159235cc33b0d72153235ac55f0a7a1ad2276c4ed10351b5e0a987e88dab14f42af45d98e3e2042141c2830bb11aa628585470a8a1aa20b5c45902d51ae6336863f0c2e241c1d341df82f2077a2ecc08b0d7113be28c85d888ef186c39441b3869a06ca238c47109de11da369c51d12491b4617086d105cd0e0627086050caa0e042c346d182920442367c0af0d751afe055896a8d730e3441c46b783ae139a1afc1d706bd1abe04c87288d530d141d9434b80320d2a350c51f0aba157c25983e711ee249234fc47b0ab9017e147875c80bb017402f4287841a0a1a34dc1a3054116f628d87f08a0f147427f84fb12ed112e1af834d11dd07761fe87b280bf017c225416b8b6e141a0b1c57b0b7a0772019c033015205ac07e816300a905ae01a816b01f904d61ff81348d27147c38f87250f091a3e1e886e484ab0a5417082c304aa0a1a233c4670292048a331c3f70132214232fc425121d159619d863d0e4a217c3f6424b849618142b245998a5e)) (q (ReplayFast.packedGroup 6 0x120c036864d05fa17fc162875f11f609ec36484f1011e0bac1d282a8817314cc18284df00d902c6058844706fe1db41c784210206166c31040b187da0fec3b6402b805620a2050c69d092e1c143cf86e10dfe14c428a82f307fa028438986cb00f61d92050c31b058a143434c408b85f21b9a03fc61f0c8e155a03dc42511cd00e6196824f02821f1a016c30f052a1dd439c822c8043075c017827d05a600fc313882b0baa176c0af86470b16244412181fa803f0bb403d86e0801f1aac06286ab06ae1aac14f84690cee022c0eb8459059a09f428f803f12360cec3f18473005a18ec32287350c8e1724139835f0fae04e412087c3001d00663ef817302ce190200bc73f0dfd001e3b186e10032001a00ac009041e00e43684007800e005400b800b003e0da426884d70a8e06bc10787570f2609d411a80610fbd007e38880070cae007c3648017001601ec010871300fe0f241e883cf0dee1a2c31586ff0d961094229869d00721af426987130f3e1b640c8849280ff0df41bc87110e2612cc3d683c90dee01ec28c87c10cce19c43b0863707a20f3c34586ff06e2109417e874705be1a74109837b025101ee17c82f70d3a00e435e40178cae007c3648021002a1c4c0048399002e0e643888519074201ec17e830f05821b6403f836909ae151c17382310142101c200869d0dfe0be404784770dcd028628c803f07ca130420f869d05f2023c32e8729019e175437b876108561f3437f407f873218e41e48083014a1bdc1e7869d036a056c37f407b87320b8c2a383cf06d21bfc31c83c9014a028437b869d0d16010621284528043005432b801f0d920084187894b079e1f4c1628041073216b403d882701ba10e41ba83e506d1010632b82c5001618240f481850d5609543ea82d30a16151c3458369015a18e2010c657003e0e8449f82c0803f0ab40538759035a087426940198dc21d8c0038015042d005e005810f00ee07d200ac65707420d9c25484a7095621b417e80170f0a246416087f30032005449f40198fe61b6400a86c900320bd4325869c803309f43a185d50e6a014408640178cae1c3c25484a7002e01fc2894017895612a43f983a10cae0b041b380e71032002c368803909a6240c1e487fd0925005605388090da1001e010801709521fcc00382e705be0a3c00a871105fa1b641d082c1127e094c38985250af217e44734015802e12a4010800705ce0a3c36482df05fa1fcc36c836707421e1448c851d058224fc325869d05ea023c32e80cf11cd001e010801706ce001400380150032044409f81490659006620a80b5017100561b3800712321e1425487f30db200142598335003a005432583670d3a1fc4088827b051e04fc0a386c90a3a068c17a84710c8a177c15182cf01fa1a2a003c4a90fe61b642598711000e1b2428c827d00820cd41a4801f00321c1426982350c5a09c434e86ab0cee0be416682a30e5a11c2020c4b309521fcc36c8711000e1b2402085190e2614bc24d8005016202e41f3840b0dfe1b2c2a686670ce2187c3b086370e261494388852f02660f241e886f70d16033c26284250f9e0e8c18483b7088a0d341c78380821b23cc37b40b98c22256c40c40b186ce1fc430883cf0839010628c8713016a1a7417c80b0802f008410b804105be04ac00b801b01720d8c08682b109ad02e6010821700820b7c00386c9025602d40028111028e1e7c38880b50d3a0be425980b884af0de4159412b85be095c09585110c2218e4159c3df06d104ae170850b0c5d010600386c90f260c3c1a3869d016a01044ad812b06f20da2003c007000a0a3c49d82b30eb206f426943478db21c441d0871309660a7c28c82f9058224fc04788210e510b0606a868a8563190411a40218956008410bc7270da90086255821700420ac41bc83f2856302d438982170db2149425582570e2212cc4ad86110f2625741b4837d025a0dec0b68171041a1a2c37f86cb0d7a134c15883b30d920e1c1ca851905ee1bdc3e080cf0b21095e1a4837509a108b649d82ae842f00141e8830f0956252c3cf886f07921efc116832880431a7438884ab000e001425986d900420d2416086bd0c16135c10b82fb06c6014c12b8111068e02e626680b90d91133636c87130a3202c641080b0868f1aa430882e285830d2436c87130a5e12ac259822f045a13343ba83690d920e5c28c82f9101e199c33986710ec2177c31b80b107660f9c20083c90dfe1b2c16086f680431c44255871309661c1426984d10a2a0834117822d04620d1c3ba86c905f20084410c5890cda203e3e087ad879e1b2a010c37910ba1aac0588611004102c604180b10e521dbe167868a804318e4010850b0f2601543d683288ec70a74370462f8c720da426888570ec50a7618a8861101e0a74317882110aa124c269429d862a150c2b9857505361dbc14e883f05be052c19187c506591dbe2a183150aea218c16f814b0edd218e18a8855845a0caa407c6e912e20f741b447d386f2215c1b4478186f22622385c4970d55159e17785668c4f0b34394444985ea189a059c4150ed223142b040a38166028c45c81ad0f0104ce2148133089113fe04788f089db0ffc28b809905f213fc15485dd0b12163433684ed0aa913fe27f8505101d17663e985d90b851206240889e84b3120412c41ed83da) (ReplayFast.packedGroup 6 0x5460a882ba83a31ba44b881d10ecd08b636a80d306f207420ffc31b0aea15dc286853f04ba13a2068c52b0c3e191c03f8421090e034440f4027869a075c2958389074e184c30c861f0c8e01fc2d08421090e03441ac835b08c2117c1bf80270e450446142811083770c6c3cb85770357150415840f785d2068c27c40e982b603a437340f588c612c206ec22d04f60da206dc535071e167a06cc2f709b102fe13f80dc806b0f3401a405780ae0e9201ac03501b203d405f81bb0356002a05fc03501b603dc24a884910f212441e880c301ea062405f87050dd60d344228277028711640a140bf806a07d406c80f50312125434786f30e3a0cec28d84590d8a11cc321858d0fea1e0c34b4035806a0f4405f403581ea07fc01a884d059102fe3c7804f01fa03d400d879905ba02fc0e682e2817f0b1c31a8299017d0b8e24a80830dee125c15342dd813a002a153c6eb075a1c1207ac59d054e03d215dc3d905610ace49086f68553097c42941a18d3a1af40d086e0854f09bc02742978daa034c42b878482cf1e8c0b342618b3a09840b4884906550936171832b05be15141264167814e002c0de85be8297013c0b384e5108e0c742a0814b0aed08d6199832d0f520c5413a86b10dc103ee10e88d701f60aea101c4bd052d079e0f3894a81f3066c049881280cb1f7c29e8271025600dc3c9806100ca08d410180f905ba1d042468512854b0b4c17b84fc852f068c0f14249827609241c241c38926229445b88f508f2070c38a839d01750a0e01785c084c321340ba859c83f70cac1968169109102ae0b680ab0f620c8c196831f0f522124031873108cd074626a83670621071619981c1847a08dc03087a4836305a40ba8054832f075c017883303f622040cb826504ce205a07fc57901fd06be164829703dd052e1e682b0821f14c439d40ff85f20ff427740bd8fbe0cac0ba879281030404042811880b3157c4aa8726801300fc28f827f054a175439a88c90fee19bc1ab874d05fe01640b04005892e0dcc00281b1037e070c44b83450a6e14ec29c850b0a1a0abc249835306d2002c1e5877b00ea0c141e38801056500161a2800504c21b0a002c6ab0d92147c29e86e104fe001444b856106e607040d78189068a1fe429b853b0a7214b4285850d09260d4c004814b021e0f34005871b017a1a040408687059a03fa0a5c22d0f55043e08787190d39043e28f827f05d6026415485dd0b1a198c37b40098a3e14f4370827f07ce025c16982a70baa17742ed87350fc216342c586b70011020606f84410102052c1594009805e1fa407681f90756166409781d10b71001636485390a760dcc1b4800509261fe429e86e1112e0dcc0c4850d128a1aac28f827f021e1a7417580990552175430f868b079a07d400486f6821f025c28f827f05a60a9c2ed858b0bba1f842ea8735005e07e40e681c50d220264175810f0d0a00bc07680c3058e1acc35b8492821f09fc08741c58a3e1f742ee87e104fe175439a82e90d6e043c34e86d90d160e1c109876a821f0f340fa869d0cca1bda07fc30305d6043c04c83f70cca17542ee865d05061cd42f687e10b1a139c16c83870752073c07f833d0ca500261a6865e800b001400481c487bf05d442643738a7614e423487510a7614e4284847f0ac20dcc1b443d580a621f21a2c53b0a7214241a283df0f5610441ea43df8ee611fa1eac47b0ac10f4e34e80a500150986160853b0a7214f428483690dbe1a9426482d3128a1a5401782eb0ac20dcc116847f031209821e7c3d10d150f2e1168560876f1fe42ae43a585de04420efc2d10f29055e16781de827b055c09e40b98a4e02e2035c2d300d509162998244826f14cc09b41b585f206d2123c515048d0e6629585f8872b149c47d438785a61faa1bac2cf084d0d7e29187ce86af0b3c2d143498a4a174a1a3c5190f950ce628e881a80a30b3c0284335859e1be2188c43d08350c2621e8418860b10f41ea42b3887a10da158c43d08690a8e22b86fe82eb05d437f416982d21bfa13dc4030dfd090e22a86fe8483114437f4231885a1bfa116c40d0dfd08a620786fe842f113c37f421387961bfa0b8c1710dfd07d61e986fe82271b54370406982260154034812883cb1f7c0b2837b0c820c4419540f5809e079407a878e800709fc1768531007e209430d84ef0cce1cd42f687610005072628c83e8836b02641ff8838834318b4320822b020e13020c2c5190309064628c877c830b0bb4390416b871205ac1af417f85a21ada0a0c775062a1d4c2a18140828f14b429886e10eea0c543a98141865615cc0bf8229107d04fe232874f002904e615a81890b8103062598189018104ce15682af00361cc40e48551065d04ae29e85af061e072c196826f126904461038566821f09fc17582a2821b0bd434d40dd85d60aa2064c51d034102c63bc8322814312cc42187670e2101b606183c907a20f3c37b868b0dfe033406780c90db2125c24a879f0f1e1c144bf834d0f061b8434e815b01421c440368713063612b400884990ebe00dc20f84db0d921af4327851d0bbe206a036c4590f3e1b841a6807b017201b430f8647084223ec24384830a0a073426e82c9058e213414680570d92160c3b6808f05d60e9419c84f880db0d3405c853302b611642ea85fb0c6200ac2c180b109ba)))) (q (q (ReplayFast.packedGroup 6 0x84c37b40358ef20b22016c11d0dc2009424b8495090a1c1435e8459067603da015c29f00561e0c49f402b823a1b8401f802b0e220acc0c3871305ca1e1448c83390346177c10f402b823a1b8401280970a3e0fd4176861b021e15e43898497108602c2012c6eb079e0094370811d0d3a1bac01686c9011e00ac49f84950db209f41e486f700da001c069871105f2052417e832d02a62532016c775014e1c72015c0250dc21bac1e486f7006a04ac01681e10d161c44364869d00e60044389804104a50096375802507921b6401a80850022138c389868b0dee01b40f98495092e094c1a68705009601ec22c844b01721884312863d0b4216dc015848309ba014422c834d0a661b6413f851d129e167c06d839102c605e42f9847304420db435e876d090a0c1c09e869c810b01cc3c1869c80e70f2437b8495069a25fc01a868b00da094c02586290b1e13fc028c38b0d91012e1dd835f083e0552012c6eb07921bdc03682b7050a012c4be869d00a21c4c24b825307a2125400887050d160d3446c815b125a076c0ec8025032215f40808085072201cc31483ae83230c0409e858280a3012c34e86eb060601441604149811e0b3c28c865c80a30f2437b838b0d9201442f0837504a5012e37583c900da026401986c9059e012c18187b50bca19ec0a48711015a1da444682b282931bdc1b88252809702643648713092e12544bd80b10e0a1c1c22c8711034612f4397833880671a2c0b682c11206250c435884f009609bc019404b81321b2428f81870e2605b401f811d120621ac370827110921de40a4804b010607d40c88711092a0f3437b834d084a23f43ae83e709e61c120c8c2e9022f13641e686f6813322440d481b70015006600c86d903ea064404c81170fea1c1204cc0990a3e184c30e86170c3e177c336808b0e220f3437b842503261aac166881508920a643824193879a1bdc3008494832306440c987050fea07d20c8c1930e0a1c4c04c861d0bbe205406686aa816702cc235819083271c4c13e81f5022e124c24b83cd0c261aac37b82cd03ae0e241a681b506161b8c0d7401983ea006438281170c26187c24983cd0dee180420f842502ab07fc3894019806a1aac0ce846903ea026428f83a1022a1fd430e85df017e1b8400c86bd045a1c4442184ec822f064c08b868b092e1aac16986ab02aa064e388803d0d160f3437b866303e9055604c81170d161e4437b86930b52200c109411787fe026428f83cd10a21bda05ec271017a1b9c3078712822702cc2d786e08167185c33686130326069428f803f0a6209fc0c88659096a12ec05940658c3a177c28f808f053e00f4382811305ea0bac35a86bd0dc214f4069895504ae072c36c893f102a204c355818900c9044e01e87050c321cac30e85df0a3e023c19a86d9022604ac24a86e1017e1fec0c481a309661af43bc80370382165a089c29f0d5619dc16982a0807b023c18286bd007a18742ef84970d560b4c224403d860a1af417a803d02b6125c2e286aa807b0c1435e80050a3e023c10986f70efe214419b83e70ab612cc089870b04fe0fc417a851f011e0b4c01781950e8a00f441585db04ca099c0aa81170b9e1db410482248443068c28e84b3097a1c4406986e105661a7411085df017e026404782c0856725143d5855c844312cc25e871101a61b8417481a3007e087c35582210dd60f44129868b04d3056c03542218c8a187404c889c843f1914314849502861bac12983c900f601b4159420d841a1af200fc01f001507de1788531050a075c3ed85e30bce17bc39b858b05ae1554110821f03ed01360268268871b157c4b78310845f1dd411680d30daa06f4267822f0bee0c421c5c1a9014e24ec1c2c71d05690df63a4871486e7213419540f784fe03da1b1c77b11ea1d6404f82b486af0244382869d106222443ac434b92d61b82082c0cf01d903fe07f834700060fac082434586060bc42364185897e181207fc27d01fd04162c4866d0baa17b439a827d0af214bc18182ed104a06143da83f902090c964718346861709fc1758664860b00143bb424f92b21c020f8c89111721aec005418f83ea1a2a06bc28506061ef204ac33b0a4a178c2fe84e70fca21d40f880d6811300bc3da88850bc6179c04a8089051616840c7858510e908662cb86bc8403149418588bd0afe24720d7c5290e6a191c244848709b622fc41d412591ae1af2071c37b024901f618d81ff0ada053c158836709d223ac3c682c300fa038a0a7c31b00a6053c0d788cc835715dc0d5857282d714a40b541c78af214bc1fa81990d710336066804f063a08020c3c923064503361968333063e2122064c34d072a0eec1c780cd0ed902ce1c6838b0e4502b637580b3038e032405681870f061dbc36c4187853e032405280b5082a13cc4728187001502ce05981c7819202dc36440b38166032620a832481670a7c20a86bd014a1b5437084f30ac212cc37e81870166176c19c870481671cac06480b2830f10543b485610a7214ec1b4837d0a1a142427986d5092a071c182821907aa061c1278068860b0ccc195893306f50bfe2b88573063e0ac2171c4a1093d0b761b1839708f90b260b88332807300e419540c18cc21864395814301821fea14cc549000a0d2c2ae4277800a1a7c4524133851a04ca12ec9510925) (q (ReplayFast.packedGroup 6 0x1c4400486ab001a1c4c3fc802d0d161d9c21886e909661b641688037006a015c19182e50f021c1413184a50a36066417f8571105a0f0c1de81ed05221eea01bc0090d5610c436c82d10ece004426586c10d3900b600687110e260e8401640358dd225c42ae8311023a0f641ee8493055215c2016c02d006a0d8c055812a801b1c44004856300961a740088061001a1a2c0b686bf064d003600486ab00961a7403086d905a2004402b87050332224401b88b900160abc1a5800d0a1a157c1f385650bc6170c0198886806f0e84025869d00c21b6400486ab0022015c382819905ca224414882ad02fa060c01b850b073e0efc25787d8806f0a44156818300121aac168870500be1b841428303006e0aac017828b0112031c065809480c32244159828d116e20f445288b90e7205f40c1884d062e0c64163871f02de0f04199851300c61564034404b8742002408a83f7026e1c14117804b0db20a3445288b70312020c04f832f114e040403a807904320b1c16287890f0e096c03081ef0b621b74039409f916e0024079809f11ca212a025c3a1022a04dc11786e10e0a0024355804b0d160f3401a86f7084a0e24177819906060a1429285330a360fdc0b5833b0aca0e9c33c86130c3215ac2f683d70e560b8c16b8471040a0612025c00900961aaa09bc115074200243558363092613cc002868b071a02440ad83db026e1b8423c86d9005e0b44372817e826f00142ae84f3053211a414780fb052d00d601a86bc8267069c35e412b843a074208ec21d100902b610e80ac81570874055405980b21af2089c1670d79043e10e83d4821b079435e4105827e1af200ac0150d79040610e813281f7087418940f792aa1af2075c21d0e61037e46786bc81b7223c35e40c18c821af205ec8690d7902e633586bc8167219c35e4045808a1af2021c0430d7902c611586bc814f09b435e40a384221af204cc4c70d79022e10e84d4808f011c35e4085841e1af203dc21d04f101ce10d86bc80db08e435e404980921af2032c4cf0d79016e11b86bc80a308f435e402b84ea1af2011c6eb00121aac388801707ea007438985790046014436c80570d3a00ac370896b0df60d8c04186bd0d160bec168882f0b52200a02bc70900ad00ae2bc851705e620d401584d90ded00ae33387350a4a0024355802b02fe13aa02bc8910eb20ad2028c02300120a3402d88d30dc21af417884d90dee0144470875901be21042494051851a234c35e82f109b21bdc1fa85790a2e17c433686170cce17b4297808312ca1edc19e8505051a234c35e88a511ea1d6445c85ad0d3a0bf402b884c80471c1401186d900b60144370405b861e1e7c3ba896b0e7201d437740518af214bc00486ab033e071c17986bd116a1a72011c0230d7a014415a82af037a0a4c0d640518e0a008c00486ab0d7a028c01a869d0d16012e16886c080471c1400481c70d5500763758711002e0fd40a380230db20074382804b0d7a258417881410dc1012e38280090d5603ec3d1868b05a21b040f8869c806f0024472401d802e1bac249835300121aac01186d903ae14a423483f50a2e05041b188f50dc21a2c3fe828505a20d5c01788ff01860e6c01b86bd0e66234c0df81a70a1e0a4c23f801d001500de16881f7032e0bf42e3832d0fc21b5a011c28d0636231c01c88cc802f1bac01180170db2145c00486ab042607d437b868b0712033c168802f04ba1c1419d86150106024434e81710646235c13186bd108604e2011c0230db2005e0fa828d0426002445b88a5003622ac0be800b11721c5403a81c303d60b143988319002d008e10984e30dee1bac28b80090d5607d434580cf05a200dc370828f0eea0abc041801b00961a7445380bb0f2201dc309861d049a1cd42c782fd057a0ae408280eb03a6008a025c77503120a3c15780090d56084c37b86f10592028c382884304c60a0a01bc0090d560b4410986f7019e0adc38982d50f6a178c39287910d3a05c444882c9065a094442d824f04f100d63bd86cf0f46002a019c029118500b614e876680570fdc14286670ce217b43b083d70c6e035c12281370692128c27083810caa11340ae8586804b097c274401185ca24641594009804a002434580330d3a006436481a90ef6027c1c2400980560024364802501321a7424a8091074211a428d845900221c441ff802d04261bdc4bf838910a20a9c3ae834d0676184c30c88230c3e191c2d084bb0772120c02d824906b100b6008871108d20024364802501321a7424a86610c321cac0a187fb031212cc42186bd0ef2071401b401180121b2401280990d3a125400886130c3e030401284950426098437b891f0db1004600486c9004a026434e84950122030401a4009804a002424b8705005a004438880650cc1004624b8705005a009400480970fde002417c84970e0a00b401280970a3e039c30e86170bbe19b419a808b0db21c4c24a801108b204343e88779022500b601686e1004a002404b851f0676012c38883ff05f20ea430e86190c2e177c395866d066a02f436c86bd0392079a025c09700ca1ffc36a402d804a002404b84970e0a0cec016871100ca00d62de8040805b147c29883ff0752187430b85df0cda02cc05f402b892e1c12004c025012e0a7c34e802b023a1b8401686d9127e00d417480090083) (ReplayFast.packedGroup 6 0x2462035c10d025900ae035802b0ff20cb4091812b0482157a015c12502ea0ccc015806b0ff2157c0b1815d8aba25bc252808a8277034c4b7808a825305240b782a3100e022a085c02d06d101ae035810b0256048e196832b02d21f12035c06b02522124195810b824a05ac03541018db219bc37b406b84a6008c080806a80330064345410781f20572080c6c901b61b2434580fd80321baa035c25301fa01ac01c86d880d71b2404d8705031e0404356806b0d49040637586c9031e031438240fd8046026c38887050d921b1c3758057097a0bdc13e82cd017b0cec0a9409b810e05e2033c16d0db5014609d809a80970a5408080510586030c0e6804a808b021c082832c80270114009812300ce03f41e68864809301240364013808a02b4091810b02120c2405e8013030102c60a183290182041c16f80850162048c054809d00150606042800a82ff0304195417d828605e6199832d024e03020b9c7c9065505c6082812c8243025c28f812082af0304199412182ae214203dc14302e60cb4128807b00ce03f4054809d02420854005416f82921582018c53d0061029e10c83df014d04fe09f8049015900e6081803882db08640a3814501820dca053c32b065a029c0d8416b82ea24020b3c55f0aba25bc08e811482cb00dc2ae85610a1a0abc1d8801a80c300dc12981f503f60cb400d850d00c1058e10b813680a304041624043820604b2009c04306f20dbc009805082c3040c198415d820a04ba0aac08706650496093812500a903ae081812e81771b8417486c880370ab415780eb003602ea06bc3030a6617b43b080d7040e15ac10482050af6194209ec13d0ac1054e0ce87b90da5053e1a6835a829b05042af414b916e2294146837c804b04dc012812e822b045418840bb822a02ea091c1230d390526114869c828f059434e4045808a1a72023c0470d390486090869c815302a434e40b5816a1a720a2c16f0d39050e0b6869c8283105434e409d813a1a72052c0a50d390126024869c827f104c34e413d882e1a72085c10b0d39041e083869c823f047c34e410982121a7209cc563087504de2b88712825f15d4389412d8ae61c4a095c5770e2504a61188712824f0c7c3894125863a1c4a089c42f0e2504462198712821b13943894105862a1c4a081c31b0e250406190871281f7150438940f98a861c4a07bc2ef022103d616685d881270fe4049402785f2009a025c527009503ce14d810481db147c35740638a2e018a072c2d301f1038e17b8202801f002400740dd80121ff206dc87700ad03562a280d4802b0a6c00a4039851a1e9c01c82c481ab028c07a40cd819a1c4a068c95d0d3902b6096869c81230ba40564035805e024401a40cb824e1a72049c36d06d6244a01ec469012600f434e40b786a21a72056c2cd10ba196c27340ab88121a72050c4070d39025616b82d90416040c04a407f84f6226a03bc45b096e11ba034c0b70d39018e178879a80970d3403f401180321a740088711079a012c0fa401182da002402b83cd0566004419683330dee0944087838900f6018c19d86a10ab204a4096807700d1027e06a83a10046152400681f4812b0d842e5409385660b943c2404b8a920e8401186f70d92136417b804a811f219417382df029a0392044c2f5015a1a72043c1710d3901f610582da80f3066425e82fb048d01d62bc82a480e709f436c406b897a0cec28b8097034601ac3f385050a020d944a0406b834612f430e86190bbe1cac23a89408067164c3e885dd0bb61f842c6858b01da062c0fc8033025e07542c38161097213b2030c2430abd017e0ca815b05ea01aa018c6d501f6034a013c08f03b9008606286a2803b15e42a480090e2600c400e86eb0d92008436c8027092607fc030805f078a0ed428688cc80c3124c004814f00320f3434e8061056205b41b3848110f1009e3758549003a1b2438280270d160064119869c804f031402b40218a9215e43898031003a1b24375800900ae00843828677001e014c0a58027046a2172029c05710ee1a2a013c51f07ea1c142ed872b0bba16343f6833b10bd008601886eb07ea15242bc8713003a1b2428f805700421a2c00c83cd09261a7437b81d702da0d340138235066e0cf406885d504d60492010c0570a9215e43898031003a1b2416686eb07ea147c04b802f092617640ca804b103a1404010404b85f20bb434e810d0dc100c62bc83c900ae0f44345871300be01cc36c82d10dee033c4be802f09261c14025845d0dc201d4364803100a60c740d5407585a2067403a404b8e260f4402f84930e0a015c34580730db20b4437b80cf12fa00bc00484e5009620dc37080310d9219dc03ac5d7068e024c04385d50bba1cd43f0896303bd00c6382871307a21a2c02b80370142066417880750d3a0ff40ad8247006101d605b8701101222441bd818100162044196404b8e260f4402f848b09ca124c34580730db21bdc067856f028a0ac415d804b07c20f8c03a86c9052224ec16e82b480eb1c1402b802f0bae020c04783b30d3a02bc071407386360184247840480c30c6c3d081ba80bf00243fe81ff00fa053c0dd405780121aaa01bc113006e15240114037806e044c00686ea809715043a7401784a6005a01bc253004600b406e80da806b0b440678884805b14e407b400d8742))) (q (q (ReplayFast.packedGroup 6 0x10e382819d05a600fc01085810c1a181c2d285f50086092c33f86790bbe18f445d846f10b221c2021c2d3003600843828425085210fc221834f005e0d7430185df0b1e237c468403b80360fe41f587050a2a008425a854b0076181c00b8425087e17d42ee834f0b76232a01dc03f00360fe41f580210af214bc3828515096a152c303824b0cea005e0ce82d305021cf2005c0570e220064007800b002e1b64382819d006a0b4c00d80210af2003c07f86e107de003c00d80210af21c140ce803505a603fc0038047002a239c00780a30a8a0b4c00d80210af20e6401d82fd09b6257c170400b801e005c00d80210af200d400c800f0e0a0b4c0ce86d900e603fc3708007008e010c05a80a5003e002c27780f3010a0f9c2a38545034201241b4404380860052023c147028a03043c98055041a01ac0364015801e005409f804e8087003c06a84db11ce00ee169801b004215e429787050a2a0e6406783a30cfe177c2c785eb01ca237c4b18200802b003c06580ad0212011c057800b002a0eca000c00100e201f201ac68b07a20066375801180320e8400780370d921c44008802d805a04ac29d8919027a0da200cc00f0e0a015c01b86c9018a0062018c8bd03a60dda00cc00f006e1b2400c868b001e00dc3648057028600c416686d90042003c01b86c9003602e437082ed022d00c601083a102861c1402b800f006e1b240ce801b07ea15e42a483250dc202c405c8793002602a404e801f00e613ba00dc1f5001e094c01b80530d91005628583970029005e01b86c8801f003c00d803b002d006e01d8021001e1c4402b800903ea084c129868b0dee1bac0218061003600c414686e1006a1b62021c03b001201fc0108087029205542af810f0a7204e4094403b801e008438280430d16015c0cc806902b600ec28a84bd0af20bec1fe80590dce1b84339866d0ce225ac2da863f0c6e020c0178077117611c408c80e9125601bc0bb403b80861a2c034815b0e0a015c0cc8021001e0024388800d02ca1bac1e484b3000e00ec36c88b70296038449d403b85de015c15b82d1050a0c0c08085e30bd217342f787e1007603c407b4069801e008438280790a92008c03488b706961b641a288e680f31c4400686eb029a01a447640598e0a00842bc82fb0f3a19cc2e884bd033200ec336863f0b6a199c3b085ed07fa056c28a88bb0a9e020408d808d0af6088c2ca4043801e0f4401186eb0a920032007c00f0d92010c02b86eb07a205a41294043801e1b241d0801181fa014a007c6c900ae003c00886eb04a60f44382854901c50046364800f00ae0e8400880db031d004601081c70e09003e02b81f30e22003c36c80110dd60f440a683c90282142c29c85610116239431c80e1005702d41e9401187421b24029802100221c12007c71100ae1c14364851d00420b3413e802b001e052411086eb0daa02ec05e402b84fa0b3415b80210e221c1428e83a10282022436a826b07a21b842ea868b06061cd41e48100801f1bac15b80210e22015c0f986c90e0a003c110802b0a7a034c36a813b0956014c1e6808f00f500ae364827d059a0adc38281a30a3a00fc01086e10176140c2998303012217542ed81cf0e6a17b439581530f6a0b6444a8341068601bc391842301ad008602180370041009607d8113025d0086364802500b2008417c802b0e0a015c0ce826880d7047c16f405980860164196814702fd016609380c10249013e0508368804b1a2c364816f02390086021803700421c4402187f900b10086388804f008601e4363802b0e0a1b2406686eb00861fe4012806b0e0a06740f9868900861fe401583b7096601942af811507b204bc17e81050dc21b3405f85d50bb61cd42f6872b012a0084343409585d6067401f82cd06ee1f940e7815308de141c1a0845b0129009601580430ff20edc0328099004a157a066c0ed01d6033424a86a481d71fe4035c103043203ac0358172819b0fdc36487f9092a1a8c34183b7127a048448c86a7022603340974025804a0452076c7f9076e026448c855f004b0f6401240cd820a1b8427b80ec809f010c3fc80cd076e239448c855f07b204dc097810d024e013c0ab400f8dd6003c364407980861c14364807902461bb40be868c8247010c3fc8123076d0476021817c80f3010c08e80790d5904763fc816300f31de409240438e0a015c0cc804300560544345811d0a92145425e8023003a0f2437b802f025a0bec1fe815b00f219a42a986210c660dfc33687170c7e11c444a88bb115e0cfc0bb8355051213d4381412d824a00e413185c10db10476021802b0e221fe42ae815d025a04dc08e800d024e1bac1e482b082a3010c0a883d10045059e07c8170808700ac36480570086059c0b5816f87a203f20b3c1670d92010c02b802b02d3017c34541678ff2010c01583d102cd010e01586c900ae010c0b4816b81c61c120b4c0430e0a1b240b4802a8087015c364802b0e0a1fe41db855f02ba12cc0a0804302e204dc09680bb024e0aec1e6816b05a608ea0b5c6cd0a3a054c19d86ea824b0cac19981450249038e345871105a6007407141518ff2157c015815d02a105a61e886eb0e220fd419d84bd003a0bdc28a8553093a19b427d878a82c71574261855e82a304b409b83cd02a1003e00786d882571574091c55f0156) (ReplayFast.packedGroup 5 0x1bda009c0050e21000e00c86c902de05b400c86c902de003c00c814303ea005c01083d10d92015c37587110db20fd416680030dc202c417e879304e6004c2f18083013a02a400f87b28033003c00c86c900ae1a2c169802f005a065412986eb0a3e025c000871105ee00ca016c019014e003c10980dc80571b2437080bb1181006600c86c900121bac02b868b012e0b4c00080210e2204d4016803507ea1b840218031052a0c3c0158015008e037c0284031801e1b2400087110a5e015c169802f012e00fc36c807303ae03d447f819b031a031c2bd8817117a137c3aa8030808722642d580428033014c345804d00320012029c01700990146007830f050d013602683c90d921a2c37b800f069a109402b802f05a60adc01f80210e221924297851909be137402785a70bf6199c4b6814f01260324311867b0f5e04c4186876d07d62092027c00f069a109430f86470ec206cc1dd870d0f5d013600783c901b90126007834d007e187c0bd884500a2180201ec2f7007a216415f40298e220bdc01440438706203201ec00f032a0bdc15085930bb616240af81590b1619b40fc82bf03aa161a003c057070e1a2a002c0050abe157405580068077003c08180f904a9002e007800b029500de00e86eb11ba1a2a01ac68b00ea015a016c3f50c3500ae14a830f01a100a636c826b00ad008600e87108037030402d401980ae017c3644001807a000200bc299000100560998000802309dc0004005800a0002007c4930001002e0dc8000800f1dcc000c0110dd6003c00383d10d161c140078021006e1b2402b819d0002006c16986f50e21001e003874b0215001e007806512910006000800f00590006007800b00020adc0334001801600d400d800f00421c142bc8057002a006401b80010d920b4c0ce83250dc200640f980e7001e001c1878295008e037c14340018e0a015c007800b006e1b240ce803505a60f9c00d80210af200040f182ed0dc206841878007002d0006007800b006e1b2400d83f907d60f9c3828057002a008429084590af214bc28a8035096612d42a580010dc206841878017808e0ca2000c7050c0e005c2ed858b0bba18dc2ea87610bda0d842e58581033a0b4c008801b001e0084113827f048a19f43b68001072600a4212805d03f9005600886eb0076015c00d80210af21c140058035001e00dc36482d3033a0c943708007001e0c3c0598047129600540f4802a80771c1402b800f001600dc364819d006a0b4c00d83f907d600842bc852f0a2a0adc01d81e305da1b8414a830f0086116c23786450b1e172401781fd03f208fc0e682cb0186258c07781590099)) (q (ReplayFast.packedGroup 4 0x84c0054007800e001401c8000800f000404f8001000a001c0088710800f003c0008005001202dc1fe83c9003a14bc290868b0dee056c00340098a92008c00040078eb6013c31840058006003c002800101ba084c00683c90dd50016000809f001e000402b85490db2075c34582d111b2239c0114003813e000600381f504a6000400381f50d16004c364800500ae000c004800703ea094c34482d30dd6003c17c838907fe1e443b8861300961b82009c00700810026007800703ea037410980078d9200140b78057000e0014364871102d2005a000c6c90d161bac0008710800f0014364816f0d92001400e8057000e1a2c2d482d3004d001600186c900ae00240438013032a00140fa8253008a058434586eb04c60b4c017887f0055004e00480030135002602b801300060024364801d002a065417b8005056e00ec370827f00321a2c1e883cd0dd61bdc1fa893700c601243334019801e14c40ca851905a600bc1a385d50b1205ec336803c800b003c364801305ee146402b80050db200a42b485b30baa098c01787350d1609cc0a1880a802b003c009805700061b240be816d0d16037436c802f07921bac01b809707ea1b8407a810502ce041c0c4802504b2044400a801a80071b2400c816f00320f3400181f507a21b24375801301b2) (ReplayFast.packedGroup 0 0xc0038001000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446894 : (runProg 6 (evenMask 217) (s2446894,get4 s2446894 0) p2446894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h36 h56 h60 h92 h94 h100 h120 h122 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u96 := (R (R (R Z4075 u32 32) u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u124 := (R (R (R Z4162 u56 56) u60 60) u120 120)
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have good : Claims4 f s2446894 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u116 Z1003 116),Z2356,Z3658⟩,⟨Z436,(R u57 Z1244 57),Z2594,Z3939⟩,⟨Z605,Z1565,(R u57 Z2926 57),Z4152⟩,⟨(R u65 Z845 65),Z2026,Z3324,(R u65 Z845 65)⟩⟩,⟨⟨Z87,Z1083,Z2383,Z3718⟩,⟨Z470,Z1309,(R u37 Z2714 37),Z3980⟩,⟨Z685,Z1592,(R u57 Z3010 57),Z685⟩,⟨Z881,Z2117,Z3410,Z881⟩⟩,⟨⟨Z284,(R u7 Z1137 7),Z2438,Z3780⟩,⟨Z492,Z1366,Z2773,Z4017⟩,⟨(R u71 Z736 71),Z1729,(R u121 Z3143 121),(R u71 Z736 71)⟩,⟨Z909,(R u108 Z2200 108),Z3508,Z909⟩⟩,⟨⟨(R u71 Z362 71),Z1177,(R u57 Z2503 57),Z3861⟩,⟨Z538,(R Z1495 u94 94),(R (R Z2829 u39 39) u56 56),(R (R Z4061 u56 56) u120 120)⟩,⟨(R Z782 u32 32),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R (R Z3210 u94 94) u122 122) u128 128),(R Z782 u32 32)⟩,⟨Z945,(R u101 Z2313 101),Z3572,Z945⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1032,Z2365,Z3666⟩,⟨Z444,(R u57 Z1251 57),(R Z2619 u52 52),Z3951⟩,⟨Z631,Z1571,(R u121 Z2939 121),Z4157⟩,⟨Z864,(R u57 Z2067 57),Z3333,Z864⟩⟩,⟨⟨Z158,Z1103,Z2392,Z3724⟩,⟨Z477,Z1313,(R u101 Z2734 101),Z3994⟩,⟨(R Z702 u94 94),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u57 Z3014 57),(R Z702 u94 94)⟩,⟨Z892,(R Z2139 u44 44),Z3433,Z892⟩⟩,⟨⟨Z293,(R u7 Z1148 7),(R Z2458 u44 44),Z3787⟩,⟨Z497,(R (R Z1392 u92 92) u123 123),Z2796,(R (R Z4030 u56 56) u120 120)⟩,⟨(R u71 Z745 71),Z1758,Z3158,(R u71 Z745 71)⟩,⟨Z913,(R u124 (R u108 Z2252 108) 124),Z3515,Z913⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1206 u32 32) u56 56),Z2541,Z3874⟩,⟨(R Z568 u44 44),Z1505,(R (R Z2855 u103 103) u120 120),Z4135⟩,⟨(R u96 Z794 96),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3234,(R u96 Z794 96)⟩,⟨Z958,Z2330,Z3578,Z958⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1058,Z2372,Z3703⟩,⟨Z453,(R u121 Z1270 121),(R Z2646 u123 123),Z3961⟩,⟨(R Z647 u69 69),(R u96 Z1581 96),(R u121 Z2944 121),(R (R Z4163 u56 56) u120 120)⟩,⟨Z869,(R u57 Z2080 57),Z3341,Z869⟩⟩,⟨⟨Z179,Z1112,Z2424,Z3758⟩,⟨Z481,(R (R Z1338 u92 92) u122 122),Z2748,Z3999⟩,⟨(R u7 Z713 7),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R u57 Z3112 57),(R u7 Z713 7)⟩,⟨Z899,(R u108 Z2156 108),Z3439,Z899⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1163 71),Z2465,Z3820⟩,⟨Z509,Z1402,(R Z2800 u120 120),Z4042⟩,⟨(R u71 Z751 71),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z3181,(R u71 Z751 71)⟩,⟨Z921,(R u124 (R u108 Z2265 108) 124),Z3534,Z921⟩⟩,⟨⟨(R u1 Z405 1),(R u96 Z1219 96),(R Z2564 u52 52),Z3878⟩,⟨(R Z572 u44 44),Z1509,(R u57 Z2917 57),Z4140⟩,⟨(R u96 Z800 96),(R u101 Z1934 101),(R (R Z3258 u123 123) u128 128),(R u96 Z800 96)⟩,⟨(R Z969 u67 67),Z2336,Z3610,(R Z969 u67 67)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1073 u69 69),Z2376,Z3712⟩,⟨Z459,(R u121 Z1277 121),(R (R u116 (R Z2696 u100 100) 116) u120 120),Z3974⟩,⟨Z675,(R u96 Z1585 96),(R u57 Z2953 57),Z675⟩,⟨Z877,(R u121 Z2100 121),Z3386,Z877⟩⟩,⟨⟨(R (R Z191 u67 67) u100 100),(R Z1126 u94 94),(R Z2433 u103 103),Z3763⟩,⟨Z486,Z1362,Z2762,Z4009⟩,⟨(R u7 Z722 7),(R u36 Z1724 36),(R u121 Z3136 121),(R u7 Z722 7)⟩,⟨Z905,(R Z2194 u44 44),Z3469,Z905⟩⟩,⟨⟨(R u7 Z339 7),(R u71 Z1171 71),(R u57 Z2490 57),Z3833⟩,⟨Z522,Z1470,(R Z2805 u120 120),(R (R Z4046 u56 56) u120 120)⟩,⟨Z765,(R (R (R u36 Z1839 36) u44 44) u52 52),Z3192,Z765⟩,⟨Z932,(R u101 Z2304 101),Z3566,Z932⟩⟩,⟨⟨(R u65 Z422 65),(R Z1231 u120 120),(R u116 Z2571 116),Z3882⟩,⟨Z583,Z1519,(R u57 Z2922 57),Z4145⟩,⟨(R u1 Z814 1),(R u101 Z1939 101),Z3267,(R u1 Z814 1)⟩,⟨(R Z994 u52 52),Z2343,Z3651,(R Z994 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z1017 u92 92),Z2358,Z3660⟩,⟨Z440,(R u57 Z1245 57),(R Z2615 u52 52),Z3940⟩,⟨Z609,Z1566,(R u57 Z2927 57),Z4153⟩,⟨(R u65 Z847 65),(R u36 Z2029 36),Z3325,(R u65 Z847 65)⟩⟩,⟨⟨Z155,Z1098,Z2385,Z3719⟩,⟨Z472,Z1310,(R u37 Z2716 37),Z3982⟩,⟨(R Z699 u94 94),Z1597,(R u57 Z3011 57),(R Z699 u94 94)⟩,⟨Z882,Z2126,Z3424,Z882⟩⟩,⟨⟨Z285,(R u7 Z1139 7),Z2439,Z3782⟩,⟨Z493,(R (R Z1389 u92 92) u123 123),Z2784,Z4025⟩,⟨(R u71 Z739 71),Z1732,(R u121 Z3144 121),(R u71 Z739 71)⟩,⟨Z910,(R u108 Z2201 108),Z3509,Z910⟩⟩,⟨⟨(R u71 Z363 71),Z1182,(R u121 Z2525 121),Z3866⟩,⟨(R Z541 u67 67),(R Z1496 u94 94),Z2843,Z4063⟩,⟨Z785,(R u101 Z1891 101),Z3211,Z785⟩,⟨Z947,(R u101 Z2317 101),Z3574,Z947⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z1046 u5 5),Z2368,Z3668⟩,⟨Z450,(R u57 Z1253 57),(R u116 Z2621 116),(R (R Z3956 u56 56) u120 120)⟩,⟨Z635,Z1572,(R u121 Z2940 121),(R (R Z4158 u56 56) u120 120)⟩,⟨Z865,(R u57 Z2070 57),Z3335,Z865⟩⟩,⟨⟨(R u36 Z159 36),Z1105,Z2409,Z3733⟩,⟨Z478,Z1314,(R u101 Z2736 101),(R (R Z3995 u56 56) u120 120)⟩,⟨(R Z703 u94 94),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R u57 Z3015 57),(R Z703 u94 94)⟩,⟨Z894,(R Z2140 u44 44),Z3434,Z894⟩⟩,⟨⟨(R Z296 u69 69),(R u7 Z1149 7),(R Z2460 u44 44),Z3789⟩,⟨Z499,(R Z1393 u123 123),Z2797,Z4032⟩,⟨(R u71 Z746 71),(R (R Z1761 u97 97) u100 100),Z3178,(R u71 Z746 71)⟩,⟨Z916,(R u124 (R u108 Z2255 108) 124),Z3524,Z916⟩⟩,⟨⟨Z386,Z1209,Z2548,Z3875⟩,⟨(R Z569 u44 44),Z1506,(R u57 Z2914 57),(R (R Z4136 u56 56) u120 120)⟩,⟨Z795,(R u37 Z1906 37),Z3237,Z795⟩,⟨Z961,Z2332,Z3579,Z961⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1060,Z2373,Z3707⟩,⟨Z454,(R u121 Z1271 121),(R u124 (R u116 Z2675 116) 124),Z3963⟩,⟨(R Z651 u69 69),(R u96 Z1582 96),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z4164 u56 56) u120 120)⟩,⟨Z873,(R Z2086 u33 33),Z3382,Z873⟩⟩,⟨⟨Z181,Z1115,Z2427,Z3759⟩,⟨Z483,(R (R Z1339 u94 94) u122 122),Z2753,Z4000⟩,⟨(R u7 Z714 7),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R u57 Z3118 57),(R u7 Z714 7)⟩,⟨Z901,(R Z2168 u122 122),Z3449,Z901⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z1165 71),(R u108 Z2468 108),Z3823⟩,⟨(R Z514 u3 3),Z1408,(R Z2801 u120 120),Z4043⟩,⟨Z758,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3182,Z758⟩,⟨Z922,(R u124 (R u108 Z2268 108) 124),Z3550,Z922⟩⟩,⟨⟨Z410,Z1220,(R Z2565 u52 52),Z3879⟩,⟨(R u108 Z576 108),Z1510,(R u57 Z2918 57),Z4141⟩,⟨(R u96 Z801 96),(R u101 Z1936 101),(R (R Z3259 u123 123) u128 128),(R u96 Z801 96)⟩,⟨Z970,Z2340,Z3613,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1075 u69 69),Z2377,Z3713⟩,⟨Z460,(R u121 Z1279 121),Z2700,Z3975⟩,⟨Z678,(R u96 Z1586 96),(R u57 Z2954 57),Z678⟩,⟨Z878,(R u121 Z2102 121),Z3388,Z878⟩⟩,⟨⟨Z261,(R Z1127 u94 94),(R Z2434 u103 103),Z3775⟩,⟨Z488,Z1363,Z2770,Z4011⟩,⟨(R u7 Z723 7),(R u36 Z1726 36),(R u121 Z3137 121),(R u7 Z723 7)⟩,⟨Z906,(R Z2195 u44 44),Z3477,Z906⟩⟩,⟨⟨(R u7 Z341 7),(R u71 Z1172 71),(R u57 Z2493 57),Z3839⟩,⟨Z525,Z1472,Z2806,Z4048⟩,⟨Z771,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R Z3205 u122 122) u128 128),Z771⟩,⟨Z935,(R u101 Z2307 101),Z3568,Z935⟩⟩,⟨⟨(R u65 Z424 65),Z1235,(R u116 Z2580 116),Z3883⟩,⟨(R u108 Z585 108),Z1520,(R u57 Z2923 57),Z4146⟩,⟨Z833,(R u101 Z1940 101),Z3319,Z833⟩,⟨(R Z995 u52 52),Z2344,Z3652,(R Z995 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1025,Z2361,Z3663⟩,⟨Z441,(R u57 Z1248 57),(R Z2616 u52 52),Z3941⟩,⟨(R Z621 u5 5),Z1568,(R u57 Z2928 57),(R (R Z4154 u56 56) u120 120)⟩,⟨(R u65 Z849 65),(R (R Z2035 u39 39) u56 56),Z3327,(R u65 Z849 65)⟩⟩,⟨⟨(R u36 Z156 36),Z1101,Z2388,Z3721⟩,⟨Z473,Z1311,(R u101 Z2729 101),Z3990⟩,⟨Z700,Z1598,(R u57 Z3012 57),Z700⟩,⟨Z884,Z2135,Z3427,Z884⟩⟩,⟨⟨Z287,(R u7 Z1145 7),(R Z2456 u44 44),Z3783⟩,⟨Z494,(R (R Z1390 u92 92) u123 123),Z2786,Z4026⟩,⟨(R u71 Z740 71),Z1755,(R u121 Z3149 121),(R u71 Z740 71)⟩,⟨Z911,(R u108 Z2203 108),Z3512,Z911⟩⟩,⟨⟨(R u71 Z365 71),Z1183,(R u121 Z2529 121),Z3868⟩,⟨(R Z545 u67 67),(R Z1497 u94 94),Z2850,Z4132⟩,⟨(R u96 Z787 96),(R u101 Z1892 101),Z3232,(R u96 Z787 96)⟩,⟨Z948,Z2325,Z3575,Z948⟩⟩⟩,⟨⟨⟨Z35,Z1051,Z2369,Z3670⟩,⟨Z451,(R u121 Z1265 121),(R u116 Z2624 116),Z3958⟩,⟨Z641,(R Z1574 u32 32),(R u121 Z2941 121),Z4160⟩,⟨Z866,(R u57 Z2074 57),Z3337,Z866⟩⟩,⟨⟨(R u36 Z160 36),Z1106,Z2418,Z3735⟩,⟨Z479,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u101 Z2740 101),Z3997⟩,⟨(R Z704 u94 94),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),Z3105,(R Z704 u94 94)⟩,⟨Z895,(R Z2141 u44 44),Z3436,Z895⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u71 Z1158 71),(R Z2461 u44 44),Z3791⟩,⟨Z500,Z1396,Z2798,Z4034⟩,⟨(R u71 Z748 71),(R u36 Z1773 36),Z3179,(R u71 Z748 71)⟩,⟨Z917,(R u124 (R u108 Z2259 108) 124),Z3528,Z917⟩⟩,⟨⟨(R u1 Z389 1),(R u96 Z1210 96),(R Z2562 u52 52),Z3876⟩,⟨(R Z570 u44 44),Z1507,(R u57 Z2915 57),Z4138⟩,⟨(R u96 Z796 96),(R u37 Z1911 37),Z3251,(R u96 Z796 96)⟩,⟨(R Z964 u67 67),Z2333,Z3589,(R Z964 u67 67)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1067,Z2374,Z3708⟩,⟨Z455,(R u121 Z1274 121),(R u124 (R u116 Z2682 116) 124),Z3971⟩,⟨Z652,(R u96 Z1583 96),(R u57 Z2951 57),Z4167⟩,⟨Z875,(R u121 Z2093 121),Z3384,Z875⟩⟩,⟨⟨Z184,(R Z1123 u94 94),(R Z2430 u103 103),Z3760⟩,⟨Z484,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2758,Z4001⟩,⟨(R u7 Z716 7),Z1712,(R u57 Z3124 57),(R u7 Z716 7)⟩,⟨Z902,(R Z2191 u44 44),Z3458,Z902⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u71 Z1167 71),(R u108 Z2474 108),Z3825⟩,⟨(R Z515 u3 3),Z1447,(R Z2802 u120 120),Z4044⟩,⟨Z759,(R u36 Z1819 36),Z3183,Z759⟩,⟨Z924,(R u108 (R Z2271 u100 100) 108),Z3563,Z924⟩⟩,⟨⟨(R u65 Z415 65),(R u96 Z1222 96),Z2566,Z3880⟩,⟨Z577,Z1517,(R u57 Z2920 57),Z4142⟩,⟨(R u96 Z804 96),(R u101 Z1937 101),(R (R Z3260 u123 123) u128 128),(R u96 Z804 96)⟩,⟨Z973,Z2341,Z3620,Z973⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1076,Z2379,Z3715⟩,⟨Z467,(R u121 Z1280 121),(R u37 Z2710 37),(R (R Z3976 u56 56) u120 120)⟩,⟨Z679,(R u96 Z1588 96),(R u57 Z2955 57),Z679⟩,⟨Z879,(R u121 Z2106 121),Z3390,Z879⟩⟩,⟨⟨Z264,(R Z1128 u94 94),Z2435,Z3776⟩,⟨Z489,Z1364,Z2771,(R (R Z4013 u56 56) u120 120)⟩,⟨Z728,(R u36 Z1727 36),(R u121 Z3138 121),Z728⟩,⟨Z907,(R u108 Z2197 108),Z3500,Z907⟩⟩,⟨⟨(R u7 Z342 7),(R u71 Z1174 71),(R u57 Z2497 57),Z3840⟩,⟨Z531,Z1484,Z2817,Z4049⟩,⟨Z773,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R Z3206 u94 94) u122 122) u128 128),Z773⟩,⟨(R Z938 u3 3),(R u101 Z2310 101),Z3569,(R Z938 u3 3)⟩⟩,⟨⟨(R u65 Z427 65),(R u57 Z1239 57),(R u116 Z2583 116),Z3884⟩,⟨(R Z593 u92 92),Z1553,(R u57 Z2924 57),Z4148⟩,⟨(R u65 Z840 65),(R u101 Z1941 101),Z3321,(R u65 Z840 65)⟩,⟨(R Z996 u52 52),Z2345,Z3653,(R Z996 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1028,Z2362,Z3665⟩,⟨Z443,(R u57 Z1250 57),(R Z2618 u52 52),Z3943⟩,⟨Z628,Z1569,(R u57 Z2929 57),Z4156⟩,⟨Z859,Z2064,Z3328,Z859⟩⟩,⟨⟨(R u36 Z157 36),Z1102,Z2389,Z3722⟩,⟨Z476,Z1312,(R u101 Z2732 101),Z3991⟩,⟨(R Z701 u94 94),Z1605,(R u57 Z3013 57),(R Z701 u94 94)⟩,⟨Z891,(R Z2138 u44 44),Z3432,Z891⟩⟩,⟨⟨Z290,(R u7 Z1146 7),(R Z2457 u44 44),Z3784⟩,⟨Z496,(R (R Z1391 u92 92) u123 123),Z2788,Z4028⟩,⟨(R u71 Z742 71),Z1756,(R u121 Z3150 121),(R u71 Z742 71)⟩,⟨Z912,(R Z2222 u123 123),Z3514,Z912⟩⟩,⟨⟨(R u71 Z366 71),Z1194,(R u121 Z2532 121),Z3873⟩,⟨Z546,(R Z1498 u94 94),(R (R Z2853 u103 103) u120 120),Z4134⟩,⟨(R u96 Z790 96),(R u101 Z1901 101),Z3233,(R u96 Z790 96)⟩,⟨Z952,Z2329,Z3577,Z952⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1054,Z2371,Z3689⟩,⟨Z452,(R u121 Z1268 121),(R u116 Z2627 116),Z3960⟩,⟨Z644,(R u96 Z1580 96),(R u121 Z2943 121),Z4161⟩,⟨Z868,(R u57 Z2076 57),Z3339,Z868⟩⟩,⟨⟨(R u36 Z161 36),Z1109,Z2420,Z3756⟩,⟨Z480,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u101 Z2742 101),Z3998⟩,⟨(R u7 Z710 7),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R u57 Z3106 57),(R u7 Z710 7)⟩,⟨Z897,(R Z2143 u44 44),Z3437,Z897⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1161 71),(R u108 Z2462 108),Z3792⟩,⟨Z503,Z1397,Z2799,Z4041⟩,⟨(R u71 Z749 71),(R (R (R Z1791 u3 3) u33 33) u39 39),Z3180,(R u71 Z749 71)⟩,⟨Z919,(R u124 (R u108 Z2261 108) 124),Z3531,Z919⟩⟩,⟨⟨(R u1 Z398 1),(R u96 Z1213 96),(R Z2563 u52 52),Z3877⟩,⟨(R Z571 u44 44),Z1508,(R u57 Z2916 57),Z4139⟩,⟨(R u96 Z798 96),(R u101 Z1933 101),Z3257,(R u96 Z798 96)⟩,⟨(R Z966 u67 67),Z2335,Z3591,(R Z966 u67 67)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1072 u69 69),Z2375,Z3710⟩,⟨Z456,(R u121 Z1276 121),(R u124 (R u116 Z2688 116) 124),Z3972⟩,⟨Z667,(R u96 Z1584 96),(R u57 Z2952 57),Z667⟩,⟨Z876,(R u121 Z2096 121),Z3385,Z876⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R Z1124 u94 94),(R Z2432 u103 103),Z3762⟩,⟨Z485,Z1341,Z2760,Z4008⟩,⟨(R u7 Z720 7),(R u36 Z1723 36),(R u121 Z3132 121),(R u7 Z720 7)⟩,⟨Z904,(R Z2193 u44 44),Z3463,Z904⟩⟩,⟨⟨Z334,(R u71 Z1169 71),(R Z2485 u128 128),Z3830⟩,⟨(R Z519 u3 3),Z1469,(R Z2803 u120 120),Z4045⟩,⟨Z762,(R u36 Z1822 36),Z3184,Z762⟩,⟨Z926,Z2299,Z3564,Z926⟩⟩,⟨⟨(R u65 Z418 65),(R u96 Z1225 96),(R Z2567 u52 52),Z3881⟩,⟨(R u108 Z579 108),Z1518,(R u57 Z2921 57),(R (R Z4143 u56 56) u120 120)⟩,⟨Z806,(R u101 Z1938 101),(R (R Z3262 u123 123) u128 128),Z806⟩,⟨(R Z992 u52 52),Z2342,Z3645,(R Z992 u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1080,Z2382,Z3716⟩,⟨Z469,Z1288,(R u37 Z2712 37),Z3979⟩,⟨Z680,(R u96 Z1589 96),(R u57 Z2956 57),Z680⟩,⟨Z880,(R Z2112 u97 97),Z3408,Z880⟩⟩,⟨⟨Z267,(R u7 Z1135 7),Z2437,Z3778⟩,⟨Z491,Z1365,Z2772,Z4016⟩,⟨(R u71 Z733 71),(R u36 Z1728 36),(R u121 Z3142 121),(R u71 Z733 71)⟩,⟨Z908,(R u108 Z2198 108),Z3505,Z908⟩⟩,⟨⟨(R u7 Z344 7),(R u71 Z1175 71),(R u57 Z2499 57),Z3854⟩,⟨Z535,(R Z1494 u94 94),Z2824,Z4056⟩,⟨Z776,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R Z3207 u94 94) u122 122) u128 128),Z776⟩,⟨(R Z940 u3 3),(R u101 Z2311 101),Z3570,(R Z940 u3 3)⟩⟩,⟨⟨(R u65 Z431 65),(R u57 Z1242 57),(R Z2592 u122 122),Z3886⟩,⟨Z602,Z1564,(R u57 Z2925 57),(R (R Z4149 u56 56) u120 120)⟩,⟨(R u65 Z843 65),(R u36 Z2022 36),Z3322,(R u65 Z843 65)⟩,⟨Z999,Z2348,Z3656,Z999⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446894 ok2446894)
