import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 1062946280693907596) (lf 119311307448473) (lf 3457321)) (node (lf 15944596496403) (lf 106115288604825) (lf 1013431976714764448) (lf 3391845)) (node (lf 121506840682651) (lf 106115221553312) (lf 130307900350637) (lf 139649252048936)) (node (lf 6778298373) (lf 53331750363153) (lf 16846250171) (lf 138553766936676))) (node (node (lf 22541666230281) (lf 16040583343) (lf 53332555817045) (lf 3522871)) (node (lf 954848892909928580) (lf 483373) (lf 13134568224772871192612) (lf 3359091)) (node (lf 14966595743) (lf 1026932878649892996) (lf 140203773485287) (lf 116560447045686)) (node (lf 96218610196643) (lf 14430134419) (lf 14093884496544902398014) (lf 96218610196643))) (node (node (lf 95118293049477) (lf 450611) (lf 121510330736797) (lf 3424585)) (node (lf 1253401) (lf 69823216705591) (lf 1071984270166999238) (lf 3506559)) (node (lf 87046201075363972919820304) (lf 99135754527527676485877768) (lf 13651140118577370775602) (lf 123158187999296)) (node (lf 57727649128457) (lf 990909030104334484) (lf 3514795) (lf 57727649128457))) (node (node (lf 11879456909) (lf 11437512784544503578646) (lf 140202699612375) (lf 3359063)) (node (lf 7969822186296669536392) (lf 140200551866543) (lf 15638241449) (lf 109961632350236)) (node (lf 2617548835) (lf 5436448837) (lf 1769656) (lf 1736788)) (node (lf 10994736881380318609451) (lf 53332287348809) (lf 3375385) (lf 10994736881380318609451)))) (node (node (node (lf 10872832132) (lf 4228259887) (lf 14564270233) (lf 3309873)) (node (lf 1946361877) (lf 864792845495894168) (lf 7181475939) (lf 3359079)) (node (lf 990879889489084556) (lf 55531042086981) (lf 130307497500845) (lf 109962706092076)) (node (lf 95119098552453) (lf 123159329734856) (lf 1711436586065690716) (lf 139653412798566))) (node (node (lf 9740205143287027277828) (lf 35737416605737) (lf 68725987057741) (lf 3408193)) (node (lf 47830836387863) (lf 532509) (lf 1062977070778040516) (lf 3187075)) (node (lf 12819095703) (lf 179226167279687) (lf 139654017663150) (lf 126456051843126)) (node (lf 127005875314855) (lf 46734814781461) (lf 140204511707326) (lf 127005875314855))) (node (node (lf 148437157003280) (lf 3959873587) (lf 8265136760400524181660) (lf 3244363)) (node (lf 10330573015638421438472) (lf 106115691405495) (lf 1071983720075411622) (lf 100065759117336)) (node (lf 106113677910169) (lf 8560262138234951729288) (lf 1859763) (lf 138551351017536)) (node (lf 92919941079177) (lf 103367511405016791359471638) (lf 3227913) (lf 92919941079177))) (node (node (lf 11879587985) (lf 105015642742935) (lf 1144037465621479582) (lf 3490135)) (node (lf 32437539397651) (lf 9371810785588483047582) (lf 7449976939) (lf 125354795368476)) (node (lf 15235063971) (lf 7315497029) (lf 2056315) (lf 125358687682646)) (node (lf 129205167022243) (lf 53332287332377) (lf 3490073) (lf 129205167022243)))) (node (node (node (lf 13221601413) (lf 11879702695) (lf 14832853203) (lf 3473717)) (node (lf 5704491029) (lf 138001528610971) (lf 15369789603) (lf 3539303)) (node (lf 4228128799) (lf 117111747322053) (lf 1067481769849749676) (lf 125355869110316)) (node (lf 1026913085091496068) (lf 6107603027) (lf 16980590812) (lf 1026913085091496068))) (node (node (lf 110511187435657) (lf 106114751783085) (lf 139103053766869) (lf 3178821)) (node (lf 100615582834835) (lf 1024029) (lf 1892455) (lf 3416479)) (node (lf 53328528793629) (lf 14362935495) (lf 974931) (lf 105565599039546)) (node (lf 819750800968704162) (lf 12544182333624451366932) (lf 3187075) (lf 819750800968704162))) (node (node (lf 11678236816) (lf 12282388643) (lf 69825498701911) (lf 3260753)) (node (lf 88520954929289) (lf 106115691372719) (lf 57731273269289) (lf 126454038577176)) (node (lf 106113677893777) (lf 876621) (lf 8523800663) (lf 123158724870216)) (node (lf 128104447402121) (lf 999917878962176198) (lf 3260687) (lf 128104447402121))) (node (node (lf 82814444134824463330082835) (lf 855785096552431766) (lf 53332690051105) (lf 3318163)) (node (lf 102814874558611) (lf 106115691389105) (lf 15906726059) (lf 139648446742556)) (node (lf 8338730055520019054755) (lf 14832738501) (lf 8523833403) (lf 139652339056726)) (node (lf 97318390292621) (lf 14564384981) (lf 3440927) (lf 97318390292621)))) (node (node (node (lf 7231862348606289805445) (lf 12819226795) (lf 16846151899) (lf 3408183)) (node (lf 86321931657349) (lf 1126004372998013082) (lf 1876069) (lf 3244399)) (node (lf 6375596055) (lf 125908377247941) (lf 69826438324327) (lf 139649520484396)) (node (lf 56628540153895) (lf 14430150867) (lf 69827243663455) (lf 56628540153895))) (node (node (lf 900812294652502148) (lf 106114751766673) (lf 123709890928797) (lf 3293511)) (node (lf 118209782210711) (lf 69823350956079) (lf 108203214755541699262988326) (lf 3359103)) (node (lf 53328528744465) (lf 44535120453701) (lf 1007667) (lf 139650460008506)) (node (lf 22542605918217) (lf 117112149942421) (lf 3326211) (lf 22542605918217))) (node (node (lf 5435957257) (lf 417829) (lf 140202833862875) (lf 3424597)) (node (lf 101715094446217) (lf 140200686117023) (lf 128108608659625) (lf 92369446043676)) (node (lf 123708011454609) (lf 1925325) (lf 7986667575) (lf 139651399532616)) (node (lf 8560118009301034123428) (lf 1777753) (lf 3211543) (lf 8560118009301034123428))) (node (node (lf 12013723795) (lf 12953526455) (lf 12986944728738332016672) (lf 3490145)) (node (lf 981886983952621714) (lf 106115624272048) (lf 68726792478821) (lf 117659019165736)) (node (lf 3020234789) (lf 14832738445) (lf 16980598971) (lf 138553498501216)) (node (lf 130304007577765) (lf 14564384921) (lf 3211559) (lf 130304007577765))))) (node (node (node (node (lf 1204357) (lf 1062944631225090188) (lf 14564368537) (lf 3522857)) (node (lf 1677893651) (lf 12953526441) (lf 1013430876934635680) (lf 3457381)) (node (lf 121506572230805) (lf 1613893) (lf 139104127639725) (lf 100067101294636)) (node (lf 95119098552483) (lf 1513254010118275088) (lf 16846119099) (lf 139653278580836))) (node (node (lf 40133852274697) (lf 8781505959783715651750) (lf 53332555767885) (lf 3277119)) (node (lf 1237015) (lf 483357) (lf 13134568226422339960868) (lf 3391859)) (node (lf 10671579287) (lf 1026937276964839556) (lf 140203773452463) (lf 117659958689846)) (node (lf 100616656707747) (lf 14698569875) (lf 14093884496544365527102) (lf 100616656707747))) (node (node (lf 112711552966797) (lf 483379) (lf 139103053717661) (lf 3457353)) (node (lf 10330573015638421454868) (lf 69823216672815) (lf 1071984270166999206) (lf 3539327)) (node (lf 88521357631641) (lf 128107132035271) (lf 2056403) (lf 125357211287616)) (node (lf 10920940892388331929636) (lf 1761367) (lf 3547567) (lf 10920940892388331929636))) (node (node (lf 10805715081) (lf 11437512780695877238806) (lf 140202699612319) (lf 3408215)) (node (lf 7969822190145161576584) (lf 140200551866527) (lf 15638012073) (lf 116558702215196)) (node (lf 87650737709102135901454371) (lf 6241787981) (lf 15571026104) (lf 138552693194836)) (node (lf 102816082665643) (lf 53332287348761) (lf 3408153) (lf 102816082665643)))) (node (node (node (lf 2483101701) (lf 7449485359) (lf 8265118743802991411352) (lf 3375413)) (node (lf 46731190542357) (lf 1531963) (lf 6778806307) (lf 3424615)) (node (lf 990878240020267148) (lf 55531042021381) (lf 139104127393965) (lf 116559775957036)) (node (lf 125905692598437) (lf 123159329734800) (lf 139105067180253) (lf 2064508))) (node (node (lf 9740205152083120300036) (lf 35737416572945) (lf 105181121517887267174711324) (lf 3440961)) (node (lf 47832447000599) (lf 1024065) (lf 1062977070778040484) (lf 3219847)) (node (lf 14966579351) (lf 179227241021511) (lf 139654017630382) (lf 1490998)) (node (lf 127005338427555) (lf 48933972254741) (lf 140204511576254) (lf 127005338427555))) (node (node (lf 1302673) (lf 3691405347) (lf 9298167940976811278492) (lf 3342667)) (node (lf 84122774184073) (lf 106115691405487) (lf 1908841) (lf 102264782405656)) (node (lf 123708011454623) (lf 8560262142083443769480) (lf 1728691) (lf 139650862661696)) (node (lf 128104447402149) (lf 103367511432038939215052822) (lf 3162383) (lf 128104447402149))) (node (node (lf 14027202705) (lf 855785096552530086) (lf 1144036915530088606) (lf 3539287)) (node (lf 10404224882845128286226) (lf 1581121) (lf 16040960235) (lf 126454307012636)) (node (lf 11476983971) (lf 14027432133) (lf 8523849851) (lf 126458199326806)) (node (lf 1053937981860438178) (lf 48933972287513) (lf 3522841) (lf 1053937981860438178)))) (node (node (node (lf 11074183301) (lf 12819243183) (lf 16846135515) (lf 3506485)) (node (lf 5704425477) (lf 855786745484361882) (lf 15772475619) (lf 3195245)) (node (lf 6375612447) (lf 125907840344261) (lf 1135037413930401964) (lf 126455380754476)) (node (lf 1368103) (lf 5704933395) (lf 139105000063196) (lf 1368103))) (node (node (lf 110512261243017) (lf 106114751783081) (lf 121510733455517) (lf 3195205)) (node (lf 118207768879251) (lf 1564735) (lf 61029808365639) (lf 3441021)) (node (lf 53330676293663) (lf 15436677319) (lf 974899) (lf 116560715481146)) (node (lf 1035923583082487970) (lf 12544200349672429617172) (lf 3195139) (lf 1035923583082487970))) (node (node (lf 1187857) (lf 12282388627) (lf 53332690001951) (lf 3342673)) (node (lf 101715631349911) (lf 106115691372703) (lf 57731139051561) (lf 1245208)) (node (lf 123705863938193) (lf 876635) (lf 8523800631) (lf 126457259802696)) (node (lf 128104984289445) (lf 999917878962176150) (lf 3293455) (lf 128104984289445))) (node (node (lf 10134659219) (lf 855784546461073558) (lf 53332689952801) (lf 3375457)) (node (lf 120409073885339) (lf 106115691389089) (lf 16040943787) (lf 94569274638376)) (node (lf 1351717) (lf 15906480325) (lf 17114833147) (lf 125359358771296)) (node (lf 130304007577771) (lf 15101272279) (lf 3178785) (lf 130304007577771)))) (node (node (node (lf 1122313) (lf 16040452267) (lf 14967070875) (lf 3424567)) (node (lf 117108525703317) (lf 1126002723126591642) (lf 13134568226422340206660) (lf 3285391)) (node (lf 86441664369572614550798358) (lf 125908377182341) (lf 69826438324271) (lf 102266795671606)) (node (lf 56628540137507) (lf 14698586323) (lf 69826975096895) (lf 56628540137507))) (node (node (lf 86321394720901) (lf 106114751733905) (lf 139103322218701) (lf 3342663)) (node (lf 819742003801809042) (lf 69823350956063) (lf 128108608643239) (lf 3383707)) (node (lf 53330676293657) (lf 40136939708425) (lf 811091) (lf 109964048269376)) (node (lf 26940786663433) (lf 990910679573217476) (lf 3350935) (lf 26940786663433))) (node (node (lf 5436088337) (lf 169328146415636) (lf 140202833862871) (lf 3473749)) (node (lf 119309428072601) (lf 105015911309487) (lf 15638257865) (lf 94568469331996)) (node (lf 8264866511433774596240) (lf 1925339) (lf 15638143161) (lf 117661971955796)) (node (lf 8560081976655523119240) (lf 53332287348821) (lf 3227927) (lf 8560081976655523119240))) (node (node (lf 14161240211) (lf 101717107875993) (lf 12986944727638820388896) (lf 3514795)) (node (lf 1286173) (lf 106115624272032) (lf 68726792429645) (lf 126455112319016)) (node (lf 2751766533) (lf 15906480269) (lf 17114816747) (lf 139653010145376)) (node (lf 130303739076749) (lf 123709622493385) (lf 3309863) (lf 130303739076749))))) (node (node (node (node (lf 1335429) (lf 1062946280693858444) (lf 15101272265) (lf 3195179)) (node (lf 46730922074131) (lf 12953526425) (lf 1859683) (lf 3506533)) (node (lf 720662262378037388) (lf 55531042054213) (lf 139104127590605) (lf 102266124582956)) (node (lf 125905424130211) (lf 123709085556881) (lf 2072701) (lf 1884262))) (node (node (lf 40134926016521) (lf 1450033) (lf 68725987057749) (lf 3350935)) (node (lf 30238247673875) (lf 1024059) (lf 128108474425541) (lf 3252619)) (node (lf 12819095707) (lf 1630279) (lf 139654017663206) (lf 123157516910646)) (node (lf 127004935774371) (lf 981902380739747986) (lf 14093884494345342271550) (lf 127004935774371))) (node (node (lf 253969) (lf 417827) (lf 139103053652125) (lf 3162443)) (node (lf 10330573011789929414664) (lf 69823216672799) (lf 1044962122311188646) (lf 85772107743256)) (node (lf 106113677910173) (lf 119310502109321) (lf 2056371) (lf 126456722931776)) (node (lf 10920940888539839889416) (lf 103367511432038939215151174) (lf 3178761) (lf 10920940888539839889416))) (node (node (lf 11879456905) (lf 105015777091751) (lf 140202699579551) (lf 3424599)) (node (lf 7969822190145161560200) (lf 140200551833775) (lf 1049465172316979368) (lf 117658213859356)) (node (lf 11208532131) (lf 7315529805) (lf 15571026104) (lf 139652204838996)) (node (lf 102815948431523) (lf 48934106505241) (lf 3424537) (lf 102815948431523)))) (node (node (node (lf 4630585349) (lf 4228243495) (lf 104576584825608357357961242) (lf 3391797)) (node (lf 1677893637) (lf 105015911276715) (lf 15504023779) (lf 3457383)) (node (lf 990879889489035404) (lf 11953868503918762827780) (lf 1135037413930598604) (lf 117659287601196)) (node (lf 125905424130181) (lf 1728595) (lf 139105000063196) (lf 2080894))) (node (node (lf 92919001325701) (lf 11215841098488869093392) (lf 139103322218715) (lf 3522881)) (node (lf 10256777031044749778962) (lf 368669) (lf 1044961022799544484) (lf 3375485)) (node (lf 14966841503) (lf 179227241136199) (lf 1007735) (lf 138550679928886)) (node (lf 127005875298467) (lf 12544200349672429731908) (lf 140203706269886) (lf 127005875298467))) (node (node (lf 1433745) (lf 3691405331) (lf 1826911) (lf 3178833)) (node (lf 101715094462613) (lf 106115691405471) (lf 57731273498697) (lf 105563317338136)) (node (lf 88521223381137) (lf 8560262142083443753096) (lf 137454121795762) (lf 116561655005256)) (node (lf 101716705222823) (lf 122610110881991) (lf 3211535) (lf 101716705222823))) (node (node (lf 7674638256168252833928) (lf 855785096552530070) (lf 1843297) (lf 3391835)) (node (lf 10404369013426366930962) (lf 4362592305) (lf 15906726115) (lf 1277980)) (node (lf 12013854883) (lf 14832771277) (lf 8523833451) (lf 1753174)) (node (lf 1417261) (lf 53332287234073) (lf 3195163) (lf 1417261)))) (node (node (node (lf 13221666949) (lf 16040468655) (lf 14832853147) (lf 3522869)) (node (lf 86321931657363) (lf 1126004372998078634) (lf 15504007331) (lf 3162479)) (node (lf 2080595991) (lf 125908377215173) (lf 1135037413527748780) (lf 1409068)) (node (lf 30239321546787) (lf 6107619411) (lf 16980476124) (lf 30239321546787))) (node (node (lf 756688309946753156) (lf 106114751766697) (lf 139103053766813) (lf 3227973)) (node (lf 100615985504407) (lf 69823350956091) (lf 108203214782563847118798918) (lf 3506557)) (node (lf 53328528777241) (lf 15436792007) (lf 1007715) (lf 1523770)) (node (lf 1035927981531652258) (lf 119311307530437) (lf 3227907) (lf 1035927981531652258))) (node (node (lf 2214731785) (lf 12550824099) (lf 69825498701855) (lf 3375445)) (node (lf 119307817394327) (lf 140200686117047) (lf 15638257893) (lf 138548666662936)) (node (lf 123708011454621) (lf 181426532859980) (lf 7986798679) (lf 1638472)) (node (lf 128104447385737) (lf 972895731106496662) (lf 3326223) (lf 128104447385737))) (node (node (lf 10403094675) (lf 106115288719529) (lf 12986944728738600517712) (lf 3408225)) (node (lf 120409073868947) (lf 106115288670369) (lf 9224444023324234498218) (lf 100066832859176)) (node (lf 2751766563) (lf 13758931085) (lf 16980599019) (lf 126458870415456)) (node (lf 130303739125925) (lf 14564384969) (lf 3522851) (lf 130303739125925)))) (node (node (node (lf 22541666164741) (lf 12819226791) (lf 9224371956933029675162) (lf 3473719)) (node (lf 117108525670533) (lf 9224227823600260169882) (lf 13134568226422340206628) (lf 3342703)) (node (lf 10805829783) (lf 1026937276964864197) (lf 69826438291503) (lf 105565330604086)) (node (lf 56628540203047) (lf 14295916691) (lf 14093884496544902529118) (lf 56628540203047))) (node (node (lf 95117487743109) (lf 797232803100295312) (lf 139103322218653) (lf 3375433)) (node (lf 963857191877664914) (lf 34638576148527) (lf 131407277777063) (lf 3408255)) (node (lf 53330676293649) (lf 99135754527527676485877828) (lf 811059) (lf 116561118134336)) (node (lf 57727649128487) (lf 990910679573217428) (lf 3449251) (lf 57727649128487))) (node (node (lf 5436219409) (lf 1499191) (lf 123710025162911) (lf 3490133)) (node (lf 6789122479188201341064) (lf 105015911309471) (lf 15638257833) (lf 100066027552796)) (node (lf 8265006124671624741008) (lf 15705260236) (lf 1900760) (lf 123159530176596)) (node (lf 8560118009301034123400) (lf 48934106603593) (lf 3277079) (lf 8560118009301034123400))) (node (node (lf 7748434236364146507923) (lf 12416639145) (lf 123710025179297) (lf 3539297)) (node (lf 88521223397525) (lf 106115624206496) (lf 13429788191944845393964) (lf 1376296)) (node (lf 6778331173) (lf 53331750395977) (lf 17114816731) (lf 126459138850916)) (node (lf 792728653582860428) (lf 15101272277) (lf 3375401) (lf 792728653582860428))))) (node (node (node (node (lf 1335443) (lf 3288719399) (lf 15101272217) (lf 3309867)) (node (lf 5704425491) (lf 12416524441) (lf 6913040483) (lf 3539301)) (node (lf 990879889489084564) (lf 55530236715013) (lf 139104127590573) (lf 105564659515436)) (node (lf 125905692565667) (lf 123709085524113) (lf 8389615725) (lf 138553901154406))) (node (node (lf 40134926082057) (lf 35737416622121) (lf 53332555767837) (lf 3375425)) (node (lf 30238650343447) (lf 532525) (lf 130307766132901) (lf 3449251)) (node (lf 14966579355) (lf 56630687899719) (lf 131407344877742) (lf 125356540198966)) (node (lf 100617059377319) (lf 1744981) (lf 140204511707358) (lf 100617059377319))) (node (node (lf 385041) (lf 417811) (lf 9298167940976811344076) (lf 3195211)) (node (lf 10330573015638421454856) (lf 96111964126363120197550110) (lf 1071984270166769830) (lf 94568200896536)) (node (lf 123705863954589) (lf 7969930299079227113608) (lf 1859795) (lf 1572928)) (node (lf 10920940892388331913224) (lf 103367511432038939215151126) (lf 3211529) (lf 10920940892388331913224))) (node (node (lf 14026940553) (lf 105015777091735) (lf 1008928926708973726) (lf 3473751)) (node (lf 32437673631771) (lf 140200551833759) (lf 1925227) (lf 123155772080156)) (node (lf 11476967587) (lf 6241755205) (lf 15571026104) (lf 123159664394326)) (node (lf 129205167038635) (lf 53332287332425) (lf 3473689) (lf 129205167038635)))) (node (node (node (lf 11074084997) (lf 7449600047) (lf 14967087323) (lf 3424565)) (node (lf 5704458261) (lf 105015911211163) (lf 15772459235) (lf 3506535)) (node (lf 2214846487) (lf 11953940561512800755716) (lf 1135037413930598572) (lf 123156845821996)) (node (lf 125905692565637) (lf 5839167571) (lf 16980590828) (lf 139654889193596))) (node (node (lf 92919001391241) (lf 97318524526761) (lf 123709890977949) (lf 3547567)) (node (lf 10256777044239291965458) (lf 1024045) (lf 1062975421309026468) (lf 3391869)) (node (lf 1318945) (lf 127008023060679) (lf 974947) (lf 139650191573046)) (node (lf 127005875364007) (lf 12544200349672429731860) (lf 3162371) (lf 127005875364007))) (node (node (lf 1433759) (lf 12550856883) (lf 69825498701915) (lf 3244369)) (node (lf 119307280507029) (lf 140200686117051) (lf 57731273498665) (lf 117657945423896)) (node (lf 106113677893785) (lf 745549) (lf 8523800679) (lf 117661166649416)) (node (lf 128104984289447) (lf 122610110881943) (lf 3244303) (lf 128104984289447))) (node (node (lf 1204243) (lf 828762948696850582) (lf 53332690051153) (lf 3277149)) (node (lf 102815008792731) (lf 1441187619047604256) (lf 16846266603) (lf 138548935098396)) (node (lf 15235113123) (lf 15906513101) (lf 8523833435) (lf 138552827412566)) (node (lf 7315267629) (lf 123709622509781) (lf 3359007) (lf 7315267629)))) (node (node (node (lf 13221798021) (lf 11745452199) (lf 14967070931) (lf 3359031)) (node (lf 117108525670547) (lf 1126004372998078618) (lf 15772442787) (lf 3211631)) (node (lf 4228112407) (lf 125907571875973) (lf 1957999) (lf 138550008840236)) (node (lf 30239724216359) (lf 5839151123) (lf 2089087) (lf 30239724216359))) (node (node (lf 900803498022609028) (lf 97318390276241) (lf 139103322218709) (lf 3227975)) (node (lf 118209782161559) (lf 69823350956087) (lf 108203214782563847118798886) (lf 3539325)) (node (lf 53330676293661) (lf 1646665) (lf 1007699) (lf 138550948364346)) (node (lf 1384489) (lf 121510330785989) (lf 3252619) (lf 1384489))) (node (node (lf 3288473609) (lf 12550824083) (lf 123710025195735) (lf 3391829)) (node (lf 119307280507017) (lf 140200686117039) (lf 128108608659657) (lf 139648178307096)) (node (lf 106113677861009) (lf 1794253) (lf 7986798647) (lf 138551887888456)) (node (lf 6789194545579406164104) (lf 999917878962077846) (lf 3522835) (lf 6789194545579406164104))) (node (node (lf 10403111059) (lf 106115288719513) (lf 12986944728738600517664) (lf 3440993)) (node (lf 981871590655615122) (lf 869299194036617376) (lf 1941613) (lf 105564391079976)) (node (lf 6778298403) (lf 15906611405) (lf 16980599003) (lf 1835104)) (node (lf 130303739125901) (lf 119311441666201) (lf 3162407) (lf 130303739125901)))) (node (node (node (lf 40133852209157) (lf 16040452263) (lf 1810525) (lf 3506487)) (node (lf 954846693886673028) (lf 532539) (lf 13134550210374361710628) (lf 3482023)) (node (lf 12819112095) (lf 954875284611965060) (lf 1648378493627318318) (lf 109963377180726)) (node (lf 10847144907794660253730) (lf 14698602707) (lf 14093884496544902529086) (lf 10847144907794660253730))) (node (node (lf 95118293082253) (lf 1466419) (lf 139103053717709) (lf 3408201)) (node (lf 963870386419851410) (lf 34638576148511) (lf 128108608413863) (lf 3441023)) (node (lf 87045020344130017658339344) (lf 99135754527523827993837576) (lf 679987) (lf 117660629778496)) (node (lf 26940786647049) (lf 972894631594852500) (lf 3482023) (lf 26940786647049))) (node (node (lf 10805715085) (lf 11437512784544503578662) (lf 140202833862815) (lf 3539285)) (node (lf 7969714099905612644488) (lf 140200551866551) (lf 15638241481) (lf 105563585773596)) (node (lf 1335331) (lf 1679437) (lf 1900728) (lf 126458065109076)) (node (lf 8560118009301034107016) (lf 48934106603545) (lf 3326231) (lf 8560118009301034107016))) (node (node (lf 1220629) (lf 12416639129) (lf 8302034753247350751392) (lf 3375461)) (node (lf 88521223397517) (lf 869299194036617376) (lf 139104127639781) (lf 138549740404776)) (node (lf 55528088969221) (lf 53331750395921) (lf 17114816699) (lf 1867876)) (node (lf 1062946280693907620) (lf 14564368585) (lf 3408169) (lf 1062946280693907620))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19c402446398ce218e2321c69b0ca1176e35285da8c6f1a9431b46418d5620aa2d9c6ab0b6518ce35586928c5f1aac31945cb8d52172a301c6a90d2917de35485f682c718bc0b140718c5e01c22fac62f0c0517c635386408a831ac42a0440d8d6210322f7c67b0cd1175e34f868c8ba71a7c32145cf8d76173a2a0c6a30a811036336840c82c717d40b1411b8be2046a2e7c5ef023501c62eb80708093174c02445cb8b9601222dcc5cf009100062dc800086730f8419c4831849e20c22eec3df0bb9232e127826c90730fd441c484d8a062132414c24f105106d610b81b49147086c45142ff85aa0bfa464c487096d231e19784c08bbb0e3c05583c68ba3177414cc29900910b1e2e882c68b6716cc00048c5833207123fbc0690fed1a8635d86a09187079414a46478b020a521aac3550a3e191c3558696918302e413648bf8a8a16aa209c413081e16aa1bcc37706f2080245ec24f117716040f38294917305f43bf48b78b0213ac2d4416d82da153245ac3a9075917ce2f98048867311d419c83c4827f012409f85f38b961aa42f94623865e0f5a2e8c62300910a6634d85d085270a642a28292898f145c263471182fa1c42459c241109122c62098415052d22be16782fc90270a0418046019026014411882fc8387096c30081c2875314ec1d4849e915b0e3c1d744118822103c1e848ab814609c2168c2d305a20142454c23b0fe10b9617282e700a1229e05b80e2914b0e3c1e443d381460f4a451c4f303d522860c181e503f9227e0f28170913b00fc0a6810c8b5f1aa42d780008c6b1a9431a489b840e097a2e4c6a50b9121062a185910b1e104442047f984ea1fe244cc3d507ae0e7c2344897846a0be244ac3f107a51ee6155874a8c97192c1aa460d87d2023c21280c90f721832449c4f70b2522461208262911f0e041a047f584de09b410e87f4911b1a0c24d488b8812138c0198348911310941d748878a6e0eba442c0a7014a16da441c17d10db090412d4657860a21b2306c60d0cae1fce12d853f075d18063f9860091030fcc2b0487f81561564130487d89c212b243dc327097121e611c823100a1216e1fe85608bd70fb442d45e58d4e17922e1c5c30bd517362e680488f4b0a143d24877850e1e9243ac4db0ab921ce02182028b7f16fc30048538a16214a438c41f07651926324835490df1a042ff486d890e126a435c471018521a6047886787d204ec06148658122218e2138794902f127c29d83b08f2b0f9c43147398ae615d42bc87390f2a205a431c30507652186142885f87f2158242dc13510b5217626f855c90b7009c0644859880e158242bc17304b5136626c84aa90ab023c1d840d181a2075a3cac2a305421bc438c87950a161652429c043040921460cb82bd04bd17a633d85e8909f0fe43f1484d83ce080a425c0b704dd20e626d88389093155c0cc825e908f133c0cc81c2908b066426881c48cc31aec3304843849e0b2414b484186ee20fe278835c8c47174434d8622907b02d4028464580d2085402845b18b6219141aa483b89d614a4110821b052920e619788030a8e131241bc05700aa0bba41ac127083611a22d2c38f078d168e2d2852d0b4520ce29985390b4119663538658906320a4028882f81de0b7414b482983c620a2416c2850ac120ae323835490530b6c14a48278e360a84381482585c20b8c028482388b616aa410c1e50535207e2bc857f0f1d1fee16587fa903b11442d0481b845e0142200c4010136037a40cc5730b21205e2ba857706b92056153829f0e09204e16b82d900a12046164826c901f1edc1d8480d85561b5238bc2a705561c5a405c48d0951202627b841f0b19201e1b983710b1920162b9858c90070cbc1ea431587fe158a0edc315095906860c1822f0342076a400c1a304a209ba3ffc4e30ac51ff616a85a88ff70b3402846838d061a7c32d47f9834e0b4413847f784261fd608f80508fe716fc30847f184660142340c6b10d011fbe16782968fdb0d2c1a4836b0645159e20485668fd70e3c1d847e588121f922f6c6ab0bd9159e14285668fd31c5411a87468fcf141c2c747e589be158a302c6ab0c091f8e26a855c8fc31ae433947df8f4617f23eec12701ed1f6e1f885608fb3030c30bc6170d7617823ebc04906aa1734355864688970d6c22547d584d609bc09480bc876b151c1da84ac8fa70dcc2ca47d18b1e1644281879c8f9f110c2c847cd89aa157a33cc67b0cf11abe35786b10ce91f2e1cc83d48d171a9c34547c986360f02310c5c30c411ae635d86b88f8f1afc30dc6a70c351f161e387c38d7e199635386648f830e6c2a647bf89ee163a30ac5c30c291ef61cc83d08f7718343dcc6b10bc51ede2e086128f6b0a142af46a18d4215023d9c17309551716024802b0b961aa42e247b1883e16223d7c03f0409175631d85bb809216ec2ea47ad807e01420dac16b03691eae0a5815900a119762de86b28b83170432e47a98d621aba3d3c27f0f4b100c2b043a387461532344c6bb0d111e8e35d86168b6f000402485b30d5617322dac0010b6e16d23d0c6110f3f1a7c341462d8b8618b23cec431087e0d723cdc6b10cad183e00083550b6a1a9432445bd8b7a183a0a9c6b10c19051e0a9814700a11e660aa82fc8f2f156405583e307911e5621a8793888a0d723c8c3150775) (ReplayFast.packedGroup 6 0x4f423d487b899a121c43d49b18ad616724d7c5ef0d09169e1e685a6935b11044d5c43306b926a61df83bd06e20c82091c1d9001e077203bc0770245269e1b7838a8d1f04dc213868e86470dcc19149a585ee088c4cb49a385920be248dc4550b411a3e3478476921704ec48d4123824602f247ac3eb09a6242a29dc2b105521d2225ac3270aa20f8422884b50a6a14ec47a43ef87320fbc21b893a9237009c1f680c8883b0e3429b891b083908762c1835c8433086410e8170931b263413149a185aa0be22d7c17d048e020c12d423b850208ec11982d100a202d4138430d86d216bc318830c933f148c16b85a8823b039408e80e0933b127c24e83690619266e1058207096d26660be84a2932f05440a280509027053c409464585aa0bec17c88bf0c891a2e20784130d16169a4cac05900aa11e2491c9230789264e1f8856293230e641f883bc931f055418045b785060c020cac197032a16da4c6c1b90189262e09580ba9313162432e8882927b1e8c34482630972028c19283d48793155c05583e5064e26241e4853f0a76098c49e84b89313155c33586670c42175c131853d09711f862d087e108ed261e1cc83f1128e1f2c4b8812b077a103c234424b8496098a4c2c4e10ac5260e26e856293030a1c4bc497f8aae0664422833b097125f62eb865a92f71ff42d6857d08cd22fe08e8121117d25ce0a8814505a225ca4bcc4e10abd25de13e896092170c1448543cf8b560f3c136497589c60c52444c38f011e2222347c68f0ce91ffe1fa87fe867319e419c83ac8d5f16243578474917f22fc136427384a206b4139497390f20be23ecc7d90ca125c61ea83d1025601cc05d460f8c3e186c2f786bf0c1d22661eb83d51132152c09688c08f8b09ac13782b301461f142d14963891a0d6427f84a991f6258c254496b8ada25aa4b7c38f078925b61cc83ba92d715bc3eb4969892615324b3c0ab07c621fc29f83c68b6305f42d8460f878e14dc40e44218842108c3074965898a05944994963802e0c7a4b0c4dd0abd25462bb84310b21238e1ff88748e0b238c382468f8f360eba345c2d70a4d12d625a868f0d1617bc35f83c50a6e24d2494c5950b1e10d422289508fe30a0c4af892905a205143f882f892bf054411d83008c2f098c30b80c492bb109c4adc38f075e0f143cd866292b3023c435888292af10d41ae49558bde184a4a9c6830759242e047890a92a315d41ae494f873215324a6c13501851a4619386909297061c0c780089293152c1de4731854a1cc24a3c3f10f7907ae10b81ea901f060412d400d8016003440748c384aa230a4a2c25701e20a5a498c87f126217720f5c16b03d5250e13c85609283090415b82609023093c408490b82fa242c29e853b101f203c12d493f865218dc324490b82fa242a49ec5d70c3924ee1dd83bd002a0c8249cc079017d20f613b82d1035f09ac13681af1079093612882530011092e125824d0b651a462ab84d10d2214f429d884912620f12348c557033212e4348868f0c4217bc424853f078924de2f28676926b1544228859c92671314260821f036124c62f7861e925f0e3c1ef84250b121acc32c892d811e0eba3f5c3df0fd5249e1f48425124e162247ec3df11590b06160824911fa1f1c43f492b84f20b5417d492984f20b4417d42bf87d2222215ec2bf057a16e2493c6b30cb20eca08cc2390f5d043e087811908ed2496105835490a30924428491d8492029c48e49238a7612e2490c495035a130a48fc2f7118221e226bc48d09ae12aa48ec2bf04c1246e22685a0923314141ae4917858a0b0c2e64915870611ea489c5070efd193e327849d0c6a0c3a1b3c3af06ce0ec2488c5070b2517ce22880ae8227044408985a0828317cc0a0490f853e1d22486c075013d0e461c88421075d0c4e18984d70951242e24f86870d0a18542e0825b0a7e2152484c279120f0c0417d82d310f1241613c855e8e2305e438840b981720f52455c2b3032622aa481c5d70c21240615c82bb0b7116c624384cf093915c61c185b10c990ad62b882b5103923fe33085e0817302e423483d091fb15c440e48fb891a135425548f98982131410f852891ef0c0c24f460f810e024c30748f58b3a1f0c1e248f3860a127a325c4210846192a40ec551103923c61fa84db0ac521ae055838f07d2182c30986610bd217042ee886b075d21761fa885c902f134c182881691df136c26146ab8d56096a476c44f08aa1f5a475c021027203221c9c393075d23a63e3859e91cf136c2f3c3f50ab9174e2e985e691cb0cbc1a348e38b221654470c5750aee237e285835c91bb187c2f783c88bab175419648db89ee127246cc4d5091a235e25684ab06e60c7a46ac04b0479234e29084c091a3048c03b80be919f00fc0fe48cd8a860ef245dc521092613d20d1c24f0306068c137826b016a0b6c028802f046e075a415c2c904ee0bdc43c80b511951fbe0f2864706b91aee12b88bb06b91ac61c3806c8d57054c30c46a98b061072353c48f0a991a9612b825500111a8e34f837904020dd41e0469f86ee0dcc1e0469b81de0b741494695849e0b7c349c57f05291a362bf87ee8cf708c411c86718ff6014407782928cdb095414d46698a960f02328c24104c11896120825e81eb03d400445dd8ab21772000c6250001177e31285de8093)) (q (ReplayFast.packedGroup 6 0x26f218ac78b04cb15e42c742198da623d43aa41fb91ea1d620e6c3f511c9069613f884a8347211c3ef88b283070014300804303f61fba0b4c1a5113d057e45082371035037e45c86fc80cf15e43e7403784aa07944f6803707fe27642a1829511c6019c2b082f313bd026e155874480cf079412a803707fe27642a1829513da27cc01b83ff000a180412a89ed02d227642a181e5052a0a6c09281fb028e151c04d80df039a08040c1806708d6068c4f084f705660cdc1d389df05921fec018815e834710e423f406780ce09920c1c03707fe276412a81e50a860a540fd818302d20a6c09281cd040213dc06f81650a8e026c0028601028e27b40d1836f06ba13ac10c83490992132c13286b113e20acc19b83a711a210044f9815f8dfa057c18a878a82bf1cbc3c187710dae1e242ac8199090e02ac0af43158eda1ddc2b5881d0d861af430a86810f52162420f810d00fe0c542d8877e862b1df4441872884cb0ffc41289a708d610e424042198686130c19a41cd87fe1fdc109805100ca01ac0c181a3869a0d1c26d833481bf00dc1ff89d90a8e09540f28543052a07ec04d829b024a05a40fe821902e21fdc33d805100ca01ac06f831509b60cd41a3818387720edc08640df84ca234420082888137079412a8975030622840e68170806f079412a803707fa12442a38543052a0a6c0fd81250136060c45082370432014204dc0050c02079412a803707fa12442a1829503f6051c2a3843902d2026c0d180de828f061c0ae8202813710e41fe82e105be15840a3810d01360b3c14441a384aa079414a829b024a11ac0d187f7042611fc03580508347079412a820103fa05941c440df87fa1a8a01bc16913da09540f280050c0200dc04d84030922151c2a18295053607ec09281a301be08040fe815d02ca27a44f9c2cf13bd27a620183890d4713942ae40df824a1fdc109805100ca037c072826711a1068e0fd81e51142068c11b882510e500de4f68037118607941498543000a18043f780ef13be21e435180fd05f900de0f280370cf61d1c4f689dc894f1e343c581a18ad620720b4c39907e227620aec50113d10136120887e806f07ec4f6825503ca00143008037034200e410081fd094e05940b484e513e60d74220815d06de0134036899713bd05763fd882507120a44084811f02b90e262a6883b071127ce2c084eb0a9a0e262648399066107ee0f280050c020954021803f06ba1fec41284970cda1604092883105d2086411081fb09e906860f280050c0209540c188a1119e010c1ae84970cda08644f9403783ca00143008389030622844678043006e0d740d0866d13e70494028438993da0e244f8c2c913bd27be15587468713001401c81e50abe0a2417987fb007e08041c4806c93db001430085790886237c2c949eb8a060d721c4c36f071127a6284835c93b300143008255092227641ae84970b0215324f3c2ab0e7d2796155874290e7084c43949e18dfa1dfc4e2c4cf0f09212612089c5109121ce33d82e88f5b0eec08183be89230794002860104aa27844398187092208644f2831906ba14043368203024a1eb24f2c491030e0eec25784410a020d72439c9e103ca001430089a910e60eec220810313c719b41ae487383ca0954002832106e60dc41ba8873040205a43fb8109052215324f0c1e5000a180446187ef052615e4220804301de0eec1b9820110f2277e3a389dd85561e2a4edc77f09a61d524ecc31108820eea0d5c16502d606ac467867093af0fe4204833093ab15cc447c58f06ee1642410c025111d112e1ac844a8c0303cc2c186a510410e4e084803f0c01021604283928d270b3c34949d3932e03f44e8c2cb052507a60f4866c8b3b1b2438f88f50e41083e2d0820f0b39273e09c8021018d27362a484f493971e6c3f9466d8b0219b24e4c58301e60a5a323c4f10c8d22fe0a8803b02191e4621a8590853b0ffc3c8416f849e0e643e58947017220d42c187c1081e0a740b788be913f095424a8183113d1ef61cc87bd12e204ac4d48003017525fe0be84870482155c0cc82630c32187434085bf0bae25fc24f4903899e240a4e2c6210d0d25062a989409207121c2ab81991106240c25c49b781e6042a354c0f30d51008e01189b68d1715f434545158c9a0e0a287c50f06b214523e2c5510f8925fe268897e936f0fb44e2441d8a621072345c35b0d15259e2ac8966801b024c00648bf8a8e26da0d1c27b03451fbe12a87ee85cf0b9c45f488987d2222232bc4cd0cad1cc615587308627123418949c78e2a237e28188de92fb13fc48c491392261c5245dc57b1175234e24988d2843b160410e46b1807e1ac2355c16b03650f76120808f0d56098a1d8c487071e0c9c1ee8305097225f41d849c5870204e41a085d38ba6031a186c1e70535057e380878302e60644120815f04c618640a98681110616bc24f849d011a0c324e1c5030b1d105e0cc84169383012c01789bf817e038a20bc4d1079104b6096841708d124c62288930937b0b24127826a927f1144227893e936b15d427f858e91f30b242bc89b48953123426088f906b213ac25449bb860613dc49348c185a2230402849b9849e069c16d826a936f0eec1de801500e600224dac24f108601dc136486385f20bec11989968117022c43148f3899a121c47949b38702) (ReplayFast.packedGroup 6 0x6fc0374163855600740bc817d053e1cd4191858105321e2a00ec551003a01fc0478089053e1cd415582a704e60c8c1ad85810f1603ac076c4430dd903ae38588df0b1d020e396872108861b72037c59b05dd007609d801d00de14cc12d86130b7a17a433c862b121623ac17782b90576166c2e581150a2a11e200ec533003a023406487bb04b501be1158227045204ec2a8854f0a5e03ac1af82ab05520a7c1768735043a03b4226845500de0df41b28361037a023c041816309421a1c3428679044106f61af821d0aa2153c298852f0a66096c30986110b821e7c1b384a102c70a643b787870ec61d5c197894680df04ec1148227045603ac15582a9053e0bb4076845506be1cd410e85510aa6153c2988533037a096c30986110bd2170433c879f1216030c064836708f616e405181c1083e18d42ed821904e602bc111816300de1e1c3b1872d0dde06b404e8008837b1cd42a8855300fe023c0418273083e11ec33e85c30b7201242e685db0c0e02bc0f081bb018d03b61af8735043a0d441a785510a9e14cc08a86730cfa19d433b86b90c2a1a042f885a304b6147c04780830d321a5c34e86350c6e17b430285bb065a03b40f085cf032606ec0de80a302c60df41a041638aa2153c10c81630533244c2c741638ede1e1c41c8756822b11dc1b1847881d708ac1138229027615442a785310a5e14cc15582a9053e0bb439a80eb04b6182c30986110d7217a42e086790f3e242c06180c90146070408a835302c62154496841f0532113422a85b90c6a0c3c24e84f7069a1dbc3c3875707ea188a1a6c5790b250a6629784790b460e0c274864e82c7058c22a810f08f210ac1c186430cdd058e14c85cb0cde19342158914822b23b423c85a30706147c301864c81d71cd42a8854f0a5e14cc03f808f010609cc20f832309ce23b423b86730cfa1ae42e185a301d6147c0dd86990d2e16d4302816281d7153c298852d018e23b423b86730cea1ae42d189250a3e103434b81150bda03aa191c32306871d8c4d686ee86471e743b0427384e60a462bc859084e71dbc4c88762844715e448985928443170c2a885530b720a642e580490b9a176c337864d0c0e02bc0638027037607841c1847b08f2113c21541e18a5e14cc1a885b302c707840b142198a5e26720fcc24f04dd07661828854839f114430741c5868e0b242af81cf05f106ae19383c482170104085416b82d606c20d1c0290b9216e20c1c17d038905c613e81d882d309e44d14147887a164206cc95f0ff6218a065c40507e60cc205ec0cb006d027e08b80c2806f079401b8695017a0d6418a852513de0b2406c4037817a0d6401b80050c0207940c1814704aa001c1c4867b0d26228410081fd06f213dc1b781730a4a036415987fb02a201b4086807f013e00c439586fd13c21dfc441860b0c221e8c3cf88b309461d7c182875281b307940c1867b03fa059405e820106de0de401b8005000e26941118671132e01b408680d9013d057e20b8754817b001430081e50306051c1ae87ef092e160415981690406080427a8173044a084c0af80bd0a561a543c2872b03461dfa05ec16903ca0014300835d0cda03bc05e834c82bf0794002860106ba19b4077818302be1bf20b4c169000a18041ae84f70306079433680ef02be1fbc15981470efe1d1c37e867b006a0b240fe89e10f0a1cac0b98487109212720b4c2ab062903360be877c81970c5415580350e8d02f60f280bd04aa12540d6817103f20eda05ec0cb03ca060c002860104aa06b401b8147006a0c5405e81a50ec205a437e821913c9032e0f28495035a060c100869b0d2a088205ec0cb019a09540f284950d3600dc0c180050c02001c1d2854d017a0b6c14880510216053404f40bd835a001c139826b01a602f2066c1e5000a18041bc810113c5032e0b480050c0207940c181470402032c1bc835d09d6095424a81ad006e0c5401a80cd0efe0ee43b040cd85561bda065c00503ca095424a81ad0306080434d8695006e001c084810d013e033416d829100a220ec49084c904fe09bc05b80cb06620d0c03640cd835a09cc066826a806b00dc0c181e5000a1804003867b006a06ac164882b0fde027c1bc810c835709540f28183000a00dc18a81690cf607f4191847f006a05cc10084f7000e12440d586f5131e0a14436809f0b7a043435987b08357124412a81e5030600143008147006e0c5433d81fd064611fc01a8173040213dc0d58693092a001c4c78799050a027c0868105083e0a4441d88ef080221b42ce87268923079401b867b06461d8404784910da511fe349847e89230a144c7432383ca09543498315064611fe2b5878c864700d401b8005000e07940c1867b0c020c542c28323021a027c415807f02d2051c10084f70e561dfc3b086fd0eee10944c444018cba1622191c379088d00d6002860103ca19ec0b48183028e00dc100832309ee0c540aa814f132e05444d380350596230c2b4840088d7023c21283e90b121adc35986150cb21fca200c77f0ec21bf43bb86d3125e23d43b681cd0ea9088600384db09861314275832f0a5208842af827304fe02f21dcc9210992136c1988755034a23d436943b783ca060c100867b071327bc18a434d83ca060c10080050c020d743f788bb10e50c560028601062a237c3c5434784f2))) (q (q (ReplayFast.packedGroup 6 0x1d9a20bc7690aaa1df2206c5570819104e39485590ed50f161e2876e881b155439143c58aaa1e1a1b2c3990f7a0f521a8c97113210bce4c583d0806b00d413e828305e60fbc1e2835106ca0fbc4ea8591081a1c743838557055a1d1436f84dd086a15741ae85210b4e234a206c59113aa0a9c15487030db6155c21a871306ba137429088d30b4e15721b2c401054e0d92200c7030ab21c321f7c5730afe0d3a1e2c035050606f44ef409b81361e1a1dcc35f05560d920dec1bd07250ede38e85570e890e7e36e85570dd50e4e37682a90e8d0e261b182a906cb1c742ac873e868710d446f42f3806a0a0c00e874b065a0a6615382a9053e1c643788735051315e40dec5910363223c2c78191886a27aa01ac299006a04663c580cd855e1c5201cc719055e1e3a01ac299006a1cd4152878a806b00d42bf8310806b03041a182890532007406681b1059e0bcc178878f0e5e0ac43fd85570ab21bc401f87890ee200d4473803903220a3c084810506ee004c08c4039801200e4078806d06da04220d8c0cd01820d0c1448299062206c415886ed01820a244a285ab0b52230c00481bd03c6265c457887908ca0b2e39585590ed906f602183570a5a0a4c33d81fd04020de40c889d301de1e640b984f7132e119c29183c30e56155c3ba846b037906c62d585330e5a1bfc1af8557104611943c3877910f2267c47382fd00a21d5c4cb805f0dde02242f585e302a6096c44181730f0214241024191808607f41bc801302190336060834305120a6400e8353059e0b3416582f305e21c043c7872f056201442ab85590de200fc3c48771006a239c0d8875903220d74079839f0212107c219842f0eca0334111878302e61234467828d0a990646380849303ce07f410084eb0a02130c3c181910ab623d400b80130eca04141cc87ac86a70c442d583530836118420984630526078c1af82b106c6265c1c943638dba1564372435f8e5a15643b743538b520d4c158835f0dba0d742ab85210dd50d7e35d88c300120d7402081e7116e19ec10043538e5a0d742ab85210f0d0d4638b8749055e1c1a1a7c7350e62243a1a1c29904f2277a196c7b90f1d0a6600e82990e721644447858f083e0cb41a18735104e0a8415185570ab21c4c37986db0e1a1f3c21a88e70e160d7438484ff0e22088a1a1c32d003a030414c82890e72163c447859106860b3c45b83228687007439c8591083e1c0438c872f02f20ab42ab85590de21e243b8806711ce1d941118758865b0074060829905121ce42c7888f0b221f9c2818311065a1cd41ae82a3085a10c434584350db21b8c36e86e70dd2256447a86e511ce1b82196c2cf0647104c1ae4311803a1e32176c8b106b90a662c2801d04f20afc15382a9053e0a6439a881f028f1644447858f028e10b41ae85030db50afe3a5857313aa16442c782bf06ba140c27887070d2a0b761508734857f104c21a82df0dbe0a7615187348533161400e82a7053e1cd440f82990e321644447858f05be1a54209883e853300742c2829f0e6a207c154882905760b7c16e86f10ef6014401f82990eca0fa42c8808f003a1bc42988533083e0a7421a892d06ba197c426861510ad0a66378844305310aee14f8735049e161440f88c30b0a0a9c154829f0e6a207c14a829911620a7415c88a30b521c6215cc8bd06b90a764ea84450de10a662c2881f0b2109ce1dd80150779099e3cf849a803b154c395854f0f0a25dc00e86fc80df0fac03742238a66023c065853107d624b2037c1d9060a223200ec06f003a15442a987470e561db413c87da82df0e7c354406f803a1d1c2a785530aa201ba066c17d0a6214cc04788f504b61d5c3a886130b820afa065c7b704b501be3c2806f0e5609e43e680838efe03343aa406f89b6239c4828722803b0aac3c580830a9e1e1403785970aa20074065822312da1f8c3bf854f019a05ba114c5790e69088e2a8876c8197032c0dfc3f30eed01be00e85310a660c0c0df83d904460fcc1f883f50eba1d44047806f10a9088e2a8859701971d9c06583fd080a1d6c3a788f50ed2088626a84a8837f15443b681bf074e239c3f1831d100e08762bc8219853e1cd20dfc01d0eee239c3f181bf0ec10786437849e837f1f4c1f74083803a154404180b907b2107c00e85510a9e14c429981bf0eea1d9c1f883f50eba1d44047892d00df23d432f82a70ee61854387848d00dd06fe1f9843d05521b9205cc77907e61dba041c0830f1610dc21e854f017205be2ae878502c7136c3aa40b981721f8c3bf80cd91ea1d8205cc2a90dd5020e00e877680df135412d85070f65007600e83e90ec20aac00e83e907da0f6423685510aa6153c2cb806f055202e404183990ede110c37240b986b610c41a1408381060334221876f0f0e02e43ab40cd81061bac37286e101730cbc05c406f8a9e154c236801d07b20fb415580c1019a0eec1de806f002a1c7c3a98757053e1cd412785790a9a123419083730b2503362a883990ed901be2a8854f0b2e0a741dd83bd06060c4403f829f0e6a0874037876d10060cbc478898704ce05ba037c52f0a6603343c3877d04b618443cf88930941007600e817d02f201bc0b141bd8ed626443af4163853e1cd415582230f1501be00e813b0a62107c1548163011e24b432f86590c5a170c33b80c908ee) (ReplayFast.packedGroup 6 0xd0440b8489091610821a0c3050d021e6c45a8794867304cc23b42ab87f20aac1c9431985521bc2176c2a90dd90aae155874685770e3c35e86c10f3617bc19c42ab84320a9c15584030f161c542bc824f017a20c4173803f029a22740828435088a03c41d282bb06b90b9e04a8318857f043400c844506390aee2ba8968806b001c01a407d81e201f211dc0910d1d08562858204842317541a041af835208ea0d2c1a90476077204dc1570292014200ec09b003a06bc1ac83f90921007600e81af05da0d3c13c821105ce069410a41af85760a1442f82bf05760d4c1ac82cb080e0a1416a835f0a8a15f40d7826b009612f423385ac86b320b415d43538f6a0aea15fc01d057e0d4c1fc86d286a700741738560857f0afc3b642e7850a09e4173434f8d92155c368434389fe0d7204dc74701360fbc15582a9054e1e2c192c58f0b221bb41a1871483231b640c886f28633026400443118d4e00e2176c6cf0aaa1b42172c2e507b60f9c3a742e58eb60f843a641af85ca06ba018c031029a039204dc09b0f1a154c39542e78dae154c36442df89ba138c199428983260c94263409b81360b9c42c82ba81370a24173809b05bd069642f822281370cb41a7854f0aa2093c04d81a513ce1dba0d2c3f9016e06942b284bf11310b7e00e82de85cf0a2400e827f05bd0a26144856105760fe43b6855105330a643a54289803a09fc36682a9054e0a7c36286c705121b2a16fc80d0d990afe2a8878c8577007436942238a5a153c2a8876a842b1b5c2a786d0838f1d8c1528732837b0aac3b141238352048c126415b92e20efa05cc38308e900e618c835c806b06b43ea401d803a00d42b080b90072056c0de81c711021d043ba855704221c920e3c0350ac2007401c815b037a10ac05c84c3038e10320adc0350abe13743e684db02b6169a0fdc78111ea1d8a0e3c2d5125611f432285ac82b700d401c806f90b61dda01cc1c708da02e401a801d00de00e40ad81fb08da056c3a382110a2a0a94158873501b20e7a0fdc01d006a02e401c81fb042200d405c801d007207ec28a82a50e6a0b3c17d82f900d215fc2d48215047a149c1ac835284230b5449582f900d20d7c2a2826b042223020fdc3b7069e0fbc12782df0d2a09ac2d4821b0d55056e26183c5054a0ac439a84a90afe0b3c2d585a905f20bec10a81450a4e0d6c23340398e961e3c3c480390562155c378872f12e62422037c01d0172071c15d81fb0e72163c27b8591111e11b401a855f099614c4297815b04460afc173868b08921fc4283806f08250b9e3c487830eca195c3418500857f088c19b803509ca157a111c01d0e72164420f888f0b1e00d44bc87e709fe088c345835c85770afc1db4223803a1c043b2871902f2088a0fdc0b9006a158400e80c107e207ec26184a905461cd447c840c82b7007439c8591111e071c23680b9006a157c0ad82bb05ce138c39d87590ea61a2c2ab84490fe21c7a173c01d0e72164420f80350ac20f642af82e707ea1392173c5310a66148420b842f011e0ebc0be80ca85771ce42c8888f0b1e16142af84df09fe16f43ac87530542155c39a871f049e0b7c176415b806a15841ff815a838f00d42af84db0f9a13742d380350abe132c05c84dd0f9a11b415d856107e2071c1d380c106220b9c15282b1055e1cd42bf8389077210041b182cf05f60d4c2d5814506ae119a1c4c2a50e6a15fc2af852b06bf19143fe42e78e920d7c16a892b0c8a0b9c4bd41c7803a030439c858f111e16440fd84f708620e241e781c70db20d7415685030de5071e2978533004e05f424e86870c2a17d412d81c70112089436f89a106c50f3e3a184970dd223e414e43898de20d7415685030e310aee01a81630abd056e00e875901721cec01a856101820fc425082d512560be4173806902b607ec3ab82a5055e1cd4384857f106107ee39c87ce837b1dec3c483f30a4902e60fd82eb006a15842af801d055606f43c780b907860f142ce83b883f700d42b0846d0abe07ec27180c10992102c188838905d60aac14f83ef0e6a06f428a824f05be0f3a0dec1bd05d60c441f784c9006a07ec4bc83890ac20f6400e85310b1e164427b841f057624b432d879f0f0a195c3bf42bb853e1cd4153850705761c2a0dec2eb06220fbc15382ab006a157c0fd84e30eae06f438442bb85be0aea264c035071215841f8849083f70e2401a855f0ae613941c4857303f600d42b083d90abe132c298853307ea0ffc290842f082e023c155817d04b6184c30885c10f3e0ebc20f84c883f700d42b0801d0e021e243c185550ee21f6c1fa81fb0ec915ce18882ab0f1615cc15387e70e2916f63ab87e70e110e2601a855f09ba1f3426d85a70b7a00d42b0831105d60fc41f783b90f9e0e222dec0350abe167418845a781061bf22cec2eb053e0fbc39a824f05be09ac25e85a88b3713743c240c7822e031a296c5250f1114ae2c282ab055e0d3c1f7873d0e0e093c16f86951052232c14b826b0d5601dc25d894e8a4b15543b845218ebe15543ad45158f0e155c39645078e42155c3af450187d60762264c52f082e05f424e84f7100a0f12209c77d0aae1c9a206c40d0825130e39f85550e8912a637285550dd5128638f85590e9d125e39385590ed112463c2847f8aaa1db2217c6fb0aaa1be2215c7750aaa)) (q (ReplayFast.packedGroup 6 0x115419c40db85de11ec105823e80bb04f4177805d08f500b6049880e8033062401680410032077406d8143063a08bc4294031829a00c404a89c081670a1c1d080b30ac60b7c1ea40bf850e261401680990082047407280e10032053405f80510ffe08bc10a831c80a7014c3bb412587c21344193892280a71d1c4ee80530432045603382ec81a70a54069829a821f147c1aa869d06fe16ea029c0530e8d03de0e7865080a71bf4154805281a7049407b40538dda014c4ee407d84ae0e8a029c76100a60b6c10c8451043a00dc3b68579056e0a9c226807d06321dfc0698337021e1e140b1832f0e2a0f4405e85471265043e0be8241033222cc26784870c3218740a986810bae220c09b83a90a81034e3aa817d07ce0c1426980d30c321a041a088090945034e269830507ce0adc069845108aa25043128197069e18a431f86750d7a084408740d384821134258819911660ccc30c861d07a2175c1c684cf090e04dc2a040538432014c16d409186620012029c21d006e014c04880d307b61db2069c579056e072c05e811f01be1dfc3b6800902660cdc06981150ce61e143d186610d72058c31283590512168a099c76d0efe0adc4ed81650ea9047e2bc809504ae03c44a2829b03ce078c08f8105020e010c4ab410b886a095c078830d06b9014e15b82a70af201f4190810b07ce1c5405e875501be00243bf813300a5042e03e8321078615e415b81cb017a0ad43aa80df00121dfc08a80538132014c3c240d38af2034c20f85930216142c28180f306b9034e020809908ee04bc0868445086a0afc1ae405391e2014c06980410af204340828445086a20d4077835d0a06079c249820109ea21cc28b82950b461f1c11542b5856e0cdc4ed877f060a0d3c31486190c7e19d435e88b3128218942d085a3032e15b42b782b5021d0c6618c87148643072c18cc0bd00120ba62bc8911086a1114020818f109a0d7216dc0370e550afe281826484c30664464423f80ba08b60248609045907463f68017069105fe0bf81d0845708fc2a583d304c10846238846f05de08ac0dd8210856b108c1aa4133899e22cc243861902a61a0444183ab093d045615b8199099e22cc24386190c3a187c3d1861b0f361a042eb86790c4e1afc2d8849f097212dc08a84e9061224fa029c623100620d42a5805282170264085405980b211ea03ec09500f904562d085a30a6e15b42b7851d022a04cc15a423b833221ea10ec403043908860088320843b1ddc37e80370e8e08744ee400589aa001210ec72b13ae10241fc87610eda08741ec82210eaa276c15b83d902ca1dfa110c2a70b0a08842de82b70475016e23b805b08e901f612b80b300f9043e4d9810f0baa0cfc19e81bb06fa0bbc4b584730b41047e08f82e8856b04f42dd896b0c9611d41b083ac8557163c2c884f7083e254c4cc426993d61c22133c451084a0aec0d04165860a0e3c22885910b1e107c27b82bb075a207432d853504cd00162468933098a00140b288d8847711443488784812315e43f3809083bb010415f41d18616127a03ec3a100f904b64d48017077d033e0f186aa812320542bc8591111e163c21a8342806f09fc01b856080a704b414b40378f1a1ddc201840907f200dc13d82ab07b2014c067880103a21d1439f873b0e7a1144173832701221b7a0e8c40307b2074417381dc83f30254004405380a61d1a0eec761036311441c7823b0dd9014e155878500a6100c01b81d10ec21144051840904f60f642d286670cca175c35f82b50e6a093c0d8826b0326157c26584e10efe121c25c83270ea906c605a827b07b2028c22885a50cca1afc15a873513720144331868101ae102415982690362077411b81cb854e1c520d8c81d0a6a15a426584e10efe129c3aa83050f7e126a029c0530e8d0246048895c80a700dc0d881cb04f6094c13682b308060f640e8876108a2014c37641d187f21db20e5c27b04a609bc0d3814301ba07442af41b1806e09ec4008009005a06c410c41b385521b8a0d8c03704f60374400824f03f209b43fa87f700be00242018409036200640ef84e1063a0dc41b98205069a1c5a0d8c1cb0abd050e0d8814300a106c6017814d01b904de29a8599096d014e21381370fc214dc11d40378e8e1ddc4ee82ab00a609fc1fc840908061dc43ac876504320c6401b82a70e3100de39c80eb05b6093c41780510e021e24268832707b200dc01f81b304de028c05880cf114a22743318435088a0d3c1ae878312962132029c05305d904fe201875a81d7093c14a826b042e1aaa029c2ab053e0a9c39a8053080615e43858831006e0b9c07584351139014e14f8735054e0aac1fc8053074e093c2bc882f07b21c4c3b5827f081200dc4148451071e1d4c0d9805104de028c05880cf0b4a2274331841f086a11143cd83a506ba0eb42a68305091e1df2029c2ab07f20a7c39a82a70af209fc09f8715071e114412783d9006e20a441881b300a609ac13787c50566028c067851d0b4a227433186610cca107c3cd86730d7e11d423b83ad103a0d84099896a827f093c13f85790e1a00dc4148831036609bc06781b11139016e02d813e822b0bbc08a8479045615c21c4c2a70e190e0e228876e86c7109c04888ac86bf18e42fd435988a225ba1a9c5b91202089c177434f860a1a043cd817d093e) (ReplayFast.packedGroup 6 0x12c42934225898a1e12110c4bb0f0908762498784843312343c2421789620cd210ac4b1066508463e687848417009c462419f86560d7c0cf4139827211ea0afc6d30dfa1db40af872a83c300cc05b81e10ff2026a103c2c9049e0a5206ac09b01aa1fe20f0c3f7114d01b618082fb04721fea007c00f00d9077609384668097012c03289be83b30c0417d82d3115106c60d88108809b123426c40498156023c120801d0caa197c3d186610c2a170c0268263114a096c06280c3013e08344c6800b00aa171402483270bf604720abc30105f2055c3fd41cf8f4a1d82056c26304be045c05641b98f4216c208ec1b90239046e243830509a6078442240e788a6039c1e586650235072e1e683308383220c308879f0b7e134c0be84871206211419d849e837b15fc14a814d0b5106ee22883ca83671fec32341b1932e078c4e841a587e20cc20c8c3f112d906262c080d281f315e42bb80f882230e741cd80f8818f04440634165886626da00fc307003e05920c0c9dd05521bb400087390b2210d41538177938e163a099c0ab026505c6384850b04d105be12082430e3505ae4be877e82cb174c19f4163900e1414405414d89e6086c2934147824e106c233409f8222027a08ac41b0fb902be22685dc80b7160402d40858b020c3202cc37500b1011e05583e308a2073c43f804712cd016e278829a8003277410c8115003a016c2cb82eb000202bc0d94077849e09b403b80848287005c004413d877612942a6410b8aae042a09dc3db06c504962aa8124826f09d40d24133803a1f62085c4cf04c103de2ac823a806b094401a40eb86ee064206dc4d112fd01762aa805c81af00741ee40cf89aa258a064c01d0c4902fe1ba82208173085c0b540b38aee271a02dc05b13ba0a7c11482a9054e051a057c43d05210216127826b01d60a4c2c080cf03d5017626683b080b7165c1d382eb00010166008831e80a70fd42b040478f8620ca022c8a511fe0312018c5910af21c12016c4e30bcd006e04783e9084a038433a813900b2183200cc5bb11da194c05c40018e8e27743b0877700020adc159829f0e6a0aa415386ed0e561c542bc80f7049e0a5c07982b880030aa437682a7003204ec14f873507d2023c0e5810b0efe000436186bd0d8218b430a85c30c4219e41778867019220dc00d872b0482097c016886c80371a04085877f04ba006c0b9813701bd006e340879b07d2023c070825b083e14f4022834d0382236a000c13b07d2023c00d80010c52178c06b40018036011c09d829f0e6a0a9c0e5810b0efe0fa4047879b0d0204cc1c8817304b2037c0be8177030204dc39587d9014a16d400085b30bf200c431380bf027900c6023813b07d220dc06485e10bca02fc33b864b00b9006e09d81cb054e0fa404780b30c5218642f182ef10ce032400d872b0482029c12f8207015d006e09d83e9011e178c064801b10ce028c31482ef044a19d414f87350af2042c3bf824f006205cc06f817d026e09f4342826d03be170441884e300b6233c3d78755083e0a3c46f841d0a0100c612e813b07d219d404785e30192219c31482ef053e1cd4085877f0062021432f861504b614e412388330b3e115402980da810b04ec14f87350af21bf4127825d07d2023c2f180c910ce19d4314810b0efe016c022841f04b60d3430888df0f3e03cc09b81f5053500c609d82ef044e0704018841f08460d3427b80850c221e7c24e8535091223b42d04085811e096c2d78084816704ec14f8735054e072c085877f07d2023c3cd868102660e440b9825901be05dc0c081370e561f6405288850b6a0004059813d8c92192c18483b2826f15e4085877f04fa20c401f8237040a047c27b88df0f0a10d4079865702121d5403184e303bd042e2bc80f70632042c488413382a6038412d841f0a7220cc1a6881d089a237c0b7876c823f13740d481708033006436940f7888a142c2c940e182a6272a02dc13b125a038429b805a81af20dc06440bf8ada1e8c35c825f0b3e14640cf40b38ada0adc28d859f0d8618b4310889b05dd02be0dd822c810b20cc22a805280b7036c2cf402d805a0584103888480a7014c40e859f015e082c2e84053884615b44b5864b0416177c2f985a2808b14fc122824703b2215418585b30b8e176401580450be6265201bc62f061d00c61f4808f0276038423b835308a2176c018865f010a1fcc05786130bd221a2018c6150b8616bc057886880330064196829900331ddc029887700621cf400c81bc8063014c00c8031006e1c7402d82870ac1016e1208749084a15ac06083d907f210244eb873f0e7611441c78267057626c4107853b058a145c02d86730cc21a841ac848509661d1426e84c08063277400cc7610e8e014c143803700320f644c182a907ce0f6c14380310dc21ffc372403187ce02cc1ec828705ca0cd401840b3850e1ffc3aa401985520b6c0298037003202cc06b80bf0431035e0d886e4817f014c01b80be806300cc271888b06960dac018838a817f0a9c2c28715062a047c05f40b38432014c01b86ed039602cc2c28315017f00240c480be8033086406b82a70dda0adc07b80a30812161400c871481af0fe420486e50712161418a811f02660b9c00480d501ae062417481dc8267161400cc315023e0b9c00482e9003104760b0819e81c3)))) (q (q (q (ReplayFast.packedGroup 6 0x43a341a782960b420d2c7df034904c62bb85751231013e02788d4800f08a400340e78262039a0d2c4d10415011e2ac804681770a0405d41a38aaa06aa0d0c5510375064613c82fe831309dc0f0418384ea07620bfc46d089105a6236844682cf11b4205416588da11a20acc4810eed05562418776829705643bb414982961dda099c4570eed049e216877682370e143bb4119870e1dda08bc45d0eed045622f87768227116c3bb410f88761dda085c4390eed03e621e877681ef10dc3bb40f5880e1dda06fc3fd0eed036e0aa877681af0fec3bb40d38a0a0982068c23b044901360c5804c819b10143bb40bd850e06942ae406981f201440348108813f027c48d4007847609a400382b88177026c0d380d10ff102e633d887903e203bc0d840ad845e1f0400840a784ea0712049c409056900861538020810f0a0c13e407b850625e2033c7db00b70a0c02bc1810e8d00a614180a300ae00a4201876d0da602ac39587f10dda204414e405785061582014c3f113260b7c3e54017854a005c39a40258932037c37e82a7004a23d401040258dfa0a9c243849901be009443681c10c1618443d185bf0f3e05fc02d40258dfa0a9c24c80df010e00a40cc84870482007406d83050236127c012867f0d0e1e8c34485f5116603dc423811704121744056402981261bf40cc82a7090e090424c80df003a019c2df879f0bae211c0c1805b0b62127c1d4810b03de015c30c84e906d2150401485870b8e18cc27e406781261bf415384870482126406f801d0c3a016c2fe85ff0d0216c41d484f70d4215a42c3858f0f15016e0cc8241003a098c4598117108e060c1048057034500860cc84870482007404780d710da240c0e180ab014e182c30883290d1216fc31d899b030600842dd403b80da055c0a48878800702e439a803b0005004600381e5017a034a001c74700061e2c0088009002f0ac415786ed017a1c52008c6a50022001c1ce80170f160e9c02d82b3059205a4395806706ba144c2c1829b03ee01ec219816480f706c40b24067873a0ddc1b9869f03220eec03f80970eda0f641fe86ed026604d43bb405b873a0a5c2c1835d0d3e025c0b2403b8e6a02e4001801102cd005e00480f500ea0452008c35b00ce1a9402d84ef09da004403d854c802313c427786a506b61e2c00480d3017a0332001c747024e00ec1ad84ef040e043c14d82930a960b34089878b03720acc3958003074e1d1c0b480c1017604643bb83fd10b60efc178831b002e00440fe850e82331e342a9846d08d2011c44a876c822700ec1ad8066821f1d1c093803b06b6043c033c9c700ce0ab4376410f8f16043c18d80170022143c0fe867b02c9043e27b84ef040e1cac3c581b90f1a15ac27380030232062420f84390eee162435686b50cc21ae433c81a10a961eb43c685530f1615ac1ec811307e20ffc201876d0eaa1b4c05584a708a206ec49a82c3078e11d41938395021d06863c584ed09de191c15981a1129e1db20c4c669117e06ca08cc35b0312152c33483bf07fa112a01dc1270e8e059c01d81190f1606e604e816585621bb20a3c37702c9046614981470232152c334869f02cb10541ae4119852a150c08c403b8ff60484376809d007622fc0b2837706b905a60e786d2824f13c409381678f3a0a42093c4f10e8e049c0b383771355059e04e84f1028e1e2c45f86690ff627241ae837b021a265c0f180cc828f0c6c1b9850c824f1bb4090c2b10f1502e605c873482331a7c1ae850d11621f2208ac69f06b902e63a382cf02d202e416788b70afe16ac2d482e5022a15242a5825504ae002413983f107fe0ff40e581470526228c0a681f305f20a0c2ad8268822b0b3c45b82e50afe16a416d85ab0d1a1a4c0de841b06ba0dcc0c8811503d6077205cc747059e15fc2d585a9116e0b6c0fa835706de0dcc05c868d0d2606f4093821b00a2045428481f303d60be417e81dd050a0a0c03186d30dfa073404141158a1e228c0b382d281731d1c16788b705b605a408c825703ea15fc16785ab0ec21cac27b85090efe02e41498127022a21e417c82fd050a0a0c4cb86d30dfa0a7c04781b9110502e60fa850904ae0d5c167857f0b5216ac0a681f303d60be417e82850506048436980bb0dfa02e42338245010507d616788b705b615fc2d485ab0a1a144c1ae846108b2106c2318297052621e4352814d03ea0be411f82d3050a0c5c20542e586ee0c8a16dc81913aa0c8a0f5c1f303c60b6a0b4c7470d2a07ac0f9816885b71eac45741eb8d2a093c32381eb068d0b4e10c822b0959044e22a811308ed0afe1ff83be857702244a642b985e60f5215bc84501c217fa0a6c4b1029901360268784837b12c40de416382c61e1203bc4b100ed0ad643a8784823f047c3c242a992ca1e12048c0910f0900160028784835f06bc3c24035806a1e12091c1230f09088e2588222826f04dc3c242a7896227120e6c1cd0f090a7e4cf87848533231c3c2428990161e12067c0cf0f090a1e471878484fb25843c2426d92ee1e12134c9330f09099e41e878484c30c4c3c2425f89ae1e1212cc8fb0f0909464738784848f213c3c2424590721e1211fc7e30f0906b60d6878484770cbc3c242378a461e12117c4950f0906a60d48784845b12c4272422b89aa1e12114c4db0f0906d625881b4844f) (ReplayFast.packedGroup 6 0x5460a886ec829f053c3764095812a1bb204bc0970dd9010e02186ec83e3110437641ef888a1bb2079c0f30dd9040608086ec81df03bc37640ff81fe1bb2078c0f10dd905962cb816483db165c29441eb8b561e320f3c5a90f1907962d6878c822b04543c641e385c21e320f0c2e30f19075e16c878c83ab0b5c3c641d388c21e320e8c4650f19072611b878c838b0b3c3c641c385aa1e320ddc57d0f19068e2bd878c82d715fc3c6405f8852017a003c3f5000d056e2ac815a808b007402240ad84aa02b2024c3df0091008647a802082bf052c0d1402580460092089c02302bd020e04181a880fb160c03e40338b0200ca008c2550021043e2c6810f06b904361ae89c7038903d608f887c81230244201823e8067048c019407582261e32039c9c90dd901ae08686ec80bf0da41b086ae80531264014805f0dd901a6268875480c310d4376404f88661bb2025c7630dfe1dbc36a872d011e05e42ee895510d900b6000874700761bb4016878b055e00ba016c14f050a008c0d4849910c224a401682fb06021db4109804f071e022c030806b01ea0f6c02584090eaa276c18282ab0b160424086807500d1012e0328861050a250c039804a81eb03d407c8154805324a4014816a8253234414d8293025224e20cec2830339031615680c50dd9042e08586ec81b7036c376419d813606720dac2410e5506c6066855c804305f401041af84a21db205dc0bb0ed906a601186fc832b15d40ca41a382ba12aa062c1ed018906863e88714833b06ec38a404f83da013a056c0ad0e29004600887148337241c38a404d809a1c520cac9c30e2901b60368714810b021438a415d82ba1c520c9c8c30e29064648f8714831f21e438a418d86f21c520c5c82b0e29062645e8714807f00fc38a403d807a1c520a3c1f10e2904d611887148247079c38a40e98a061c52073c1ed0a210106020871481b3079438a409b846a1c52045c1ed04790206101871480f7080438a404380861c52038c5090e2901be285871480cf07fc38a405d840a1c5202dc18f0e2900be11c8714805b00a44e389288047015c00fc2eb003e008c369808b00761bb2011c01f004601ec3bf802f00b61e2c018802c80b70ac4011402f805e1cd400f802300b6070c3aa83eb060a0484047803110e20a42017c2a300471bb404d873500461e2c49480290542271a014c5770f21008e04d813e803f007c39a805b01b21bb43b082eb00060994090401f8ec2007c39580230fe21bb2011c0670eda016c4ba875504da0c9c23f802f0da60f94014806f004619ac2e182ba80470f2c0d0844d00b9007e3b080670eda00a402d825d0492048c16586ed00f601bc4ba855f0ac221dc043877f0eaa132c1ec86d3064e0f2409a8023033a066c00f80e70b6a03a4040839700e219ac3cb40e7857a039c2dc41238ec20a943c580c50f9e2384494408b81161b4a04dc05b01b1022e175805b01b2204c39a82a10fd102260918714807700ec02f877e80bb01743c6403b8e8e12640dc8285074e03ec15187350076026c090405f8562022c3c540318cbe18540c087470112022c3bf82ad054600c438a87350af209944e1814710861cac441886d0dfa05cc02d805e8117048c1568714805b022c09d87550eda00b4029825104f20094395418783c61c52071c1fd0e29005e00b800880e7038c03980e4830b0b4417c4183836208fa0adc38f015621fc1ef88dc8297061c38a413f854a1cd2022c0ab011e0f7c02241378aae24f2091c1310fcd047e0c5871481ab154c1628917032a092a048c981042209fc04840a9864e068c1e5839501521f5a062c76108860a4439a82a10e2902ee1f48049111102de1158288816b1f6c1f8839904f2056a058c9c70b29029e1b581548143037c4a1409b852209941bb814a80bb0b542d585ad0a8a15ec113821f04d500ce10e84f4805f00cc01787548067029c062827b0066062427189750fca102410b81d0805f09ec02e80b70ff200bc04d80ba80bb017405880a7014206340c280088143017405a80a101aa031445481910446100c1ec80a3014e05cc08f877f0ec20c9c45289af11e5047e05080f5014e05cc062813f0ed20c1424384cd093e1a142e088650fe21b92050c27b0ac1017613d87f9013600bc07183d9005e100c02e80f4805f029c13d81c9005e0b44138405d8ff2026c13d80dd014e004c3fc809b023e09ec40081f90142064c02e8760814309bc12980a0823f06440e9890480bb01fc13d8801018a047c3b8805d13021e0a08fc0c5014e004c0fc86ed084e088c03f876d064e11444ad40bb87f2038a053c183014e02ea00ac015049903160d7811f035e09ec062802f03aa048c13340c58b3604da05cc6ed0e2a02e439a40a78466026a049c0c301260312046c275035226f2031c17b011a21b202fc06d0af208d405388970ff6017c03181fd03ae077c420828d036a08842a641dd819a0ad2065c3e9084a023c23585390196221a0ecc01d1121073639c858e839706fc1e841b18362033400241c5821e16320e1c4e3019a15920a5c51106b605fa0a4c149029601420d2c1a5116506f60938590837701b417c814b0ff506c606681bf06610506435886c812701540a040918126091c04841318af21cd409885950aee15d40d841b9850a06ce07a856083630a8c3c986ec8357)) (q (ReplayFast.packedGroup 6 0x6c065873501c2008427c86190cea1af400c820f08a2113c3b686410ae211ec097803b0e5609e412782c9032100ee48b819701910096015800100761b4c01583a700021d1c0a78285005a004c2c282a50e6a03640c5800f8ff6003c04c8095002d0086009802b0ad61dfc27d8309124d004e009807f0ec1004e01580010e8e06e401580010e8e00b405380fd0e5600ac03f80010e8e00b405380210026107c3bf86d301060094056401381b601b405782f10ff600fc0fb818500d60a3c00980e2815f036c0578146804304fc01040af8236063a010c02d005600043a380a7004203cc07c80c301661642010c6d3005a00ac0008747011e029c06d877f04ba02c437e88f511060084305866101721d5c07d80cd04a2107c0ac80af0edd02e607c80c303ba16442bb81708163026c2db40ad820606ba053c2b1005600043a3802d053a029c01e872d052215e40ca81270219029e3bf86d3005a0a7405388f500421e2c148857904ca077409380e901b9029e01580010e8e00b4053819d0dfe271c0938290814f00ac0008747005a067413286fe80ff00ac03f81aa8023150c1cd801080ff00b4058807f01ae039408580db02aa046409f828b0ff602e417e403d84f200f203fc02d01ca03f4058813f0e561d5407280db005a042c0d4877f01ce037c03f809d012e029c0e080090a8602b2073c0db0216037c06840e5856202c601680b10f15020605f8080814f0eec053893a816303dc4a880b081a323340ab806b020e01040788008802b252400a896c818b104404fc12b07a100661f484250ad6006c07085e30cea1af404f801880cb0a640ad80d1043e07b2016c2ad005900d60888746805b0abc0d481b7005600043a3878b00ca1cac01682790ec21e9c0b28943120a1f6c07685430aea0ffc2ca80e7045a1a7c01a808b813a025c004402d874e0194395802b00021d1c3c58279005a1b4c041805311f20b72016c27900561dfc0a782fb060200b416840658f16022c03280f905220b72045c78b074e0312032c76104ba00ac00087470f1606a40db877f031a0b742bc8265052205a427880650da625640a14065850a217c094808a806f06ec0e981ea805700ac15880ea805f03fc149402b82ee015c0c981a902ee015c07280370efe068439a816b038a09e4395802b028a054417a805100ca0634087402b838a05ac0f582fd005e063c01580ef03a21a943b6804112b2041404e876083430a94075419383260bec0a2818f05f1064e0eb818f0325013e027835c81cb1b4c0d380e480cb07140a2815100c903ae07581a10f1504de1ff8487073204dc15f867f11ed06860bb8739034103ae075878a81f71bfc36a872d0042040c0e440eb81d6015c0bb8739006e0734037859101f6103c0f581c5053906360c6876081d705dc02b80370efe03ac0de876301e6066c36a88f5004225643ab81c984a21dba0dec73902ee0c92072c17701c903ae02b817701d606f437f40eb8e7203ac0dec09b0506064a0a9c16b02a5069e02b82eb02231e94088419385f20c040a881d482ef024c39c805702ee054c16e40eb8b1e03ac2c8418d804a1caa0c2c1f7121a01aa0bbc58f111e13ac073416984ca223c0734149832a0d7201bc03702920ab439c81bd02ed052639c80f90b2100de0118036828f036c17e40378f160ac401b4143835e020a01dc03b0da504760b5811c822300ec3b0410f8392079a01bc03701270abc3c540378126015c06d810b01be00dc0ac8155022a063c088814881e703f4396409380ae024c07e872a812703cc02b80db05d61dfc00e80370e6a043c37f8763004207ec04787571106094430586130ede1e8c2f480ab07be24744288092821f015c06d8037027d04060d18226808b09dc02240f38da603960cd8056806f05ac0c2402b806e00ac02840dd82e2043a032c0f300a1003e01f800f020a019407280dd07f2234207ec279008903ce0b58193030e00ac1498257020203fc07e86690286038a007c03f00d6041407980f102d2063400781a681b3053c17b818f01de0a4c06c8147020a026404a8008834f0364004419b829e0a1418082fb03ae063a08dc0ef03e9044608581f702360464088893a830b07140f582fd022a063a0adc4ed09d60a620abc2550395054e0e281e68207023c081414983aa0bf208ec1c503d5040e02488fc81170a140a7815705f6084c045806501ba026404a810303d20022061c0f90b2900f60cd81a7007901560f8804300d501160cd814502a2063c0c2403d85f20bec09a8148806f05ac0f08036805705ac0f1802a806f03bc14b400f807a0ddc1b6800f00b900ae0c38294801702ac0ec861f0bd218643cd815304821d5c3c0861710da030c0b9800b00aa076c01587630b8e0e3c42a8367006d0036047838f0156056c45280450cd6003430a8621061e21b41318631041a17dc08e408d8486090439b808d0e5907560eb81d500a107e60e181ea82db08bc0b641ef83de16520fbc03f021107d60848147052507ce19383e5067d072e06c801101e60a6a03ac39900e905fe10a836482cb03b42c8412b87aa04ac0b2408581e2021203ac075039503ee07d817e820b0414376410982121bb2083c1070dd903e607c86ec828b0514376403f807e1bb2020c0410dd9040e08186ec81330264376409d813a1bb207ec0fd0dd9) (ReplayFast.packedGroup 5 0xc0008007003e0abc1c1804a800f013419b80570506014c369804f00ae0a0c2b183d9036e0074035808f055e1cb43b7808d1262040c024886b000e1fac161842304b605840cf800c809b000c3b0400180ae013c03580410032006c39a8001003e1b4c152804c8003013c03582830002026c04a8563068a077a00dc6a500d6006c042807d06b9006e027806b0036160c04580088037055c00440198032016c00d4065849e0b240394033800601ac041803280bb01b4037807100b31644030835c8083005c020401f803e01ac114806480ab016402e403187aa01e415c401f80d608a411d82a900a9000e02b800300de013c035801f00ce157405e82a904d20894018816c8007015c0018067809e2412001c0930005013639682c10edd000e026878b03020a94001404d809e01ac028804d017a0aa2016c18f00cd002e0d1802c800f001c005400d800e0032000c0f5000100a6014800080b7016c0004095823e0002044c08900010136026800081230574000408b82be0002041c14b0001020605b800080ff060c000407b81220002038c9b5000101be098800080db034c0004005800a0002035c2190001018e0b1800080ab097c000405184b20002027c22b0001011e169800080830984000403f8622000201cc13d000100ce46b800080630ed4000402d80720002015c0cf000100964be800080432174000401b895a000200cc3170001005e0388000802712bc000401189be0002003c499000300043b0802d002204840034011802225440a44011805a01bc21f8594800f00ac0d58007005a006a003c78b000e00640d48011054a1cd41758021036e030401680030592093c0178279032201da008c0010ec2001c152873505d6000c01682c9031200bc1a38011035a022a003c1a90f160084003872b054a1cd400b802d0efe05f400c82a505d6000c01781990482133c060801100261db41f8813702fd004e01681230b02004c0158047004a0acc28b89cd0529001e00c8021005a0bac39582a50e6a000c0178007002f027404b8016800f001c008402f828a05440c787fb00a2061c017807a802300b40088055009d001e0db80c1005a087409180330a2e00943b683f10732001c1df812d01010096009802b0ad61dfc1f18047015624d436186150b86188403185af139e0352008c02d01a2041c03583ff01e2010405f800900220f02010c0010ec1006636981cf0003006401583a70002004c016877f0e8e1e2c00d80350da6020c018813b0eda0fd412889430319006e0ca83250aee271c0f7835c803300ac0008013005a1dfc2b5842503521d1c00e817d004a0a941f4808f11ea))) (q (q (ReplayFast.packedGroup 4 0x7439581b503320adc30b817b02ea02942d98885122e1474474803a801323ac49b8008801b005400682ad000d0056044800c802300041648076801b00040028215001a09e400882eb03521b4c3aa876d00d20004193845107da06a4013825d003a1e2c25a856b0a3a146400a85e10c7a20840f9805f0152199435f881d018e0a94163401580020c9c22886610d121ae409283cb11562072008c94707320fc44c9809f018a106400a8038801b0004002821502260e641f880c506a1000e001800080130e0409c400580520012003c06f0b22163c0308024800b00442b3801103621e2c008855d07fe008448287610da602ec39540038386051c09a818f022a07e408081e48003000404482ad0002013c0378063000600140158058800b000404482ad00b900060908001009e241402b40018006015c03d8001010e01fa000c0570002001c3c5804f0aba000c0b38087000a0f3408e813e800f015c0438251000e0134157872d0daa1bfc3b7808f02f20502003c251009e01ac020801900361cd40b78007054a1cb436a876f011e012443587eb04b60c0c0b98046800f0104035804f0032006c00181c68003024c000804d0da61e2c02b808f0ad60a9439a800700b6011c4dd8050800f013c00d8033002e010c0048081005e03c41b881088003) (ReplayFast.packedGroup 3 0x241758035001a001e003878a801b0abc00482eb006a00340228008801b002417580350012053c14281b301121e943c582a50e6a003c06c4009801200a40494009801a0024008803d002700043698761011e0fac044878b0352009c00e8005042a044c39581bf0482066430b80a307ae0f5409981170a8e02440c782b1028e0acc0d2817300aa004a008c001001202243c58005042a028406f8113073225c41de82b10215003600287548013003400280230ec206a4369875507d2023c014878b05620a9415784250e6a002400a8279049e0b240328091005e06440084015800200a43c5856b035200143aa8027011e)) (q (ReplayFast.packedGroup 2 0x1e2a000c2b1001a000400380050eaa002410a819b0006044c03a8012800f001c1578001000e00143aa81a90012066c07e86d302261cac1f6802700161d84152808f084a1cd415b81c502a604740b98037029a0744048802c801700040048005042a0fc44a38399016a074c018800b007d003615780068013) (ReplayFast.packedGroup 0 0x2b80010052)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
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
  intro h28 h30 h56 h58 h64 h90 h120 h122 h123 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u26 := (R (R (R Z4030 u56 56) u90 90) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z1126 u94 94),Z2264,Z3512⟩,⟨Z441,Z1437,(R Z2484 u128 128),Z3776⟩,⟨Z682,(R (R Z1658 u94 94) u128 128),Z2786,Z3998⟩,⟨(R u26 Z884 26),Z2029,(R u121 Z3149 121),Z4156⟩⟩,⟨⟨Z158,(R u71 Z1175 71),Z2330,Z3579⟩,⟨(R Z491 u90 90),(R u30 (R u26 Z1505 26) 30),(R Z2566 u58 58),Z3833⟩,⟨(R u71 Z740 71),(R Z1761 u97 97),Z2843,Z4041⟩,⟨Z944,(R u121 Z2106 121),(R Z3234 u64 64),Z944⟩⟩,⟨⟨Z290,(R u57 (R u26 Z1239 26) 57),Z2373,Z3654⟩,⟨Z546,Z1566,(R Z2641 u123 123),Z3885⟩,⟨Z782,Z1843,(R (R u57 Z2929 57) u58 58),Z4072⟩,⟨Z989,(R Z2168 u122 122),Z3337,Z989⟩⟩,⟨⟨(R u71 Z363 71),(R Z1364 u28 28),Z2420,Z3716⟩,⟨Z596,Z1594,(R u124 Z2688 124),Z3968⟩,⟨(R u1 Z814 1),(R u37 Z1906 37),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R (R Z4136 u56 56) u120 120)⟩,⟨(R Z1047 u5 5),Z2228,Z3432,(R Z1047 u5 5)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u7 Z1137 7),(R u124 Z2269 124),Z3550⟩,⟨(R u26 Z452 26),(R Z1441 u90 90),(R u57 Z2493 57),Z3784⟩,⟨(R Z702 u94 94),Z1729,Z2798,Z4005⟩,⟨Z902,(R (R Z2058 u103 103) u120 120),(R (R Z3179 u58 58) u64 64),Z4161⟩⟩,⟨⟨(R Z163 u3 3),Z1193,Z2343,Z3615⟩,⟨Z500,(R u30 (R u26 Z1512 26) 30),(R Z2588 u122 122),Z3866⟩,⟨(R u71 Z748 71),(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z2856 u103 103) u120 120),Z4045⟩,⟨Z952,Z2126,(R (R Z3259 u123 123) u128 128),Z952⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u57 Z1248 57),Z2377,Z3665⟩,⟨(R Z572 u28 28),Z1580,(R Z2646 u123 123),Z3943⟩,⟨Z790,Z1868,(R u121 Z2943 121),Z4077⟩,⟨Z999,Z2194,Z3353,Z999⟩⟩,⟨⟨(R u71 Z368 71),Z1384,(R Z2432 u103 103),Z3722⟩,⟨Z605,Z1604,(R u37 Z2703 37),Z3974⟩,⟨(R u65 Z847 65),(R u37 Z1911 37),Z3105,Z4141⟩,⟨Z1067,Z2236,Z3437,Z1067⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u71 Z1161 71),(R u101 Z2307 101),Z3568⟩,⟨(R u26 Z459 26),Z1489,(R u121 Z2523 121),Z3792⟩,⟨(R u7 Z713 7),Z1749,(R Z2802 u120 120),Z4011⟩,⟨(R Z914 u90 90),(R u57 Z2070 57),(R (R (R Z3207 u94 94) u122 122) u128 128),(R Z914 u90 90)⟩⟩,⟨⟨Z185,Z1210,Z2361,Z3632⟩,⟨Z522,(R u30 (R u26 Z1519 26) 30),Z2594,Z3875⟩,⟨Z762,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z2921 57),Z4050⟩,⟨(R Z964 u67 67),(R Z2141 u58 58),Z3318,(R Z964 u67 67)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u121 Z1276 121),Z2388,Z3692⟩,⟨Z577,Z1584,Z2657,Z3955⟩,⟨Z798,(R u37 Z1876 37),(R u57 Z3011 57),Z4107⟩,⟨Z1006,(R Z2217 u123 123),Z3386,Z1006⟩⟩,⟨⟨Z410,(R Z1392 u123 123),Z2439,Z3756⟩,⟨Z631,Z1637,(R u101 Z2736 101),Z3979⟩,⟨Z859,(R u101 Z1936 101),(R u57 Z3118 57),Z4146⟩,⟨Z1105,(R u124 Z2252 124),Z3463,Z1105⟩⟩⟩,⟨⟨⟨Z87,(R u71 Z1169 71),(R u101 Z2316 101),Z3574⟩,⟨Z477,(R Z1497 u94 94),Z2541,Z3821⟩,⟨(R u7 Z723 7),Z1755,Z2817,Z4016⟩,⟨Z926,(R u121 Z2093 121),Z3225,Z926⟩⟩,⟨⟨(R Z191 u67 67),Z1222,Z2368,Z3649⟩,⟨Z538,Z1562,Z2618,Z3880⟩,⟨Z776,Z1819,(R u57 Z2925 57),Z4064⟩,⟨Z973,Z2152,Z3327,Z973⟩⟩,⟨⟨(R u7 Z341 7),(R u30 (R u26 Z1293 26) 30),Z2411,Z3710⟩,⟨Z586,Z1589,Z2677,Z3960⟩,⟨Z804,(R u101 Z1892 101),(R u57 Z3015 57),Z4113⟩,⟨Z1018,Z2223,Z3424,Z1018⟩⟩,⟨⟨(R u65 Z427 65),(R u124 Z1427 124),(R Z2460 u64 64),Z3762⟩,⟨(R Z651 u69 69),(R (R Z1654 u94 94) u128 128),Z2758,Z3991⟩,⟨(R u26 Z875 26),(R u101 Z1940 101),(R u121 Z3138 121),Z4151⟩,⟨Z1115,(R u124 Z2259 124),Z3500,Z1115⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1127 u94 94),(R u124 Z2265 124),Z3515⟩,⟨(R u26 Z443 26),(R u124 Z1438 124),(R Z2487 u128 128),Z3780⟩,⟨Z685,Z1712,Z2788,Z4000⟩,⟨Z891,(R (R Z2034 u39 39) u56 56),(R u121 Z3150 121),Z4157⟩⟩,⟨⟨Z159,Z1177,Z2340,Z3610⟩,⟨Z493,(R u30 (R u26 Z1506 26) 30),(R Z2567 u58 58),Z3835⟩,⟨(R u71 Z742 71),(R Z1763 u97 97),Z2850,Z4042⟩,⟨Z945,(R u121 Z2109 121),(R Z3235 u64 64),Z945⟩⟩,⟨⟨Z293,(R u57 (R u26 Z1242 26) 57),Z2374,Z3656⟩,⟨(R Z569 u28 28),Z1571,(R Z2642 u123 123),Z3886⟩,⟨Z785,Z1850,(R u121 Z2940 121),Z4073⟩,⟨(R Z992 u28 28),Z2170,Z3339,(R Z992 u28 28)⟩⟩,⟨⟨(R u71 Z365 71),(R Z1365 u28 28),Z2424,Z3718⟩,⟨Z597,Z1595,(R u124 Z2693 124),Z3971⟩,⟨Z833,(R u37 Z1907 37),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z4138⟩,⟨Z1051,Z2230,Z3433,Z1051⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1139 7),Z2271,Z3563⟩,⟨Z453,Z1447,(R u57 Z2497 57),Z3787⟩,⟨(R Z703 u94 94),Z1732,Z2799,Z4008⟩,⟨Z903,(R (R Z2061 u103 103) u120 120),Z3192,(R (R Z4163 u56 56) u120 120)⟩⟩,⟨⟨(R Z164 u3 3),Z1199,Z2354,Z3616⟩,⟨Z503,(R u30 (R u26 Z1513 26) 30),(R Z2589 u122 122),Z3868⟩,⟨(R u71 Z749 71),(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R Z2857 u103 103) u120 120),(R (R Z4046 u56 56) u120 120)⟩,⟨Z956,Z2132,(R (R Z3260 u123 123) u128 128),Z956⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1250 57),Z2379,Z3670⟩,⟨Z574,Z1581,Z2647,Z3944⟩,⟨Z794,Z1869,(R u121 Z2944 121),Z4078⟩,⟨Z1000,Z2195,Z3382,Z1000⟩⟩,⟨⟨(R u71 Z370 71),(R Z1389 u123 123),(R Z2434 u103 103),Z3724⟩,⟨(R Z620 u5 5),Z1606,(R u101 Z2729 101),Z3975⟩,⟨(R u65 Z849 65),(R u101 Z1932 101),(R u57 Z3106 57),Z4142⟩,⟨(R Z1072 u69 69),Z2238,Z3439,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u71 Z1163 71),(R u101 Z2310 101),Z3569⟩,⟨(R u26 Z460 26),(R Z1494 u94 94),(R u121 Z2525 121),Z3811⟩,⟨(R u7 Z714 7),Z1750,(R Z2803 u120 120),Z4012⟩,⟨Z917,(R u57 Z2074 57),(R (R Z3209 u94 94) u122 122),Z917⟩⟩,⟨⟨Z187,Z1213,Z2362,Z3633⟩,⟨Z523,Z1553,Z2606,Z3876⟩,⟨Z768,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z2922 57),Z4056⟩,⟨(R Z966 u67 67),(R Z2143 u58 58),Z3319,(R Z966 u67 67)⟩⟩,⟨⟨Z334,(R u121 Z1277 121),Z2389,Z3696⟩,⟨Z578,Z1585,Z2663,(R (R Z3956 u56 56) u120 120)⟩,⟨Z799,(R u37 Z1885 37),(R u57 Z3012 57),Z4109⟩,⟨Z1009,(R Z2219 u123 123),Z3388,Z1009⟩⟩,⟨⟨(R u65 Z415 65),(R Z1393 u123 123),Z2444,Z3758⟩,⟨Z635,Z1638,(R u101 Z2742 101),Z3980⟩,⟨Z864,(R u101 Z1937 101),(R u121 Z3132 121),Z4147⟩,⟨Z1106,(R u124 Z2255 124),Z3469,Z1106⟩⟩⟩,⟨⟨⟨Z141,(R u71 Z1171 71),(R u101 Z2317 101),Z3575⟩,⟨Z479,(R Z1498 u94 94),(R Z2562 u58 58),Z3823⟩,⟨Z728,Z1758,Z2821,Z4034⟩,⟨Z932,(R u121 Z2096 121),Z3230,Z932⟩⟩,⟨⟨Z284,Z1225,Z2369,Z3651⟩,⟨(R Z540 u67 67),Z1563,Z2624,Z3881⟩,⟨Z777,Z1822,(R u57 Z2926 57),Z4067⟩,⟨Z976,(R Z2164 u122 122),Z3328,Z976⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R u26 Z1312 26) u28 28) u58 58),Z2414,Z3712⟩,⟨Z591,Z1590,(R u124 Z2681 124),Z3961⟩,⟨Z806,(R u101 Z1901 101),(R u124 Z3098 124),Z4132⟩,⟨Z1019,Z2224,Z3425,Z1019⟩⟩,⟨⟨(R u65 Z431 65),Z1428,(R Z2461 u64 64),Z3763⟩,⟨Z652,(R (R Z1655 u94 94) u128 128),Z2770,Z3994⟩,⟨(R u26 Z878 26),(R u101 Z1941 101),(R u121 Z3142 121),Z4152⟩,⟨Z1121,Z2260,Z3505,Z1121⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1128 u94 94),(R u124 Z2266 124),Z3519⟩,⟨Z444,(R u124 Z1439 124),Z2488,Z3782⟩,⟨(R Z699 u94 94),Z1726,Z2796,Z4001⟩,⟨Z894,Z2052,Z3158,(R (R Z4158 u56 56) u120 120)⟩⟩,⟨⟨Z160,Z1182,Z2341,Z3613⟩,⟨Z496,(R u30 (R u26 Z1507 26) 30),Z2570,Z3854⟩,⟨(R u71 Z745 71),Z1765,(R (R Z2853 u103 103) u120 120),Z4043⟩,⟨Z947,(R Z2112 u97 97),(R Z3236 u64 64),Z947⟩⟩,⟨⟨(R u7 Z304 7),(R u57 (R u26 Z1244 26) 57),Z2375,Z3661⟩,⟨(R Z570 u28 28),Z1572,(R Z2644 u123 123),Z3939⟩,⟨Z787,Z1859,(R u121 Z2941 121),Z4074⟩,⟨(R Z994 u28 28),Z2191,Z3351,(R Z994 u28 28)⟩⟩,⟨⟨(R u71 Z366 71),Z1372,Z2427,Z3719⟩,⟨Z598,Z1597,(R Z2696 u120 120),Z3972⟩,⟨(R u65 Z840 65),(R u37 Z1908 37),(R (R u124 (R Z3103 u123 123) 124) u128 128),Z4139⟩,⟨Z1054,Z2232,Z3434,Z1054⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1146 7),Z2299,Z3564⟩,⟨(R u26 Z454 26),Z1484,(R u121 Z2516 121),Z3789⟩,⟨(R Z704 u94 94),(R Z1734 u33 33),(R Z2800 u120 120),Z4009⟩,⟨Z906,Z2064,(R (R Z3205 u122 122) u128 128),(R (R Z4164 u56 56) u120 120)⟩⟩,⟨⟨Z181,(R Z1205 u56 56),Z2358,Z3619⟩,⟨(R Z515 u3 3),(R u30 (R u26 Z1517 26) 30),(R Z2591 u122 122),Z3873⟩,⟨(R u71 Z751 71),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u57 Z2919 57),Z4048⟩,⟨Z958,(R Z2138 u58 58),(R (R Z3262 u123 123) u128 128),Z958⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1251 57),Z2382,Z3689⟩,⟨Z575,Z1582,Z2650,Z3945⟩,⟨Z795,Z1870,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4105⟩,⟨Z1001,Z2201,Z3384,Z1001⟩⟩,⟨⟨Z386,(R Z1390 u123 123),Z2435,Z3735⟩,⟨(R Z624 u5 5),(R u30 Z1608 30),(R u101 Z2732 101),(R (R Z3976 u56 56) u120 120)⟩,⟨(R u65 Z851 65),(R u101 Z1933 101),(R u57 Z3116 57),(R (R Z4143 u56 56) u120 120)⟩,⟨Z1076,Z2241,Z3443,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u71 Z1165 71),(R u101 Z2311 101),Z3570⟩,⟨Z467,(R Z1495 u94 94),(R u121 Z2529 121),Z3818⟩,⟨(R u7 Z716 7),Z1752,(R Z2805 u120 120),(R (R Z4013 u56 56) u120 120)⟩,⟨Z919,(R u57 Z2076 57),(R (R (R Z3210 u94 94) u122 122) u128 128),Z919⟩⟩,⟨⟨(R Z188 u67 67),Z1219,Z2365,Z3635⟩,⟨Z525,Z1557,Z2615,Z3878⟩,⟨Z771,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z2923 57),(R (R Z4061 u56 56) u120 120)⟩,⟨(R Z969 u67 67),Z2145,Z3321,(R Z969 u67 67)⟩⟩,⟨⟨(R u7 Z339 7),(R u121 Z1279 121),Z2392,Z3707⟩,⟨Z579,Z1586,(R u124 Z2675 124),Z3958⟩,⟨Z800,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z3013 57),(R (R Z4110 u56 56) u120 120)⟩,⟨Z1012,(R Z2220 u123 123),Z3390,Z1012⟩⟩,⟨⟨(R u65 Z418 65),Z1425,(R Z2456 u64 64),Z3759⟩,⟨Z644,Z1649,Z2748,Z3982⟩,⟨(R u26 Z866 26),(R u101 Z1938 101),(R u121 Z3136 121),Z4148⟩,⟨Z1109,(R u124 Z2257 124),Z3486,Z1109⟩⟩⟩,⟨⟨⟨Z155,(R u71 Z1172 71),Z2325,Z3577⟩,⟨Z484,Z1499,(R Z2563 u58 58),Z3825⟩,⟨(R u71 Z736 71),(R Z1759 u97 97),Z2824,Z4035⟩,⟨Z935,(R u121 Z2100 121),(R Z3232 u64 64),Z935⟩⟩,⟨⟨Z285,(R Z1231 u120 120),Z2371,Z3652⟩,⟨(R Z541 u67 67),Z1564,Z2627,Z3882⟩,⟨Z778,Z1839,(R u57 Z2927 57),Z4070⟩,⟨Z977,(R Z2166 u122 122),Z3333,Z977⟩⟩,⟨⟨(R u7 Z344 7),Z1341,Z2415,Z3713⟩,⟨Z593,Z1591,(R u124 Z2682 124),Z3963⟩,⟨Z809,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z4133⟩,⟨Z1021,Z2225,Z3427,Z1021⟩⟩,⟨⟨Z436,(R u124 Z1429 124),Z2468,Z3764⟩,⟨Z679,(R (R Z1656 u94 94) u128 128),(R Z2777 u56 56),(R (R Z3995 u56 56) u120 120)⟩,⟨(R u26 Z879 26),Z2022,(R u121 Z3143 121),Z4153⟩,⟨(R Z1123 u94 94),(R u124 Z2261 124),Z3508,(R Z1123 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u7 Z1135 7),(R u124 Z2268 124),Z3524⟩,⟨(R u26 Z450 26),(R u124 Z1440 124),(R u57 Z2490 57),Z3783⟩,⟨(R Z701 u94 94),Z1728,Z2797,Z4002⟩,⟨Z897,Z2055,(R u30 Z3167 30),Z4160⟩⟩,⟨⟨Z161,Z1187,Z2342,Z3614⟩,⟨Z499,(R u30 (R u26 Z1511 26) 30),Z2580,Z3861⟩,⟨(R u71 Z746 71),Z1773,(R (R Z2855 u103 103) u120 120),Z4044⟩,⟨Z948,Z2117,(R (R Z3258 u123 123) u128 128),Z948⟩⟩,⟨⟨(R u7 Z305 7),(R u57 (R u26 Z1245 26) 57),Z2376,Z3663⟩,⟨(R Z571 u28 28),Z1574,(R Z2645 u123 123),Z3941⟩,⟨Z788,Z1866,(R u121 Z2942 121),(R (R Z4075 u56 56) u120 120)⟩,⟨(R Z996 u28 28),Z2193,Z3352,(R Z996 u28 28)⟩⟩,⟨⟨(R u71 Z367 71),Z1373,(R Z2430 u103 103),Z3721⟩,⟨Z602,Z1598,Z2700,Z3973⟩,⟨(R u65 Z843 65),(R u37 Z1910 37),(R (R u124 (R Z3104 u122 122) 124) u128 128),Z4140⟩,⟨Z1058,Z2234,Z3436,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u7 Z1149 7),(R u101 Z2304 101),Z3566⟩,⟨(R u26 Z456 26),Z1487,(R u121 Z2519 121),Z3791⟩,⟨(R u7 Z710 7),(R Z1735 u33 33),(R Z2801 u120 120),Z4010⟩,⟨Z909,(R u57 Z2067 57),(R (R (R Z3206 u94 94) u122 122) u128 128),Z4167⟩⟩,⟨⟨Z184,Z1209,Z2359,Z3620⟩,⟨(R Z519 u3 3),(R u30 (R u26 Z1518 26) 30),(R Z2592 u122 122),Z3874⟩,⟨Z758,Z1799,(R u57 Z2920 57),Z4049⟩,⟨Z961,(R Z2140 u58 58),Z3317,Z961⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z1274 121),Z2385,Z3691⟩,⟨Z576,Z1583,Z2651,Z3952⟩,⟨Z796,(R u37 Z1875 37),(R u57 Z3010 57),Z4106⟩,⟨Z1003,Z2203,Z3385,Z1003⟩⟩,⟨⟨Z387,(R Z1391 u123 123),Z2437,Z3746⟩,⟨Z628,(R (R Z1631 u28 28) u64 64),(R u101 Z2734 101),Z3978⟩,⟨(R u65 Z856 65),(R u101 Z1934 101),(R u57 Z3117 57),Z4145⟩,⟨(R u30 Z1091 30),Z2250,Z3460,(R u30 Z1091 30)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u71 Z1167 71),(R u101 Z2313 101),Z3572⟩,⟨Z473,(R Z1496 u94 94),(R u121 Z2532 121),Z3820⟩,⟨(R u7 Z722 7),Z1754,Z2806,Z4015⟩,⟨Z922,(R u57 Z2080 57),Z3211,Z922⟩⟩,⟨⟨(R Z189 u67 67),Z1220,Z2367,Z3645⟩,⟨Z529,Z1560,Z2616,Z3879⟩,⟨Z774,Z1818,(R u57 Z2924 57),Z4063⟩,⟨Z970,Z2148,Z3322,Z970⟩⟩,⟨⟨(R u7 Z340 7),(R u121 Z1280 121),Z2409,Z3708⟩,⟨Z581,Z1588,Z2676,Z3959⟩,⟨Z801,(R u101 Z1891 101),(R u57 Z3014 57),Z4112⟩,⟨Z1017,(R Z2221 u123 123),Z3410,Z1017⟩⟩,⟨⟨(R u65 Z424 65),Z1426,(R Z2458 u64 64),Z3760⟩,⟨(R Z647 u69 69),(R Z1653 u94 94),Z2753,Z3984⟩,⟨(R u26 Z873 26),(R u101 Z1939 101),(R u121 Z3137 121),(R (R Z4149 u56 56) u120 120)⟩,⟨Z1112,Z2258,Z3498,Z1112⟩⟩⟩,⟨⟨⟨Z156,(R u71 Z1174 71),Z2329,Z3578⟩,⟨(R Z490 u90 90),(R u30 (R u26 Z1501 26) 30),(R Z2565 u58 58),Z3830⟩,⟨(R u71 Z739 71),(R Z1760 u97 97),(R (R Z2829 u39 39) u56 56),Z4038⟩,⟨(R Z940 u3 3),(R u121 Z2102 121),(R Z3233 u64 64),(R Z940 u3 3)⟩⟩,⟨⟨Z287,Z1235,Z2372,Z3653⟩,⟨(R Z545 u67 67),Z1565,Z2630,Z3883⟩,⟨Z779,Z1842,(R u57 Z2928 57),Z4071⟩,⟨Z982,(R Z2167 u122 122),Z3335,Z982⟩⟩,⟨⟨(R u71 Z362 71),(R Z1363 u28 28),Z2418,Z3715⟩,⟨Z594,Z1592,(R u124 Z2687 124),Z3965⟩,⟨Z811,Z1905,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z4135⟩,⟨Z1022,Z2227,Z3430,Z1022⟩⟩,⟨⟨Z440,(R u124 Z1430 124),Z2483,Z3775⟩,⟨Z680,(R Z1657 u128 128),Z2784,Z3997⟩,⟨Z880,Z2026,(R u121 Z3144 121),(R (R Z4154 u56 56) u120 120)⟩,⟨(R Z1124 u94 94),(R u124 Z2263 124),Z3509,(R Z1124 u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
