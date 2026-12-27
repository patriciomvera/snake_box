import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2442044 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13422878792) (lf 286725) (lf 286725)) (lf 7084274890716363292816) (lf 11806492703664705503264) (lf 8389501005)) (node (node (lf 139271) (lf 98967589650476) (lf 139271) (lf 139271)) (lf 127004935774371) (lf 5436448781) (lf 17114579134)) (node (node (lf 99516071190675) (lf 126457259802696) (lf 99516071190675) (lf 99516071190675)) (lf 12819226791) (lf 1549287205720621080) (lf 3506473)) (node (lf 18143888236565) (lf 16711688361) (lf 6913024035) (lf 3490135))) (node (node (node (lf 2483200005) (lf 85772107743256) (lf 2483200005) (lf 2483200005)) (lf 12013887651) (lf 55531042086981) (lf 140203773452463)) (node (node (lf 5435957261) (lf 12080144436) (lf 5435957261) (lf 5435957261)) (lf 15637749925) (lf 1728595) (lf 3514795)) (node (node (lf 7822122132367603810436) (lf 138552693194836) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3288670225) (lf 136903761928345) (lf 3359031)) (node (lf 8117414157133615939724) (lf 105015911211163) (lf 130307766132933) (lf 3359079))) (node (node (node (lf 1122439) (lf 17046896664) (lf 1122439) (lf 1122439)) (lf 29140078338053) (lf 127008023060679) (lf 1657395038864932912)) (node (node (lf 1204243) (lf 117660227125306) (lf 1204243) (lf 1204243)) (lf 102266125508770) (lf 12544200349672429731908) (lf 3457297)) (node (node (lf 963857191810515078) (lf 17047519332) (lf 963857191810515078) (lf 963857191810515078)) (lf 3959840803) (lf 16980386013) (lf 3473729)) (node (lf 12819112095) (lf 139101174472885) (lf 131407277777095) (lf 3391859))) (node (node (node (lf 6198790635083801870468) (lf 17046929436) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 99517413499013) (lf 12101460473106039078920) (lf 8255266875)) (node (node (lf 15944596496403) (lf 138551351017536) (lf 15944596496403) (lf 15944596496403)) (lf 1433647) (lf 12617996333166656897094) (lf 3277083)) (node (lf 14563877013) (lf 12685058197) (lf 140202833862815) (lf 3244363)) (node (lf 10625612834976808796176) (lf 4228341807) (lf 1117020816129425576) (lf 10200743943)))) (node (node (node (node (lf 1335429) (lf 14362402902) (lf 1335429) (lf 1335429)) (lf 2617548835) (lf 12953559201) (lf 68726792429613)) (node (node (lf 647215) (lf 109962706092076) (lf 647215) (lf 647215)) (lf 1035923583082487942) (lf 6241755149) (lf 3162371)) (node (node (lf 117110136283283) (lf 14227767375) (lf 117110136283283) (lf 117110136283283)) (lf 26941189365801) (lf 136904298930391) (lf 3309867)) (node (lf 51129237020685) (lf 136352328220840) (lf 126459139874978) (lf 3162463))) (node (node (node (lf 13221568645) (lf 102264782405656) (lf 13221568645) (lf 13221568645)) (lf 24741763391523) (lf 125908377215173) (lf 7449976913)) (node (node (lf 3288604689) (lf 117659824472116) (lf 3288604689) (lf 3288604689)) (lf 1400875) (lf 14430150867) (lf 3211529)) (node (node (lf 1677910035) (lf 126458199326806) (lf 1677910035) (lf 1677910035)) (lf 106114751766697) (lf 1810587) (lf 3506487)) (node (lf 2214846491) (lf 846779546229620890) (lf 1062977070778040484) (lf 3506535))) (node (node (node (lf 1122313) (lf 102265050841116) (lf 1122313) (lf 1122313)) (lf 95119098552483) (lf 1646665) (lf 811091)) (node (node (lf 1812127763) (lf 16644522042) (lf 1812127763) (lf 1812127763)) (lf 11068532859376786292748) (lf 12544200349672429617172) (lf 3178773)) (node (node (lf 48929945346057) (lf 16913465468) (lf 48929945346057) (lf 48929945346057)) (lf 12550824099) (lf 16980353181) (lf 3227973)) (node (lf 12819095703) (lf 103915996946589) (lf 1071984270166769830) (lf 3252619))) (node (node (node (lf 1155085) (lf 105564391079976) (lf 1155085) (lf 1155085)) (lf 8412490009117514285188) (lf 114912455598217) (lf 1711438235534573676)) (node (node (lf 46732801122323) (lf 14362001475) (lf 46732801122323) (lf 46732801122323)) (lf 7449485359) (lf 12617996332616565440534) (lf 3522845)) (node (lf 1270031589472165906) (lf 4228177943) (lf 123709890961617) (lf 3178833)) (node (lf 123705863954585) (lf 106115691405471) (lf 7315742763) (lf 11274616839)))) (node (node (node (node (lf 89070240841860) (lf 15301927012) (lf 89070240841860) (lf 89070240841860)) (lf 6644129827) (lf 680003) (lf 16913375460)) (node (node (lf 1433745) (lf 15033794604) (lf 1433745) (lf 1433745)) (lf 26940786663433) (lf 778319) (lf 3252619)) (node (node (lf 99516071190661) (lf 2031695) (lf 99516071190661) (lf 99516071190661)) (lf 4362477615) (lf 123709622493385) (lf 3457325)) (node (lf 88521223397517) (lf 11584834533905444192282) (lf 1603340847750594628) (lf 3342687))) (node (node (node (lf 11074183301) (lf 10201194520) (lf 11074183301) (lf 11074183301)) (lf 55528357404707) (lf 116561655931012) (lf 8657936433)) (node (node (lf 11879456909) (lf 16644472884) (lf 11879456909) (lf 11879456909)) (lf 10994736874783114616866) (lf 14430134419) (lf 3244301)) (node (node (lf 5838675991) (lf 15302656100) (lf 5838675991) (lf 5838675991)) (lf 1466419) (lf 122060556353690) (lf 3440955)) (node (lf 2080595991) (lf 103916399665325) (lf 1892455) (lf 3309935))) (node (node (node (lf 22541666230281) (lf 10469629980) (lf 22541666230281) (lf 22541666230281)) (lf 125905692565667) (lf 48933166964745) (lf 1859795)) (node (node (lf 12013707411) (lf 109964048269376) (lf 12013707411) (lf 12013707411)) (lf 130303739125925) (lf 119311307415701) (lf 3375385)) (node (lf 10330573015638421454868) (lf 169328347856932) (lf 139103053717661) (lf 3375433)) (node (lf 18144022470681) (lf 7084401006900703232156) (lf 128108608659625) (lf 3375485))) (node (node (node (lf 9887797112474236461060) (lf 116559507521576) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 2751782947) (lf 8560262138234951729288) (lf 139104127525053)) (node (node (lf 29138736029701) (lf 2031683) (lf 29138736029701) (lf 29138736029701)) (lf 4228243495) (lf 972895731106496662) (lf 3326241)) (node (lf 10671595675) (lf 170428463366166) (lf 1013431976714698912) (lf 3391829)) (node (lf 123705863938201) (lf 140200551866543) (lf 7315742821) (lf 12080021511)))) (node (node (node (node (lf 2483101701) (lf 16912449543) (lf 2483101701) (lf 2483101701)) (lf 12013838499) (lf 55530505183301) (lf 7449960551)) (node (node (lf 95668115996806) (lf 138550008840236) (lf 95668115996806) (lf 95668115996806)) (lf 1333091880732508168) (lf 5436416017) (lf 3326211)) (node (node (lf 117108525670533) (lf 15034122324) (lf 117108525670533) (lf 117108525670533)) (lf 35737416605713) (lf 136903762026649) (lf 3424565)) (node (lf 121506840682645) (lf 11585104749883086422042) (lf 1603340847750348836) (lf 3424613))) (node (node (node (lf 73735) (lf 125354526933016) (lf 73735) (lf 73735)) (lf 55528357437477) (lf 56630687899719) (lf 1657395038999380016)) (node (node (lf 11879587985) (lf 12482797626) (lf 11879587985) (lf 11879587985)) (lf 102815948431523) (lf 51133264076869) (lf 3244303)) (node (node (lf 118208171548823) (lf 2080992) (lf 118208171548823) (lf 118208171548823)) (lf 3557187603) (lf 68725718556701) (lf 3350935)) (node (lf 6375596055) (lf 139100906021037) (lf 1612345298024710182) (lf 3457393))) (node (node (node (lf 79791760533807327459983364) (lf 125354795368476) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 125905692598437) (lf 12101460473106039095364) (lf 16712016089)) (node (node (lf 12013756563) (lf 15033958464) (lf 12013756563) (lf 12013756563)) (lf 8707709976289488486564) (lf 972894631594852500) (lf 3490073)) (node (lf 88520954929301) (lf 169328347742228) (lf 17114603743) (lf 3490121)) (node (lf 35736342732825) (lf 35738356244527) (lf 136904835899593) (lf 3473789))) (node (node (node (lf 95118293082253) (lf 126455112319016) (lf 95118293082253) (lf 95118293082253)) (lf 6912548903) (lf 876623) (lf 139104060407996)) (node (node (lf 46732801187861) (lf 116561655005256) (lf 46732801187861) (lf 46732801187861)) (lf 11879702695) (lf 48934106603593) (lf 3375401)) (node (lf 12550660251) (lf 12148088985) (lf 6913040483) (lf 3539285)) (node (lf 106113677861009) (lf 35738356162593) (lf 68726792478765) (lf 12885426183))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14227767303) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8264866511433774596240) (lf 1441222253865205792) (lf 8389500973)) (node (node (lf 385041) (lf 102266124582956) (lf 385041) (lf 385041)) (lf 127005338443943) (lf 6241755205) (lf 140203706269886)) (node (node (lf 117108257235091) (lf 16644636744) (lf 117108257235091) (lf 117108257235091)) (lf 16040452263) (lf 123709622509781) (lf 3522857)) (node (lf 18143888236557) (lf 16711688345) (lf 15504023779) (lf 3539287))) (node (node (node (lf 4630814725) (lf 92369177608216) (lf 4630814725) (lf 4630814725)) (lf 15235113123) (lf 55531042021381) (lf 16040902830)) (node (node (lf 2214731785) (lf 109963242962996) (lf 2214731785) (lf 2214731785)) (lf 15637815465) (lf 5839167571) (lf 3547567)) (node (node (lf 7822230220957885309074) (lf 17047388244) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4362477585) (lf 9150562459341049888920) (lf 3408183)) (node (lf 8117414155484147122316) (lf 855787295844221098) (lf 130307766132901) (lf 3408231))) (node (node (node (lf 1237127) (lf 92369446043676) (lf 1237127) (lf 1237127)) (lf 55528894341157) (lf 117661167575174) (lf 1007715)) (node (node (lf 1543675923) (lf 15033909306) (lf 1543675923) (lf 1543675923)) (lf 102266259726498) (lf 12544200349672429731860) (lf 3358995)) (node (node (lf 1253401) (lf 16644882534) (lf 1253401) (lf 1253401)) (lf 12550840499) (lf 15101304989) (lf 3522881)) (node (lf 14966595743) (lf 106115557073053) (lf 1071984270166999238) (lf 3424627))) (node (node (node (lf 7379382255801213173892) (lf 94569274638376) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 125906229502117) (lf 128106595147973) (lf 2072701)) (node (node (lf 29138736029715) (lf 17047224384) (lf 29138736029715) (lf 29138736029715)) (lf 3288719403) (lf 12617996333166656897046) (lf 3326235)) (node (lf 7969714099905612644488) (lf 12148056213) (lf 17114587351) (lf 3260747)) (node (lf 106113677910173) (lf 4228341791) (lf 1049465172316979368) (lf 10201653272)))) (node (node (node (node (lf 1204359) (lf 1835015) (lf 1204359) (lf 1204359)) (lf 2885984291) (lf 869299194305052832) (lf 59930162339885)) (node (node (lf 9961593105864873607174) (lf 11543371820) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1384489) (lf 7315496973) (lf 3187075)) (node (node (lf 86321931657349) (lf 14362001487) (lf 86321931657349) (lf 86321931657349)) (lf 35737416622125) (lf 123709622509721) (lf 3326251)) (node (lf 10478164982626875818004) (lf 136351522816152) (lf 1876069) (lf 3211615))) (node (node (node (lf 10000375941) (lf 105563317338136) (lf 10000375941) (lf 10000375941)) (lf 29139809902627) (lf 117111478853765) (lf 7449976881)) (node (node (lf 5436088337) (lf 15033860148) (lf 5436088337) (lf 5436088337)) (lf 32438747504683) (lf 1745107) (lf 3227913)) (node (node (lf 47830433718291) (lf 16644751446) (lf 47830433718291) (lf 47830433718291)) (lf 97318390276241) (lf 1827027) (lf 3522871)) (node (lf 2214846487) (lf 106115557187765) (lf 1044961022799544484) (lf 3539303))) (node (node (node (lf 22541666164741) (lf 105563585773596) (lf 22541666164741) (lf 22541666164741)) (lf 99517145063587) (lf 48933166964805) (lf 811059)) (node (node (lf 82814444134824463330082835) (lf 138550948364346) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11068532859376786243596) (lf 119311307530437) (lf 3277077)) (node (node (lf 18143619751945) (lf 2081016) (lf 18143619751945) (lf 18143619751945)) (lf 12550824083) (lf 139103322218709) (lf 3211591)) (node (lf 14966579351) (lf 139100905971885) (lf 1071983720075411622) (lf 3449251))) (node (node (node (lf 24740957921293) (lf 11274838056) (lf 24740957921293) (lf 24740957921293)) (lf 8412526037914533249156) (lf 128107668971721) (lf 1711438235534573660)) (node (node (lf 15944596496389) (lf 1835075) (lf 15944596496389) (lf 15944596496389)) (lf 3154468903) (lf 122610110881991) (lf 3178785)) (node (lf 1270046982769180699) (lf 170428463464486) (lf 123709890896033) (lf 3244369)) (node (lf 123708011454623) (lf 140200686117051) (lf 7449960491) (lf 11275395112)))) (node (node (node (node (lf 1089541) (lf 15436144742) (lf 1089541) (lf 1089541)) (lf 87650737709102135901454371) (lf 811075) (lf 15906668716)) (node (node (lf 1302663) (lf 125355869110316) (lf 1302663) (lf 1302663)) (lf 10920688686960707141640) (lf 909391) (lf 3260675)) (node (node (lf 117108257235077) (lf 16912449615) (lf 117108257235077) (lf 117108257235077)) (lf 35737416605737) (lf 136904298930389) (lf 3522861)) (node (lf 86322065875085) (lf 11585104751532957909034) (lf 1603340847750594596) (lf 3514795))) (node (node (node (lf 13221666949) (lf 116558433779736) (lf 13221666949) (lf 13221666949)) (lf 55528894275619) (lf 125357748953220) (lf 7315529777)) (node (node (lf 14026940557) (lf 138550545711156) (lf 14026940557) (lf 14026940557)) (lf 10994736881380318601250) (lf 1728659) (lf 3326221)) (node (node (lf 5838659603) (lf 15436873830) (lf 5838659603) (lf 5838659603)) (lf 434227) (lf 1810525) (lf 3522875)) (node (lf 4228112411) (lf 103916399665309) (lf 61029808365607) (lf 3375473))) (node (node (node (lf 40133852274697) (lf 116558702215196) (lf 40133852274697) (lf 40133852274697)) (lf 125906229436579) (lf 44535120437257) (lf 1859763)) (node (node (lf 14161191059) (lf 12885549120) (lf 14161191059) (lf 14161191059)) (lf 130303739125901) (lf 121510330671253) (lf 3408153)) (node (lf 10330573011789929414664) (lf 169328347856916) (lf 1826911) (lf 3408201)) (node (lf 35736342749213) (lf 9298023808193998979228) (lf 136904835915977) (lf 3391869))) (node (node (node (lf 9887797121270329483268) (lf 117659019165736) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 56627600613411) (lf 8560262142083443769480) (lf 16980476124)) (node (node (lf 46730922074117) (lf 16912449603) (lf 46730922074117) (lf 46730922074117)) (lf 7449468967) (lf 999917878962077846) (lf 3359011)) (node (lf 102814874558611) (lf 12953493673) (lf 1013431976446263456) (lf 3424597)) (node (lf 106113677893777) (lf 140200551866527) (lf 8389501035) (lf 12080701492)))) (node (node (node (node (lf 4630585349) (lf 16912539772) (lf 4630585349) (lf 4630585349)) (lf 15235063971) (lf 55531042054213) (lf 7449960495)) (node (node (lf 1187857) (lf 17047060524) (lf 1187857) (lf 1187857)) (lf 1333091880732491784) (lf 12396576851988690042896) (lf 3350935)) (node (node (lf 117110136348821) (lf 125358553464916) (lf 117110136348821) (lf 117110136348821)) (lf 4362477613) (lf 136904298930377) (lf 3473717)) (node (lf 6936696433977169445004) (lf 105016045559987) (lf 128108474425509) (lf 3457381))) (node (node (node (lf 188423) (lf 126454038577176) (lf 188423) (lf 188423)) (lf 29139809902597) (lf 98530627489893313900199942) (lf 1657385143260282928)) (node (node (lf 14027071633) (lf 109963645616186) (lf 14027071633) (lf 14027071633)) (lf 102816082649251) (lf 51133264076821) (lf 3260687)) (node (node (lf 711652314142883974) (lf 126459138850916) (lf 711652314142883974) (lf 711652314142883974)) (lf 483379) (lf 68725718491165) (lf 3375425)) (node (lf 6375858207) (lf 139100906021021) (lf 1612349146650951718) (lf 3482023))) (node (node (node (lf 79791760605864921497911300) (lf 126454307012636) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 99517145063557) (lf 12101424440460528091144) (lf 16712007896)) (node (node (lf 14161240211) (lf 125357211287616) (lf 14161240211) (lf 14161240211)) (lf 8707709976289488486540) (lf 990909030104334484) (lf 3522841)) (node (lf 10268893333) (lf 12685058227) (lf 15101321375) (lf 3539273)) (node (lf 35736342732817) (lf 35738356244511) (lf 136904835899561) (lf 3506557))) (node (node (node (lf 95118293049477) (lf 16644374568) (lf 95118293049477) (lf 95118293049477)) (lf 6912532515) (lf 1486246156383649858) (lf 140203773386943)) (node (node (lf 46732801122309) (lf 117661166649416) (lf 46732801122309) (lf 46732801122309)) (lf 11745452199) (lf 48934106603545) (lf 3408169)) (node (lf 12550627475) (lf 16711590057) (lf 7181475939) (lf 3359063)) (node (lf 123705863905425) (lf 1441187619047604256) (lf 8389501029) (lf 12886007872))))) (node (node (node (node (node (lf 1106053) (lf 14228185172) (lf 1106053) (lf 1106053)) (lf 8265006124671624741008) (lf 12953575613) (lf 7315497005)) (node (node (lf 647185) (lf 105564659515436) (lf 647185) (lf 647185)) (lf 127005338427555) (lf 5167947789) (lf 140203706269886)) (node (node (lf 99516339626131) (lf 138551887888456) (lf 99516339626131) (lf 99516339626131)) (lf 16040583343) (lf 136903762043093) (lf 3195179)) (node (lf 51129505521685) (lf 16711491737) (lf 15369789603) (lf 3211609))) (node (node (node (lf 10000343173) (lf 94568200896536) (lf 10000343173) (lf 10000343173)) (lf 8338730055520019054755) (lf 97926090784102505085681668) (lf 17047609518)) (node (node (lf 3288473609) (lf 12080242740) (lf 3288473609) (lf 3288473609)) (lf 15637749897) (lf 5704933395) (lf 3383707)) (node (node (lf 7822230220957885309060) (lf 15034138710) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 97318524526761) (lf 1827037) (lf 3424567)) (node (lf 8117414157133615890572) (lf 855787295844221082) (lf 128108474179749) (lf 3424615))) (node (node (node (lf 1368199) (lf 94568469331996) (lf 1368199) (lf 1368199)) (lf 55528894275589) (lf 126457260597382) (lf 1007699)) (node (node (lf 1812111379) (lf 125356808634426) (lf 1812111379) (lf 1812111379)) (lf 1417261) (lf 12544182333624451366932) (lf 3391763)) (node (node (lf 18143619768341) (lf 138553901154406) (lf 18143619768341) (lf 18143619768341)) (lf 12148170915) (lf 16980353237) (lf 3547567)) (node (lf 10671579287) (lf 139101174472877) (lf 1071984270166999206) (lf 3506547))) (node (node (node (lf 7379454313395251101828) (lf 98967321215016) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 125905692565637) (lf 128107132035271) (lf 68727732019293)) (node (node (lf 46730922074131) (lf 13422362691) (lf 46730922074131) (lf 46730922074131)) (lf 3288719399) (lf 12617969311018801217558) (lf 3391773)) (node (lf 1269787) (lf 846776247694688404) (lf 140202699579551) (lf 3293515)) (node (lf 123705863954589) (lf 11732417495893935505438) (lf 1117020816129196200) (lf 10469212167)))) (node (node (node (node (lf 1335431) (lf 1835143) (lf 1335431) (lf 1335431)) (lf 6644080675) (lf 565315) (lf 68726792233005)) (node (node (lf 1187975) (lf 116559775957036) (lf 1187975) (lf 1187975)) (lf 26940786663461) (lf 663631) (lf 3195139)) (node (node (lf 99516339658901) (lf 1835087) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622121) (lf 136903762043081) (lf 3391789)) (node (lf 10478164982626875768844) (lf 136352328122520) (lf 59930162520133) (lf 3277151))) (node (node (node (lf 11074117765) (lf 10201096216) (lf 11074117765) (lf 11074117765)) (lf 55528088969251) (lf 125907571875973) (lf 8657952817)) (node (node (lf 82209907429036952849055752) (lf 125356405981236) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 32438613270563) (lf 14295916691) (lf 3178765)) (node (node (lf 2080579607) (lf 138552827412566) (lf 2080579607) (lf 2080579607)) (lf 106114751766673) (lf 1826971) (lf 3359035)) (node (lf 4228128799) (lf 106115557187757) (lf 1062975421309026468) (lf 3211631))) (node (node (node (lf 40133852209157) (lf 10469531676) (lf 40133852209157) (lf 40133852209157)) (lf 125905424130211) (lf 40136939708425) (lf 679987)) (node (node (lf 10134659219) (lf 17047175226) (lf 10134659219) (lf 10134659219)) (lf 97318390292645) (lf 121510330785941) (lf 3227927)) (node (node (lf 48929945329673) (lf 17047715964) (lf 48929945329673) (lf 48929945329673)) (lf 837768498751226002) (lf 123709890928797) (lf 3227975)) (node (lf 8191210140627843104918) (lf 139100905971869) (lf 136904835916005) (lf 3187075))) (node (node (node (lf 42334217707533) (lf 109962437656616) (lf 42334217707533) (lf 42334217707533)) (lf 8412526040113556504708) (lf 8560262142083443769540) (lf 1711436586065690716)) (node (node (lf 29139004497941) (lf 15301640259) (lf 29139004497941) (lf 29139004497941)) (lf 4228243499) (lf 999917878962176198) (lf 3244321)) (node (lf 1270046982769172498) (lf 170428463464470) (lf 1013431976714764496) (lf 3342673)) (node (lf 88521223381137) (lf 140200686117039) (lf 7181459499) (lf 11543085063)))) (node (node (node (node (lf 872488965) (lf 2031623) (lf 872488965) (lf 872488965)) (lf 11208532131) (lf 1613893) (lf 16913375404)) (node (node (lf 1433735) (lf 126455380754476) (lf 1433735) (lf 1433735)) (lf 1333091880732508196) (lf 1712209) (lf 3285391)) (node (node (lf 117110136316053) (lf 2080847) (lf 117110136316053) (lf 117110136316053)) (lf 26941055115281) (lf 123709622493337) (lf 3375413)) (node (lf 88521223348365) (lf 11585104751532957909018) (lf 1603336999258325028) (lf 3375461))) (node (node (node (lf 13221798021) (lf 117657945423896) (lf 13221798021) (lf 13221798021)) (lf 29140078370853) (lf 125358554259588) (lf 8657707057)) (node (node (lf 10805715081) (lf 17047126068) (lf 10805715081) (lf 10805715081)) (lf 96218878664867) (lf 1744981) (lf 3162383)) (node (node (lf 5838725143) (lf 2031840) (lf 5838725143) (lf 5838725143)) (lf 3959857203) (lf 68725718556749) (lf 3211583)) (node (lf 6375596059) (lf 139100906021045) (lf 1612349146651181126) (lf 3408241))) (node (node (node (lf 40134926016521) (lf 117658213859356) (lf 40134926016521) (lf 40134926016521)) (lf 99517413531813) (lf 48933166948361) (lf 1728691)) (node (node (lf 10403111059) (lf 116561118134336) (lf 10403111059) (lf 10403111059)) (lf 130304812884133) (lf 990910679573217476) (lf 3424537)) (node (lf 10330573015638421454856) (lf 1387137825643986964) (lf 192420910841886) (lf 3424585)) (node (lf 35736342749209) (lf 1564735) (lf 136904835915945) (lf 3416479))) (node (node (node (lf 86321394720901) (lf 15033761832) (lf 86321394720901) (lf 86321394720901)) (lf 3154452519) (lf 8560262142083443753096) (lf 16980476092)) (node (node (lf 46732801155093) (lf 2080835) (lf 46732801155093) (lf 46732801155093)) (lf 7449600047) (lf 999917328870719638) (lf 3178789)) (node (lf 10537361555) (lf 12953493657) (lf 1013430876934635680) (lf 3473749)) (node (lf 123705863938193) (lf 864796144299262110) (lf 68726792478821) (lf 12482723847)))) (node (node (node (node (lf 2483134469) (lf 2080775) (lf 2483134469) (lf 2483134469)) (lf 11476983971) (lf 46734143692805) (lf 7449927727)) (node (node (lf 1140957193) (lf 102266661453876) (lf 1140957193) (lf 1140957193)) (lf 11342766245) (lf 123709085524113) (lf 3449251)) (node (node (lf 117110136283269) (lf 126458065109076) (lf 117110136283269) (lf 117110136283269)) (lf 35737416572945) (lf 123709622395033) (lf 3506485)) (node (lf 8117288054694580748428) (lf 105016045559963) (lf 130307497681061) (lf 3506533))) (node (node (node (lf 319495) (lf 16644243480) (lf 319495) (lf 319495)) (lf 55528894308389) (lf 98531217785703672605851654) (lf 13577380159482921353264)) (node (node (lf 14027202705) (lf 12482895930) (lf 14027202705) (lf 14027202705)) (lf 95669055742114) (lf 48933972254741) (lf 3293455)) (node (node (lf 963853893275631750) (lf 16644866148) (lf 963853893275631750) (lf 963853893275631750)) (lf 417827) (lf 1567303803253391388) (lf 3408193)) (node (lf 10805829787) (lf 106115557138605) (lf 131407277777123) (lf 3539313))) (node (node (node (lf 84122371432581) (lf 16644276252) (lf 84122371432581) (lf 84122371432581)) (lf 125906229469349) (lf 12101460469257547055112) (lf 8389615723)) (node (node (lf 7748434236364146507923) (lf 126456722931776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8707709974640019669132) (lf 990910679573102740) (lf 3195163)) (node (lf 88520954912905) (lf 99517816152213) (lf 140202833862871) (lf 3162443)) (node (lf 35736342700049) (lf 4362592303) (lf 128108474212521) (lf 3539325))) (node (node (node (lf 85771571798148) (lf 138549740404776) (lf 85771571798148) (lf 85771571798148)) (lf 6912598055) (lf 5436448837) (lf 17114710238)) (node (node (lf 83418980732527781374738436) (lf 15034024008) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819226795) (lf 48934106505241) (lf 3424553)) (node (lf 837756402579759250) (lf 16711590041) (lf 6778806307) (lf 3408215)) (node (lf 123708011454617) (lf 1441222253865320496) (lf 7315693645) (lf 1105987))))) (node (node (node (node (node (lf 1204357) (lf 14362001415) (lf 1204357) (lf 1204357)) (lf 1335331) (lf 12953575585) (lf 68726792429645)) (node (node (lf 647199) (lf 11543273516) (lf 647199) (lf 647199)) (lf 783718705347707014) (lf 7315628109) (lf 8658067521)) (node (node (lf 117108525670547) (lf 17047289928) (lf 117108525670547) (lf 117108525670547)) (lf 1450033) (lf 123709622509769) (lf 3244331)) (node (lf 51129505521677) (lf 105565197238424) (lf 15504007331) (lf 3277149))) (node (node (node (lf 11074084997) (lf 98966247473176) (lf 11074084997) (lf 11074084997)) (lf 1351717) (lf 97926681079912863791333380) (lf 8657952877)) (node (node (lf 5435957257) (lf 116560312827956) (lf 5435957257) (lf 5435957257)) (lf 8560081976655523119240) (lf 5839151123) (lf 3178761)) (node (node (lf 1237015) (lf 125358687682646) (lf 1237015) (lf 1237015)) (lf 106114751783085) (lf 1810643) (lf 3473719)) (node (lf 1302559) (lf 855787295844155546) (lf 1062977070778040516) (lf 3457383))) (node (node (node (lf 1630343) (lf 98966515908636) (lf 1630343) (lf 1630343)) (lf 88255274378863047984037892) (lf 126458200121478) (lf 1007667)) (node (node (lf 5570207763) (lf 126456320278586) (lf 5570207763) (lf 5570207763)) (lf 11068532859376786292772) (lf 12544200348022960848916) (lf 3424531)) (node (node (lf 48929945346069) (lf 17047535718) (lf 48929945346069) (lf 48929945346069)) (lf 12148170899) (lf 14832803997) (lf 3178821)) (node (lf 12819095707) (lf 139101174472861) (lf 1044962122311188646) (lf 3539315))) (node (node (node (lf 7379454317793297612932) (lf 102265856147496) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 125906229436549) (lf 128107132035269) (lf 14020102025499227553884)) (node (node (lf 29139004465171) (lf 14227767363) (lf 29139004465171) (lf 29139004465171)) (lf 4228259887) (lf 12617996333166656798742) (lf 3490077)) (node (lf 32437539397651) (lf 4228276263) (lf 123710025113761) (lf 3342667)) (node (lf 106113677910169) (lf 106115691405487) (lf 1117020815994978472) (lf 10470088732)))) (node (node (node (node (lf 1335443) (lf 15301640199) (lf 1335443) (lf 1335443)) (lf 2886000675) (lf 581699) (lf 139104127590573)) (node (node (lf 1302673) (lf 117659287601196) (lf 1302673) (lf 1302673)) (lf 22542605918217) (lf 647239) (lf 3227907)) (node (node (lf 117108525703317) (lf 15301640271) (lf 117108525703317) (lf 117108525703317)) (lf 3288719401) (lf 136903762043033) (lf 3440941)) (node (lf 88521223397525) (lf 1531963) (lf 59930162274341) (lf 3318163))) (node (node (node (lf 13221601413) (lf 109961363914776) (lf 13221601413) (lf 13221601413)) (lf 29140078338083) (lf 125908377182341) (lf 8657936465)) (node (node (lf 10805715085) (lf 126455917625396) (lf 10805715085) (lf 10805715085)) (lf 58827831877675) (lf 1761491) (lf 3195149)) (node (node (lf 47830836387863) (lf 17047404630) (lf 47830836387863) (lf 47830836387863)) (lf 864788446912512144) (lf 1728667) (lf 3391803)) (node (lf 6375612447) (lf 139101174472891) (lf 1062977070777794724) (lf 3285391))) (node (node (node (lf 40134925950981) (lf 109961632350236) (lf 40134925950981) (lf 40134925950981)) (lf 99517413499043) (lf 44535120453641) (lf 1666398938913718322)) (node (node (lf 10403094675) (lf 12885450816) (lf 10403094675) (lf 10403094675)) (lf 130304007577771) (lf 121510599237781) (lf 3277079)) (node (lf 10330320810210796666888) (lf 1482805) (lf 139103322218653) (lf 3342663)) (node (lf 1318945) (lf 139100905906333) (lf 128108608659657) (lf 3219847))) (node (node (node (lf 42334217805837) (lf 11274936360) (lf 42334217805837) (lf 42334217805837)) (lf 1368103) (lf 7969930299079227113608) (lf 1711438235534458972)) (node (node (lf 46731190542357) (lf 15435874371) (lf 46731190542357) (lf 46731190542357)) (lf 7449468971) (lf 999917878962176150) (lf 3277089)) (node (lf 102815008792731) (lf 170427658059798) (lf 1013431976714764448) (lf 3375445)) (node (lf 106113677893785) (lf 140200686117023) (lf 1941613) (lf 11543830572)))) (node (node (node (node (lf 1409359877) (lf 2031751) (lf 1409359877) (lf 1409359877)) (lf 11476967587) (lf 46734412161093) (lf 1957999)) (node (node (lf 1433759) (lf 16644407340) (lf 1433759) (lf 1433759)) (lf 1333088032240467976) (lf 5436448841) (lf 3293443)) (node (node (lf 99516339626117) (lf 117661971955796) (lf 99516339626117) (lf 99516339626117)) (lf 3288703017) (lf 136903762026697) (lf 3391797)) (node (lf 103914654638229) (lf 11585104751532957843482) (lf 13134568224772871192612) (lf 3391845))) (node (node (node (lf 7231862348606289805445) (lf 15033630744) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 24741763391493) (lf 1630279) (lf 1657395038999380048)) (node (node (lf 14026940553) (lf 105565599039546) (lf 14026940553) (lf 14026940553)) (lf 102816082665643) (lf 51132995625029) (lf 3211535)) (node (node (lf 84023517438318590189256710) (lf 16913268860) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3557187619) (lf 51132995575837) (lf 3277119)) (node (lf 4228112407) (lf 103916399599773) (lf 1612349146651181094) (lf 3441009))) (node (node (node (lf 40134926082057) (lf 15033663516) (lf 40134926082057) (lf 40134926082057)) (lf 95119098552453) (lf 48933703852041) (lf 15168323762)) (node (node (lf 14161207443) (lf 117660629778496) (lf 14161207443) (lf 14161207443)) (lf 6936768500368374268044) (lf 990910679573217428) (lf 3473689)) (node (lf 10330573015638421438472) (lf 1387137825643986964) (lf 15101321431) (lf 3457353)) (node (lf 18143888220177) (lf 4362592315) (lf 128108608430249) (lf 3441021))) (node (node (node (lf 95117487743109) (lf 125355600674856) (lf 95117487743109) (lf 95117487743109)) (lf 56628003282983) (lf 647245) (lf 16980345020)) (node (node (lf 29139004465157) (lf 13422420040) (lf 29139004465157) (lf 29139004465157)) (lf 11879702699) (lf 1777753) (lf 3309863)) (node (lf 12550643867) (lf 16711688373) (lf 1859683) (lf 3490133)) (node (lf 123708011454621) (lf 1581121) (lf 59930565189677) (lf 12483354682)))) (node (node (node (node (lf 4630618117) (lf 2080903) (lf 4630618117) (lf 4630618117)) (lf 12013854883) (lf 55530236715013) (lf 13503516619794991923246)) (node (node (lf 2214731789) (lf 105565196386356) (lf 2214731789) (lf 2214731789)) (lf 15637749927) (lf 14027391120) (lf 3482023)) (node (node (lf 6641530511650192507012) (lf 16644735060) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4362477609) (lf 136904298930329) (lf 3522869)) (node (lf 8117414157133615939732) (lf 105015911276699) (lf 125909316706469) (lf 3539301))) (node (node (node (lf 581639) (lf 138548666662936) (lf 581639) (lf 581639)) (lf 55528088969221) (lf 98531217821735768159698950) (lf 1657395038999150640)) (node (node (lf 7674638256168252833928) (lf 116560715481146) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102266259734699) (lf 51132995510293) (lf 3326223)) (node (node (lf 963857191877664902) (lf 138553766936676) (lf 963857191877664902) (lf 963857191877664902)) (lf 417811) (lf 15101305045) (lf 3440961)) (node (lf 10805829783) (lf 106115557138589) (lf 128108608643271) (lf 3359091))) (node (node (node (lf 92918464454789) (lf 138548935098396) (lf 92918464454789) (lf 92918464454789)) (lf 125905424130181) (lf 12101460473106039095304) (lf 8389615675)) (node (node (lf 1220629) (lf 16644571200) (lf 1220629) (lf 1220629)) (lf 8707709976289488437388) (lf 1761367) (lf 3244315)) (node (lf 10805780629) (lf 12685058213) (lf 123710025162911) (lf 3195211)) (node (lf 10625473221738958618640) (lf 4362592287) (lf 136904835670185) (lf 3383707))) (node (node (node (lf 94567664820356) (lf 17047027752) (lf 94567664820356) (lf 94567664820356)) (lf 88859811084653856798556166) (lf 6241787981) (lf 17114710206)) (node (node (lf 86321931657363) (lf 125357748158536) (lf 86321931657363) (lf 86321931657363)) (lf 16040452267) (lf 48933972287513) (lf 3457321)) (node (lf 1286173) (lf 12953395353) (lf 7181492323) (lf 3473751)) (node (lf 123708011454609) (lf 1441222253865320480) (lf 7315693613) (lf 13422362631))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13524a7c31b07f9 0x19341b649518852 0x18742db495389c6 0x79404c495584fa) (w 0x1f5438b495783ea 0x256e390836c92b3 0x1c624aec65f0cd1 0x152c339495f8d3a)) (q (w 0x1a3c3e4876092c3 0xfd24b1c00308f6 0x1dc24b2c08f0122 0x49c1b649678faa) (w 0x1d0e351874292d3 0x1e6a4b5c33306a5 0x25be38d896d8f76 0x1a4434749718b26))) (q (q (w 0x1ac44b9c0030d23 0x6340c5807302ce 0x1a343e786b68d63 0x1cfa4bac0030116) (w 0x3c13449778f96 0x1f7c3904269800e 0xdac4bdc73b12f3 0x25f6189827907f6)) (q (w 0x195a3d0c7df0f41 0x1f543e9497f8966 0xffc4c0c73d0fa7 0x261619a83529307) (w 0x1f5a4c3c6a10eed 0x19b41a9898992be 0x8f41a8498b866a 0x7ac0ff8098931b)))) (q (q (q (w 0x26461218350931f 0x2624c9c23506a1 0x1afa0f3c1e703f2 0x1d3c0fcc08b0d36) (w 0x1afe03c82de8d37 0x1a9a4cac11b06c9 0x22c02d86b50f9a 0x1efe3df864e80b7)) (q (w 0x19aa4cbc1fb0131 0x10c42d549998a72 0x135a4cec5851337 0x1c724cfc103095a) (w 0x1f7c3e849a1930e 0x26963ea86d29347 0x269e0a987178e2e 0x1c7a4d4c4a909d9))) (q (q (w 0x9e42db49ab8d46 0x26be24a863a935b 0x1c924d8c4ab0cad 0x47400847258f96) (w 0x99c00849b38212 0x76420149b584a6 0x71406a813a936f 0x26ee25686569373)) (q (w 0x1e92395c6a30e55 0x42400847a58f96 0x26fe3e987b4937b 0x100a4e0c4a909e1) (w 0x260420149c38e7a 0x271e2a584d6938b 0x271a4e4c5510ced 0x151433b49cb8a26))))) (q (q (q (q (w 0x273e2a684d6939b 0x25ec1b649d18a26 0x194426585aa93a7 0x1adc3e7875e93ab) (w 0x1b424ebc08b08f6 0x195a390c7210fbe 0x16142d549d98b0a 0x27764bc86f893b7)) (q (w 0x196a4bec3d712f9 0x157433e49df8b9a 0xdf41bc887a93c3 0x27961e0867693c7) (w 0x1c3c3ccc7cb0f31 0x27a6402809893cf 0x27ae1c2837f11bd 0x27b61c283791161))) (q (q (w 0x1cf2382c7cf0e09 0x183c33a49ef92b2 0x1c643e5870e93e3 0x1c363ea870c8e1f) (w 0x19b236ec7cf0db9 0x157427749f38a72 0x27de29c866e93eb 0x19d24fcc4a30989)) (q (w 0x11c24fdc60f078a 0x12ac26b4435886a 0x27fe1f5868093fb 0x182416589e70b31) (w 0x28061f583a493cf 0x1e5a501c2a90751 0x28163da87978faa 0x1f64388c7bb0e21)))) (q (q (q (w 0x1ba635186e8940f 0x1f6a504c69f0e35 0x1ed432047db8f26 0x1e6c3dd87749417) (w 0xfa61f48098941b 0xd6203ec07d05ad 0x13143bb86a10e3a 0x28464b78594941f)) (q (w 0xccc1aa4a1386aa 0x285e21485aa942b 0x19a250cc7bb0fb1 0x2732503c2cb140e) (w 0x19143354a1b878a 0x197c3354a1d898e 0x288629c8687143f 0x13c2511c3d71185))) (q (q (w 0xf5c1fd4a258882 0x28a61dc89cc944f 0x1a02515c6871291 0x14cc3394a2d8386) (w 0x27bc1ac4a2f8bde 0x1f543724a318806 0x98c30785a88dcb 0x28d612783649467)) (q (w 0x19da51bc5830b4d 0x1c6c1ac4a39878a 0x28ee2ca879b0d3e 0x26251ec9ef0805) (w 0xd240084a3f85fa 0x15642b74a418696 0x29161ea83a49487 0x1312523c2b905b1)))))) (q (q (q (q (q (w 0xfbc04c4a499342 0x7c446c4a4b87da 0x293e1e38676949b 0x194426b4a518aa2) (w 0x29561e6867694a7 0x20dc41f8a578a9e 0x296e2a7867694b3 0x19da52ec68710f9)) (q (w 0x70451f4a5f8776 0xfa251fc3a50752 0x12a426b43e987ce 0xea2531c55114c3) (w 0x15742b74a658572 0x29a60b7809894cf 0x262535c55d0d01 0xd5a536c3f107e6))) (q (q (w 0x1a0449c4a6f866a 0x70e0f481c30382 0x1b9a526c1ef1499 0xec41d246e78d42) (w 0xcec1eb839494e3 0x1d7e3af847a94e7 0x29a253ac4290b4d 0x29a61d183a5056e)) (q (w 0x19aa2b2c5650131 0xae41d14a778c8e 0x1f5c3bb8a1c94f3 0x1c6438e869d0d42) (w 0x1dce3e587728d43 0x8f449e4a1d8fae 0x25bc1a84a7b9162 0x190c323859514fb)))) (q (q (q (w 0xd4c32684c494ff 0x138a540c0f509fe 0x19442e34a838946 0x1f5a542c441144a) (w 0x175c2214a878f96 0x9ec4ba4a89888e 0xdb41b5813304fa 0x2a362bc85929517)) (q (w 0x11ea547c33506a1 0x13623aec68b0eba 0x25e43e84a918226 0x2a5625584d49527) (w 0x13b24d1c9a30e59 0x16aa54bc557095e 0x16aa12fc25f085e 0x2a662c184290b9e))) (q (q (w 0x2a6e2a284ab09b5 0x3f434487cd0d91 0x1ebc39b46c98006 0x15c24d47378d76) (w 0x1a2c375876903be 0xa6c178808b0d6a 0x1dea345c0ab052a 0x3d41ac477b8fbe)) (q (w 0x152c28984dc953b 0x2a8613c8296953f 0x19a2551c2790529 0xdba552c5930c86) (w 0xff2553c03b007a 0xf5c554c6691302 0x17544314aab8cbe 0x15e4121823d112a))))) (q (q (q (q (w 0x2aaa556c5910b32 0xc6c3018aaf8d0e 0x2ace13c836a9563 0x265a542c5d31509) (w 0xcd44c9499783d2 0x2ade28789de956b 0x2ae633686430b25 0x1a7434f87d70f36)) (q (w 0x1b5234ec7190e36 0x10b42d54abb92ee 0x2afe2a08672957b 0x1d8a560c7930db1) (w 0x1e1c34ac47b0d2a 0x1e1e11b829a8ec7 0x16a2561c0f50989 0x15c0ab4ac58ba2))) (q (q (w 0x176432d4ac789fe 0x2b2e18d84029593 0x1312566c41b13f1 0x164a567c5950c92) (w 0x1662568c5790bfe 0x15e42c84ad38836 0x2b5e3cb86fa95ab 0x1b5a3b8c9a50ee1)) (q (w 0x55c4d2c6ff0f76 0x2b6618f80570536 0x11ea56dc1d907fd 0x25dc37e47618ec2) (w 0x2acc4ee829892ef 0x2b7619d83d704f2 0x1bf256fc26306c9 0x25dc14d46fd8f96)))) (q (q (q (w 0x1da43e686b495c3 0x1a7c37f4ae38116 0x2b962e9865a8d3f 0x2b9e39f87251565) (w 0x1a96352813112b5 0x1b6a35bc6b70115 0x1f2c36a46a38d46 0x1b6e2fd86688dab)) (q (w 0x1e6a36cc7db0db1 0x19a42c8879b9432 0x256e2fd85908fb7 0x286619683270131) (w 0x2502574c4390b71 0x4c41b64aeb8bf6 0x26fe4df864095db 0x176c5754aef8cd2))) (q (q (w 0x2bc650e84c295d7 0x282437f4af38cda 0x282632684c28dff 0xa6256ac41b15a9) (w 0x8f450a4af584f2 0x4b4094897495ef 0xc07081e095f3 0x1f243e6868f0dd6)) (q (w 0x1a3e04586b90d6a 0x130a57dc33306a1 0x25ec5764afd8c8a 0x2bfe1eb833b07f6) (w 0x2c062bf858112c5 0x106c2628a0d0b21 0x164a581c4a309f2 0x192c3368b058f36))))))) (q (q (q (q (q (q (w 0x19541b24b078c8e 0x372585c4d91613 0x15142984b0d8962 0x2c46199836e961f) (w 0x55c589c71706a5 0x2a8c56b8592962b 0x2aec2014b178af2 0x8f414d4b1982aa)) (q (w 0xd0c1d883649637 0x2bb44bd83fe963b 0xd4c38b814e963f 0x2c8e25484d89643) (w 0x130a3b3c76708f5 0x2c9e1a98b259342 0x2ca62dc87a10df1 0x552595c50909dd))) (q (q (w 0x2c82596caed0e42 0x13c2597c1310666 0x3b45904b31895e 0x1dec3a84b338666) (w 0x2cd622c84e10ea3 0x161c32b4b378872 0x1aae3e486aa9673 0x54a59dc12902a5)) (q (w 0x1f243a44b3d8262 0x1f3434480028e93 0x2d060b9819e967f 0x19aa5a1c2b90449) (w 0x13ba38cc719150e 0x1c641a94a87824e 0x2d1629286808e33 0x20825a3c4a309c9)))) (q (q (q (w 0xccc4c94b4981f2 0x90c11a88769697 0x2c1c34e8350969b 0x149c29284ec969f) (w 0x2d4e25184c296a3 0x25aa5aac5ef0b5d 0xa5238fc7450e3e 0xd4a5abc3550dfe)) (q (w 0x1dde3bb87930e3a 0x292c04c83270815 0xeb41f5840a96b3 0x2d7603c819a96b7) (w 0x29025afc5290749 0x14a45af819b00f6 0x2d8e1998ab296c3 0x1aea5b2c23d1125))) (q (q (w 0x1cdc04546bb8f5e 0xc3c190873787ca 0x2da622084f296cf 0x1c625b5c0f912d5) (w 0x1f34375471981f2 0x20e25b6c08b0d6a 0x19aa5b7c823047a 0x15743424af195e2)) (q (w 0x2826504835296e3 0x5a400186910dbd 0xea236fc0fb0d23 0x12cc06e4b739482) (w 0x1efe3ef87be81bb 0xe9a5bac1730749 0x1f3437a4b7782ee 0x1a2600182470d12))))) (q (q (q (q (w 0x164a5bcc1770749 0x16141124b7b8c96 0x1cb63ef872c96fb 0x1f741ca87450e65) (w 0x1662399ca1f02ca 0x154c3424b7f92da 0x2e0e20d845c9703 0xa5c2c2c305ad)) (q (w 0x8ec4b9468d8d1a 0x1c625c3c339066e 0x1aec04547198a72 0x128c09884e28d77) (w 0x2e2e57e866a9713 0x2625c6c5790b6d 0x10c4dc4b8f893a 0x2e4617f82bc9373))) (q (q (w 0x4f2033c04100cd 0x114143413d8086 0xa260228288850f 0x4ea09fc043027d) (w 0x10c0a0413b8086 0x18e02080628283 0x192030c04100c1 0xec09b40658082)) (q (w 0x126e246849a826f 0x10f221dc03f0875 0xfc21f443d807e 0x16601c8058887f) (w 0x1552212c40d0849 0x124c30f45558922 0x109e20684268c3f 0x2a1213fc03d04fd)))) (q (q (q (w 0x12ac5874a858a1a 0x2e2627d8b88961f 0x2c0202dc03900b5 0xec57c4b018826) (w 0x2d9e18f8b6695f3 0xa345c48d0d15 0x1a4c00146998d32 0xe34b80028d27)) (q (w 0x22a34bc6b90115 0x1af404546b58d6a 0x2b636080ac8117 0x32a35cc6c50195) (w 0x1b0c06546bd8d8e 0x84e37982128197 0x193a23dc76508f5 0x1f0c32746c18f82))) (q (q (w 0x1b163e3864e8d87 0x32a327c7c50c9d 0x1f7c10940cb8fbe 0x1b1e3dd87568427) (w 0x1ee2379c7bb0f4d 0x1eec05647578f76 0x1d663c98758815b 0x1cba3b2c7930f01)) (q (w 0x1f5435c472f8faa 0x1b063ea86c08d73 0x1af23aac7cb0ea9 0x1f2c36146bd8f96) (w 0x1c4e3a287128d87 0x1e22381c7450e05 0x1f3435a47458f9a 0x1abe3e786ae8d6b)))))) (q (q (q (q (q (w 0x1d7a346c7cf0d19 0x1f243a6475f8f9e 0x1b363e486cc8e9b 0xa349c7af0d25) (w 0x1e3c04540038f1e 0x11ee3c7847a8117 0x1b8a359c7390d65 0x1ce437846e38e72)) (q (w 0x1c2e39c870a8de3 0x10ea34cc7390d31 0x103c21e443b881e 0x10fe207843e887b) (w 0x10f221dc48f0875 0x123c21f443d891e 0x1ce63fe8010887f 0x423c0c0470021))) (q (q (w 0x1fbc00847899002 0x1e4e3f580108f1f 0x423d3c81f0021 0x1f9c00847af9022) (w 0x1eee40980108f73 0x423e0c8090021 0x1fcc00847c3900a 0x1f1e3fd80108f8b)) (q (w 0x423e4c8170021 0x206c00847cb8fc6 0x1f3e40680108f9b 0x2d823eac33b12f9) (w 0x6b434547df876e 0x1d8430382468d17 0x91e59f89730dea 0xdaa0bdc17b0021)))) (q (q (q (w 0xccc1b646f58666 0x210c11e88588fc7 0x1fbe32a84da8fcf 0x1d82400c52916e5) (w 0x19bc334853b0cba 0x2640b783a6900b 0x17ec43b481f87d2 0x2d862be87be92fb)) (q (w 0x207a5b9c57b0f7d 0xc9e1d68327065a 0xcde19b833912e5 0xd4c40fc9590e45) (w 0xb7a5c9c3330fc6 0x2e5621780350c22 0x2e5e25585590a61 0x2e6618885f313ad))) (q (q (w 0x23ac486880b12e9 0x2e7649882331737 0x2e7e1db807905ad 0x3560e280d50281) (w 0xcec0e2c27506d5 0x2e8e11c829a9743 0x266a5d2cabb02ad 0x19025d3c5cd0b06)) (q (w 0x1a6c21f4ba98636 0xddc46c4bab891e 0x9c41148296975b 0x2ec618b8640975f) (w 0x13925d9c37711c5 0x22ca5dac7290eca 0x2ee64708bb786ee 0x22dc46589e51139))))) (q (q (q (q (w 0x2ef620e84c89777 0x2a325dfc239162d 0x9c457c4bc18472 0x2e861f08ba09787) (w 0x2f161ea85530d01 0x1dec5e3caed1712 0x9d45e14bc992f2 0x25142e989049787)) (q (w 0x2f3618983fc9797 0x8e45e7c5ff15a5 0xc38482b097a3 0x25325e9c5eb0007) (w 0x143432d4bd58aba 0xff25ecc5d317af 0x3d41a94bdb863e 0x2f7e4ac899297bb))) (q (q (w 0x2f8608b81050f91 0x130a5f1c05512e9 0xd3c1c34be5894a 0x2fa62848a6697cf) (w 0x2fae18a806b0595 0x2fb64478a6b1121 0x2fbe25281290195 0x4c4261818702a1)) (q (w 0xa5a0c3c4fb0946 0xa441654bf18096 0x4c40c3836f02a6 0x14457c418789f6) (w 0xa6a148c15702a2 0x207c1aa4bf380ae 0x2fde2f7867297eb 0x13fc32d85d31175)))) (q (q (q (w 0x106c5674bf989ee 0x2ff62868ac897f7 0x1eda5ffc5790b71 0x9e45ff4c018eaa) (w 0x1a5c3a6843c97ff 0xf8413c805700a2 0xdbc272815307c6 0x25e43bd8ac115da)) (q (w 0x4c419d87150e3a 0x15543a286ea9807 0x2e2402881af03c2 0x2b043b2815302a2) (w 0x1bae09884fb0e52 0x1d1641081890595 0x154c602c4950ae1 0x19f41828680980f))) (q (q (w 0x302e30b86389813 0x1d5c6054c0d8bde 0xc0c3124c0f8cfe 0x16a2608c5c30b8e) (w 0x18e2609c5830b9a 0x1dec3684a05940a 0x305e0ec8856982b 0x1a0260cc2390b25)) (q (w 0x22d44558c1b8ab2 0x307e28488c2983b 0x164a610c51b1185 0x1e5c3a94c2392da) (w 0x309e379871a984b 0x1c2614c23517e5 0x30ae561801f090a 0x19fa616c6ff0535)))))))) (q (q (q (q (q (q (q (w 0xe40a94c2f9816 0x261c5614c318076 0x8d45b24c338e3a 0x2fee27f8bfa96cb) (w 0x30d646c850911ad 0x231a61bc59311d9 0x1ab261cc5d30af2 0xb1c03882af0eba)) (q (w 0x59c1cc4c3b8596 0xd543268ac2987b 0x1e7c3ce89ab130e 0x185c33f4c3f8b2a) (w 0x27bc1a84c4187aa 0x25c047832e9887 0x15dc13785c4811f 0x164a622c593052a))) (q (q (w 0x2f72623c5f10af6 0x146c5644c49866a 0x313611e8bfa9897 0x17f43b04c4f81ea) (w 0x314e1fb838698a3 0x311c2cc84210ebd 0x315e5b681e098ab 0xf6618683d907f9)) (q (w 0x31660ea83db07fd 0x316e208840d0989 0x317626184830989 0x8c14d4c5f8ebe) (w 0xbcc31f40238096 0xd045b0842698c3 0x1d9c3ae86990e8e 0xf2c1e68844884f)))) (q (q (q (w 0x1234249863e96c3 0xec01c815498c7 0x319e2c085b898cb 0x25cc35b861b0ec1) (w 0x6414c461b8d1a 0x7740ab4c69852a 0x8b42c94c6b80a2 0x31be19b876098db)) (q (w 0xf1454e82351105 0xc5c18f888498e3 0x31d61ea867e98e7 0x299a63bca6b1215) (w 0x75c0ab4a678a0e 0xc5414d4c7980a2 0x31f623e849a98f7 0xbcc571cae30935))) (q (q (w 0x131263fc6390c82 0x1d9c34c84a501ca 0x32062fe85f10b1e 0x1d7a641c0e512c5) (w 0x31566238c550bfa 0xa62642c3e306d9 0xa6a643c29b0412 0x16b2644c04b047e)) (q (w 0x16140084c8b8b0a 0x323e0ee8696991b 0xdb2642c12d1909 0xa52648c36b1786) (w 0x1e1a114c22904e2 0x1dec27247878096 0x325630c85b49927 0x218a64bc4af0cad))))) (q (q (q (q (w 0x203c4eb4c998636 0x275a64dc90f11da 0x327644587ed110e 0x327e6188c5b13ad) (w 0x32862c185cf0b51 0x18da636c57d18d9 0x199a651c48d0926 0x1f3a652c5350c02)) (q (w 0x329e42b8105022e 0xe52654c1b10729 0xef44224cab86d2 0x1d8c29e4cad877e) (w 0x1d8e0ee84028a7b 0x23ac4eb4caf863a 0x23d44eb4cb19016 0xcec5594cb3903a))) (q (q (w 0x1adc115868c996b 0x108c11f8ace996f 0x275a65cc79712ce 0x197429a81d505ea) (w 0x19a4337840307fa 0x1c1435b4cbb995e 0x32fe1b48298997b 0x33063f2884d13ad)) (q (w 0x330e3b0857d12e5 0x3212662c6490b71 0x15ec2c84c858676 0x33260d58152998f) (w 0x2662665c1a90729 0x4143e14ccd8cbe 0x332c1ff4ccf822e 0x156446643db87b6)))) (q (q (q (w 0x33462bd8c189997 0x18e2669c4a50989 0x231265dc31f1976 0xcb435f4cd58bf6) (w 0x216c08287ba8d7f 0x23f4220892499af 0x32c64868cb08883 0x195a66cc3d50d05)) (q (w 0x1a5a66dc4b3068e 0x15ba66ec3e307c2 0x1312235c57108d6 0x125c11f86491906) (w 0x1644651803f081e 0x11846368599198e 0x1dcc3cc875708ba 0x19a43eb87d90eaa))) (q (q (w 0x13fc02b85fb0836 0x228c2e988ae9907 0x2d4e27d8b529947 0x337e1a383450f91) (w 0x1dd24dbc31f136d 0x1ffc5714ce18d8e 0x4141b24ae3891a 0x13ec4fc4ce38792)) (q (w 0x216c08b8cd693f3 0x211c1e1888099af 0x22441e1885699cb 0x2410a899a99cf) (w 0x171c2e18621050e 0x1d943944ce98b06 0x33b62a984e099d7 0x33be07781d9158d)))))) (q (q (q (q (q (w 0x5a4371c6e30ecd 0x33c61c983950bd2 0x1302679c3950192 0x106c67ac5910c92) (w 0x13143b8815299ef 0x33ee284865a99f3 0x170c67ec303050d 0x182460c4cff8b8e)) (q (w 0x340e4c48a1e9a03 0x26241a84d059892 0x17ec11e8d078cd2 0x25b43ec86689a13) (w 0x34361e1840a9a17 0x8d438d869f1541 0x174c4634d0f9326 0x23042ae88cc9a23))) (q (q (w 0x1ecc2a9877b1712 0x146c2ba84950c82 0x1ed465d4d1388d6 0x25b43cb87430fb2) (w 0x106c32185910f3e 0x17ec68988bb1906 0xc7c45e88b90fea 0xf7c1ee86b69907)) (q (w 0xff42f9875f1977 0x1d043348ca5195e 0xa6437d869f0fa6 0x22f445c87f504f2) (w 0x186a652c057063e 0x1264095812f04e6 0x16e42da841d082e 0x1eac22e845f168e)))) (q (q (q (w 0x13fc02b875b0f06 0x1c0c57a42738872 0x23345f488c104e6 0x231c02b8ca50c86) (w 0x23142ec85cd1176 0x22f445c87f51906 0x1d4422f4417863e 0x154c24a84e10c37)) (q (w 0x230a3a8c56f0aea 0x227220bc8bf082e 0x164c11e8c8386ee 0x185c63a836a994b) (w 0x11aa689c2790b6e 0x320a665c8c31996 0x128c0988cf901ea 0x345627f80570836))) (q (q (w 0x231c21c86590ea1 0x128c68a88c50b9a 0x15c4618be91182 0x22dc66588bb09fe) (w 0x233445f8829082e 0x1d464e2866e882f 0x26a24e2c65109b1 0x27142d54ccb8aba)) (q (w 0x193427049c58852 0x1ea439587651566 0x345613c85b90f56 0x19245598ceb09c1) (w 0x1a3268acd150c96 0x2c5a68bc33d067e 0x346611c83170bfe 0x4be097812b12e9))))) (q (q (q (q (w 0x334268dc4a712c5 0x14fc5214cd18bee 0x15d42b08b8e9487 0xcc2194b8f8ade) (w 0x347e26a8d1d89ae 0x16ec690c6f30e4d 0x4ea691c2791566 0x1a6c21d4d25837e)) (q (w 0x54463c8131025a 0x1e8435189550b72 0x1a6e13c876f0ef2 0x320261fc23d187d) (w 0xa54693c591045a 0x1e8c38187971972 0x1d343b04d298f56 0x16dc2dc86190876))) (q (q (w 0x13244fc85371a52 0x15e407782790d36 0x2edc47081d9063e 0x244c4798819187e) (w 0x278234dc57901de 0x1e842db894d0c2e 0x157466c49e184f2 0x185c313894d0802)) (q (w 0xdc468b8cba8c4f 0x32ee3d5872b06de 0x52402886270b6e 0x1e5414c8c890b22) (w 0x9e44f086f90e76 0x23cc40c81d9063e 0x13ec49685791226 0x2edc11e8a3a99b3)))) (q (q (q (w 0x3bc34d8cd911c2 0x1abc35b469b8af2 0x62c0c681b300e6 0x1abe1998b5680e7) (w 0x4c40a84cd9847a 0x189c49684fb1a53 0x1e84560873f0b6e 0x2a8c37c87010dfa)) (q (w 0xc7c13c8579162e 0x1db424d863a8c4f 0x4a43d086990f66 0x31e40a889550c3a) (w 0xf7c35b42918522 0x2be41b783711a2e 0x1a7c4aa829900a2 0x1b4436b89790f42))) (q (q (w 0x2a5a3b6c31f04f2 0x52465d85b9086e 0x278437c829900a2 0x1db414884fb125a) (w 0xc7c313822d0b1e 0x244c479881903b2 0x1084211857901de 0x9e428d84490d36)) (q (w 0x26ac57b8bb68293 0x18ac4b842918f56 0x2edc11e8cd915ee 0x52447082910b6e) (w 0x16c42bc85e304f2 0x162c145893701de 0xa4652483548293 0x8f461f864b0c92))))))) (q (q (q (q (q (q (w 0x2b046778bb88b1f 0x192411f8d268c4f 0x13fc07784c517f6 0xddc470469b8836) (w 0x1a6c3bc86a319de 0x163c45986270f3a 0x174c48284ff0836 0x23cc40c8149128a)) (q (w 0x2bd20a4c0ef1226 0x25145db88e1063e 0x176448280570b9a 0x189e3808149127e) (w 0x9ca34dc05715e9 0x2d1c20e812b1602 0x128c21c89f918ba 0x1dec35184ff01de))) (q (q (w 0x9ce36989670da2 0x4a43b6c23b196d 0xccc1b78aa1025a 0x1a6c190830f04f2) (w 0x15c48988f31032 0x14245ea84f28d37 0x1c0434d862693c3 0x24142e689450e52)) (q (w 0x189e0a4893f0bb2 0x117c2708533180d 0x13fc251843916a6 0x1a6c4f0892c8d37) (w 0x2b1c0a981cf024e 0x1d9402b84ff01de 0x189c5608759130e 0x17644a28905088a)))) (q (q (q (w 0x206c0a4893f0b9a 0x259c5404149926e 0x28142c8462792b2 0x16d431484588d37) (w 0x1dbc3ba87a10d8e 0x13fc21c8b0313f2 0x4ea314c41b0af2 0x281653589e18392)) (q (w 0x157427684f30962 0x24b44a68a498a12 0x2514222893f0c52 0x177c2ea85db120a) (w 0x3bc49b814910fa 0x2e220a4c1431036 0x2dd2314caed19d6 0xd2453c4a818696))) (q (q (w 0x6400d829094f3 0x2bd612283548523 0x28c420180191749 0x14144d44a3181e2) (w 0x2c0e3ab87409603 0x19da361c6c30fad 0x151426b4b758a96 0x2ede32a84d6974b)) (q (w 0x171a570cae10805 0x25dc14c4bb98b06 0x2f5629f84dc92ef 0x2fca603c3df12e9) (w 0x26940aa4c3f863e 0x19da4d2c0570536 0x1cfc1fd4cb78a82 0x33ae3b287a89977))))) (q (q (q (q (w 0x195a68ac4391a29 0x230a693c0d301a2 0x33ec4604d2b8a26 0x30540a84d2d9186) (w 0x1e846894d2f89c6 0x2c0c31c4d1392f2 0x34ce2a286729a63 0x220c1218c331539)) (q (w 0x30ce1e683cf113a 0x27e43bc86a31a51 0x30cc42480ef03b2 0x30ce27c841b0946) (w 0x542694c7bf0e29 0x76426187718ee2 0x34de28d865a9a6b 0x227407c827919b1))) (q (q (w 0x29ac4664cd986fa 0x21240ec83fb07aa 0x164c2ff8883079e 0x1c6c4af896d0e7e) (w 0xc7c11e80f506b2 0x34641e788829a73 0x34e44148cd91092 0x233266cc579063e)) (q (w 0xe142ef84451492 0x1fdc2d88cd910ce 0x163e07a858e99b3 0x2b6445d4d3997f2) (w 0x272a56cc5d317f2 0x1c0c5f949cb8956 0x184c55f4bf98f3e 0x10545bf871a9a77)))) (q (q (q (w 0x12ac07684d506b2 0x17bc69d83cf1092 0x8f42a58659157e 0x2dfe43388c5113a) (w 0x19dc5bf83611395 0x105454a49cb8a96 0xd4438d896d0b32 0xdf444e823d0666)) (q (w 0x17bc43389cb1052 0x152c55f8659118a 0x13f421c8c929397 0xd4c46087150262) (w 0x135406f84a10952 0x2dfe199854b153e 0xcc1a68a531361 0x2dfc21980070012))) (q (q (w 0x227441488bb118e 0xdec1c285df0baa 0x272e32c854b1396 0x22745bfc37b10cd) (w 0x220c2cc8aad0472 0x219c5e088c69927 0x106c45d85df0ba6 0x2bea649c8831926)) (q (w 0x2b644634d3b8486 0xc4c07781d9162e 0x219c42488290472 0x22741bd83cd06fa) (w 0x324c3cf89ab1a76 0x2afc2f788b71106 0x32dc4e588bf118a 0x164c61c88ba95b3)))))) (q (q (q (q (q (w 0x33644604c3995a6 0x20a445d88c71866 0x33661c285df0baa 0x8f41ac896f1871) (w 0x3e466c88671873 0xf2c1e7889d1092 0x272c45f8cb715b2 0x2afc2f788b7118a)) (q (w 0x1c6c34f8aa29397 0x33ba56cc2351696 0xdf4424882904e6 0x22f456c889d079a) (w 0x9ce18d87f51172 0x23041398a95117d 0x111445d8867152e 0x176c3388883118e))) (q (q (w 0x183c2e685d90b42 0x1fdc32c89cb196e 0x2fca139cabf116e 0x283426049cb8dfe) (w 0x34f61898bbe99b3 0x188a69fc0f51725 0x1a046a0c67d060a 0x23346a2c5591a87)) (q (w 0x34fc44e4d478b62 0x1564340837b07aa 0x171c181862519d2 0x110c25a85830b86) (w 0x20a409887f70a36 0x351c463865b0a3e 0xc0e1398cfb1182 0xc0c4628c33196d)))) (q (q (q (w 0x20a467d88c1116e 0x196c28d88bb0a3e 0x106c69c430384e6 0x196a619c8c50c4b) (w 0xc0c45f8d398a26 0x9e4688427384e6 0xc5c5f98b571176 0x212438d80ed0d3e)) (q (w 0xccc33b83c71326 0x219c11a83831052 0x198c1fb8bbb0702 0x9cc2a58a391106) (w 0x2fca181c5130cb6 0x31c465b4bbb862e 0x220c2ff8c9298e3 0x2d4c51781869927))) (q (q (w 0x3d46498cfb1182 0x2b0438a89790666 0x25b4388871d130e 0xe0c4148c710e36) (w 0xf1c4248303117e 0x32dc1e28883046a 0xddc44e838110ce 0x312c462418784e6)) (q (w 0x173467d4187830e 0x4c446388c11927 0x313c0a98d0f118a 0x61c45d84ff00ae) (w 0x25b465b83c51106 0x1c7438d8ac1130e 0x227407a833318e2 0xe041bb882910ce))))) (q (q (q (q (w 0xc0c45f82730706 0x9ce3b2871c830f 0x1df2181c27916ad 0x128c26184e112ce) (w 0xdbc3908152989f 0x160c57b88c498e3 0x9bc36985c712b2 0x343e1998c7102a6)) (q (w 0x492688c5490ced 0x19f2091c123000e 0xfb431141258c2e 0x352628b8ae49a8f) (w 0x18e24c6c3331319 0x14845644d4b8bfe 0x353e2a9867c9a9b 0x13ca6a8c23d1519))) (q (q (w 0x12a426a4d53824e 0x17c62f88c509aab 0x1382628c2591825 0x183c6284d578946) (w 0x3566356807098a3 0x33409d4d5b8d6a 0x357627884ed0396 0x139a0c3c1871185)) (q (w 0x89c1b24ceb99d6 0x358620a85909abf 0x176428d88c508de 0x12424a844f1176) (w 0x17344634d63886e 0x2c6c14c88c504f2 0x359e2ae88c29acb 0x23042228d6989e6)))) (q (q (q (w 0x231409381310b9a 0x25645608af702a6 0x3d43fb86fb0e02 0x35ae02b84ff0892) (w 0x31c411d822b15f1 0x15c19982791542 0x231c2e68c329adb 0x3594190830f1ada)) (q (w 0x22f427f80571ad6 0x30ce07a865b1172 0x2b2446285fb1871 0x227407a8c331176) (w 0xe0c1bb88671052 0x61c465865b0702 0x30e621c845e9867 0x11826b5c5fb15dd))) (q (q (w 0x1ec5c24ce199c2 0x2aec0aa4b8584ae 0x2e1c1a94d6d87fe 0x19743344b8786b2) (w 0xc445cc89d71adf 0x35be2f98d6e9ae3 0x35ce2cc8a7f1a15 0x29ac4614d75847a)) (q (w 0x163e20d858e9aef 0x35e64fc8c1f1181 0x19ac5ee86451649 0x2822592c0f514ee) (w 0x1f743eb89ab0ee6 0x199a504c0f5164a 0x26fc3374b258c86 0x35ee2fd8d50937f))))))))) (q (q (q (q (q (q (q (q (w 0x1e5c5bdcb7b06a1 0x8f458d86fb12b2 0x38c1a94d7d8bf6 0x1adc34b868d066e) (w 0x36062a6856e9aff 0x360e06f853309ad 0x230a6c2c43909c9 0x106c59a4d878a3e)) (q (w 0x362e4d5898c9b13 0x106c6c6c5fb0b31 0x363e0c388cb117e 0x36460c38d8d1195) (w 0x190c2c686870cd1 0x1efa2c6c1871196 0x12842c685930cca 0x61c465853309aa))) (q (q (w 0x16e22c6cd91082a 0x199613c8aa1089a 0x16346c9c5fb0d39 0x25b43eb8d8f0a32) (w 0x263438a871b12be 0xccc0c388cb047a 0x363e18f82948b1b 0x1c6c34f8d9584f2)) (q (w 0xe0c45b83511b2f 0x36661be889d0666 0x196a6cdcd8713bd 0x13e422f4d879b0e) (w 0x1c0421c80fd0eb2 0x359409b849903b6 0x12436586cf0d6e 0x30c0b186930d1a)))) (q (q (q (w 0x1fd445c88bd01be 0x231c6cc822b0476 0xf7c1ee86591b36 0x1a1c20181cf07fa) (w 0x16344628d87063e 0xdf444e81871196 0x49c4148383116e 0x4cc6b488c081fb)) (q (w 0xa6402a869712e6 0x3f41a9871b0d3e 0x1fd445c88bd024e 0x9e422487f7088a) (w 0x19646cc822b0476 0x366c4638333119a 0xc7c1fe83df07ba 0x16344628d870d0e))) (q (q (w 0xdf40c388cb113a 0x3f64148383116e 0x1bbc4b980e703bd 0xa6402a86bb0d2e) (w 0x1c9c4ac869f06a6 0xf7c07e836f0e46 0x22f41fe840307ba 0x8ec13c87f51172)) (q (w 0xc7c3438d990456 0x23146cd88c70666 0x61c465889d0b1a 0x20a41c188b706fa) (w 0xf7c0618be281fb 0xdbc1a9829907ba 0x25e44ac86fd1566 0x3f439d873d0e7e))))) (q (q (q (q (w 0x366411d822b063e 0x23146cd88c704f2 0x1fd445c88bd0b1a 0x22741998383116e) (w 0xd4207ec82906fa 0x3352146c36b051a 0x16360c388cb0bb6 0x1a4e2c88c2508b1)) (q (w 0x20a407e838510cd 0x1b2e1c2882881fb 0x2c5a367c3831051 0x43c26e4be3847a) (w 0x3f46a688ba984b 0x190c6114cd59052 0x8f44c68d090e36 0x22741998cd5118a))) (q (q (w 0x61c465868706fa 0x219c36788b71052 0x17ec46546cb8d96 0x2312365c6cb030e) (w 0x148436586cf9592 0x3f641480fd1176 0x26ac395828d07f9 0x230a146c3330e86)) (q (w 0xa642dc86411ac6 0x25b4365c6f30eae 0x17ec18f82790d3e 0x23142bc81871196) (w 0x2fa44604c238bb2 0x73c46181310a66 0x1f6420083710cce 0x233461187410e4e)))) (q (q (q (w 0x17ec18f827901fa 0x61c46585d9118a 0x1e5c34f86ca99ab 0x191c55987230e4e) (w 0x17ec18f827919aa 0x23142bc81871196 0x10ec59446cb8bb2 0x1a34028874b0532)) (q (w 0x9e4094813115f2 0x335632386689653 0x1c9c3ec8b2906de 0x8b436583dd1846) (w 0x17ec2bc8b17047e 0x22f422485d9118a 0x61c46587f51172 0x1b2e18f827901fa))) (q (q (w 0xff2594cb711185 0x10e44608b2907aa 0x1cfc2db85b90c2e 0x1be43d088cd0dfa) (w 0x1b2c45d80570532 0x2ca607e831f04f2 0x2dc62ae850909e5 0x49c09888c11186)) (q (w 0x2334594864b06de 0x15c14c86f912f2 0xc7c36588bb088a 0x9e42d880fd0fee) (w 0x1bf439f83fc8d97 0x2c244e74b29863e 0x73c20b4b098236 0x13fc67b81550a66)))))) (q (q (q (q (q (w 0x3f402b8143096a 0x105e0c388cb0bf6 0x25ca584c3c91611 0x764402814f01c2) (w 0x22fc2898b091092 0x12644618bc3082e 0x1f4c36a87570c82 0x1cfc3a089670f2e)) (q (w 0x22744418bdb0e7a 0x32246b282270472 0x2ca414c8c3f190e 0x15c3fa88b9117a) (w 0x17ec07e85d31176 0x61c46585cd118a 0x105e36588c7063e 0x35bc320849913ad))) (q (q (w 0x1cf43a087d30eae 0x7643a889b70a76 0x12ac4e74b29863e 0x144c1c3811b1847) (w 0x55267bc0fd0286 0x358e3518703197e 0x30063208c0108c1 0x106c3cf8cc713ad)) (q (w 0x1a3407281529ad3 0xa646438c8906d2 0x1adc6b486a30e06 0x106c60084970932) (w 0x230c67b88bf09fe 0xf741ef8b291092 0x15c2fd831f082e 0x174c2e688bb118a)))) (q (q (q (w 0x22e445e86cb118e 0xa2c0c388cb0fea 0x1a3220bc3f701fa 0x54c365c0e501e6) (w 0x321c0ee83690d6e 0x1a8c3818d630532 0x5aa594c3df07ba 0x12945f784c30a72)) (q (w 0x117421b8ce89803 0x1a3411f8023118a 0x1b5c34f8c3f1802 0x231c36581530da2) (w 0x9e4138836906ce 0x112414581871196 0x1d6c46683df096a 0x3f402b8b290ef2))) (q (q (w 0x1b7445e88b90fea 0x128427888c08047 0x35e44fc8127086e 0x10740a9845d098a) (w 0x34b21b3c0fd01e6 0x345c1b780fd0262 0x1c044bc8ac106ce 0x105c01182990df2)) (q (w 0x15c59487790eb6 0x22f445c87f501fa 0x1a0c2ae88c08047 0x17cc30b861f0872) (w 0x190431f845f1186 0x8c3d686b70932 0x2334594875b0f7a 0x22f41ea83dd07be))))) (q (q (q (q (w 0x61c46587f51172 0xdc2011c0fd00ae 0x1a6a1b3c29913ba 0x15dc30b841b0bf6) (w 0x33a42e385c9118a 0xd9c1378279118e 0x142446084430262 0x61c46587f70cb6)) (q (w 0x3f402b84490516 0x8c46188cd096a 0x105c32d4023882e 0x8e01188bf1a56) (w 0x34b22e4c11b139d 0x3f420b802309fa 0x4c421c8b468047 0x17d411689628d37))) (q (q (w 0x300632684e49653 0x230a011c31f0045 0x8c45d84171a6e 0x4ec0e486808047) (w 0x232c3438022882f 0x192c2dc4023830e 0x1dfc39586f306de 0x34842dc4ce98f06)) (q (w 0x1394326864906de 0x4c427e843919d2 0x22fc6b389a899ef 0x8c45b88cd1866) (w 0x23042d887f7088a 0x3f445d827919ee 0x22ec67b88c1183e 0x1b3a60fc0fd04f2)))) (q (q (q (w 0xdbc39187971af6 0x61c46588c10262 0xccc60f827901fa 0x2bdc4b78d7a8d9f) (w 0x30cc5fe88c49867 0x61c46580f51a57 0x358e3678c1f01fa 0x307c0c38d2b1195)) (q (w 0x15344614d2b8d9e 0x37c07684d71092 0x358c45f84a91a56 0x22dc64180fd0d9e) (w 0x1b3e60f8c210046 0x320a60fc41509a9 0x308601188b70666 0x34ae1a98d830cd5))) (q (q (w 0x25b42998c1f1b21 0x232c4c6871b0d3a 0x22fc254823d030e 0x173446286250bf6) (w 0x61c4658d2d0cb2 0x230436788c701fa 0x8c45b8377113a 0x307c5ec88ba983f)) (q (w 0x307e46086cf118e 0x22ea696c1cb0275 0x230c32d86250a36 0x189636788c701fa) (w 0x343a6b1c28f02a5 0x312c45d844300ae 0x3d431288c51186 0x1b3c46387f709f6))))))) (q (q (q (q (q (q (w 0x3f460f813109be 0x9d413889748c4b 0x22fc69c88c292eb 0x8c45b8c830c4a) (w 0x1a3c0758c568c4b 0x343e4d38af68d1f 0x2bb2641cd651905 0x1a8c3958155035a)) (q (w 0x1e2c2aa4d658262 0x320a6b4c75f1acf 0x35946bccaed16ce 0x1fd445e872b0e06) (w 0x15c6108023116e 0x307c2e988bb09fa 0x1b3c463862501fa 0x185c055863a9b07))) (q (q (w 0x2d9c13a86830e6e 0x4c4576836f07aa 0x8c64188b69b0f 0x18942e988bb00ae) (w 0x320e07e86cf118e 0x320c190830f0d1d 0x154c6c387270d3e 0x554652864909c6)) (q (w 0x1fd445c88bd02a6 0x13f402b81311842 0x3f460f85d31176 0x1e0c4668023116e) (w 0x360c3cf8c6d0f7a 0x23140c388cb0bf6 0x1b3c46386250b9a 0x25e434f8d788d1f)))) (q (q (q (w 0x22f434786d10dae 0x15c60f8c210fea 0x22dc07e85d31176 0x1b3c46386250046) (w 0x6bc0dd8b2c8d1f 0x8f42c9864909c6 0x1e7c3478377113a 0x13f42fd8d830f06)) (q (w 0x173445d88c500ae 0x307c09886250ba6 0x22dc36788c71842 0x3f40c388cb0046) (w 0x18961c088b68047 0x25e4576868f87be 0x1b3e07e802310ce 0x1a3e011868f10cd))) (q (q (w 0x22ec596c5df0cb5 0x219c60fc4f709fa 0x2742610c0fd0046 0x18a427188bf0942) (w 0x7440d788c31092 0x30840a9815501be 0x1a3c57687290eca 0x3f409686cf0da2)) (q (w 0x27460118b7e8d1f 0xccc5bfc37b1139 0x1a3e01188670d1e 0x212445f854d14c1) (w 0x2c8459980df01ea 0x3f41bd889d0666 0x4b4284802310ce 0x7543124a6181fa))))) (q (q (q (q (w 0x3f4011886714c2 0x1896461868f1182 0x1a3e19186011731 0x232c1c08687116d) (w 0x29860118867030e 0x1c8c07889591afd 0x4c41998aed1726 0x3c4071868c9667)) (q (w 0x9ec59983f9165e 0xc4446086b719ee 0x22dc44e8a490646 0xdec46384451176) (w 0x196c2ea85df0702 0x22fc4618513119a 0x1fdc3fa88b9117a 0x8c43380fd0286))) (q (q (w 0x3d459746258c4a 0x8c43383f916fe 0x2dfa597c62501fa 0x8c4338b2f1a7e) (w 0x2cbe31280fd0262 0xccc07a89a717b9 0x219a4d3c4fb0262 0x22dc599c0230702)) (q (w 0x22ea597cb2f16ff 0x16342ef88c715aa 0x33ec01188670baa 0xccc5ee871b12da) (w 0x189407e89d1113a 0x189659788c11186 0x23145ccc5db0cb5 0x230446185090c4a)))) (q (q (q (w 0x18960118867165e 0x144c32d858d185d 0x2272597c02310ce 0x22fc610c9a713a2) (w 0xff41ea88cd165e 0x1b5c36a87570e7e 0x2ccc45b862501fa 0x308407e4b2f9186)) (q (w 0x231c59b88ba9843 0x17542ef8553092a 0x105432d856f0aea 0x15344e784dd0942) (w 0x37c61088bf0a26 0x7644248b2f02a6 0x22dc3128b19039e 0x230c01188671666))) (q (q (w 0x3f460f80fd0262 0x22dc343802310ce 0x18960c388cb1666 0x196c2ea85df0889) (w 0x2334424c5091492 0x1fdc46186251182 0x8c43380fd0286 0x774226805a8c4b)) (q (w 0x261c5a381511586 0x1c5438e877b1582 0x2f7414883dd07be 0x227419980f51a7e) (w 0x4c427d84a313a2 0x1fdc45e88491182 0x8c43380fd0286 0x1c7c3de42918c4a)))))) (q (q (q (q (q (w 0x52c1ea8c2f113a 0x100c1fe858d06f6 0x22fc2898a610cb6 0x219c07e88c30522) (w 0x16424e8c6250046 0x22ec2bc864108a6 0x16342ef88c7118a 0x298432d85d50bb6)) (q (w 0x219c14888bf0a26 0x1cf43cb86250046 0x230c4e887410eae 0x19742fc866893a3) (w 0x12a428284d68bf3 0x2cce4d58d7e965f 0x22f43e887dd0d9e 0xccc07e87f51172))) (q (q (w 0x35fc1ef87e28d9f 0x13943c189ab0e56 0x13436786690c8a 0x9ec21c831109fa) (w 0x231c45d889d19ee 0x16342ef837b0262 0x298432d88c10baa 0xa4445f85131092)) (q (w 0x22f44e880a51186 0x232c3fb87f51172 0x219c07e8143030e 0x23345bf86250046) (w 0x9e432585b68047 0x8c46440fd9566 0x2d146a3867c830f 0x15144f242918a4a)))) (q (q (q (w 0x7cc0f180988b1b 0x1b3e11e85988c4b 0x16523fac23312e5 0xd4a3fbc3510c96) (w 0xcdc34688b981ce 0x16da45dc233048a 0x28ea174c2e905ca 0x135c26a80df082a)) (q (w 0x76c19184028b6f 0x18841f6867e918f 0x2cfc3a384249193 0x27462bd8cc28e8f) (w 0x131451dc6490b21 0x19742fa866894c3 0x2dfe1e48994966f 0x2c2a60fcd6306dd))) (q (q (w 0x9e467b4c218856 0x12cc0678530985f 0xbf418082249907 0x29c61a18a708603) (w 0x2b3e4b38797159d 0x329607c80ed1065 0x330e003800f04d5 0x2d4a2c7c4ff0b1d)) (q (w 0x1f5c5c54d478a72 0x2e2e38e895f130e 0xe524e3c503138d 0x1b844eb81690cc2) (w 0x13ec4924d638d76 0x360e41b89191af3 0x135a6c3c5fb1519 0xc6c44649bd937a))))) (q (q (q (q (w 0x14cc33b4d9191aa 0xd0c1da83a49b33 0x1ebc08288589b37 0x46432884da9b3b) (w 0x342c6c34d9f84be 0x19142724d0b8bf6 0x368e21984d89b43 0x14cc2c8879b0cdd)) (q (w 0x1e6e26c84d7082a 0x367e21785471b3d 0x19f203ac0750335 0x90c1ab4da58b82) (w 0x1dcc3cc8cf49b4f 0x1a0267ac66d0fae 0x33ac2da4da987aa 0x353a675c4390262))) (q (q (w 0x158c6a14d4f8c2e 0x14e40778af29b57 0x1d943274dad8946 0x23626d7c4e50c9f) (w 0x45c6ce4db18d0e 0x107c4b14d9d90b2 0x5cc0d14db38832 0x1f4c3364db5876e)) (q (w 0x2b461218ad09b6f 0x110a670cce10981 0x160c6084443808e 0x36e6301893e9823) (w 0x13126ddc5d11771 0x4643e444c58836 0x2ac054863c9b7b 0x247c254892a9b7f)))) (q (q (q (w 0x144c25489249b83 0x35d62fd8d749b87 0x37160fc87910aa9 0x2c4e27e8b1302a1) (w 0x371e20f82450b29 0x5426e4c9890cdd 0x1bcc6624dcb9576 0xdbc674872709ca)) (q (w 0x33a61eb8b92998b 0x34d26e6c0b700c1 0x1cac3624d358a72 0x2fd41b74dcf95da) (w 0x32525fac33301ea 0x1a643a787670876 0x5cc3d34c95894a 0xedc0d2819f00f6))) (q (q (w 0x111602384449ba3 0x2a22223c047088d 0x46c6674a89808e 0x32b66568ce4999f) (w 0x2e5a5d5c03f1755 0xf0c35f4b978a7e 0x338e1a38ce28d7f 0x1a6a5f7c33f17dd)) (q (w 0x2144660469b89f2 0x32ce48a8cb29983 0x2e12672c4111a35 0x244ce4b858012) (w 0x1d1e2068746933b 0x25d2097c03b025d 0x13f46754975807a 0x346e2068db299d7)))))))) (q (q (q (q (q (q (q (w 0x31fa5cac02f1729 0xc8c6b84c7f98c6 0x109e20684269ae3 0x2fba4e3c4a9138d) (w 0x1a1c6ba4bef81ca 0x34d60778d349aeb 0x31fa6d9c0910c45 0x1a1c6b84c7f807a)) (q (w 0x169e32885a69ae3 0x68a6e9c1770a61 0x309c2dc4dd582ee 0x375e2bc827915ee) (w 0xe926ecc72b0f3d 0x19942ca4ddb876e 0x1c9c3cb869f0de6 0xccc13c836f0e46))) (q (q (w 0x4ea332c23d0af2 0x35740e58da3000e 0x135a0e5c4a91352 0x9245a14ddd8a8e) (w 0x2b4a124c3490b0e 0x2e8c2ff8ddf95ae 0x1bf465d4de18472 0x1c86390836c9977)) (q (w 0x378e37e8c3f1209 0x25ca5b6cb6d03bd 0x2bc26f2c23b0456 0x379e29c84a309f2) (w 0x19b26f4c2b705ad 0x37ae32f8a6f1312 0x5526f6c6090486 0x94c1b24def80a2)))) (q (q (q (w 0x37ce17e82d69be3 0xe9a6fac42f0fdd 0xfac1d143e787ce 0x2f960728be49bef) (w 0x254265cc0f31971 0x29045324df98a2e 0xcda532c3b702ee 0xc7c6344dfb81ee)) (q (w 0x37f624986b70d1a 0x37fe28785210885 0x3806215811909b1 0x37661998dd91565) (w 0x2992701c24f16fd 0x35f2532c00d0012 0xccc5764e0580ae 0x382618f88749c0f))) (q (q (w 0x111a705c31f10c9 0x35ea706c4650b8a 0x376644f88db1bb2 0x383e49e85fb1291) (w 0x2a92124c2810491 0x2f6c39e87970fa6 0x161c1124e118d0e 0x2a8c4ee8b629c27)) (q (w 0x385e325836a9c2b 0x54270cc68711c5 0x1f5c55247178e2e 0x386e38d895f12da) (w 0xb5c11282f9065d 0x8fc2118d8c865f 0x387e4bc83709c3b 0xa22710c97916c5))))) (q (q (q (q (w 0x27bc4b542f985f2 0x246c07a88389c47 0x389e0db81509c4b 0x38a6568824314f9) (w 0xeec6884e2b8666 0x8f453e8d509c5b 0x38c64b78a8e9c5f 0xdba719c23d1aa2)) (q (w 0xb1a71ac33f0252 0x2bfa71bc313046a 0xc644eb4e3983b2 0x38ee061836e8633) (w 0xdc271ec23d052d 0xb7a71fc4f3024e 0x9e41b84e418056 0x39161318b1c9c87))) (q (q (w 0x1a5a723c3131545 0xd62724c0590d56 0x12c409d4e4b846a 0x2c0e581863e9c9b) (w 0x199a10ec21d050d 0x106c2fd84c1143a 0x99c2568010850f 0x37943b0466784a6)) (q (w 0x37ee6fd8358943b 0xdba727c6030cd1 0x82c0014e5192ea 0x395602482989ca7) (w 0x180472bc53b0cdd 0x396e104836e9cb3 0xff272ec6010cdd 0x10e42704e5f8d1e)))) (q (q (q (w 0x398e28b89c49cc3 0x34fa0c9c19305b9 0xebc33a4e658262 0x2c0e58184009ccf) (w 0x2522734c41b1585 0x39ae48f885d0aa2 0x30fa621cc430805 0xbc2184e6d95ae)) (q (w 0x245c2c789269cdf 0x163c47e4e7191f6 0x150c2578dd29ce7 0x39de56081529ceb) (w 0x39e62ea85d310d9 0x135a73dc4ff11f9 0x272273ec4d50066 0x160c32b4e7f8776))) (q (q (w 0x15042a488569d03 0x3a162b186809d07 0x2afa4b8c97106a1 0x50c5f34e878bde) (w 0x10a42d38df89d13 0x34b669684ec8b4f 0x1f3a6fcc533165d 0x2d944314e8b8696)) (q (w 0xf3c4e44e8d969a 0x12a40e584f09d1f 0x3a461ea8c1a8397 0x152c749c4ab1a3d) (w 0x3a5e1fb8e889d2b 0x240648084fd1251 0x13b274cc7d31a55 0x38ba74dc4a90ac6)))))) (q (q (q (q (q (w 0xf3c4f84e9d8bf6 0x39a627f8e689d3f 0x552750c2eb13ad 0xf3c6884ea3836e) (w 0x24e42a788609d4b 0x24642a788529d4f 0x241c2ef887e9d53 0x24fc2c789209d57)) (q (w 0x3abe4ab8b8e9d5b 0x262758c58f1125 0x39cc43a4db39b66 0x140c2764e739262) (w 0x3ace4958dc10aba 0x47a75ac0cd023d 0x19dc2b780cd032e 0x152c4e384ef1cfa))) (q (q (w 0x65e2ae84a90a06 0x34424e3ce1b06a1 0x14e45934e1b878e 0x3ae625886569d6f) (w 0x68c0df80af0409 0x25bc2cb4205833e 0x16a412c889692df 0x1eea75dc5ef0c06)) (q (w 0x36f275ec00b000a 0x2a242e24dbd820e 0x14fc4a84a898b96 0x17542ef84449d7f) (w 0x3b0e2e98d369d83 0x18ea762c53f1529 0x15446124ec78c2e 0x2a263108a88984b)))) (q (q (q (w 0x1f22764c5451d25 0x2ee2765c10b01fe 0xee433a4bb98b9a 0x15746a08a6a9d9b) (w 0xf7418883fc9a83 0x3b461eb81869d9f 0x16b2769c5630cf9 0x2c143344ed584ca)) (q (w 0x181403782ca960b 0x181660d893480df 0x58a548c42f1521 0x176085805d03da) (w 0x1a0276bc0330b55 0x32a467945658aca 0x92c12d87c89953 0x3fc08587cc99e7))) (q (q (w 0x30462e68c109db3 0x283e11e841b141d 0x3b6e08081110f91 0xd4276ec22d12e5) (w 0x2d1c4034dfb9bf6 0x37ea76fc03b007e 0x76c34b4ee19bca 0x5ac0654ee383a6)) (q (w 0x30e06186c882d7 0x262772c3130805 0x2d76005817316ba 0x2db2773c439109d) (w 0x34a45474ee98146 0x106c66c85949a53 0x3fc3e74cd98af2 0xc7434b4eeb8216))))) (q (q (q (q (w 0x3bbe4c288b69ddb 0x22e2778c5791a01 0x89245ccee10672 0xee44404ee18552) (w 0x191c32189709de7 0x34a619a8d2892e3 0x1f2277ac09f16d9 0x1f4c50f4ef78226)) (q (w 0x368c01a84d89df3 0x99c12987929df7 0x1aac21180589dfb 0x224c20d88888d57) (w 0x3c0621185949dff 0x2e9a781c60f1d99 0x33fc2e38009042a 0x2ac5b64f058b06))) (q (q (w 0x170c10a8cfc9e0f 0x173478245c38b8e 0xbe017843299fb 0x3c1601d803d06e1) (w 0xdb2784c26106c9 0x2a1e1988655150e 0x3c2e12982670f91 0xffa780c23f1e01)) (q (w 0x3c3e07c8f0d9c46 0x2e32523c24f148d 0x12945934b8d84f2 0x3c4e2218cfc9e23) (w 0x3c561e683cf1101 0x13ca4bfc34b12fd 0x129409b4f178272 0x1bcc2dd41378946)))) (q (q (q (w 0x3c6e1a486569e33 0x37a278eca771565 0x3a46694325864a 0x2bd607d8af499a7) (w 0x9fa788c0e91e21 0x22ec6fd427f8412 0x355245dc6b70d2e 0x12ac5d24d1d9a3a)) (q (w 0x37ee1dc8676974b 0x3b3c05481d31175 0x10f278fc3fd07fe 0x22e47764f218e96) (w 0x3bb63a189ab0806 0x2d1a791c05512e9 0x284457d4f259e42 0x3a43bb8cd29423))) (q (q (w 0x199e33384d88eef 0x2a62585c4291616 0x3722333c4290cce 0x3232669c9910c12) (w 0x17642d785a9085a 0x120c24385988b5f 0x239c561882c991b 0xd426e4c411081a)) (q (w 0xce47884f27866e 0x5a625281689e23 0xd4a794c7490849 0x55a637c95918de) (w 0x17e418c4f2b8096 0x3cb609486988633 0x324261bc413186d 0x259c57e4f2f9a2e))))))) (q (q (q (q (q (q (w 0x41408b87929e63 0x3cce421886314ca 0x213408281170e71 0x239454288ee8e73) (w 0x372c20048ef91d2 0x25e465c8f2e950b 0xb1a6e5c6f90df6 0x29945f04f358552)) (q (w 0x3cae0798f2a97c3 0x2f8644b8be110b9 0x37279bc33b030d 0x1d9a06ec173040a) (w 0x77435b42059e5a 0x3ce620d89309e5b 0x218c130824f0f25 0x92c12d878e9e77))) (q (q (w 0xaca3c7cf3b04aa 0x3bf279dccd118da 0x13e47304efd84ba 0x14d43af4e618946) (w 0x98412787c89e7b 0x3d0605581de9e7f 0x131a7a1c31b1a95 0x26044cc4a3b9476)) (q (w 0x1f4c6b78c6e9303 0x7740298b1898df 0x1b6636c81509e8b 0x3d4313841d18dd) (w 0x107627f8a090a6a 0x67c7a3c079147d 0x3d260b985431b6a 0x335c58e82610f76)))) (q (q (q (w 0x3d2266bca651d7a 0x15c14c4ebd8016 0x5cc2a1819e9e93 0x377e6ef8c3e9e97) (w 0x3d3620684130b21 0x2c741308ebd0f5d 0x21644498a651b3a 0x3ccc58e4d9d8686)) (q (w 0x3af43c74f4f90c6 0x3af61a18f331e9e 0x17166098c0d0b89 0x1bea606c64b1921) (w 0x13fc20d8c3f159e 0x323e0ea8c8e959f 0x76407786d91331 0x3cce1d0819a8db3))) (q (q (w 0xd0c42d8cd71129 0x150c2598dd299af 0x12ce4218f4f0f1e 0x25d435b8dcb052d) (w 0x372c76e8c8e9b97 0x7744ba8367061a 0x153c52f430d83aa 0x324e6498f129b97)) (q (w 0x37c6e9c4f91599 0x1d0c4d58f1e9dbb 0x3d4e1998bdc9ea3 0x209a796c1d51e59) (w 0x2b327aac38506f6 0x13fc0ec80ef0ee2 0x13c42508e688ee3 0x25ac4d08acc9eaf))))) (q (q (q (q (w 0x183c55f49a189f2 0x2b3603d87c8957f 0x14cc6024f59834a 0x3ba601c8ee8980b) (w 0xecc7adc34316f1 0x77419184009ebb 0x76407781509ebf 0x3d8e68b836c9ec3)) (q (w 0xd4a7b2c1db0805 0x131a7b3c0e90672 0xed47794f698a66 0x87617d821c9de7) (w 0x169a17dc3451c05 0xec452345a78bb2 0x380e3438bda948f 0x1dda706ce0d0885))) (q (q (w 0xedc7a543398672 0x37465328dd08eef 0x27425aec3b716b9 0x123478349d18826) (w 0x2a2e7828a8a9e0f 0xc62708c23d1c21 0x128c64a43198616 0xeec1dc8844992b)) (q (w 0x10842fe8a3a9e0b 0x3d2e7658f589477 0x19027acc64706d9 0x3b5c4cd4f6b9e0e) (w 0x3204530499b86ca 0x8b411f89670f2e 0x106c6778acf0da6 0x377a116c0ef09fe)))) (q (q (q (w 0xad41124acf8472 0x377e3658f2c9903 0x2c72390c7211ec1 0x225c5f08ed784aa) (w 0x88e11185889edb 0x7644db8c990805 0x3dbe30385909933 0x2f327b8c7771e7d)) (q (w 0x1cbc1ca4f7387aa 0x3dde2a380dc9eeb 0x190429984950ad9 0x4643e54f798cde) (w 0x27bc45c4f7b820e 0x263440f8b629efb 0x3c8e0278f229eff 0x27be4a789ef15f5))) (q (q (w 0x427c0ca65112d 0x3a042224f83806a 0x44e08984dc9d03 0x44a7c2c31d1ec9) (w 0x40c77b4113885e 0x333e5328cce9def 0x72a7c3c4fd1249 0x12b43c74f898a0a)) (q (w 0x39f408380109f17 0x3e3e2a689cf1f1b 0x3e3a7c8ce7d1379 0x29943f985130956) (w 0x30066008aec9f1f 0x3e4e08381190f9d 0x35ae19184991ad5 0x135a7cac1190349)))))) (q (q (q (q (q (w 0x3b47864f8d9f1a 0x3b45c94f0d83b2 0x25e43bd8c009f2f 0x89c13785c49803) (w 0x173402b8c3f0532 0x30022e2c31f0b06 0x15fc2da4c018262 0x249461789328b6b)) (q (w 0x275478d4f9991fa 0x17342c185c319fe 0x3e1e7c388fc9f37 0x3e7608e81090f9d) (w 0x2e7a4cac3b31329 0x2a5a5cfc0791e66 0x3a0628184a91d02 0xedc0d287771599))) (q (q (w 0x39434c4acd94ca 0x1a6627f8ac71e56 0x3cce08e81090f91 0x14c24cac3431329) (w 0x3e8627a8f9f9372 0x32ee1898cbb1745 0x3e8e42a8c2f10b5 0x30b47d2c23d151d)) (q (w 0xed465b4c2d847a 0x3ea62ea865a9f4f 0x26540cf817319e5 0x36f45664fab8236) (w 0x32ee02b8cba959b 0x3eb61d983b11089 0x3e427d7c1d90fa9 0x27127d8c6510b0e)))) (q (q (q (w 0x2dc0308027004a 0x96214847108da 0x92013c4ad0f99 0x26ca012c5170bb2) (w 0x3c45ce40618b0a 0x2bec76781d501c6 0x1c8c4ac83ff1726 0x1f8c4bc873b1ebe)) (q (w 0x16ac03089c4973b 0x271621485dd04ba 0x3afe28886511d7d 0x165a7afc2550719) (w 0x90c4f745978c96 0x391e11c8e4693df 0xdb413e827b15f1 0xecc42a4fb386d6))) (q (q (w 0x3e41ac4fb59182 0xcdc11783509f6f 0x9041ac433792e6 0x3eee19b8fb981f6) (w 0x1dda7dec1cf158d 0x2c0828db51e8e 0x2ca42c84db58686 0x210a594c9d10b2a)) (q (w 0x14d472e4f4796f2 0x3eb41a18f469cbb 0x225c534885c9e8f 0x3eb41a1837b102e) (w 0x3d3e3c78f4e94d3 0xa4e1b48d5f0525 0x1447d683431632 0x32bc39f86fd063a))))) (q (q (q (q (w 0x37c04d8a691e8e 0x23bc4784fbf87aa 0x874138827912c6 0xe8c72e836f1372) (w 0x19ac53b865d074a 0x13fc27d81470976 0x1cf44bc87d31f7e 0x29a47a38caf0e76)) (q (w 0xf540a180810136 0x3cc0728fad0686 0xdec5bc885c8103 0x2d9a0a3cfad0686) (w 0x29ac474421d871e 0x275c6598cb111df 0x1dec5c48d6f14d3 0x155410e84030e76))) (q (q (w 0x8761ea86bb0f1a 0x1b44535877b1dbd 0x874632881d1016 0x29ac403421d87aa) (w 0x326a35dc81d1016 0x1e3664e8adf0bf6 0xf540a3821d1e8d 0x2d9a10ece5d0102)) (q (w 0x1d0c351840318ca 0x3d1c1c7821d0fba 0x1e3210ec3d5028e 0x19ac337865d1cba) (w 0x100a3c6cfad0686 0x1e343ee8743063e 0x3d1c040821d0976 0xf7c1ea80df028e)))) (q (q (q (w 0x87672e8d708103 0x12ee6358abb195d 0x1b546b78e5d193d 0x1cf439f89670fa6) (w 0x12ee25d831f0806 0x3d1a3c6cc5d13ad 0x2041ea81470976 0x1bf4149814e8977)) (q (w 0x14418e873f0daa 0x5945384293995e 0x35bc72e8a6898cb 0xc7c201873d0fa6) (w 0x2047d683430526 0x13ec35d81471e8e 0x53a149c3d50976 0x1cfc36a86fd197e))) (q (q (w 0x3d1c6578051063a 0x19ba534c3d5028e 0x2cdc4eb85350c0e 0x3eb46ce893098d7) (w 0x330453287389967 0x35bc72e8c9d13ae 0xc7c201873d0fa6 0x3d1c040829314d2)) (q (w 0x12ec27d86bb028e 0x2fb444d408187aa 0xf741ef8080828f 0x1b643228d348103) (w 0x5424580728527 0x1ba40ab818d014a 0x19bc57e87790d46 0xec29c80ef1332)))))))))) (q (q (q (q (q (w 0x1214039448b8526 0x63426480a5002a 0x1a8c374877302ae 0x3bc24587dd0fae) (w 0x56149803b0a72 0x259c3e98afd1331 0x3bc00a84030e7a 0xec456f40158a72)) (q (w 0x39742fd8c9d1936 0x19bc1ef83430646 0x2044cc865d0a72 0x4843c78e4082af) (w 0x33e1d88a71019e 0x48644b837b10c5 0x19bc0ab85ef019d 0x5fc1ea84b50286))) (q (q (w 0x20409083070a72 0x1ba4632818a819f 0xf5409080cf0fba 0x2d9c040853901de) (w 0x20400a84fb0d76 0x33e1ef83d5071e 0x62c0b28a71028d 0x100a0a3c5390dca)) (q (w 0x13ec0a3873d019e 0x20407783d5002a 0x259c5a98146802b 0x100a067c53901de) (w 0x33c39e801505ce 0xc6c00ac3d50102 0x33e1bd88748103 0x19ba0a3c52f0cad)))) (q (q (q (w 0x29ac49541578c1a 0x14d430687508527 0x12ee1d98b788917 0x3ed44308a6b10ad) (w 0x1902306c38f0766 0xf741ef8d5b0142 0x7435d87410eae 0xe8c15482c9058e)) (q (w 0x1c341a183d50c1a 0x23a2322c4030e7a 0x1ff4478886b1092 0x23ac47788f48db3) (w 0x1e2c207875e8dd3 0x2e240988555168e 0x191439cc4fb07be 0x1f4c2fc848b0c06))) (q (q (w 0x100c39d873d0ef6 0x1d42245c0150102 0x14e400a80810c06 0xbd431c40158916) (w 0xbd629686808103 0x25cc164801d058d 0x1f443ee8bef0e26 0x17e479e866e8917)) (q (w 0x12044df448b8916 0x1c4c1648d5b0a6a 0x600086030fba 0x42fc8e5d0ebd) (w 0xe8c0b282a90916 0xd0c30686e9074a 0x323c79686bb0c06 0x7640ee81d50d76))))) (q (q (q (w 0x2e2476f8dc48003 0x7740ea87d10ef6 0x122e27d84df07ba 0x2a9c16480f31ab5) (w 0x1c4c4b382a9193e 0x1df41d186a30e56 0x1ce432383b30f06 0x17e472e86691982)) (q (w 0x427d86030916 0x7541a183d507ba 0x540ec83f903ba 0xb1c00e80708003) (w 0x3c24008401d8592 0x215c4068ca71502 0x29e41a18a6b00e3 0x18345bc88548c1b))) (w 0x18361a18fad17da 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,31074375834561101606691341062335995929),(1,2150098839976533167854894152990724),(10,31074375834561101606691341062335889433),(14,6085386449600359341903236829511696),(17,16711630906),(18,75264081839173659937538200),(19,9298118395879593377916),(23,125357748953229),(44,9740205143287027277828),(45,193140408490553001469529890820),(46,7969700589106730508421),(48,8449631219984524025990),(49,900803498022609028),(50,900812294115631236),(51,900812294652502148),(55,11068393247788337758237),(56,4543730225259316038889185238859804),(57,25942680003083386629978382538154258800297690316804),(58,56825417187140972093513861),(62,465518653890705178656339263620),(64,13577380158380389564463),(69,14942214005766452543494),(71,105564995911839),(86,128451320029296518781566984),(97,1703885825068828578299368362262532),(101,124824616366432827151122451),(103,136904231526440),(106,14362566807),(110,37222846487516249307791789838516256915),(126,13209264933140576059433),(137,8449599696438547390597),(144,99517345398824),(145,954862087519273109),(146,17114579055),(151,1764762774112797123438590556241924),(155,10256772556582583205911),(157,86871620378770),(158,117657945956498),(159,117658348617879),(160,117658348609682),(163,15168061595),(164,76171514163677233965932569),(171,14020102025497214033965),(180,10404346509172259651611),(181,68627115124944209421714900572740681747),(189,842262201163104388),(195,1523770),(201,584364524439560528934246506645),(203,77078356066362034874646680),(225,10805829785),(226,1396149972701143081),(229,68916741679864736780959896),(243,869290396399902854),(252,15089787958356128956422),(258,2150128559605231280293109649424388),(265,124825206662251983023669283),(270,63140926257723473749746329017737527302),(273,126459139874987),(276,1333091881000968227),(278,16783227644741584747386863766475055110),(291,1393944955633994611036657415230009262867529732),(292,1040434329870999715),(303,8560320698775009304709),(308,1026915284316102803),(313,2810165),(319,10847144907794660253733),(323,2596457951153199314262602038263881),(324,126455515512999),(326,15975456864323064209449),(328,140203169390785),(329,1148554259522371670),(372,1612345298024538159),(378,17114316955),(380,126455716839591),(381,959366238043398301),(384,8338788606713825362083),(385,31131795435154886860505108),(390,619194055692687947167165333656566621831246426166712647684),(396,517250467903253365192909022182143655395334),(402,56826413392396192471875724),(403,58337570675921678262050950),(407,307647164981960973384654319580393866657932),(411,983017480915911197966488092676),(412,396363501016621075),(435,2287612460464636870664),(492,11806492703664504168489),(493,792376530542399082087926087711),(499,7121289991997915218074),(500,869299743993495686),(523,1148539960971944082),(526,69288605738228709661957962418949922822),(530,11953868503918762827780),(531,4605269958905565391576549078794448841039986692),(538,574473094970082794893887996036),(541,179226167279687),(542,179227241021511),(543,179227241136199),(544,1040454672580264008),(545,14362935495),(546,15436677319),(547,15436792007),(565,8597196170325365694624),(573,1824016128436437058),(581,943336607208334196697597222937),(589,1513254010118275088),(601,557140119961307263085658308636),(605,855786745685754013),(610,102762421305909871135760404),(670,32039965692530637859733532),(682,23488880670),(690,9408807855977038741638),(710,139102516682933),(711,3726625148993387438105),(715,13134568224770857787428),(723,9187541524128263217353),(727,75264340165648283627307142),(730,1612349146919657542),(731,544758907139085297784979890212),(737,8560329705973257404581),(738,61150492015912774527408021541694545945),(740,8302007727800892956829),(760,1783485382601064514),(764,1711438235534450733),(770,17114792126),(774,77076031605453261409452060),(781,12654862795317325643784),(783,1648378493627318318),(786,869290396399935622),(787,15384967403578830790681),(788,3468379745758382276633),(807,1544801748974714930),(818,3800484182882263572502),(819,571997517122971441599870042246),(836,2028404381750012634529708617285636),(837,49183078907405711406854031606158688262),(838,14499438098204019703812),(839,309517955927918916181304786950),(840,163418362162067680691423854596),(841,267425577478545607964517515332),(842,1806001729926955074),(843,14610172612439680614406),(844,67962460569664718479803338910710571014),(845,12618036865013413126169),(846,11400650846886330859556),(847,3481897),(848,93394242494713510052266004),(849,3547417),(850,1860034479020982297),(853,982954919705807997295122317321),(855,1955571067137865056276),(856,25942680000359466078481550488527759928556655788036),(857,3350797),(858,14351918195407746891782),(859,14462598659850004201478),(860,126033542186047456325828627),(861,12751388679),(862,127242468005662085500534803),(863,8707732492637753811089),(864,1878068121400131634),(865,1715938534814793778),(866,1945622115810689074),(867,3481929),(868,1703885825068828578298268649308164),(869,118780098020886115820675078),(870,3252503),(871,13134568224770857803817),(874,3449113),(876,9408852871076685307944),(877,1711438235534573669),(878,3219739),(879,14124386225480493300498724078311587846),(881,1274576973897236546),(882,3416349),(883,3514653),(884,12751388739),(885,770025001708317894620448235540),(888,3350817),(889,3481959),(890,170428463489062),(894,3449129),(895,2531625),(897,3547433),(898,3219755),(901,3350827),(902,3416365),(903,2531629),(904,3481901),(905,3547437),(907,11400484171913575448596),(908,38690238463172448319062045),(911,29058572308),(912,217903138986249719501084106774),(914,3449143),(917,3547447),(918,3383611),(919,3416379),(921,383800102416931061515942322226),(923,193137991266184144307630505990),(929,3547457),(930,49849214274198931265674694322282496021),(931,207996898847158477818741964804),(932,3252549),(934,3252551),(936,38690238400125902631862304),(938,3449161),(939,3481969),(940,3514697),(942,1751958534398509122),(943,1769972932907991106),(944,1783483731790102594),(945,11806492703663765790737),(946,3514711),(947,1837526927318548546),(950,12961311729172319095035640455412973574),(952,250090185208498724753669038102),(953,3449173),(955,68008977214817165452148883),(957,3383639),(960,109412279795844),(963,10920688689159931633669),(964,900808995714924616),(966,3791270978097012573465708502573935864081154054),(967,815242252061605928),(969,756693807639068712),(971,3416421),(972,3449189),(973,4381527900319562726113042032795746),(976,3383655),(978,3449191),(979,139648849559684),(983,1026909785281298532),(988,729668911339962396),(989,1035916984536039526),(991,1860053722890649650),(992,963859390498111574),(993,954852191243370580),(994,810737003167514676),(995,864780198695960640),(996,136350314676356),(997,729666712316706840),(998,1134996176338190460),(999,123156175143044),(1001,3416445),(1002,3800322045598559969312),(1005,38690238463185095924400196),(1007,547226928240431270665586376838),(1009,170428463489046),(1011,8412471988114417819676),(1015,990909029164671124),(1018,982954919004746136508650536964),(1019,13135468944696331903012),(1024,8154307660125314269316),(1026,980563363789814059693632929821),(1039,2548021),(1060,77078208492409442245214342),(1116,119997251088368065889673222),(1117,51177326554227825285614408649511403526),(1123,1441222253865050129),(1124,140203236270255),(1152,8486466154184659640345),(1191,1441222253865320493),(1192,8449599696438547857609),(1193,103374594981763243682807830),(1194,196819494387759),(1195,1013405584475791494),(1196,3416373),(1197,1603350193599430724),(1198,1711438235534458939),(1199,3449141),(1200,139104060448981),(1201,262466865186185459019685085188),(1202,105565935583377),(1203,3416405),(1204,170434436251698),(1205,20669964308),(1206,3481957),(1207,11400574281844173340708),(1208,554002134572900388),(1209,14647012050793696116740),(1210,193138594917351635189179219972),(1211,1445681871416770568),(1212,3383607),(1213,2629943),(1214,1026913082406707240),(1215,15168135315),(1216,11843386224801500274717),(1217,1715941831134920736),(1218,169328750534676),(1219,3514709),(1220,3121461),(1221,37783433354950488090910740),(1222,169331569106985),(1223,1013416030708703366),(1224,1387164214124494893),(1225,1387137825644060713),(1226,959369537115160733),(1227,1013405584475758726),(1229,4706086072897311371058759033307300),(1230,8560320691077555454115),(1231,990910679572750483),(1232,3726634162791054221332),(1233,3121467),(1234,217899511581506993818880385046),(1235,391859900382388232),(1236,999917878962200774),(1237,3547445),(1238,1612349146651181097),(1239,1657439569220304944),(1240,15168348338),(1241,959366237305086086),(1242,1031423831544316038),(1243,11806492703663296061465),(1244,10403119255),(1245,124259109585043),(1246,544758907139085341769740632196),(1247,4722929492202869096496),(1248,972895731307823254),(1249,1873567818092773408),(1250,69218973125754596474822790),(1251,38690238400130849628897316),(1252,139102516641949),(1253,11400416626716331769881),(1254,16980287676),(1255,8302007727800892760212),(1256,30529029751918534737313796),(1257,176475777417238),(1258,8560320693827207323812),(1259,262466865186185465617560240134),(1260,125908175700131),(1261,1044961020786016419),(1262,2548009),(1263,136904701681880),(1264,105013562237074),(1265,12147957800),(1266,139102986444981),(1267,37782658411531216999448588),(1268,954858789118541908),(1269,11342651456),(1270,11342651444),(1271,4722821382170298720301),(1272,139103590383789),(1273,14020088513050138288157),(1274,9408852906269715611798),(1275,14020102025498287841309),(1276,12544177830023884120084),(1277,139103590424749),(1278,120960776315028),(1279,140202632290491),(1280,9408708775686597656730),(1281,846779546229489707),(1282,9408852905715731456146),(1283,316950433490412276672071237644),(1284,38690238328066110912897049),(1285,1873567820978716720),(1286,2924885),(1287,250090487439994165207266304020),(1288,454917442998018084),(1289,30528992813381748808515604),(1290,169328347742228),(1291,8560320698775009566884),(1292,869292046472691846),(1293,139102516682925),(1294,2150128559605231365870299602108422),(1295,1711438235534327867),(1296,14020088492706287280157),(1297,123157785092159),(1298,8523368657784919367830),(1299,1441187618846277664),(1300,139102516633773),(1301,138555109154881),(1302,140200484544671),(1303,16979435613),(1304,316939248823404318968938438661),(1305,9335097462319832539309),(1306,6936791021115491508372),(1307,1062977070912282820),(1308,139102986444973),(1309,107606942186586264648130580),(1310,1391682657964130336),(1311,56826413405900393277423750),(1312,102816350781572),(1313,1148541614534860960),(1314,846779546229489727),(1315,8707705475438841536675),(1316,9408960997608574730392),(1317,1148524020670529670),(1318,88521223381056),(1319,139102986444957),(1320,139102516682909),(1321,1022438076189417620),(1322,139102986346653),(1323,139103321890973),(1324,815237854418403352),(1325,139103321948317),(1326,1134999473731674152),(1327,139102986395805),(1328,881516070650809631075870474260),(1329,9335025397028340605076),(1330,102815948365981),(1331,9408852908468738793632),(1333,140202833797310),(1334,1148522920890466438),(1335,1387141124380196884),(1336,855786745685713050),(1337,1414197357566189594),(1338,8707908163813708046537),(1339,1711438235534327859),(1340,855787295844180131),(1341,1117018063993380901),(1342,196266382737444),(1343,553998284067610660),(1344,855787295844049043),(1345,12617996333166656921622),(1346,2596366326361660222386870461579284),(1347,11437981243578883924030),(1348,77077544414125838975705254),(1349,51509674140279809521464311650462072836),(1350,1603340847884836900),(1351,169328750534692),(1352,8449581680390569140357),(1353,3121463),(1354,120960776315076),(1355,123709555400902),(1356,1040457422299799716),(1357,139102516707476),(1358,1387155418031357977),(1359,9335174021313602289812),(1360,1333122117302255624),(1361,1333122117772058660),(1362,114861087521699731826581540),(1363,20804157447),(1364,38690238463185093508186160),(1365,4722929492201056985136),(1366,881488572200419183259267137589),(1367,563009331411771440),(1368,68723839295533),(1369,1396172513494843433),(1370,1387141124380270633),(1371,1121523316177952921),(1372,114861087508179586625798180),(1373,2629913),(1374,8560320698774203957381),(1375,139103590686893),(1376,3514649),(1377,102761941677051505598177305),(1378,8707903660214080315556),(1379,84627943648301887787311124),(1380,136904567357641),(1381,1441222253865181216),(1382,5030594721222071920310876749693085),(1383,267425576998862699805442121753),(1384,1603338098971156525),(1385,13134568224771998818340),(1386,13134568225872584286281),(1387,2924841),(1388,463899901898891305),(1389,11806492703664705347609),(1390,3800322045598761295880),(1391,8449455562006669402260),(1392,38688024520593040350642184),(1393,60449279695584556868681744),(1394,136904701575369),(1395,1445712109395918889),(1396,13208332681419566948390),(1397,9372067513856114532461),(1398,1396163717401821209),(1399,4722929499900524232752),(1400,316950433490340241070950596628),(1401,309521886043754414385807376404),(1402,11363649259700249575429),(1403,1387164214124421140),(1404,193138595101796555179694358532),(1405,20669964324),(1406,12544339963460102823956),(1407,3210026235240055570457),(1408,1121518367436087494),(1409,38689684871688058170638368),(1410,38690238463185095924400164),(1411,4612172462718655553572),(1412,68010047306128971646927005),(1413,567041827846181658170844414086),(1414,7932901677101242024083),(1415,139103120826522),(1416,170427859386390),(1417,215423631687444204203330945044),(1418,26598323611591230288461832),(1419,3984960646211441074212),(1420,316939248823381792174238777352),(1421,10920927384338698674184),(1422,842272647731773588),(1423,38688836253905023047827481),(1424,16020111928430140967780360),(1425,972895731307806868),(1426,14020102025498287956060),(1427,27808540860944495759736852),(1428,484582861731567022869406422241806878031876),(1429,9187491980683735875734),(1430,136903694819497),(1431,1121517267924459668),(1432,118761685827734),(1433,589382020818794591037401569767299716530180),(1434,232759326963785821503149883460),(1435,1711438235534450789),(1436,127007687327907),(1437,10330573011789795188744),(1438,10330573045874991202312),(1439,14351864145614343290884),(1440,66497856896837421186056339),(1441,68311208692245968312369315),(1442,17114570942),(1443,12617969311019002544150),(1444,5756068744873541566485),(1445,169328347815977),(1446,1026913077574344741),(1447,4612172462718655569956),(1448,121510532145350),(1449,12544200349122673451028),(1450,1044961020786016365),(1451,16020112000496532172603412),(1452,631407757643095328478094033030),(1453,9408708775136103604384),(1454,463042169349179571497212215443),(1455,995399983871516850),(1456,1139514621720625180),(1457,1396172513494868009),(1458,1026915276597567525),(1459,23576378033474275484352518),(1460,8523395679932774949014),(1461,169330495365149),(1462,193132549993065123368197554182),(1463,8412471985915394564120),(1464,9408960997608574730390),(1465,15237560102869279588402),(1466,139103322153148),(1467,855787295844155549),(1468,855787295844221085),(1469,13135468948546837192740),(1470,8449410519962276364451),(1471,7859128224800969097373),(1472,140203706007647),(1473,99135643847065983007637512),(1474,465521676315952699018717667461),(1475,119997251088368065889599494),(1476,1540282755446382617),(1477,93394242494713510253731860),(1478,1612349146651205673),(1479,631417430230437543553942159494),(1480,131403183644834),(1481,34088417411092),(1482,76170185836009530773053573),(1483,140202833780890),(1484,136904567357609),(1485,67701543152012896275398660),(1486,564568362482691075521625923606),(1487,31739131955413126791725489957255676049),(1488,170428262113321),(1489,10920927381589718278152),(1490,139102718173332),(1491,75264155698213596261810308),(1492,13577380158381530554413),(1493,3763523139640452431888),(1494,136904231526464),(1495,1333090231465041928),(1496,13577380158381530390569),(1497,139654688317504),(1498,11474271178448809017366),(1499,990910679572963476),(1500,1121523316177813670),(1501,10920801279150615986201),(1502,102762089264516543759417349),(1503,3984960646211441106985),(1504,13134568225872583958569),(1505,193138594917351632440735694852),(1506,17113538623),(1507,103374595706842233799327769),(1508,15238159070623529582617),(1509,9298280537558256238664),(1510,11806492703664705478697),(1511,13134536690777708666916),(1512,13134536690777708666921),(1513,2251510887994791519974630409420804),(1514,1013428677709955220),(1515,136904768676041),(1516,136904701567177),(1517,1441222253865320489),(1518,1387155418031472665),(1519,1878030185027444777),(1520,9150427333206057779228),(1521,3984960646211776675881),(1522,12544200349672429264915),(1523,105564391800885),(1524,9408960997608910413984),(1525,90673421170501635002310673),(1528,10920657160113913798661),(1529,10920801280799883427865),(1530,3136185204204011462678),(1531,16980344941),(1532,13171304057792448725017),(1533,881516070392483148200272928788),(1534,136904567349449),(1535,1612345298226036777),(1536,15237406969484752175129),(1537,51343216404663849630822933210341736454),(1538,1013431972687224913),(1539,12961311758888018157072052567993794564),(1540,17114579119),(1541,1657456063102681136),(1542,6287792112836285068666795056037892),(1543,15680880985020293808176),(1544,1144051210053787846),(1545,1121526065091354788),(1546,2810137),(1547,1008892082800304153),(1548,13134568224772871004201),(1549,17114603710),(1550,12752158772),(1551,6288240250152230534974731572133908),(1552,534854479687616651637969551493),(1553,1013428677709635732),(1554,9335025395927688126617),(1555,2941237),(1556,89463204114834492072730649),(1557,56497625724535842859483891440925409293),(1558,3726508044407623983112),(1559,463918595274252313),(1560,1261056275853246471),(1561,4612149944717901373460),(1562,1121515617112473664),(1563,1603406818917769252),(1564,99135717634043377827258376),(1565,3345258794723617902105299819091628498043928580),(1566,94905178111042243969392659),(1567,10920801290145732263961),(1568,17113669695),(1569,38688024543115987095158816),(1570,59156649995001022158925768255099707428),(1571,195720251220004),(1572,1387155418434150425),(1573,136904567431369),(1574,7221379648655221950065982755250196),(1575,28413151358217949832331284),(1576,9335174024613210726569),(1577,98967322034241),(1578,118790096313828094459265060),(1579,193137990638882247014594248710),(1580,11806492703664504037401),(1581,1531272257522393108),(1582,12544182333624451440660),(1583,7971828805501601764793900708937748),(1584,13577380142986220134439),(1585,202318730092592),(1587,1612345296145399843),(1588,1333091880732508165),(1589,517250467903310313155241970167423040618502),(1590,1603340847750127651),(1591,69288605738226593967955128176624058372),(1592,26598212877079744010682376),(1593,105564659392553),(1594,17114710079),(1595,1148541612788990031),(1596,84628054184644544429195281),(1597,10920675176161690656776),(1598,1513254009849815056),(1599,7464243679437673132342718285201424),(1600,68310876637341842658328739),(1601,122060555853971),(1602,170428261982233),(1603,1333091880732483592),(1604,10920927381589449711621),(1605,1062975419295498403),(1606,1603336998922854436),(1607,119686534126683053747281926),(1608,6287740115727709995855576563843076),(1609,75264155698220743892992168),(1610,3991973603156920127684993695284996168216526852),(1611,15168364722),(1612,96720412005806800566984729),(1615,3791507817615213391808791284992709226062315536),(1616,1062976521022021796),(1617,9187527986383426224180),(1618,954846687443263509),(1619,1008905833206161436),(1620,427414925790610218493246707676404628291607),(1621,94905178111042243768041495),(1622,869298635421351964),(1623,11806492703663296028689),(1624,8264618768366909505552),(1625,8412557570254387380252),(1626,1396172513494917161),(1627,16980385980),(1628,126034243333491479996997637),(1629,250085953230210760012963512345),(1630,11031504262140027600902),(1632,47152018017013026699575312),(1633,1026919682362613907),(1634,31133086873885327973728278),(1635,1603340848153272388),(1636,84628054148616846921859080),(1637,9408852906269715636422),(1638,14020102025496744124445),(1639,6899897530218219479124),(1640,1603340297994346537),(1641,38690238368600704434978861),(1642,1711438235534458931),(1643,569520427085446293702431834140),(1644,255046176864330879080394727460),(1645,15168086163),(1646,14610172621787475607558),(1647,136351590015108),(1648,227807566732857324108715163656),(1649,815246651317002387),(1650,262469585527588075253608267780),(1651,1008912432087007260),(1652,292766414929051668),(1653,33249260510085932839936025),(1654,12618577297518587691078),(1655,84627943648315082530856985),(1656,3501383072076678909896677029285106715099103250),(1657,1116992224732946578),(1658,309521886043794948981678317636),(1659,463918595274227737),(1660,217903139613466025860607934472),(1661,136904768757975),(1662,75264155698213596262088872),(1663,8560329705973257404578),(1664,13134644785966536302633),(1665,1391682661991022651),(1666,38690238328064459900624921),(1667,38690238463185092702781476),(1668,38690238463181244412084265),(1669,4722929499900188860452),(1670,7121298993149721706653),(1671,250090486259217870514773196808),(1672,16980082845),(1673,15238159079420495020073),(1674,31133308239327159508254761),(1675,1769950940862922756),(1676,56631627194409),(1677,262473816583466763872196771846),(1678,68916889258322026468884680),(1679,8412706208291128754376),(1680,2941239),(1681,4058747605464788647977),(1682,88520887820434),(1683,15167824019),(1684,4501446951832549498916),(1685,63144577316795908696809209314666782770),(1686,65289927305006454142066834),(1687,232759326963785795111649198100),(1688,1445725856512966704),(1689,16980476117),(1691,136904768757961),(1692,136904768757973),(1693,169331569106989),(1694,3984960646212581957673),(1695,382840056743927830),(1696,140203169423575),(1697,17114644702),(1698,17114644705),(1699,102763306745121806009704468),(1700,136904701550793),(1701,13577380159482451329069),(1702,136904567234713),(1703,17113669727),(1704,13134568225872584024105),(1705,999917878962077719),(1706,990910679707459780),(1707,12617996333166656921670),(1708,14315015690164528848900),(1709,1582216129874555527191914881269764),(1710,7969961829224420671637),(1711,846776247694557221),(1712,1603389776487817314),(1713,28682839465138519396635840648196246532548089479174),(1714,130869466992081238495535112),(1715,26307452958),(1716,3911137628477079437342),(1717,38690238463181245754384401),(1718,316939248823444842569021964296),(1719,208915800236139),(1720,7707625157974313791026465851293702),(1721,38690238400130850635554852),(1722,4612140919377510178857),(1723,1148536115231670330),(1724,1008923970248548377),(1725,13134644787066249322537),(1726,4612140911130032021512),(1727,419240837358325359305714266051415610802180),(1728,8302034751048125776029),(1729,1008923978503487577),(1730,103366958002694580072947734),(1731,1603350193733672996),(1732,2048756129295782512152074393296966),(1733,238051045842985),(1734,1603350193599184932),(1735,1333101226581344292),(1736,954868685662224433),(1737,1391681011112968228),(1738,1333122118912909348),(1739,1391668914068725796),(1740,16980082781),(1741,1139515171880214682),(1743,8560320691625230835845),(1744,12618126937555850543126),(1745,68916741670855888258367620),(1746,1148546013588078791),(1747,11363649242107862163476),(1748,17114579007),(1749,17114644695),(1750,309521886043736399437541646361),(1751,302086991515232160715303698454),(1752,123158188269693),(1753,1076486766456979590),(1754,4564086911265324832126876584722579),(1755,1878069772278399068),(1756,1135032457738616877),(1757,1040457421292904614),(1758,1117009816449163413),(1759,13577380159482920968209),(1760,136353602519124),(1761,1121515618522783830),(1762,3505232680066530541574),(1763,13134536697924534312965),(1764,12544740816812287483957),(1765,139103321940125),(1766,941344691298836612),(1767,36875853451942888619786265),(1768,76774906955189633609343124),(1769,12544240881519320178708),(1770,8117414171977022865548),(1771,3800484181232996130836),(1772,564558692994865780672390742057),(1773,7010605019008093888666),(1774,972894631594533012),(1775,14124629646591547907388547224081440774),(1776,30528513220551081382453256),(1777,1042421682784182024677563334681),(1778,119988322805682997972582406),(1779,316950433490317721422740561940),(1780,56826413396900891879309452),(1781,37782916774040687840886804),(1782,37782658519623655907237908),(1783,84628054184646193696653329),(1784,8449455562006669320340),(1785,57733144655100011179442316),(1786,8449599694786998206597),(1787,9408708775686597656746),(1788,1121514519010639965),(1789,139102986395821),(1790,3300661385720894557377733858723345749516615686),(1791,136903761911961),(1792,7969952822025367298181),(1793,1441220604597878825),(1794,37782658434051964116738073),(1795,1396163717401845785),(1796,123156577132593),(1797,810740296265924657),(1798,8781668110263303856294),(1799,138555109965933),(1800,37782916814576383626223657),(1801,8523197496257114570915),(1802,3800308531501344301092),(1803,170430946590758),(1804,139650862686333),(1805,16980123805),(1806,13134644785965663854597),(1807,227053312196630),(1808,1860043275114029097),(1809,21542379540),(1810,8412670144302153113621),(1811,84628054283725385901482004),(1812,463926290513543213),(1813,56631627259949),(1814,16980074653),(1815,3984960646211776692265),(1816,196266785415204),(1817,3984960646212179370025),(1818,170426852646931),(1819,90673421260580225223573545),(1820,3210026235240055545881),(1821,1396143374825857043),(1822,10920927384338228887560),(1823,93699942347398218380722214),(1825,1396172513494769686),(1826,1031427131153162388),(1827,10920936417927373365289),(1828,1582206226354241226135316910358532),(1829,1387137825308483604),(1830,968389928965832855),(1831,1711438235534573613),(1832,51509167028037773176499104751672229892),(1833,2150098839976533167856543420432388),(1834,1333140809469730854),(1835,14020102025498287775773),(1836,1711438235534204957),(1837,1396143374758862870),(1838,1711438235534270541),(1839,53171716289343858257885463841555595270),(1840,12618036868861838139465),(1841,75264192591702293503836308),(1842,391859900986597401),(1843,139104060186811),(1844,102762421292397422382063641),(1845,1117014211944939548),(1846,13171304067138297561113),(1847,116561655931021),(1848,564565343267803042475728511001),(1849,68917036760191174992896025),(1850,1013431976378982557),(1851,15827702745755375796232),(1852,1121524415822626856),(1853,1008916273667153945),(1854,990910679573217413),(1855,139102516633757),(1856,8449622213886928814258),(1857,16980353052),(1858,17114521790),(1859,16980385901),(1860,105564390989849),(1861,1008909132882002052),(1862,1026915284315185189),(1863,139102516519069),(1864,17114603583),(1865,1026941675816788168),(1866,9335079445721628975304),(1867,92363339243545),(1868,69292256797301144608989316968463376434),(1869,1148536666665427142),(1870,4612149944717901447209),(1871,139103590260893),(1872,2150128559605231320833203346997254),(1873,84628054283725385901481992),(1874,16979959965),(1875,139654957080604),(1876,1139532215987372060),(1877,1144051210186719272),(1878,623990696393527666154492207129),(1879,631417430230437543553942134918),(1880,564552644860652118851946094617),(1881,77078171598920197260099668),(1882,6641530511650326749316),(1883,309511609325692407407106564116),(1884,124259243802771),(1885,74961961136805780887937133),(1886,37388350937500530408859200991573377052),(1887,1031449124338835657),(1888,136904835653801),(1889,136904701649097),(1890,123709555384516),(1891,1657456061760274480),(1892,1139536064547561672),(1893,1116981778567078037),(1894,139104060137645),(1895,175930450911279),(1896,12482781247),(1897,17114710231),(1898,8707894651363544899717),(1899,842272647731814548),(1900,9297888682611179692156),(1901,1116992224263086229),(1902,12544457061998149673033),(1903,1540348726211158023),(1904,8338730053320861573163),(1905,119686534126683053747314694),(1906,11806492703663564595232),(1907,7379400247656378327068),(1908,23575750731575332442406921),(1909,1008895387510186133),(1910,4828285573015055189520772096381924221338755078),(1911,11364059142792415715348),(1912,13134644787066249257001),(1913,1139514622123343916),(1914,193132549993065123368197529606),(1915,1117009816449130645),(1916,1878071421747036219),(1917,68916741670855888258506900),(1918,1031423831544315944),(1919,8412616112100734443564),(1920,13134536697925339521029),(1921,139103590375597),(1922,1139514622123278364),(1923,24482445096286304323436550),(1924,6936791021115491385477),(1925,1117018613817319570),(1926,4722659250933841764377),(1927,38688762466928728410947613),(1928,414379549934395411),(1929,75264155698214696579039400),(1930,1139514620110077996),(1931,8191327264457341788313),(1932,1914090321684774950),(1933,124258908332195),(1934,940928126330838632138464018473),(1935,435612607533037469226064500636324655767558),(1936,215511124738119),(1937,193140711459882176623574925321),(1938,970648357720847341953768554518),(1939,119997251088368065553940484),(1940,14647093138680357363716),(1941,84628054382809525573066757),(1942,118477608307068424572575750),(1943,65304613033049719966354836219492352004),(1944,15385138550811373772820),(1945,1117009817724272789),(1946,11068816619138860818468),(1947,1523763),(1948,1026943866047635525),(1949,7221275663808132390701008557531177),(1951,1116992225001382034),(1952,10625689396170474094616),(1953,13577380159482451468333),(1954,316939249118606267343349923857),(1956,10920801280799883444249),(1957,5030582332148796657468059751227538),(1958,195720318328899),(1959,56523960545023601475387420),(1960,71947061670375303459125108978225487878),(1961,169330495365145),(1962,136900539482136),(1963,56496571353707377614485947428337262617),(1964,170432557203478),(1965,855787295844245661),(1966,104466155479197),(1967,9150449851205806235800),(1968,84628054382822719511273494),(1969,118788399055734678080241668),(1970,11806492703663765823505),(1971,169330495365139),(1972,12544781312374891642900),(1973,61147084221944954860115995012903403526),(1974,9150427333207399956508),(1975,13134644785966536564804),(1976,5030594711247253253814675683123348),(1977,11806776465076047421481),(1978,15385134030717125541914),(1979,37222704510649023746098822207757254803),(1980,7708226841266817481521796007952432),(1981,7859042644861767557144),(1982,119997730703713982338015238),(1983,463926291117547561),(1984,1116995522865111084),(1985,887299847174111366),(1986,11806492703663296061457),(1987,1008923977697665049),(1988,75264044954699308977406104),(1989,7859263334438519799848),(1990,66498890031626627358892166),(1991,616562149500627947289085976628),(1992,66498890031626628634001542),(1993,1008923425392271509),(1994,66498779238544706290942085),(1995,279252315901468694),(1996,8486511197884091015193),(1997,616563963479788305723994628264),(1998,1008923426667380885),(1999,999920077649412247),(2000,8191345278856656896152),(2001,69521130536906402029600793),(2002,1387164214527172649),(2003,139103321940149),(2004,136904701575337),(2005,5030582339705136544983239741407389),(2006,851283146057285660),(2007,31132238197543403268579353),(2008,69823841895464978548695174),(2009,6287802016356599351713942051356676),(2010,7896057743388835266588),(2011,1387155418031357981),(2012,1387155418031431685),(2013,983017481616946023962465419270),(2014,84630747607461879957626900)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442044,get4 s2442044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd0c3068b7910c1 0x2de4422460d9f5a 0x1c2322cfad0686 0x3eb43228a791d22) (w 0xf5400a81d90002 0x45c56f40718686 0x29e45408cb30f4e 0x23d444d886118d6)) (q (w 0xf742458071103a 0x3eb40ee81d50686 0x540ec80010c1a 0x14d40ab400187aa) (w 0x23a440389d6802b 0x55e08b8f0880e3 0x2245c52b0cad 0x14e462740018d0e))) (q (q (w 0x13ec7ae885101de 0x12442478a6b1216 0xf54000890d122a 0xab4365878c8003) (w 0x4768452b855e 0x275c6b887628003 0x19166b78e5d0c1b 0x1ce62478d571215)) (q (w 0x1dec5c48f531151 0x1e363ee89ab0fa2 0x1ff638a877b1711 0x1c5a477ce7110e5) (w 0x3d4c27d89998262 0x242c0384a6981ea 0x3d4c0ee8a3c80e3 0x22a448580710d1e)))) (q (q (q (w 0x1c634386bb0dd2 0x1a3c35dcf2d0805 0x22943f888a10ebe 0x1e0c3a189ab1ea6) (w 0x397433480711712 0x1a042a9878d1ade 0xf741ef868714d6 0x1cf2038c00107aa)) (q (w 0xc8c518840318de 0x282429a80f503ba 0x1d7c35d4a318d0e 0x1e0c72e8d710e86) (w 0x4c42a98a830f1a 0x29ac454868109f6 0x1a1c45287f11142 0x19745188c9e8d77))) (q (q (w 0x50c25a8dc901ea 0x124453587389463 0x1a1c3064a319462 0x1ba463b860d8cba) (w 0x2a9c72e8a3109f6 0x2b044c3873f0fae 0x1c744af89790ef6 0xf7c35d8f530e2a)) (q (w 0x1a1c00083d507ba 0x1c6038865d0c8e 0x32c235dc0011156 0x35bc72e8d710ec6) (w 0x202c4af873f0fae 0x1aec7a9890d11d6 0x1c41ef83dd0d0e 0x1aee0d68e2680e3))))) (q (q (q (q (w 0x191639f87d70c89 0x137c76f8c151861 0x124439c46e989f6 0x205448886448e73) (w 0x201c48586448ec7 0x28f674888aa9463 0x257c322c6870c89 0x20741ee83df1ea6)) (q (w 0x445a88f5122a 0x3e9c496400180e2 0x1c600083d514d6 0x2494541c3d51d09) (w 0x2302038c07117db 0x1c61ea80711aee 0x1c44548a6b1155 0x8e414a407187aa))) (q (q (w 0x1c61eb80709183 0x1a8c7b084bb10bd 0x1a042a98b890f06 0xd0c09884fb07aa) (w 0x1c400083d71196 0x2952038c0011166 0xf2c4f844bb8a92 0x2fbe2968d9a93e3)) (q (w 0x288a60ac2ff0c45 0x3a441ea868117de 0xd92038c071147a 0xccc5e34a3d9ebe) (w 0x3d4c38a877b12f2 0x2f5e2ef8bd6978f 0x1812595c55d1655 0x3a445f6460587aa)))) (q (q (q (w 0x23ec52488fc97db 0x196c1c385df1d82 0x2fbe0a184f709fe 0x1c60388bc717d9) (w 0x3a1c56a4bed9296 0x176c4a38eab1282 0x14241c38fa90516 0x1c6c4b68bed19f6)) (q (w 0x3e9c45a833317ba 0xfdc000894d0286 0x24e403883d7119a 0x62a5f6c071125e) (w 0x2c9a627c1d901de 0xf5c4664c65866a 0x34441dd807118d7 0x1c44308001129a))) (q (q (w 0x31de53488b498df 0x253449c8fa718d5 0x1c463b800100e2 0x663781d917da) (w 0x2172038c0150631 0x3dc41b243199eb6 0x21741a1889717c2 0x19bc602863c97c3)) (q (w 0x1cf43a087d30eae 0x2f8418d860307fa 0x15744ab867d0c2e 0x24d4495885d102e) (w 0xfc44a486870002 0x2fb62ae8e748c7b 0xc62602c12d1d41 0x75410e43198c7a)))))) (q (q (q (q (q (w 0x61a31ec3ff07fa 0x3940a843198632 0x19ac2438cf11952 0x1cb43e986d50cd2) (w 0xffc39d873d0e7e 0x2c32243c65f0002 0x1ec79f8cdf020a 0x14ac44b82db05b2)) (q (w 0xb8c35b86dd02d2 0x1dcc1ca83930552 0x197c3e887d70e5a 0x217440a88f11222) (w 0x2444000821d060e 0xdc216cc81511e2 0x14d44eb8ca905d6 0x1f4c1c9866b0bd2))) (q (q (w 0x1cec39e89790e5a 0xcec32f83fd1556 0x1f241408e12961b 0x9545c28ce319be) (w 0x225c311831f10f6 0x1adc36e81690a56 0xe541c982a905c6 0x1f443eb872d0ee6)) (q (w 0xc1c16c85ef0cd2 0x424381dd161a 0x244419d865f071e 0x157433e881511e2) (w 0x150c2b742d990ba 0x71c0e482d909ee 0xc141fa8957034e 0x2174495855d0cfa)))) (q (q (q (w 0x1a1c1c783f7102e 0x252449a83190526 0xff462c821c85b3 0xc66000873b0fa2) (w 0x73c0ea807117c1 0x1d0c3e983ff07fa 0x244400087830efa 0x3712243c81511e2)) (q (w 0xffc1fe81d505ca 0x1f744bc874306e2 0x393c09880010fa2 0x14ae04d88151222) (w 0xffc1fe81d500e1 0x1c8c4bc87d30e76 0x2f84295864715da 0x2de41f88a6d12ae))) (q (q (w 0x205c00084871712 0x217440a88f11222 0x1c649a81870686 0x17b429a81dd13ad) (w 0xffc1fe8c5905c6 0x1f4c39d83930cd6 0x373c39189790e5e 0x1c432f833b15da)) (q (w 0x448888f1102a 0x317a038c2d90946 0x8442aa878b0d96 0x1c20dac1b50bda) (w 0x19a2038c9490d0e 0x180c55442119306 0xf2444b86870636 0x21741d981870cbe))))) (q (q (q (q (w 0x1c603889490002 0x19f402385c11b65 0x157452483f307e2 0x21ca16cca6b19f6) (w 0x52c22f42e386f6 0x1d540b48af110da 0x1b74299849508ca 0x3cb45f485730fae)) (q (w 0x316476781cf043a 0x157428483ff07fa 0xc643968395086e 0xcec000886f0fd2) (w 0x32a41b641698cbe 0x1cf43e98e5d0cd2 0xc644bc872d02d2 0x197c3f4886f0676))) (q (q (w 0x33ec524818706f6 0x40a186d905b2 0x1c417180cf00e2 0x2a1c6af41698d0e) (w 0x15b44bc8d0b0332 0x1a1c18c88770ae6 0x1fa44378c4b08ca 0xdec32f8879088a)) (q (w 0x157452481871cf2 0x33c36c82d919f6 0x6660a1800105c6 0xf240c38ab10241) (w 0x13dc27f81990766 0x2bb2090c07102d2 0x1cf44bc87d319aa 0xc6c30183fd0e76)))) (q (q (q (w 0x156425941698d0e 0x666000837b02d2 0xcec34386a50631 0xdec3f4886b10de) (w 0x33c0008199030e 0xe5476f81b48333 0x1cbc4b387650726 0x1c8c39484910826)) (q (w 0xcec1b686291b9e 0x13ec25184df0262 0x1c40cc8120836b 0x1c41bd88428243) (w 0x197c0da41218242 0x2a041f889568333 0x55c3e081050eee 0x6d61a1880914ca))) (q (q (w 0xb8e6258c930889 0x1ec4170861f1605 0x73c4ab84951566 0x2fa42b6833b08f6) (w 0x1b6c631853311da 0x1d5c6b78e5d0cd6 0x1cf43a089790fa6 0x418f83fd0e76)) (q (w 0x197c023855d0a12 0xa2c0a18a4905c6 0x34845ff42e1896a 0x1a1c17043199566) (w 0x4840a182d9030e 0x30141b642e180e2 0x19a400e864706d6 0x223c53686030136))))))) (q (q (q (q (q (q (w 0x3ed41a181b516f2 0x1ab440488070046 0x23a44858d6f0eba 0x24a46258c92803b) (w 0xcec36d8ab3124e 0x1f4c72e801d0cbe 0x1cec39e89790e1a 0xb84343831f07fa)) (q (w 0xa2c0388001096a 0xcf44b1401d8242 0x397463481b5867e 0x1f4c37e8ab31ade) (w 0x1cec39e873f12f2 0x382449983fd04f2 0xa2c475890d1016 0x171479c845c85c3))) (q (q (w 0x2f6447e445d80ae 0x121c27f845c890f 0x39743b0874d087e 0x1bf43aa87571ade) (w 0x1cf439f87410fa6 0x382417083fd0b62 0xa2c00088eb121a 0x1c400e8687124a)) (q (w 0x17ec555401d8242 0x1a1c18f818705c3 0x292417182d910b2 0x7442a88570516) (w 0x48403884b50286 0x10fe0798974803b 0x380a22ec16919ad 0x12ce4bc84878e76)))) (q (q (q (w 0x4c41d9845d1c86 0x54c19f843e88bb 0x2bb41b88739081e 0x25e43bd8c010daa) (w 0x774701873b0e7e 0x137c0008d6d03aa 0x1a1c21fc13109f6 0x3cbc790452b80ae)) (q (w 0x12c02889791802 0x1a1c701843f0e76 0x14ac47288f70ffe 0x3b0c2d8800109f6) (w 0x40cc802308ba 0x10fe00e812100e2 0x2bb406e853314ed 0x25e43e98ca70022))) (q (q (w 0x1cec39e8a6502ae 0x380c1a183b31122 0x2034011868702d2 0x41fb81430332) (w 0x740908071087e 0x25cc7968f2a81bb 0xcf413a87610ebe 0xdc46b78e5d067e)) (q (w 0x25e43e986d515da 0x380c39d873d0e7e 0x1f9442881310d0e 0x7427d80dd109a) (w 0x166200ec1210002 0x89c4d240dd8f3e 0x3940798365061a 0x24fc20d8cf901be))))) (q (q (q (q (w 0x30bc02b89451926 0x206400084b5120a 0x21f418f88f31226 0x48609884fb0946) (w 0x1f340b985431b69 0x346444c8a6502ae 0x312c2e9893f128a 0xb6449681211a6e)) (q (w 0x21f40a183430766 0x1704769412186f6 0xb8c49f8319128a 0x50c67d8a49086e) (w 0x377a16cc87d096a 0xd9c643815304ea 0xc3618f800100ae 0x14cc56e814b16a5))) (q (q (w 0x146c572846b128a 0x2b0418689051a6e 0x1c9c39489670d3e 0x2bb40e785530e46) (w 0x13ec0988aff0c52 0x232c19d82d9125a 0xdec43e831f0242 0x23cc48988190002)) (q (w 0x52e4bb83fa8243 0x37f216cc73b07f5 0xcf4096861d00a2 0x390c07e814b067e) (w 0xc7c00082791566 0x1c409089368297 0x2b3a00ec01d10be 0x1347d940718bfe)))) (q (q (q (w 0x1c5458a897900a6 0x399445841218666 0x3b3c4af8762861b 0xc6645888f11ea6) (w 0xc6219ecf531161 0x34fc4af812d0e7e 0x1a1c00088b1067a 0x22bc34d88a88633)) (q (w 0x1cec3bd8f531146 0x87219ec73d12b2 0xff43be81d50fa6 0x22a4343869b07fe) (w 0x1fc445088a3115e 0x10fe19e8001114a 0x117632286871d9d 0x4b44af890b11d2))) (q (q (w 0x34fc7a98e650076 0x2924000833d087e 0x191221fc4450286 0x4b44af873d1d9e) (w 0x202c69f8f53083a 0x23f445588eb121a 0x41fb843f1b62 0x196c2ef8386883b)) (q (w 0x2f5c43a446b8a36 0x1c54492897916c6 0x22ac4998f531cca 0xfdc0a1841d08d6) (w 0x21241c3441d8002 0x87463086b68a57 0x1d5c7b18371089e 0x1344bc8c010fa6)))))) (q (q (q (q (q (w 0x1cec39e874100a6 0x13fc00083ff1ada 0x1e322e2c1310d0e 0x7e410e87910aaa) (w 0x1a1c0008ecf07fa 0x35bc72e8d68843b 0x1cf43bd87d31712 0x17140ee821d0e76)) (q (w 0x39740da421d8d0e 0x25e43e98aed1ade 0x35b439d873d009a 0x4c410e81d507fe) (w 0x13fc343852b1152 0x22943f888a11146 0x41fb81430fe6 0x14247d48386836b))) (q (q (w 0x1a1c7678a30843b 0x4b44af873f11d2 0x6d469f8f531cca 0xfdc0a1821d0002) (w 0x257c39f845c836b 0x202c69f8f53025a 0x445588eb121a 0x117423581b488bb)) (q (w 0xfdc0a18319083a 0x14ac4a44319803a 0xfdc0a18e65125a 0x24dc459881b0002) (w 0x3e8a00ec01d0632 0xb8c649884f1492 0xb8e42181431896 0x216a18ccb61196d)))) (q (q (q (w 0x1c468c884f1d86 0xdec42182e310b2 0x217452b8319096a 0x72038c01d14ae) (w 0x7041fa42e38976 0x10766068c188633 0x1c603882e310ad 0x15c4171c965093d)) (q (w 0x73c2f6c6810b8b 0x22a43148aff0aa6 0xfdc0a1852b08d6 0x227419d87f30002) (w 0x296c78a831b1162 0x744238dcb0a9e 0x158c7d0462980e2 0x2f5c1c34645895e))) (q (q (w 0x1c431488aa8d5b 0x157453385c480e3 0xc3449545c594d6 0x18a618283f4861b) (w 0x15742e281c10cfa 0x90c56945c594d6 0xfd40e085708db3 0x19f44b28305093e)) (q (w 0xc3423585591836 0x50c2a78dcb0b8a 0xfd61a7800107ee 0x14c434081710c51) (w 0x297c76984af0ac6 0x18a6732892482e3 0xfd400083f702e2 0x11c52441718a92))))) (q (q (q (q (w 0x215442b83f58a56 0x50c0b8885d1cca 0xd3c00e800107ee 0x3a94448401d80e2) (w 0x5c6223846c80e3 0x33ba36ec98107fd 0x3f239cc3fb1576 0x19da3b1c9790f42)) (q (w 0x15042578531073a 0x1e2e2a085c48eef 0x4b409486e302d9 0x1f4c1b68c4f1cba) (w 0x197432f89790dca 0x1b7439d873d0c8e 0x252429c868707fe 0x764000891111e2))) (q (q (w 0xfdc3bb878a82db 0x740b68a6b0aba 0xed46cc8b528dc7 0x1b4c0c386e592ce) (w 0x4c43908f610676 0x4186892b09f6 0x740b686e301de 0x3cc439e416d926a)) (q (w 0x1a1c29c83ff0dba 0xc3236ec87d061b 0x400e81d901de 0xc7c39c89048dc7) (w 0x1b7437181491a6e 0x3bc0ec800106f6 0x10fa36ec16d003a 0xfdc0b6846b036a)))) (q (q (q (w 0x399449641b58286 0x6d40a488b319f6 0x5b400e80010dba 0xcec0988720836b) (w 0x4845b5443f8002 0x23a445488fb1252 0x22b2090c0ef1216 0x4c473288a30ee2)) (q (w 0x154c6a146dd8002 0x3bc0ec81311a5e 0xc7c39c46e38946 0x1e8437e814a8e43) (w 0xfec39d873f12f2 0x23a44948873063e 0x1b8c0a5c001100e 0x740ec8d4106f6))) (q (q (w 0x369467d46e382da 0x249a39cc55d1492 0x23a447d8873045a 0x8a116c8071216) (w 0x3d8421f86d30dca 0x8b421fc0ef0262 0xdec7618c930e72 0x7425a81430dc6)) (q (w 0x2202116c1b502da 0x1b741fd8abf0636 0x764000833d1cca 0x292400081d90242) (w 0x11ac0da801d088a 0x50c1fb816d045a 0x116420d89268243 0xb9431a8dbb1756)))))))) (q (q (q (q (q (q (q (w 0x1bd41fd887304de 0x1d6439f805300ae 0x257c58a812d12f2 0xccc69f87150e3a) (w 0x22a447d8f0d16d6 0x16c407781d90002 0x9bc70f41b58886 0x1b747b08dbb0da2)) (q (w 0x1b7219ec0010262 0x110c0da833d1926 0x8b42358121043a 0x7425a83f70286) (w 0x4390412182da 0x3bc6a341b583b2 0x3b0452488fa843b 0x35040a5422d8bbe))) (q (q (w 0x740ec8143045a 0x13dc32d84fb09fe 0x29220a5c16d0242 0x3b0c47d855d1b4a) (w 0x13fc27d865b0296 0x5b40a1812109ee 0x22aa0a5c9370243 0x6d443a422d8c52)) (q (w 0x10fc49b433d91fa 0x5b421fcd79124a 0x4846d58d79061a 0x400e81d901de) (w 0x4840008dab045a 0x2f641bd833c8c53 0x18a4090816d003a 0x11646288f388dbb)))) (q (q (q (w 0xc6c31a8bab1122 0x14c37a83fb05ca 0x4b44bc87590e7e 0x1c5438e895f162a) (w 0x3d4c78683331a7e 0x4455833d11fa 0x1ab42d880ef03b2 0x1b7422e814b17de)) (q (w 0x741fb814309be 0x52e314812102da 0x764000830d087d 0x35e40b6801d01de) (w 0x52c11681210296 0x1d4200ec1210002 0x191c36d41218bf6 0x1cf44bc87d306da))) (q (q (w 0x1f5c31e414b8e76 0x43cf87990e86 0xa6413b812e82db 0x16c4311422d990e) (w 0x9d47968698861b 0xa64643875f0ece 0x1b5437e8e5d1ade 0x380c39e873f0fa6)) (q (w 0x218452b894d1c32 0x41fb8057036a 0xc7c47a8915103a 0x35bc4b141b5803a) (w 0x3c043e981290842 0x1cf40a58c6d0b22 0x386470185fb02da 0x245440e800107ee))))) (q (q (q (q (w 0x32da0b6c01d11ea 0x226c0b6894d0796 0x25044a385791a32 0x6d44838c4b1d86) (w 0xdec43f801d1296 0x25020b6c01d1296 0x176c7608eab1eae 0x261c67d83870516)) (q (w 0x3d4c69f871d024e 0x142400083f70286 0x5b400e88b51296 0x5b473288b4836b) (w 0x7400081b5125e 0x2e32000c01d1272 0x95c01b401d8c2e 0x3af4431405f80be))) (q (q (w 0x4945c6416d9086 0x6d62268b46824b 0x1a1219ec7391a81 0x10fe1f883a305fe) (w 0x11760d180af033d 0x2644ab832b173d 0x2e1417f82d68657 0x37cc5c242ff80f6)) (q (w 0xbfc33f462980f6 0x5dc0cd42ff8c52 0x18d612287f48c53 0x33cc536817308b9) (w 0xecc08d89951eba 0x18f649a854d102e 0xffc09883d50525 0x257c560873f02a2)))) (q (q (q (w 0x18f4458896b0e3a 0xa4e49a8001123e 0x24ac6e0850313e9 0x18f648f81270262) (w 0xffc342c97b0fc5 0xb1c0b98a028d33 0xd0c4ca822719e6 0x27416446ad8766)) (q (w 0x8bc38386970566 0xcdc6b783dd07be 0x22c4071869915f6 0x1c344ac87d30d5a) (w 0x100c58c873d002e 0xe3c149831b0c06 0x247c4788911102a 0x24d431e88971292))) (q (q (w 0x1b405642938002 0x38c6bf896308fe 0xf7c1178241029a 0x2bec4b58d6f07ba) (w 0x1ab433788b10d32 0x1d0438689590fa6 0xc6c30184030e7a 0x252449a863d0526)) (q (w 0x23c443d891f112e 0x2b600088151222 0x19020a6c99912d5 0x3c4117896308fe) (w 0x25ac57d8d6f01c6 0x1d044ac87d30eae 0xa4e20187510e7a 0x24844538d910c06)))))) (q (q (q (q (q (w 0x242440188e7111a 0x368223fc00107ee 0x22a421c86db0262 0x22cc45188af115a) (w 0x1cf43e9873b0ef6 0x3d0c6dc86388d5b 0x381c49346dd8636 0x19fc1ea89ef0dc7)) (q (w 0x1d5c35686dd0c2e 0x100c39d874112f2 0x185c67546ad8636 0x36a433f86e58aa6) (w 0x4c434c872187aa 0x224c44787398af2 0x1dc64408889112a 0x1dde45981691151))) (q (q (w 0xf543bb8e2b0dc5 0x1d5c36e86170cfe 0x240439d874112f2 0x1dc418d86ad0806) (w 0x17542ed8ec10396 0x50c69c851308d6 0xc6c14946ad87ee 0x243440588910c06)) (q (w 0x1ab449b88ab11d6 0x21da149c37b08fe 0x3bf43cb87d3154a 0x2654256873d044e) (w 0xc6c1c385c90806 0x21d443186030a26 0x2b4149887110fa 0x2b600083f70286)))) (q (q (q (w 0x24ac6e0850309ad 0x22c44bc811b15da 0x15341ff86990e76 0x24d41eb833b0c7a) (w 0x224223fc001123e 0x21ca356c9371562 0xffc597873b0d4a 0x46c1eb833b0a9a)) (q (w 0x41bd887110ea 0x1a96056818708fe 0x44468ab11241 0x1dc64f789268dc7) (w 0x25e457688a9111e 0xf5c19d83ff0e76 0x34e42ed8ec10396 0xfdc0a1851308d6))) (q (q (w 0x1a941c386ad0dc6 0x50c056818708fe 0x1a9651580ad87ee 0x4371c6871241) (w 0x2514715893e8eef 0x1a1c3c6c8b30f17 0x144c69c8fa90bb6 0x1a1c44c47778eee)) (q (w 0x1ddc34389368f63 0x2b452e837b0f62 0x176c3c540ad8d4a 0x1a962898d391f52) (w 0x323a3bbc3b31f55 0x1cec19b83fd0616 0x1a16342894e8f17 0x1fd657d82411afd))))) (q (q (q (q (w 0x1ddc45886050d09 0x18f40e7891f0a9a 0x181649a88970002 0x2b23bbc5031995) (w 0x61a302c87b0c0a 0x225c30287ff9562 0x18164a486871292 0x1e2a404c20f0565)) (q (w 0x25e407180f112b2 0x4c47038b930e46 0x1424760865a8f17 0x1e2c48b880d9492) (w 0x242440188e7114e 0x22a23c5c0010286 0x2fa42ed81690ee2 0x3a443c5854d1a72))) (q (q (w 0x8bc3fa4169839e 0x82c159477195f6 0x183424482c90596 0x17e4301866f0cd2) (w 0x1c4439f87d70913 0x1c143b8871b12be 0x7541ee83f90d6e 0x202c48688eb03ba)) (q (w 0x253c0a28e2287f3 0x5a445583f90d0a 0x5a61bd838f0d0e 0x1a4c3c1841f1665) (w 0x9ec13e85fb09ce 0x33dc44984390af2 0x176c44a84fd0262 0x22244478553092a)))) (q (q (q (w 0x15bc2ba865b1f52 0x1534289846b17d2 0x22043f688871116 0x50c0b4888d1122) (w 0x7740ea81cf07ee 0x22ca0b4c00106f6 0x248444c89370d4a 0x5a6000837b02d2)) (q (w 0x3ea41bd85db0f19 0x24841fcc5131a72 0x1b6a306c0011562 0x224c342ce071526) (w 0xdec2ed888f1102 0x153469c865f17d2 0x183444688990f62 0x61c35683d70002))) (q (q (w 0x2ea20b4c1cf02d2 0x1d5c4ef897d0d0e 0x138c21c877f10f2 0x119c43684fd166a) (w 0x4c426e84a1082a 0x154c24a811b0b92 0x15d432d838710e6 0x15342898be90ade)) (q (w 0x21c443e887510c6 0x2b40e7860502d2 0x2b600083f70286 0x228c45784391801) (w 0x82434441699152 0xe441558c8e8c0b 0x14c418d816507f6 0x8bc4b984ab0ab2))))))) (q (q (q (q (q (q (w 0x33a457d80f101c6 0x18f44788911102a 0xcec1eb8001123e 0x25e44ac872f0e76) (w 0x24ac1eb8e070e46 0x29542e281871162 0x198c73583f71cfe 0x24d4000891f02fe)) (q (w 0x21c2306c0ad112e 0x29542a8869386f6 0x73c2ac85ec8d4b 0x61c48b8d9115fe) (w 0x246452f846b0b8a 0x5fc1fb81431d52 0x2b430686a50002 0x34e445545ed8002))) (q (q (w 0xe42356c8650bb6 0x8bc5cd86910556 0x33a457d80f101c6 0x202c475833b07ae) (w 0x7540ee89590e5e 0x4c47038aff0e46 0x34e428289250636 0x13523c5c3d70cb6)) (q (w 0x176c2d088750a26 0x1ab425586730f16 0x13f421c8bb48d5b 0x22bc250813115da) (w 0x3ea468f88a31152 0x50c289846b032e 0x12a45eb8d1e8f17 0x1e2c455478d8a0a)))) (q (q (q (w 0xcec1eb83f710ca 0x435285510d5a 0x3ea449447b182fe 0x249449385131c56) (w 0x128427e8d848feb 0x3ea468f88ff1276 0x34ec498851308d6 0x1c8c39489590eca)) (q (w 0x50c3fa81311c0e 0xf5c2a8878d07ee 0x21264bc8e069037 0x1ab43d8881b070d) (w 0x17b42a88e7f030e 0x1a940bf83f70286 0x17b600080ad0c1a 0x22342ed8d391121))) (q (q (w 0x105455646ad8002 0x1e5c4488d39153e 0x381c674872301be 0x224c3c6888f0262) (w 0x61c2f783d70d5a 0x22042a88e7f0ce6 0x1a942f6888d10c6 0x2b600080ad0c1a)) (q (w 0x2b422f6c5111485 0x19a2306c2431c62 0x1cf44bc87d31eb2 0x2712352c3ff0e76) (w 0x396c16546ad8a22 0x62435b8d170d1a 0x5447a2804d01c2 0x1c3439d89791632))))) (q (q (q (q (w 0x100c39f86d50e7a 0x3a04495404d83b2 0x1ab4481804d09fa 0xf7c1eb81870686) (w 0x24d431e86a507ba 0x100c39e87d30cde 0x205c40a86870636 0x448f88f11222)) (q (w 0x2524301889703b2 0x2b2a026c89710ba 0x25ac4af873f0d0e 0x252402688b101da) (w 0x225c056885d03b2 0x626759891e809b 0x1a3633f86e50d01 0xb2c16482310565))) (q (q (w 0xf741ef81f900d6 0x18f43b3814b0e16 0x1c343e98935166e 0x100c3a8873d0a76) (w 0x4343831b1562 0x7644788911102a 0x2524026893d0c12 0x136056889710ba)) (q (w 0x1ab648c85051249 0x216c4238e2b10b1 0x34e47d4837b0bb6 0x214c42288570a26) (w 0x1a1c0ec82928dcb 0x22641fc89368527 0x437282931242 0x24aa026c0ad009a)))) (q (q (q (w 0xfdc0c385c51c72 0xa4e000891f0a96 0x19dc5cb839d1835 0x448f82930a96) (w 0x225c42e89350636 0x3e22026c04d015a 0x141432d85db1d82 0x2bfc0c3429397ae)) (q (w 0x2b400086e4873b 0x203448c43f9809a 0x171600081430526 0x13f46c1846b11f1) (w 0xdec45380ed029a 0x41fb8143122e 0x34e2372c5c503b2 0x22a449287f50bb6))) (q (q (w 0x1c840b482d88e17 0x22bc45684fd0af2 0x38ac47f42d99146 0x3b40a684fd1202) (w 0x196c7d485db05b2 0x53216cc31b03b2 0x13dc28988ab01da 0x177c16c478d83b2)) (q (w 0xb66385878d0cb6 0x13f432d85df1111 0x2204076814d09ee 0x17140ec82d9111e) (w 0x1341fc86e506f6 0x30045e284e6809b 0x1a9216cc1310ef6 0x1574439813118ea)))))) (q (q (q (q (q (w 0x144c31c8f790c2e 0x1d043e9875710ea 0x1a1c3018c990e7a 0x21ec00088710636) (w 0x134421886303b2 0xcf443a43f9815a 0xed44e6433d8286 0xc6c1ce83870b8b)) (q (w 0xfe443e833d10e6 0x21ec421886303b2 0xfdc0a1804d10e2 0x2612026c0ad0002) (w 0x24d2056ca1f1312 0xbfc66f4197832e 0x21747b683c916fe 0x367a17fc255058a))) (q (q (w 0xbfc5bf8cdf0546 0xcf612a891f10ba 0xe762ee8ebf142d 0x17442c18ebb0d49) (w 0x15746d4839d088a 0x448f863d0312 0xcf40ec893509be 0x2aaa1cec00104aa)) (q (w 0x3db417f8187060e 0x36a435243f9858a 0x24d4000863d0aba 0xe7470783f903b2) (w 0x2524000891f0d0e 0x73c6c0885c873b 0x36a434386991e1a 0x247c31e85030aba)))) (q (q (q (w 0x3b44b543f98002 0x24d2385c9590dcb 0x1341ce88b107f2 0x1a321cec94910f6) (w 0x299456643f98af2 0x11fc0c3468d8a9a 0x301a23fc85d1eda 0xffc07580e100a6)) (q (w 0x1b4439d815102aa 0x33dc16c827d04f6 0x23c448888150872 0x26c2075c4fd0262) (w 0x17442c1825f19be 0x2c7412489b285b3 0x3b44352424984aa 0x250c16c8e0f0492))) (q (q (w 0x205c162847f01d6 0x247c4a486870262 0x383c55540eb8002 0xbfc19e8187060e) (w 0x252434382c51eda 0x3ac4814249923e 0x412481d91256 0x2c7453c89b281d7)) (q (w 0xf541eb81870762 0x10a42ee8b5485b3 0xffc0a5893d0d4a 0x9240ec80eb05b2) (w 0x1a1c4958131102e 0x448f894904aa 0x205c4ab868c81d7 0x95c19289350493))))) (q (q (q (q (w 0x299454087c900f6 0x247c43d804d076e 0xf541eb81870002 0x1a3c72b8d7084ab) (w 0x257c39f87d70806 0x95442e80ed12d6 0x244440a869907be 0x95e4a4868711e2)) (q (w 0x1cec17fce5f0cd1 0x1c8c4bc865f0fa6 0x9543468e07030e 0x7640ea885d126a) (w 0x20540268257039e 0x448f88f11222 0x22c44a486870262 0x1341ce892b01d6))) (q (q (w 0x50c0cb40eb90f6 0x448f89cd0796 0x9560988b92832f 0xf5c12a81971255) (w 0xee4458818701da 0x3a3c42e89cd0796 0x448f804d01d6 0x314078824681d7)) (q (w 0x2a3c334820b0bd2 0x1f4c1c98395130a 0x1cec39e872d12b2 0x31619a865f07fe) (w 0x257c39f87d705fd 0xbfa0cbc65f130a 0x197c396873b0fa2 0x95638b896a848f)))) (q (q (q (w 0x229a12bc5fb1235 0x246217fc00106f6 0x50c1a783f707ea 0x3ac000887105fe) (w 0xf5460d8918867b 0x25ac38a89791c0e 0x21c417f833d122e 0x246219ec0eb0002)) (q (w 0xbfc652885317da 0x3be21cec0010286 0xdb45f487230a66 0x3140e781451232) (w 0x1a1c1ce818707ae 0x13416282ff0666 0x239c401890901d6 0x419e892110e2))) (q (q (w 0x1ec5a28dd4873b 0x29941ea8a810f86 0x2344f443f5876e 0x306c1f883f30656) (w 0x256448c8afb044e 0x245c1fa8e070e46 0xcae17f83b70002 0xfd61eb86870189)) (q (w 0x82c1fa81d50d21 0x1cbc57d8393072a 0xf5c703872312b2 0x214c19581870cbe) (w 0x329407880e30666 0x50c1ce891705fe 0x2424075804d058a 0x248443888e71006))))))))) (q (q (q (q (q (q (q (q (w 0xbfe19e80df0002 0x50c3f9852b1155 0x1622195c3f706f6 0x34e42898fa90bb6) (w 0x22bc1fc88ac867b 0x11ac7d485db1146 0x22ac0a18d390a26 0xfdc1bd832b1152)) (q (w 0xa4a195c0eb05fe 0x1f44334439d8286 0x17ec1eb81690d0e 0x228c45688a909fa) (w 0x3ea42ef85db06f6 0x5a632f8d390a26 0xe740b4837b1155 0xdec4594169830e))) (q (q (w 0x7642fd86a487eb 0x1a1c2ed8847115a 0x4c44558d391f1e 0x50c1bd82931152) (w 0x5a41ea80eb009a 0x3ac17f83f50656 0xcae32f818682d3 0xbfa1fac7dd0cdd)) (q (w 0x3dda1cec0eb073a 0x3e4c3e783f98696 0x2e4a23fc3b714ca 0x1e242bc81310e42) (w 0x41c3dd87c10f5e 0x19fa2c4c0df0232 0x68c16b86230742 0x162426e802f064a)))) (q (q (q (w 0x11ac7d482a10546 0xfdc0a1854d0cb6 0x2e641db8a65069e 0x190c6b58d7e8347) (w 0x271c3cd89ab0466 0x14cc47e866f0fba 0x1f3c26b80131c02 0xf741ef8a810956)) (q (w 0x4c42fd8b9d07aa 0x3e4c49886870666 0x23ac486880b124a 0xc961db8a65126e) (w 0x1f043d787390f11 0xe866d184ad0f76 0xedc03d8b95006d 0x9e0138da28b13))) (q (q (w 0xbfc5cc81a30649 0x1341ce816901d6 0x1ec2a38dd48347 0xfdc0a1847f064b) (w 0xfe223fc513076e 0x3e4c23f43f9876e 0x13453281a30a26 0x195a0d1c2ff01d6)) (q (w 0x47c256834b067a 0x24a223fc143069e 0x26c48588e91f66 0x141ea8a6d1c0e) (w 0x207c2f4c3330026 0xe7460d868d92d6 0x5a40758fa901be 0x47c007847e8d1f))))) (q (q (q (q (w 0xbfc07581430d1e 0x11fe0d18169069e 0x196c0a685df1f0d 0x11fc347cc17124a) (w 0x5a40d1839d01be 0x1a1c1d0447f81d6 0x19445a14027804e 0x76401343a18caa)) (q (w 0x368c25683a10f72 0x1e5c2bc895a804f 0x105442f885b10b2 0x1dc02f80ed0e46) (w 0x306c536868d0bd2 0xa7c7d48027000a 0x11ac32d85db0542 0x9e1fb834f0286))) (q (q (w 0x17e42b80ed0d1d 0xbfc026847f004e 0x5a40d1839d01d6 0x215c3c686ac804f) (w 0xa7e289834f0002 0xbfc07581a3004e 0x1a1c0cb402782d2 0x4b4496890b11d2)) (q (w 0xf5c674803b0262 0x242c47480c4832f 0xf5c34c803b0262 0x65c06f8c22818b) (w 0x197c34386848347 0x3b442f885510b2 0x176c1eb81970346 0x3ac17f85130cb6)))) (q (q (q (w 0x5a40138187073a 0x35bc7678e528347 0x25643e9873b06a2 0x91c39189790726) (w 0x23ac486880b0fc6 0x75407880e3028a 0x197c34380c5032e 0xccc0d183d7126e)) (q (w 0xb141ce8027030e 0x3912013c169009a 0x1704311406180c2 0x157467d867d087e) (w 0x50c43a83431492 0x1844d840c58762 0x5b41fc40618686 0xb140bf811b1e9e))) (q (q (w 0x36c77d40e38762 0xb6453883630f1e 0x25f434386a507aa 0x1fac0308131058a) (w 0x134071884303b2 0x9c43e814307ee 0x36e07582ff0a26 0xe8c33f82b70c45)) (q (w 0x25f434386a507aa 0xd0c1d880db1d86 0x7643f580610262 0xbfc07580e31086) (w 0x21f40a183f7009a 0x3144398875004e 0xe1c01380eb009a 0x18601383f70286)))))) (q (q (q (q (q (w 0x292462589df0889 0x3ac282814310ea 0x14aa062c02705fe 0x2b6c42188750b92) (w 0x1a1c36d87dd0e86 0x50c1eb80c510ee 0x61c32f87eb07ee 0x1414013887d00c2)) (q (w 0x31617f84a901d6 0x144c5848f8b139d 0x2b6a06dc11b058a 0x2bb44bc873b0d0e) (w 0xf5c06288730676 0x9c43e8061030e 0xe1c06d884280c3 0xfdc0a1887500c2))) (q (q (w 0x9c17f80eb009a 0x19dc2a0891880c3 0xc8c7d940c58772 0x3140c383d7144e) (w 0x25e44b6873f1b8e 0x25ac38a871b12be 0x246c2bc8ca50666 0x176c48e88a711f2)) (q (w 0x196c7d4837b0bbe 0x76447389090286 0x3160008ea510a6 0x764284814d122d) (w 0x50c4298ca509ee 0xdec48c8001114e 0x3160008ea5018a 0x152c4b0860f0f15)))) (q (q (q (w 0xfdc19d83d71156 0x314514818706f6 0x11ac3078e9481b7 0x17a071c51312c2) (w 0x50c14980e3053e 0x3141bd8e8f07ee 0x134075806101b6 0x3160a1838680bf)) (q (w 0x21c44e683cb07ee 0x4026806100be 0x36e241853c80bf 0x1c143b8870f0911) (w 0x100c79683df03ba 0x38e5588ecf129e 0xff2078c6030cdd 0x2a9a0a2c3dd0616))) (q (q (w 0x117451f414d8666 0x5b60d68ea282d3 0x1e020cbc1b90fc5 0x68e54c825304ce) (w 0x32d2123c54714a9 0xa0c544429f87ae 0x221411c886885ff 0x1824552430b91b6)) (q (w 0xe86145805e873b 0x6b4051853903c1 0x29a473289a7164e 0x128c27d833301ea) (w 0xfe608383f883c3 0x1c541ac84bd0fed 0xc5c460447f8f2a 0x12f65068dd28913))))) (q (q (q (q (w 0x3552295c5031aa9 0x152c46c453d8a0a 0x271a2e4c8e10cee 0x26c22f4c8e10bf6) (w 0x9ac10dc21b0432 0x110a311c03104d7 0xbf41d246858a0a 0x36c2160c2c1057a)) (q (w 0x17262e482fd9a72 0x172446c8b750bd1 0x89c150889f0666 0xc413588db06c6) (w 0xcf446c426b86c6 0x1f1c06980d10cae 0x2362126c031049a 0x31cc551433d9a72))) (q (q (w 0x1f1a2e4c22704a2 0x173446e85c91a4e 0x934434833d0b36 0x9ac1ac871b0d3e) (w 0x227c01880df044e 0x2a8a126c8df06c6 0x145c564426b8c56 0x133e267865a867b)) (q (w 0x34c339859d0cad 0x9b42ed84cf01a2 0x237c1b180310f8e 0xa84267867284db) (w 0x237c126826d05aa 0x175417e8aa484db 0x236c2fd8d8711ba 0x9b447083d304b2)))) (q (q (q (w 0x257c4b687d711be 0x37c11383590e36 0x41c1268363113e 0x86e10d80310f8e) (w 0x9b632b84cd0ce5 0xd8c10d858b0c45 0x168c13683d285ab 0x196c2c282510432)) (q (w 0x40c08785190f8e 0x236c12683630062 0x86c1b1838705aa 0x4420410391be) (w 0x31cc614421b9246 0x17c41e424d910a 0x189415b83e684db 0xcd44c842d5876e))) (q (q (w 0xffc0e98d7085fb 0x16d21f3c68707fa 0x187478344cd8c32 0x2db2267c6390c82) (w 0x3b822cdc3230622 0x144c649459d84de 0x6b477445a393be 0x195c1a28f908b6b)) (q (w 0x299441245c98952 0x186661789168bd3 0x188e1d18c150cfd 0x25e43e98a7706d5) (w 0x1a1c701873b0e7a 0x1a3e3a4876a8d1b 0x1a66190830f13ad 0xea238bcc751c85))))))) (q (q (q (q (q (q (w 0xd1451a42c18582 0x9ce139869a8e43 0x1ce6362872b06dd 0x39423b5c0f31779) (w 0x110a3b8c33b190a 0x132c32b44eb89d6 0x22123c5c58313be 0x9e439c478d9e06)) (q (w 0x8d414a47398af2 0x1e6e4428c730f1f 0x1ec644f8f7f11b5 0x27342d086711529) (w 0x23642a586730f77 0xc8414c47f58cb6 0x16ea406c0550fef 0x2c1240dc61d04ee))) (q (q (w 0x216e4e389710c96 0x9fa44ac0211afd 0x15c616427f851e 0x252c149887e9183) (w 0x50c02f8923125e 0x12142cc48cb8002 0x251a242c60b0596 0x34e46a48eab1c66)) (q (w 0x22d4466894b0892 0x7a40be460b9282 0x290c5878c83023e 0xee4747860b0ab2) (w 0x19dc2f786130796 0x12ac4a88e7d12c2 0x11aa0f4c54b0a22 0x38ac49e460b870a)))) (q (q (q (w 0x240645888971286 0x7a628881e91749 0x2e3a48ec1311f2d 0x144440b898f0a7e) (w 0x3dfc41c497787da 0x216241dc8231076 0x1c524c0c927123a 0x3dfc4c689291092)) (q (w 0x21cc48e88429093 0x20ee41d89811092 0x2acc2998db70e45 0x2e3c32f85fb0676) (w 0x22cc45688af10ca 0x136241dc83b0fe6 0x20ec2548a4908c6 0x312c1c184071846))) (q (q (w 0x25dc1c08ec30cb6 0x14441f583ed030e 0x35d443d484987aa 0x252446f88b1127a) (w 0x136420a84630cb6 0x118e3bb84a90a22 0x383c49e8e1110f5 0x1dde4a488df1162)) (q (w 0x38423d8c7b111b9 0x25ec5b148dd8bf6 0x237449d89299c06 0x3c7c06d47b18f62) (w 0x1cec2c88b370cde 0x25e44ac87970fa6 0x61a06dc6870e46 0x26c1918a6d1556))))) (q (q (q (q (w 0x36c1b681351516 0x1a1c2bc885b048a 0x21a443c897d0666 0x21dc3f4886f10d6) (w 0x12d43d888730fd6 0x3dfc4a240db87aa 0xf5406d893f10fa 0xfc44cb8b8e81b7)) (q (w 0x2aac346889d0a66 0x382c2fd868704f2 0x22b444f88af10ca 0x144406d87f31166) (w 0xf543bb846308d6 0xf543bb8ec31092 0x265c52140db9092 0x118e40b851107e2))) (q (q (w 0x3d441ed859b07fd 0x1f443ee872d0e86 0xccc32f8aab0db6 0x11ac231818688d7) (w 0x24f4343802704da 0x23c440a89111c1e 0x34e44a488df1162 0x175c145884907aa)) (q (w 0xfd2231c1e901b6 0x2e3c42e8f510a66 0x61c1f889970492 0x2404013826d08d6) (w 0x2444707893d0d0e 0x22c440b88f1102a 0xf54288894911be 0x36c231860b0516)))) (q (q (q (w 0x2f52013c1e91092 0x9e01385110852 0x306a06dc52d074d 0x8647c14027804e) (w 0xb9c3b642499986 0xa6409a81330642 0x1a7c1b78b63052e 0x25ac38a871b12f2)) (q (w 0x9e4214846f0092 0x37c288887b0bc2 0xccc488881511e2 0xfd626f84471286) (w 0x10542c8871f0f3d 0x24f42bc82a508de 0x14441fa85dd1c1e 0x111c4a188b101be))) (q (q (w 0x144476243f589be 0x34921fac3f508ce 0x15cc0acc159019a 0x6242ae84ef08ca) (w 0x12d41fa8dc11256 0x29ac22341898a22 0x2e4c02483d508e6 0x22c4199863d1642)) (q (w 0x111c2ae856c8093 0x144423a847309a6 0x574024883c87eb 0x5c2024c0df039e) (w 0x15cc2ba855d09a6 0x144425a83f50092 0x5f41f886808093 0x12ac2988c83031e)))))) (q (q (q (q (q (w 0x1cfc4db415d812e 0x25ac34380eb12be 0x255c41e88df10ba 0x159c0ae8997131e) (w 0x62402485ed0ad6 0x205c4a4802701be 0x3d92024c8b103d2 0x35bc72c89d71ae2)) (q (w 0x3ac1ef83e681d7 0x5763438ecf1cb2 0x12740ff853f0ae9 0x57446f8c1b1496) (w 0x25ac4af873f0fae 0x23c440b80df0a22 0x3aba0aec911102a 0x5c62a685111192))) (q (q (w 0x1cfc3eb80e31f01 0x33a44af831f030e 0x237c4b5868704da 0x43c41e863d02e2) (w 0x1240ae885d1b7a 0x205c47888151222 0x7a425a89491162 0x290a024c02701be)) (q (w 0x576288838702be 0x12a459580cd1409 0x336066813c82e3 0xfb4203883b030d) (w 0x144460d83d507d6 0xe0c0b88d491896 0x34e40f485df02ba 0x290a0b8c0270092)))) (q (q (q (w 0x177c0ae817103ee 0x144401380491a72 0x12665e82b2804f 0x311c31d857d0142) (w 0x2a4c50f40a18b26 0x1c3c165415d96c6 0x5c611a831706ae 0x22c21c86f704fd)) (q (w 0x307c00c80a300b6 0x54c0a886bb05e2 0x381c1b78b4706aa 0x25e43bd89ab0d46) (w 0x3d4199876f0ef2 0x158c49c40198262 0x16e25784ed152e 0x562fc80150ec1))) (q (q (w 0x258a0c4c5831589 0x5cc0b4418f9ece 0x1f4c55c41698696 0x8e41ce41e98f2e) (w 0x398a13fc7d30f2e 0x17ec42d439d8bb2 0x101e03d8f9487eb 0x118e1ca89a30cd1)) (q (w 0x24ca235c5fb19e9 0x84a237c9471a8a 0x84e2be8271055a 0x107618b87870839) (w 0x542239c4bd179d 0x37ba23ac12d03a2 0xc3c14c44bd83ae 0x159e1a18df689a7))))) (q (q (q (q (w 0x2ec22b5c3170f0d 0x4441b245d78c06 0xadc0c882da8bbb 0x15920c8c62505aa) (w 0xebc33b42d59496 0x275c31a8c4685b7 0x1bfc54745658d2e 0x1d844b18de5190e)) (q (w 0x17b61eb8e028bc3 0x2e422fcc8b90ec1 0x14b41d383a50442 0x253a110c67f0d02) (w 0x25642fc460b8d0e 0x1f7439e8d6f1cb2 0xa36343828d1c06 0x182434e8b071325))) (q (q (w 0x18f612184728bf3 0x2a82346c58f1021 0x6140aa46f780ae 0x1bfe1da8676830b) (w 0x18fa387c1ab07fd 0x3e4593471f8932 0xeac500476d8666 0x10c5b847778686)) (q (w 0x19fa3d8c817008e 0x17c3d3483b87d6 0x212600680050016 0xa2c6178cfd1025) (w 0x204e2248817008e 0x205c02380451771 0x1fcc409868c808b 0x205c1c083770fd6)))) (q (q (q (w 0x143e180010ff6 0x1792346c00d0016 0x16c422245e58b62 0x111e2d88446888b) (w 0x11ba2c1c58308dd 0x16fc23745bd8b7a 0x171e2e3846e8b7f 0xa222e5c5cb08dd)) (q (w 0x173c23742898b62 0x174e2e9846e8b9f 0x11ba2eac5d508dd 0x173423745d18ba2) (w 0x17062e0846e8b9b 0x11ba2f1c5b10bc5 0x188423745878b0e 0xa06140846e8c43))) (q (q (w 0x11ba141c28308dd 0x277c2374285850a 0x1fae512846e8f87 0x11ba3f9ca9908dd) (w 0x2ce423747fb956e 0x21e65ec846e9027 0x11ba457cc4508dd 0x328423748c99826)) (q (w 0x1106220846e91bb 0x11ba480ccff08dd 0x28dc23749339a92 0xa462d882909277) (w 0x11ba4a1c5b11a85 0x36ec2374945974e 0x253e5b4846e928f 0xbe24abce7908dd)))))))) (q (q (q (q (q (q (w 0x33f423742f98b62 0x25ee608846e92ef 0x11ba4c0cf1308dd 0x199c23745c38b86) (w 0x260e572846e8ccf 0x11ba4c7cfb108dd 0x3ea423749979f36 0x268e2d88fa29333)) (q (w 0x11ba4e2c5b11f31 0x16c431141a38346 0x1e2e3c5846e8c47 0x11ba0c4c18908dd) (w 0xbfc23745a38b46 0x271e2d88c1485ff 0x3512111c5b10445 0x11423745b18b62))) (q (q (w 0x1a1c3a840459022 0x15040e787cd0bf6 0x15642b685730a66 0x1124046849f0f4e) (w 0x2c00287c7063e 0x353c691446f801a 0x16c43d347cd9a2a 0x204600680050016)) (q (w 0x10d2022c46f008a 0x2b2440885d31266 0x11c02080450f12 0x340058793102e) (w 0x9e42e94045800a 0x8f44f4843517ea 0x1f1401387af0262 0x1ec41bb8c4b0f82)))) (q (q (q (w 0x254049808d008e 0x1141c187cb0f26 0x2c00288170082 0x3400587a7001a) (w 0x15343dc4027800a 0x343c06f80ed09ba 0x3e243e0813109fa 0xddc3e2858f13d2)) (q (w 0x23402387af0866 0x1e2402b80950126 0xe0c3e58793004e 0x2c0028817008a) (w 0x155c2794041801a 0x1042d18c2f0f82 0x1e4c02380270f12 0x10c02283830f96))) (q (q (w 0x340058005102e 0x9c1c08816804f 0x21241c287ca8083 0x9c14580410f8e) (w 0x205c00680050016 0x1e2434687ca804f 0x144c28d851f0f82 0x1400580270a12)) (q (w 0x343e78817001a 0x2bca002c00b000a 0x19b2005c6470c9a 0x261c3eb800d95fa) (w 0x2c1ab871d12be 0x42013c53901f2 0x34b42784011800a 0x10e21d8c668083))))) (q (q (q (q (w 0x16aa022c54b0a55 0x2802023c5830b9a 0xbd41d3408d8a5a 0x25600280988127) (w 0x28fa04cc00507d1 0x143ef43e9800a 0x11be0028a4a886b 0x2d62295c00514d9)) (q (w 0x1419345ab800a 0x1a360028800864f 0x28623c4c0051481 0x140bd4793800a) (w 0x1896002862482f7 0x26ca3d8c0051379 0x140f347b9800a 0x1f060028b0a83cf))) (q (q (w 0x199a2d7c0050b5d 0x147c84667800a 0x1f7e002898e8f8b 0xb62400c0051f19) (w 0x147c142d9800a 0x92600282489023 0x26d22e4c0050b91 0x140b44817800a)) (q (w 0x646002819082d3 0x7e2002c00505a9 0x1d3c1748e3d00a2 0x1c6c21d87a10d3e) (w 0x2d5c098812d0e2a 0x3d45fa8a151bae 0xb5613c85790666 0x38f417380a51c91)))) (q (q (q (w 0xdbc5b181b71546 0x47a052c2790666 0x4ac0a9411f8062 0xba654e88368257) (w 0x1d9c02886b31855 0x2c6c24285390972 0x5c42cc8cd10c92 0xccc2c983170bf2)) (q (w 0x1a7c388838110ea 0x236438e871b130e 0x243407a800105d2 0x20dc12185fb11d6) (w 0x3bb445c8ee285d3 0x3df43b0443b9356 0x1f746b78e5901d6 0xa341ef83dd0876))) (q (q (w 0x3dfc498428d9b62 0x24cc5148ac91446 0x23ac486828d126e 0xe0c46c85191016) (w 0xdf4455838510ea 0x1ace3078d328877 0xac41c8474f8bc6 0x25cc35b81670e0a)) (q (w 0x289c1388ee303a6 0x1cfc37a8ba1188e 0x1544bc872d12da 0x1c5438d895f009e) (w 0x24c47d2823d185a 0x243418f874f0f86 0xe1443a880b11d6 0xb1419985190cb6)))))) (w 0x23645148a230046 0x215c21d88fd0706 0x43b9d1e 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(1,2150098839976533167854894152990724),(2,1148536115432898704),(5,37782916774056632907096084),(6,940937193163728710173769506836),(8,10872832132),(10,980563363789814047049249210413),(12,844301706370777187001345187846),(14,1612420065151197225),(17,16711630906),(18,75264081839173659937538200),(19,37782916756040582982565917),(23,125357748953229),(32,7969961829224420671634),(33,108210888596563415215161379),(34,1139534415213011140),(35,1121522214451314790),(36,2150128554164327262801674899685382),(38,1148512467341869081),(44,9740205143287027277828),(45,14497276102),(46,7969700589106730508421),(47,140192094945305),(48,1148556447806980121),(49,900803498022609028),(50,900812294115631236),(51,900812294652502148),(55,11068393247788337758237),(56,139103254585388),(57,25942680003083386629978382538154258800297690316804),(58,56825417187140972093513861),(62,465518653890705178656339263620),(64,13577380158380389564463),(69,14942214005766452543494),(70,9408843886424265023666),(71,105564995911839),(73,1148522371202113706),(74,11678236816),(76,106115691405456),(80,275402812137458021510975249978480891491998755725615110),(82,3457018417210540140319946398956955220641366020),(86,4722929483404561260564),(97,1703885825068828578299368362262532),(98,105565197238297),(101,124824616366432827151122451),(102,117657945956501),(103,136904231526440),(106,14362566807),(109,1004407183126257834),(110,1945614419430506532),(113,4237577170420660625022725819423018739780755462),(117,517282369436115798952969460374936968470534),(120,1711438235534327853),(126,13209264933140576059433),(129,959372284820365376),(137,8449599696438547390597),(143,6641571046246063448210),(144,38690238368600705240268832),(145,954862087519273109),(146,13209017296733722157097),(149,84628054391807927929430024),(151,1764762774112797123438590556241924),(155,10256772556582583205911),(157,86871620378770),(158,117657945956498),(159,117658348617879),(160,117658348609682),(162,1441222253865197613),(163,15168061595),(164,76171514163677233965932569),(165,11843386224800090800150),(166,20804182023),(171,6936791021115491459205),(172,10805764245),(174,316950432789363951974591406121),(180,66497856896837970941870227),(181,68627115124944209421714900572740681747),(182,10330573032681254363144),(184,32642952709671524061315084),(189,102815210102916),(194,693274532771876569179268227080),(195,1523770),(196,1062975417483559014),(199,51177427983610631720061008149785657348),(200,584366036150313937223810293917),(201,584364524439560528934246506645),(203,1396168115448356895),(204,4612077878328374550553),(209,69218862391245859177250918),(218,846777586449347944803438084105),(225,10805829785),(226,1396149972701143081),(229,68916741679864736780959896),(240,87047271090131629087563801),(243,106114550341785),(244,15385147566807594008612),(252,15089787958356128956422),(258,2150128559605231280293109649424388),(264,38690238463185093508186144),(265,1022569000003610381874196938787),(269,139652205051969),(270,12544348967910376710169),(272,1148522371202113708),(273,125359560679527),(276,1333091881000968227),(278,3300650500174640297126871971063377574643171332),(291,139102516584605),(292,8412602605706207887525),(294,732918538042295384257480433689),(298,3246865665346995666964),(299,1026937271662518356),(303,8560320698775009304709),(308,1026915284316102803),(309,10920972451124988944420),(310,1148554254622400552),(313,11400551756148582719513),(319,15385161086952324571177),(320,92919941062758),(321,96218610196582),(322,96218475946086),(323,2596457951153199314262602038263881),(324,95668787273831),(326,37222278414130131872118530399034122246),(328,140202565181543),(329,1121514519010812056),(335,1396172513696243753),(352,6936818042713188614298),(362,17115859179574144070916326512077774854),(364,7859128222051585237055),(365,139102986444987),(368,4722929488352766287920),(369,941362286169678010),(372,7221154380745013061925247172124717),(378,17114316955),(380,97318054715495),(381,959366238043398301),(382,1387164214527172653),(383,9408857408767146664038),(384,8338788606713825362083),(385,31131795435154886860505108),(389,8412580083309285474341),(390,16040444007),(396,864796144299262113),(402,64382236712518966955901061),(403,7121285482900595490973),(405,12483272827),(407,307647164981960973384654319580393866657932),(411,983017480915911197966488092676),(412,396363501016621075),(414,136904567333065),(435,2287612460464636870664),(462,9187509990133503131796),(464,140199074471961),(492,11806492703664504168489),(493,792376530542399082087926087711),(499,63144820480365259176496424994962907142),(500,6936818042712450351248),(506,576529478558588964),(508,554661519984136834711439999123),(515,66498779238551853317988485),(523,1148539960971944082),(526,3969954644657059477254598539270037721009299472),(530,11953868503918762827780),(531,4605269958905565391576549078794448841039986692),(538,66800162138724520344920212),(541,76473745578097428787306549),(542,179227241021511),(543,9408839380075791401135),(544,1008915724783763528),(545,14362935495),(546,13423403111),(547,14362927207),(558,8117414155484147122321),(561,316950433490412284369592270874),(565,37783433323425292645736516),(567,140200686117008),(569,30528587061584315644411924),(570,10330573015088934101012),(573,1824016128436437058),(575,15200572029233007075364),(578,107605466447052119063502884),(579,1855551770315964457),(580,1333121018059104294),(581,15168430258),(589,1513254010118275088),(601,1400688207951544361),(605,16980025501),(606,84628054184644544429211665),(610,102762421305909871135760404),(614,196819762864198),(615,61147084221961577663922672458893819910),(617,1333091330976694280),(629,122610110759111),(661,140200551866512),(670,1121517267924459716),(682,23488880670),(690,484578873581079292454774108111915576328198),(691,9408708775686597681322),(693,1333090231464960005),(705,15369789542),(707,15235047526),(708,41875002483513201614377615823303934085),(710,139102516682933),(711,3726625148993387438105),(715,13134568224770857787428),(717,193138292981017615114145300486),(718,8338730052221281853479),(721,9187509996730505822310),(723,9187541524128263217353),(725,77076142290416910214611088),(727,9187541524126987747474),(728,17114603623),(730,23576377979422282990419977),(731,544758907139085297784979890212),(734,131407277744230),(735,128108339978342),(736,131407277514854),(737,8560307172579944472678),(738,139102516633781),(739,1044959371652808806),(740,8338919231996424790197),(741,1071980969417031782),(742,136904835899494),(743,128108474212454),(744,128108473950310),(745,136904835670118),(746,136904835407974),(747,13577380167727379226665),(750,6936791021114887446661),(752,1182045676249607104385480118018884294389317636),(753,1049464070926041191),(754,1117020814115668071),(756,6899816456628497383448),(758,1441220604597854249),(760,1783485382601064514),(764,37782658519620356835450916),(770,2028404381750012643538557139468292),(773,1441220604597878829),(774,463926290916220973),(780,64685353232786859703476249),(781,12654862795317325643784),(783,1648378493627318318),(784,140203772993638),(785,9408695264887715545191),(786,106114550341789),(787,15384967403578830790681),(788,6936818032816577216652),(794,119989614136321549866778630),(798,30528587061584316181356564),(802,1148538865688559768),(807,1544801748974714930),(818,3800484182882263572502),(819,69218973125754596474650726),(834,1121515618522693831),(836,2028404381750012634529708617285636),(837,49183078907405711406854031606158688262),(838,995398884292640900),(839,2761029),(840,163418362162067680691423854596),(841,1121512867595190312),(842,1806001729926955074),(843,14610172612439680614406),(844,262466865186185467267565993990),(845,12618036865013413126169),(846,11400650846886330859556),(847,3481897),(848,93394242494713510052266004),(849,3547417),(850,38690238400111059023429654),(853,982954919705807997295122317321),(854,1121519467080892500),(855,1955571067137865056276),(856,25942680000359466078481550488527759928556655788036),(857,139103590588589),(858,14351918195407746891782),(859,14462598659850004201478),(860,126033542186047456325828627),(861,10330573032681254363156),(862,127242468005662085500534803),(863,8707732492637753811089),(864,1878068121400131634),(865,1715938534814793778),(866,1945622115810689074),(867,3481929),(868,1703885825068828578298268649308164),(869,118780098020886115820675078),(870,3252503),(871,13134568224770857803817),(874,3449113),(876,107598382897332214319980589),(877,1711438235534573669),(878,111230473590450124854140973),(879,14124386225480493300498724078311587846),(881,1135023662987640897),(882,169328347684889),(883,3514653),(884,391859898503299079),(885,770025001708317894620448235540),(888,3350817),(889,3481959),(890,170428463489062),(891,10920936402532599889945),(894,3449129),(895,139102986395829),(897,3547433),(901,229251731398681),(902,3416365),(903,11806492703664705363991),(904,3481901),(905,3547437),(907,11438129874453697732630),(908,38690238463172448319062045),(911,13577380159480572280849),(912,846776247359135892),(914,3449143),(917,3547447),(918,3383611),(919,3416379),(921,383800102416931061515942322226),(923,193137991266184144307630505990),(924,36876037982434019693109270),(929,3547457),(930,49849214274198931265674694322282496021),(931,207996898847158477818741964804),(932,3252549),(934,3252551),(936,38690238400125902631862304),(938,3449161),(939,3481969),(940,3514697),(942,1751958534398509122),(943,1769972932907991106),(944,1783483731790102594),(945,1860047126156263465),(946,3514711),(947,1837526927318548546),(949,102762089264516543759458309),(950,3394597273064513642525),(952,51509167028040493259570719669178466308),(953,3449173),(955,1148524020402397338),(957,3383639),(960,109412279795844),(963,10920688689159931633669),(964,12550824068),(965,9187509990133234810982),(966,9335083931177367109676),(967,10920711208807604494374),(969,106114751766686),(971,3416421),(972,3449189),(973,89467594975861187232997414),(976,3383655),(978,3449191),(979,139648849559684),(983,1026909785281298532),(984,66498890031626628634001540),(988,117110136389781),(989,9335119982517194260693),(991,1860053722890649650),(992,69218973125754596944683156),(993,136904567357542),(994,8117540287063797440674),(995,864780198695960640),(996,136350314676356),(997,729666712316706840),(998,5172269491178846840235105469218857),(999,123156175143044),(1001,3416445),(1002,3800322045598559969312),(1005,38690238463185095924400196),(1007,8375812720143709413478),(1009,170428463489046),(1011,8412471988114417819676),(1013,7969961829224621981798),(1015,990909029164671124),(1017,1031441426146426982),(1018,76473745600617078876274752),(1019,1333088032240312328),(1021,1121522215726293094),(1022,1391663967743156249),(1023,102262970523693),(1024,8117540287063797285021),(1026,980563363789814059693632929821),(1028,10994736881380318601255),(1030,1333105624627855377),(1032,108312969625746),(1033,115460667629670),(1035,125906229436562),(1037,1612345296145473577),(1039,2548021),(1053,140203706032315),(1069,4722929492203472855076),(1084,136903627710566),(1098,3434420939639401343433318109454383192194809862),(1111,59156649995001017620999704524785786916),(1116,119997251088368065889673222),(1117,51177326554227825285614408649511403526),(1120,30528070435645666550423577),(1123,1441222253865050129),(1124,1121526064956604518),(1125,47283362398233),(1134,1062975419631042662),(1143,564565343267803087557919940633),(1152,8560307172579944448102),(1166,391847255998701593),(1172,4612149924927296151593),(1177,136903493492838),(1181,1062977070777794662),(1185,17114579047),(1186,75264081834669508272357478),(1187,1031433177661751398),(1191,8191327264457543041126),(1192,8449599696438547857609),(1193,103374594981763243682807830),(1194,196819494387759),(1195,1121524407165583400),(1196,3416373),(1197,1603350193599430724),(1198,1711438235534458939),(1199,3449141),(1200,139104060448981),(1201,262466865186185459019685085188),(1202,105565935583377),(1203,3416405),(1204,170434436251698),(1205,20669964308),(1206,3481957),(1207,11400574281844173340708),(1208,554002134572900388),(1209,14647012050793696116740),(1210,193138594917351635189179219972),(1211,75264081834669510554353766),(1212,3383607),(1213,1144051209919316070),(1214,1026913082406707240),(1215,15168135315),(1216,75264081843683307013079142),(1217,136903694819430),(1218,169328750534676),(1219,3514709),(1220,3121461),(1221,37783433354950488090910740),(1222,169331569106985),(1224,1387164214124494893),(1225,1387137825644060713),(1226,959369537115160733),(1227,616563358574138617994792992870),(1228,136903694557286),(1229,4706086072897311371058759033307300),(1230,8560320691077555454115),(1231,990910679572750483),(1232,3726634162791054221332),(1233,64683287197444554772152345),(1234,217899511581506993818880385046),(1235,391859900382388232),(1236,999917878962200774),(1237,3547445),(1238,1612349146651181097),(1239,1657439569220304944),(1240,15168348338),(1243,11806492703663296061465),(1244,10403119255),(1245,124259109585043),(1247,4722929492202869096496),(1248,972895731307823254),(1249,1873567818092773408),(1250,8265105225300211736601),(1251,16040419431),(1252,139102516641949),(1253,11400416626716331769881),(1254,16980287676),(1256,30529029751918534737313796),(1257,176475777417238),(1258,8560320693827207323812),(1259,262466865186185465617560240134),(1260,125908175700131),(1261,1044961020786016419),(1262,2548009),(1264,105013562237074),(1265,12147957800),(1266,139102986444981),(1267,37782658411531216999448588),(1269,11342651456),(1270,11342651444),(1271,4722821382170298720301),(1272,139103590326445),(1273,14020088513050138288157),(1275,14020102025498287841309),(1276,12544177830023884120084),(1277,139103590424749),(1278,120960776315028),(1279,140202632290491),(1280,9408708775686597656730),(1283,316950433490412276672071237644),(1284,38690238328066110912897049),(1285,1873567820978716720),(1287,250090487439994165207266304020),(1288,454917442998018084),(1289,30528992813381748808515604),(1290,169328347742228),(1293,139102516682925),(1294,2150128559605231365870299602108422),(1296,14020088492706287280157),(1297,123157785092159),(1299,1441187618846277664),(1300,139102516633773),(1301,138555109154881),(1302,140200484544671),(1303,16979435613),(1305,9335097462319832539309),(1308,139102986444973),(1309,107606942186586264648130580),(1310,614076294861681139665842929812),(1314,846779546229489727),(1315,8707705475438841536675),(1318,88521223381056),(1319,139102986444957),(1320,139102516682909),(1321,1022438076189417620),(1322,139102986346653),(1324,815237854418403352),(1327,139102986395805),(1328,881516070650809631075870474260),(1329,9335025397028340605076),(1330,102815948365981),(1332,391859900382445593),(1333,140202833797310),(1335,1387141124380196884),(1337,1414197357566189594),(1338,8707908163813708046537),(1340,855787295844180131),(1341,1117018063993380901),(1342,196266382737444),(1343,553998284067610660),(1344,855787295844049043),(1345,17114521663),(1346,2596366326361660222386870461579284),(1349,51509674140279809521464311650462072836),(1350,1603340847884836900),(1351,169328750534692),(1352,8449581680390569140357),(1354,120960776315076),(1357,139102516707476),(1358,1387155418031357977),(1361,1333122117772058660),(1365,4722929492201056985136),(1366,881488572200419183259267137589),(1367,563009331411771440),(1368,68723839295533),(1369,1396172513494843433),(1370,1387141124380270633),(1374,8560320698774203957381),(1376,3514649),(1377,102761941677051505598177305),(1379,84627943648301887787311124),(1380,136904567357641),(1384,1603338098971156525),(1385,13134568224771998818340),(1386,13134568225872584286281),(1387,2924841),(1388,463899901898891305),(1390,3800322045598761295880),(1391,8449455562006669402260),(1392,38688024520593040350642184),(1393,60449279695584556868681744),(1395,1445712109395918889),(1396,13208332681419566948390),(1397,9372067513856114532461),(1398,1396163717401821209),(1399,4722929499900524232752),(1402,11363649259700249575429),(1403,1387164214124421140),(1404,193138595101796555179694358532),(1405,20669964324),(1407,3210026235240055570457),(1408,1121518367436087494),(1411,4612172462718655553572),(1415,139103120826522),(1416,170427859386390),(1417,215423631687444204203330945044),(1418,26598323611591230288461832),(1419,3984960646211441074212),(1421,10920927384338698674184),(1422,842272647731773588),(1423,38688836253905023047827481),(1425,972895731307806868),(1426,14020102025498287956060),(1427,27808540860944495759736852),(1428,484582861731567022869406422241806878031876),(1430,136903694819497),(1431,1121517267924459668),(1432,118761685827734),(1435,1711438235534450789),(1437,10330573011789795188744),(1438,10330573045874991202312),(1439,14351864145614343290884),(1440,66497856896837421186056339),(1443,12617969311019002544150),(1444,5756068744873541566485),(1445,169328347815977),(1446,1026913077574344741),(1447,4612172462718655569956),(1448,121510532145350),(1449,12544200349122673451028),(1451,16020112000496532172603412),(1453,9408708775136103604384),(1454,463042169349179571497212215443),(1455,995399983871516850),(1457,1396172513494868009),(1458,1026915276597567525),(1459,23576378033474275484352518),(1461,169330495365149),(1462,193132549993065123368197554182),(1463,8412471985915394564120),(1465,15237560102869279588402),(1467,855787295844155549),(1468,855787295844221085),(1469,13135468948546837192740),(1470,8449410519962276364451),(1472,140203706007647),(1473,99135643847065983007637512),(1475,119997251088368065889599494),(1476,1540282755446382617),(1477,93394242494713510253731860),(1478,1612349146651205673),(1481,34088417411092),(1485,67701543152012896275398660),(1488,170428262113321),(1489,10920927381589718278152),(1490,139102718173332),(1494,136904231526464),(1495,1333090231465041928),(1497,139654688317504),(1499,990910679572963476),(1501,10920801279150615986201),(1503,3984960646211441106985),(1504,13134568225872583958569),(1505,193138594917351632440735694852),(1507,1148465739439972377),(1508,15238159070623529582617),(1509,9298280537558256238664),(1510,11806492703664705478697),(1511,13134536690777708666916),(1512,13134536690777708666921),(1513,2251510887994791519974630409420804),(1517,1441222253865320489),(1518,1387155418031472665),(1519,1878030185027444777),(1521,3984960646211776675881),(1522,12544200349672429264915),(1523,105564391800885),(1525,90673421170501635002310673),(1528,10920657160113913798661),(1529,10920801280799883427865),(1531,16980344941),(1532,13171304057792448725017),(1533,881516070392483148200272928788),(1534,136904567349449),(1537,51343216404663849630822933210341736454),(1540,17114579119),(1541,1657456063102681136),(1543,15680880985020293808176),(1547,1008892082800304153),(1550,12752158772),(1552,534854479687616651637969551493),(1554,9335025395927688126617),(1555,2941237),(1558,3726508044407623983112),(1559,463918595274252313),(1560,1261056275853246471),(1561,4612149944717901373460),(1562,1121515617112473664),(1563,1603406818917769252),(1564,99135717634043377827258376),(1565,3345258794723617902105299819091628498043928580),(1566,94905178111042243969392659),(1567,10920801290145732263961),(1568,17113669695),(1569,38688024543115987095158816),(1571,195720251220004),(1572,1387155418434150425),(1573,136904567431369),(1574,7221379648655221950065982755250196),(1577,98967322034241),(1578,118790096313828094459265060),(1579,193137990638882247014594248710),(1581,1531272257522393108),(1582,12544182333624451440660),(1585,202318730092592),(1586,27808540860944496162414612),(1588,1333091880732508165),(1590,1603340847750127651),(1592,26598212877079744010682376),(1593,105564659392553),(1594,17114710079),(1596,84628054184644544429195281),(1597,10920675176161690656776),(1598,1513254009849815056),(1599,7464243679437673132342718285201424),(1600,68310876637341842658328739),(1601,122060555853971),(1602,170428261982233),(1603,1333091880732483592),(1604,10920927381589449711621),(1605,1062975419295498403),(1606,1603336998922854436),(1608,6287740115727709995855576563843076),(1610,3991973603156920127684993695284996168216526852),(1611,15168364722),(1617,9187527986383426224180),(1618,954846687443263509),(1620,427414925790610218493246707676404628291607),(1621,94905178111042243768041495),(1622,869298635421351964),(1623,11806492703663296028689),(1624,8264618768366909505552),(1628,126034243333491479996997637),(1629,250085953230210760012963512345),(1632,47152018017013026699575312),(1633,1026919682362613907),(1634,31133086873885327973728278),(1635,1603340848153272388),(1636,84628054148616846921859080),(1638,14020102025496744124445),(1639,6899897530218219479124),(1640,1603340297994346537),(1641,38690238368600704434978861),(1644,255046176864330879080394727460),(1645,15168086163),(1646,14610172621787475607558),(1647,136351590015108),(1648,227807566732857324108715163656),(1650,262469585527588075253608267780),(1651,1008912432087007260),(1652,292766414929051668),(1654,12618577297518587691078),(1657,1116992224732946578),(1659,463918595274227737),(1660,217903139613466025860607934472),(1664,13134644785966536302633),(1665,1391682661991022651),(1666,38690238328064459900624921),(1667,38690238463185092702781476),(1668,38690238463181244412084265),(1670,7121298993149721706653),(1671,250090486259217870514773196808),(1672,16980082845),(1673,15238159079420495020073),(1674,31133308239327159508254761),(1676,56631627194409),(1677,262473816583466763872196771846),(1678,68916889258322026468884680),(1679,8412706208291128754376),(1684,4501446951832549498916),(1685,63144577316795908696809209314666782770),(1688,1445725856512966704),(1689,16980476117),(1692,136904768757973),(1693,169331569106989),(1694,3984960646212581957673),(1695,382840056743927830),(1701,13577380159482451329069),(1702,136904567234713),(1704,13134568225872584024105),(1705,999917878962077719),(1706,990910679707459780),(1707,12617996333166656921670),(1708,14315015690164528848900),(1709,1582216129874555527191914881269764),(1710,7969961829224420671637),(1712,1603389776487817314),(1713,28682839465138519396635840648196246532548089479174),(1714,130869466992081238495535112),(1715,26307452958),(1719,208915800236139),(1721,38690238400130850635554852),(1725,13134644787066249322537),(1726,4612140911130032021512),(1729,1008923978503487577),(1731,1603350193733672996),(1732,2048756129295782512152074393296966),(1733,238051045842985),(1734,1603350193599184932),(1735,1333101226581344292),(1736,954868685662224433),(1737,1391681011112968228),(1738,1333122118912909348),(1739,1391668914068725796),(1745,68916741670855888258367620),(1747,11363649242107862163476),(1748,17114579007),(1750,309521886043736399437541646361),(1751,302086991515232160715303698454),(1752,123158188269693),(1758,1117009816449163413),(1759,13577380159482920968209),(1761,1121515618522783830),(1766,941344691298836612),(1767,36875853451942888619786265),(1768,76774906955189633609343124),(1769,12544240881519320178708),(1771,3800484181232996130836),(1772,564558692994865780672390742057),(1773,7010605019008093888666),(1774,972894631594533012),(1776,30528513220551081382453256),(1777,1042421682784182024677563334681),(1778,119988322805682997972582406),(1779,316950433490317721422740561940),(1780,56826413396900891879309452),(1781,37782916774040687840886804),(1782,37782658519623655907237908),(1784,8449455562006669320340),(1786,8449599694786998206597),(1787,9408708775686597656746),(1788,1121514519010639965),(1789,139102986395821),(1791,136903761911961),(1793,1441220604597878825),(1794,37782658434051964116738073),(1795,1396163717401845785),(1796,123156577132593),(1797,810740296265924657),(1798,8781668110263303856294),(1799,138555109965933),(1802,3800308531501344301092),(1803,170430946590758),(1804,139650862686333),(1805,16980123805),(1806,13134644785965663854597),(1808,1860043275114029097),(1810,8412670144302153113621),(1812,463926290513543213),(1813,56631627259949),(1814,16980074653),(1815,3984960646211776692265),(1818,170426852646931),(1819,90673421260580225223573545),(1820,3210026235240055545881),(1821,1396143374825857043),(1822,10920927384338228887560),(1823,93699942347398218380722214),(1825,1396172513494769686),(1826,1031427131153162388),(1827,10920936417927373365289),(1829,1387137825308483604),(1830,968389928965832855),(1834,1333140809469730854),(1836,1711438235534204957),(1838,1711438235534270541),(1840,12618036868861838139465),(1842,391859900986597401),(1843,139104060186811),(1844,102762421292397422382063641),(1845,1117014211944939548),(1846,13171304067138297561113),(1847,116561655931021),(1849,68917036760191174992896025),(1851,15827702745755375796232),(1853,1008916273667153945),(1854,990910679573217413),(1855,139102516633757),(1857,16980353052),(1858,17114521790),(1860,105564390989849),(1861,1008909132882002052),(1862,1026915284315185189),(1863,139102516519069),(1865,1026941675816788168),(1867,92363339243545),(1868,69292256797301144608989316968463376434),(1869,1148536666665427142),(1870,4612149944717901447209),(1871,139103590260893),(1874,16979959965),(1875,139654957080604),(1876,1139532215987372060),(1877,1144051210186719272),(1878,623990696393527666154492207129),(1880,564552644860652118851946094617),(1882,6641530511650326749316),(1883,309511609325692407407106564116),(1884,124259243802771),(1888,136904835653801),(1891,1657456061760274480),(1892,1139536064547561672),(1893,1116981778567078037),(1894,139104060137645),(1895,175930450911279),(1897,17114710231),(1898,8707894651363544899717),(1899,842272647731814548),(1900,9297888682611179692156),(1901,1116992224263086229),(1902,12544457061998149673033),(1905,119686534126683053747314694),(1906,11806492703663564595232),(1907,7379400247656378327068),(1908,23575750731575332442406921),(1909,1008895387510186133),(1911,11364059142792415715348),(1912,13134644787066249257001),(1913,1139514622123343916),(1914,193132549993065123368197529606),(1915,1117009816449130645),(1916,1878071421747036219),(1919,8412616112100734443564),(1920,13134536697925339521029),(1921,139103590375597),(1922,1139514622123278364),(1923,24482445096286304323436550),(1925,1117018613817319570),(1927,38688762466928728410947613),(1928,414379549934395411),(1931,8191327264457341788313),(1932,1914090321684774950),(1933,124258908332195),(1934,940928126330838632138464018473),(1937,193140711459882176623574925321),(1938,970648357720847341953768554518),(1939,119997251088368065553940484),(1940,14647093138680357363716),(1945,1117009817724272789),(1946,11068816619138860818468),(1947,1523763),(1949,7221275663808132390701008557531177),(1951,1116992225001382034),(1952,10625689396170474094616),(1956,10920801280799883444249),(1957,5030582332148796657468059751227538),(1958,195720318328899),(1960,71947061670375303459125108978225487878),(1961,169330495365145),(1962,136900539482136),(1971,169330495365139),(1972,12544781312374891642900),(1973,61147084221944954860115995012903403526),(1975,13134644785966536564804),(1977,11806776465076047421481),(1978,15385134030717125541914),(1981,7859042644861767557144),(1986,11806492703663296061457),(1987,1008923977697665049),(1988,75264044954699308977406104),(1993,1008923425392271509),(1995,279252315901468694),(1998,1008923426667380885),(1999,999920077649412247),(2002,1387164214527172649),(2006,851283146057285660),(2007,31132238197543403268579353),(2011,1387155418031357981),(2012,1387155418031431685),(2013,983017481616946023962465419270),(2014,84630747607461879957626900)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2442044 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9e455989dd1b1d 0x6c40c18b6c8e0b 0x2e843f182cb144e 0x1cb4388873f072a) (w 0x257c02a897112f2 0x30b42ff87150e36 0x1f0c47e89311f4a 0x8c51187051266)) (q (w 0xc4c199880b121a 0x6ac0244183846a 0x2fac62383fb04ea 0x1bd43f182291c6e) (w 0x1a7c388896d0e7e 0x1c5438d895f12f2 0x1f0c49889910bfe 0xccc405890d0e0a))) (q (q (w 0xb2a024c2350626 0x25b43ab8e370142 0x26442ff871b0e22 0x1bea050c2350626) (w 0x9e46c781b197be 0x185c05089310b9a 0xf541ef83dd0cfe 0x196c405890d0092)) (q (w 0x39fc42b82350666 0x10ec4488183071e 0x14641c288d910ea 0x12649c81430706) (w 0x24cc5648ad11261 0x25b461f88fd0a2e 0x8d4725871b0d3e 0x20dc46c804d01da)))) (q (q (q (w 0x224473f88570092 0x882050c9391452 0x28a405083eb075e 0x272c47e40a19272) (w 0xcf411a83171c96 0x215c076838110ea 0x23f20c1c83714a2 0x10ee499838f9776)) (q (w 0x1c1633f8617171a 0x20dc382838110e9 0x1c5438d87a10d3e 0x60c49882431322) (w 0x60e4e68405066a 0x2fca382c93311f9 0xc4c19a88fd0362 0x183449841b1846a))) (q (q (w 0x1340d88933067a 0x20dc448818311b2 0x24dc02480a10046 0x274039404d9272) (w 0xfec14d8c8904ee 0x305c7048d8f031a 0x1cfc29983c511b2 0x19cc33a86e70d3e)) (q (w 0x17f438e871b12be 0x38bc11e83530bde 0x2b242ef893110ea 0x243428b89330cb6) (w 0x3b416283351016 0x3a3c42b8049106e 0x2302039c0a10046 0x60e47e828b1c12))))) (q (q (q (q (w 0x17c0c186b31261 0x1340398a1b11b2 0x12441b80a10046 0xa6a024c9371272) (w 0x1c6c34f804d862e 0x8d4725807380ae 0x60e16a88788143 0x20dc48c8bc71249)) (q (w 0x24c20c6c0491272 0x60e2248bfd0306 0x24e446c84051d09 0x202c48681828363) (w 0x285438d869f071e 0x60e07a8875046a 0x39ca1c7c38111b1 0x22444fd829110f2))) (q (q (w 0x6c433b838f0306 0x236448c8837031a 0x60e49b80491272 0x60a0c6c2910ced) (w 0x24020c1c8d90706 0x14841c285c3133a 0x160c3e185cd1bfe 0x8d46cb8b4a8363)) (q (w 0x6c41c288750523 0x183648c8001106e 0x23f4359c5211305 0x441b8e47179e) (w 0x90c38d896d0d3e 0xe1443a474f9a76 0x20dc30689310e9e 0x12448c81830002)))) (q (q (q (w 0x165420d80a48c1b 0x202c48685791e02 0x3da4339474f847a 0x16642ca85ef0c92) (w 0x1d3c35988fd0836 0x25e44c3869f12da 0x3edc38a871d0e36 0x3e40008837047a)) (q (w 0x21265118b628e9f 0x8c4c2871512f2 0x1d3c4988f030362 0x215c07c838510ea) (w 0x20dc306889100e2 0x246449b81830002 0x3d0432040498092 0x60e1a48e8a80e3))) (q (q (w 0x230a306c3170f1d 0x18b45c6474f951e 0x108c052462d9546 0x7240df840a8f1f) (w 0xf5431148c18276 0x1260248934931f 0x5ee0c1817b0749 0x195a2d0c5a11529)) (q (w 0x9842ee499d8b06 0x26ce5fc8ad28bbb 0x24d402483771155 0x26f61be8836936b) (w 0x15144e7c9190002 0x12445583cb0cee 0x24d44da88d9126e 0x1244e788aa93bb)))))) (q (q (q (q (q (w 0x273e49a89b511b2 0x277e4e789cd126d 0x288c3ea8cbb0e09 0x305c49c83a110ea) (w 0xdf441b8937048e 0x26d446c80491156 0x277c1da89350046 0x22ac4ee8891139e)) (q (w 0x1c1649889370092 0x24d4024837d1155 0x171457f8022939f 0xe847048c170d5a) (w 0x448c82471272 0x22ac49a89cf106e 0x26d446c89370092 0xed4522836693bf))) (q (q (w 0x61c09389b90686 0x27143ea82791382 0x15c4ef87c3088a 0x277470488fd1122) (w 0x21d4123833d182e 0x20dc00083a11232 0x236449c8705139e 0x1244558935136a)) (q (w 0x158c5804049926e 0xd8c4ed8f9c8ac7 0x12a42ec842909b2 0x1c1422285628e0b) (w 0x111c01289c48e0b 0x50c1d088750e0a 0x199a012c37711b2 0x1f0a0d1c1a30212)))) (q (q (q (w 0x24e2012c939004a 0x271443a44478742 0x145c282837b0e0b 0xd1432b4937804a) (w 0x26d62e1890113aa 0x110c2c185cd06f6 0x9449b85050a2e 0x19641bd8900804b)) (q (w 0x145c2218653068a 0x1a1c13f49378a0a 0x2e8c46c86fb1383 0x21d402b804906ee) (w 0x94498851711fa 0xc4c5d649cf9122 0x273e43a8891139e 0x27561bb8e0911b1))) (q (q (w 0x164a4eec5871361 0x2c742bb82271cda 0x61c4ee8f9d1202 0x236434385fb1556) (w 0x1414221804906ee 0x23f443a8659126e 0x273c01289310a2e 0x81249bc37b13aa)) (q (w 0x2cdc72c814b1912 0x1cf439f87d30dfa 0x215c60b82d907fe 0x243410382fb049e) (w 0xc7c024880b11d6 0x305c29987508297 0x1f3c25683f90f8a 0x52c7ce8b1d04c2))))) (q (q (q (q (w 0xc7c55581870286 0x52e02485fb11b2 0x1a2c240847d13cd 0x100c5e689b70c82) (w 0x9fc39e86fb0f6a 0xc7c0a588910472 0xddc46c86870bf6 0x202c49b837b10ea)) (q (w 0x81601289310092 0x36c468c814b1121 0x3224794414b8092 0x1f4c37e8591100a) (w 0x1cf439f853b0f2e 0xc7c2fd89b70ea2 0xe840a5887485b3 0x24c4102837711b2))) (q (q (w 0x2712012c939004a 0x9410285170a0a 0x45d64025819e 0x3652012c0251232) (w 0x26f2067c7ab0e06 0x1a741ab4025804a 0x8161c089348297 0x1c8c4ac899310ea)) (q (w 0x23621fcc3331122 0x224402483f90c16 0x20da1fcc9790e76 0x24de49a8447070a) (w 0x24d44c98875071e 0x381c5f98440937b 0x171c1c18837062e 0x8d455985cd0b06)))) (q (q (q (w 0x24d4137820510ea 0x1bd44de871b0d3e 0x1ab432d42058666 0x381c49288791ce6) (w 0x273e1c188368883 0x2fcc41b44418882 0x174c47e83170706 0x90c34f89350882)) (q (w 0x25b402488751de2 0x24c419989bd0e36 0x81644883f9040a 0x8141fcc38f1269) (w 0x257c39f860b11b2 0xccc4488049137a 0x11061c18db0840b 0x3b924dec38311b1))) (q (q (w 0x1a1c1ef828d1dea 0xb2c17689bd07ee 0x257c388873f058e 0x8d45a583170e36) (w 0x23ac405838510ea 0x22443018205121a 0x275649a81430092 0x21d4223c447071d)) (q (w 0x315a4efc837046a 0x2e2453481bb013e 0x13dc4928919004e 0x202c32d8bfd067a) (w 0x176441b8049121a 0x9c34380e2804f 0xb1c16588fd05da 0x111c43a831717e6))))))) (q (q (q (q (q (q (w 0x1a7c388873f0fae 0x1c5438d895f0ef6 0x23ac40589df06a2 0x1243018333121a) (w 0x17c1c74027906e 0x246449c843b10ea 0x1a7c4b682e9151a 0x24c412189910e36)) (q (w 0x275441b8935004e 0xccc02488910c06 0x3e475b4027840a 0x816121885a81c7) (w 0x9449a42e98c12 0x9c1c7c8ab05db 0x10ee0b78094804f 0x126a223c6170b95))) (q (q (w 0x11f623e84250d1e 0x18d224dc5390019 0x1a3e1a9835101ce 0x118c10881a90b35) (w 0x67a108c65f1556 0x5cc2a3845d07d2 0xedc53281830f9e 0x14cc39943e9804e)) (q (w 0xcd432f81a50336 0x1e4237893888c7 0xf5401383c308c6 0x151c20344638092) (w 0x24dc1fc47338f9e 0x131c324895a87f3 0x25b44ad48918836 0x52a49bc7750c86)))) (q (q (q (w 0x128c50749d5960e 0x1e404c8b7893bf 0x106c5084099804e 0x28424f4c579047a) (w 0x8f42bc89e90f1e 0x1c6c34f871512f2 0x4a46f2478f931a 0x23f473d8bf302a6)) (q (w 0x1a64492805117fa 0x2e8464281e11962 0x1d843b389350de2 0x2b0434f87d71ade) (w 0x1c7438d895f12f2 0x312407a85350e2a 0x23ac40580011a0a 0x21d46848931121a))) (q (q (w 0x22ac19a865f07f2 0x786024891905da 0x1cec3968ca91555 0xcd432f85ed07ae) (w 0xcd42f683d713a6 0xfe443a890d11d6 0x1c640f08837137a 0xbb445583350cbe)) (q (w 0x2bba378c0491232 0x1d0c1ed83d91e0e 0x1d443e887dd0e5a 0x1bc43008e5d0a6a) (w 0x246438c880b137a 0x22ac19a83f910ea 0x20dc024865f05da 0x24d44de8e0903c2))))) (q (q (q (q (w 0x7861fc81e1106e 0x1240f084411269 0x1dac78885e087b3 0x2ff447e8e7b00ae) (w 0x18042f986311262 0x8744f989250bf6 0x2434475880b0a72 0x24d432f83f910ea)) (q (w 0x1f5c38e898703c2 0xf6441b8c4912be 0x246417688ab0092 0x4a43488caa8883) (w 0x13fc0a98c870532 0x128c60145e180ae 0x243440589251b06 0x3d462483f910ea))) (q (q (w 0x22ac48c83d9106e 0x8ec2f0469185da 0x1cb407a833517e6 0x1c6c34f871d1582) (w 0x312438a8979190a 0x23f45638c570152 0x2434475880b17fa 0x2b0407a86870cbe)) (q (w 0xfe443a8ba10e3a 0x78449a8441190a 0x20dc624871512f2 0xbb4455804907b2) (w 0x21e2054c6911232 0x2a44988e731af6 0x312438d896d0d22 0x22ac49a83d9106e)))) (q (q (q (w 0xfe443a804905da 0x60c04c40a99232 0x9c1d682df00f6 0x230c1688b768133) (w 0xc9a0c1c0270152 0x64431441e1859a 0xc40f0807b075a 0x2a043e78183004e)) (q (w 0x9c1d683eb14f2 0xc605488c31272 0x78c31287931bd1 0xc9c16b4183875a) (w 0xb3c5ad4191875a 0x1ec01881910306 0xfac53c8a810f9e 0x230c0138939075a))) (q (q (w 0x2f2449241e18152 0x2c5c57b88790e2a 0x24c473985fb047a 0xcc2d68837126a) (w 0x194c19880df1dd6 0x1ddc500819b1156 0x26404a830702de 0x64415b81e10d7e)) (q (w 0x1f3c03d80310306 0x24641fc88751502 0xeb41f58a790092 0x2a44618939004e) (w 0xccc6c180e28063 0x12401888570706 0x24d448c89250946 0x1dda002c939000a)))))) (q (q (q (q (q (w 0x2a4461893902f2 0x22aa04cc0270f26 0xadc1968099000a 0x1605488c3004e) (w 0x39ec02b800b1629 0x17bc308842d11fa 0x21d4331803705be 0x230c29c83ad07f2)) (q (w 0x12400280270152 0xc442b891901f2 0x2a746c989308133 0x2bc04c822704ca) (w 0x48c5168203016a 0x2d6c0e781e7106e 0x246429c893907d6 0x2a44618027056e))) (q (q (w 0xc442b88ab000a 0xbd43bb40058092 0x230c49c83eb000a 0x9c1d680930152) (w 0x2a4461893907d6 0xeb41f58a7902f6 0x2a44618939004e 0x379407d8f26800b)) (q (w 0x35bc50e4031970e 0x1f4c7b38afb1cba 0x10d40d2409392b2 0x73c54087cf00f6) (w 0x1cf45ed840307aa 0x29941db8eeb0126 0x94455828d10ae 0x47048837126a)))) (q (q (q (w 0x230c00288d91b62 0x23ac40589190152 0x21d40138049121a 0x2a04399400587f2) (w 0xf540e78a65076e 0x17b45ed84031186 0x215c7048005004e 0xfe443a8049051a)) (q (w 0x2434475880b07ee 0x2aac2f788c88133 0xfe443a88c31092 0x9e472a40a98092) (w 0x1ec2178047006e 0x24c449a80a907d2 0x2bec4c680df044e 0x25e44ac86fd12d6))) (q (q (w 0x26439d873d0e7e 0x23ac405828d10ae 0x21d40138049121a 0xfe470483f7000a) (w 0x16cc31f4037871e 0x1efc3818757101a 0xc843e887dd0fb2 0x215c231840a8133)) (q (w 0xb1401b88d919ce 0x37e40ae40a9804e 0x21d402483e3138a 0x20dc057c00507f2) (w 0x69c3c980a9149a 0x215c01b88d9004e 0x24c45478227073a 0x21d432f83351a12))))) (q (q (q (q (w 0x261406f800507f2 0x26469540a98092 0x271424c85050952 0x2a41c18837112a) (w 0x236448688eb1016 0xe7447e822b006e 0x34244988a8f044e 0xfe443a865f066a)) (q (w 0x1244c280df000a 0x1ab474c86fa8133 0xc8413c8c2f0532 0x1b2402b84a11736) (w 0x202c25a8099018e 0x23f4115802111d6 0x24c45478227073a 0x21d432f83351a12))) (q (q (w 0x261406f800507f2 0x31c36480af0092 0x12d4475880b0132 0x89c1ce822b0042) (w 0xcd46848931151e 0x141fc88750cbe 0x266024898501be 0xfe443a89791741)) (q (w 0x1be47a489ce8153 0x26418782770152 0x2364002839d11fa 0xcd46848931006e) (w 0x89c4c280df0cbe 0xfe443a8049151e 0xe0c49a4099926a 0x236404c80ed106e)))) (q (q (q (w 0xdba04cc985006e 0x171c24c826f025e 0x13dc356844308c2 0x151c6ee80a9165e) (w 0x20dc076805710ae 0x1f5c4bc87550706 0x10544ae84ab0fa2 0x173446480470bde)) (q (w 0x236425a890d11d6 0x261401080df006e 0x1fcc47e85830456 0xcd468489310132) (w 0x2a3c11380050cbe 0x24d41fc88750092 0x116c21b85c68133 0x2fcc14b863304de))) (q (q (w 0xe0c20a883700ae 0x23242e682271276 0xfe443a85ef0b06 0x2be27e8c388153) (w 0x21d446c86f70151 0x357459740b587f2 0x12d449286ad0952 0x126411640c7800a)) (q (w 0x339405784e50c66 0x8ac06384fd0872 0x50c02b80b50476 0x180448688eb1016) (w 0x11141fc88750092 0x169c46c88fd0152 0x24d44e780050bde 0x35bc33586690a66)))))))) (q (q (q (q (q (q (q (w 0x1dec3ac869f0fae 0x1c5438e871b12be 0xcd468489310132 0x23641fc88750cbe) (w 0x36a04cc049006e 0xfac33f8681138e 0x230c1d689390153 0xdc46c80270132)) (q (w 0x17ec11e885a816b 0xcf42758996818f 0xfac49a86810f86 0x2d406389311272) (w 0x21d402480991186 0xdc46c800507f2 0x3e4c19283e8806f 0x266013800514ca))) (q (q (w 0x315a01bc037071d 0x138c0a981af01da 0xc3c190812f02aa 0x13dc02b841f17e6) (w 0x1b3c63684a11b86 0x25b426d84dd11fa 0x24cc3bd8ac10d3e 0x1c5438e871b0a66)) (q (w 0xcd4547866d1c5e 0x1a1c48688eb1016 0x36c40028383106e 0xdc49a80251156) (w 0xfe443a80490bf6 0x2363f7808c816b 0x19b2091c54710ad 0x1a04046815d8a66)))) (q (q (q (w 0x1405a88c307d6 0x89c01b89391b62 0x2320bcc0490bf6 0xd5434080ed0246) (w 0x164c461864b07d6 0x1f5c4d58799151e 0x141c188370fba 0x944558db11272)) (q (w 0x1242fd8037126a 0x17ec4b88179011b 0x24d401288ab044e 0x26ac3a741238092) (w 0x1b3c10b879f1bee 0x48c20a88110492 0x89c45589391b62 0x162c66188750bf6))) (q (q (w 0x12401b8935004a 0x105405a412387f2 0x257c4b687d70d9e 0x3b44618a6f0e36) (w 0x25c40918ce7075a 0x21d401382c50bf6 0x20dc01288ab07f2 0xdc6d889350706)) (q (w 0x2402091c2270092 0x196c2828443138a 0x20dc43a85a50b3e 0x24d41c183f9067a) (w 0x12401b8db1000a 0x170a0bcc02704a2 0x27140bdc5830b9a 0x5e426c85050886))))) (q (q (q (q (w 0x99412887cf095a 0x9c0918931067a 0xe0c41b83f910ea 0xdc6d88005126a) (w 0xfe438241238092 0x36c449a8383106e 0x2cba0bcc049006e 0x11140bc850516a2)) (q (w 0x60e0028935067a 0x110c480821f0b8d 0x1f0c26585050cae 0x60c2c185cd008e) (w 0x1449a83f9067a 0x2d9c5f941238246 0x1c0c6b28e07151e 0x1e543cf89791356))) (q (q (w 0x230a0c1c33300ae 0x105404680b50132 0x215c67381830d9e 0x202c0988d0f01da) (w 0x25c401382c5121a 0x48c498823d0bf6 0x23f402b80251156 0x3e1c49283f910ea)) (q (w 0x24d41c188371266 0x12401b8db1000a 0x325c41d834c804f 0x1c00485bf0b82) (w 0x12a432d8da30396 0x9449980270a0a 0x24e400289350706 0x48c02480371b62)))) (q (q (q (w 0x1e84381862c8013 0x246bd87950f3e 0x21d40918931047a 0x24d401288ab07f2) (w 0x37aa004c049006e 0x6b46aa8b670a66 0x343c0a784f71f0e 0x105420f8c9115f2)) (q (w 0x1b3c63682750642 0x1a7c4b68e3d17e6 0x1c7438d89791582 0x17ec11e8af70e2a) (w 0x37c48688eb1016 0x9445583330012 0xfe443a88fd00ae 0x1449a8383106e))) (q (q (w 0x9e02480371b62 0x1414023844302f5 0x9c49887c309a2 0x24d400283f91266) (w 0x12a46ae40278012 0x11140bc8505011b 0x36c400289350706 0x9c0048049006e)) (q (w 0xcf46198930806f 0x2406f8027006e 0x12449a80251156 0x1600283f910ea) (w 0x2653284ab1001 0x173443f80c71281 0x1a1432d40258baa 0x448440279266)))))) (q (q (q (q (q (w 0x142d88914806f 0x2660678b8c8093 0x2e3205ac687018d 0x12063c98d184e) (w 0x17c48a40cf8a3e 0x20c4145838111a6 0x128c6c44123870a 0x24240d8890b121e)) (q (w 0x123427b85190a1e 0x1acc47b8491091e 0x5ee6c5875a82f3 0x25e41b685c11aa5) (w 0x157423f83d50cfa 0x13e4002890b14d6 0x123c246841b08b2 0x243c11e865b0666))) (q (q (w 0x21bc48a80490f86 0x1d5c31d41838246 0xd442f781918e36 0xc7c249848d12c2) (w 0x2424002812310de 0x243c11e817b0306 0x1acc47b81790f86 0xccc091886f0092)) (q (w 0x21ba0bcc38311a6 0x243a0bdc123016a 0x244c067817b0f86 0x1241c188d302f2) (w 0x5ee28d800482f3 0x312c4d58af7121d 0x13ec6ab80050f06 0x242407a88791216)))) (q (q (q (w 0x124248848f1266 0x5e4418812310de 0x4c430d84e68307 0x1244247848d09fa) (w 0x21bc0c188f700ae 0x69e0bc88310246 0x10545318d8d1225 0x37c07684d910a2)) (q (w 0x1d4c4d5879715ee 0x12a40bc88310eb6 0x14143e1890f047a 0x21bc02481a71216) (w 0x17ec0a541cb8246 0x1364489853301be 0x1420a80450a7a 0x243c11e81cb08b6))) (q (q (w 0x123428284a90f86 0x15c1998049091e 0x48c437818311ee 0x69c48581791062) (w 0x243c2d18004808b 0x23dc02289090b1e 0x5e441880490306 0x12022c12310de)) (q (w 0x52e2e681239a72 0x13f420a8b231215 0x123422f845b09ee 0x1144884179891e) (w 0x69e2a080048307 0x120e5c5110009 0x144c00241e183ee 0x7de284800483cf))))) (q (q (q (q (w 0x12101c54b0009 0x153c002422d8a2a 0x7d60fa80048493 0x120f8c1f10009) (w 0x157400242518a9a 0x9de2ac800484cb 0x12146c55b0009 0x157c00242cd8ac2)) (q (w 0xbb624e8004859f 0x1217ac5690009 0x141c00243258a3a 0xcb62858004864f) (w 0x121a6c5030009 0x14fc00241fd83fa 0xe3e2a1800486ab 0x121ecc5570009))) (q (q (w 0x79400241eb83d6 0x7fe0ff800483cb 0x120fdc1fb0009 0x15b400243e98aea) (w 0x10d62b7800487f3 0x12220c5710009 0x80c75440058ae6 0x116e2ff86d888b3)) (q (w 0x17e2109c2310425 0xb9c0404231846a 0x24e34380928103 0x2792075c68701d5) (w 0x60c45282e7834e 0x118e0d3867688bf 0x196c4188517006d 0x1142e988a506fa)))) (q (q (q (w 0xde22f88d31222 0x117e46980011061 0x1f0c48783d71975 0x24441d0886f03ce) (w 0x22f41e5888b122a 0xf3466081d9076a 0x214044808708ee 0x234c000890908f2)) (q (w 0x60c45284630782 0x244201bc03711ee 0x20c40c188a506fa 0xc3201bc049006e) (w 0x2ec1fc4049860a 0x160c53a4085886a 0x4546e640878b9e 0x11c4236825d04ce))) (q (q (w 0x68c21487f30cce 0xddc46940898396 0xdc48986870177 0x318c18f80ba8347) (w 0x16ec3d087b30346 0xdec3e1886f04f2 0x2294249848f03ce 0x173c04440bb8306)) (q (w 0x2ee05d89108113 0x37da0c1c4a91a39 0x5f410080950576 0x45408d8361037a) (w 0x214298800f068a 0xd5421a87c509ae 0x15c0bc41bd8956 0x24cc42888f70236))))))) (q (q (q (q (q (q (w 0x234c4378b8d136e 0xdf41bb837b1062 0x1edc3d087430eaa 0x68c31b87b30f7a) (w 0x244402288a50bf6 0x124c24680bb121e 0x117a01bc0371226 0xdc484837706fa)) (q (w 0xde4888045114a 0x11617681ff0009 0x2ee41280011109 0x40bcc37b1079) (w 0xe4c39684868347 0x197c19d83d70552 0xaee15a80948403 0x161c112826f06d5))) (q (q (w 0x12cc19d83d71566 0xd1412783d70402 0x299441481a31046 0x408b81050f96) (w 0x2ec0008a59021a 0xf2468841a3821a 0x68c1bd88de8403 0x23c05c82ba88bf)) (q (w 0x2e61a28c96811f 0x322c21885af11bd 0xb7215dc7c7096a 0x23e0ca82df011e) (w 0xcec1ea86eb15d9 0xa14640446d916e 0x11b424581cd012a 0x23c0a381a100f2)))) (q (q (q (w 0x184439c838f0b0e 0x37c09e833b0262 0x43441583c902fe 0x137c4348345049e) (w 0x804470865f0946 0x1f1c53288b711b6 0xcba047c105022e 0x7940fa8095056a)) (q (w 0x1bac1b7413d832a 0x894137833b0262 0x4f40a381a105a6 0x23c2c282bb071e) (w 0x20ac1e4817f01be 0x22dc1a2824f021a 0x41408b87c714ca 0x2e43e3408f90d2))) (q (q (w 0x2e646b8105022e 0x88c29886110325 0xf2405c85850b0e 0x41408b87c7049e) (w 0x235c1ec838f095e 0x23c1e4838f0cee 0x43405d81a308be 0x214c5ee8820811f)) (q (w 0x3d44e583568173 0x45e01b8a8a820b 0x2d9a09ec03715f1 0xdc4024193806e) (w 0x68e01b8696832b 0x2f0a100c0370ec1 0xdc6014223806e 0xb4e01b86b48577))))) (q (q (q (q (w 0x1ada045c0370115 0xdc0fc432f806e 0xd5e01b876683f3 0x1a5222fc0370ebd) (w 0xdc3ae446d806e 0x11de01b847a88e3 0x315223cc0371875 0xdc213447b806e)) (q (w 0x11fe01b89d6884f 0x315a245c0371921 0xdc66e448d806e 0x4be01b812e891f) (w 0x3392248c0370e6d 0xdc6544493806e 0x12ce01b8d5a893b 0x358a265c03712e9))) (q (q (w 0xdc68d44d1806e 0x139e01b8c9489cb 0x3b8a275c03716d9 0xdc4e84503806e) (w 0x142601b88ba8a0f 0x3c8a285c0371dd1 0xdc7a84511806e 0x145601b89628a27)) (q (w 0xf9a28dc0371651 0xdc07543e7806e 0x147601b85b481d7 0x1a6228fc0370ee1) (w 0xdc2f8453f806e 0x5601b80148a83 0x622a1c0370b35 0xdc0c74019806e)))) (q (q (q (w 0x151e01b8564831f 0xb5220ec0370839 0xdc05242d5806e 0xb6601b82d8814b) (w 0x1e3a108c0370421 0xdc049454b806e 0x24e0fb865a806f 0x1c744c38b5311ae)) (q (w 0x3d433985331ea6 0x20ac69985db11aa 0x1e34777454d870a 0x128c61a454f9c96) (w 0x153c38e89870986 0x13dc2a4884b01f2 0x14cc46a854d10d2 0x130a2abcd330ce6))) (q (q (w 0x235a261c4a309f2 0x234422284c316a2 0x1c744c3865b0bb2 0x23542a688690a9e) (w 0x155c3e186730a66 0x1a7c3cd454f9a66 0x22145a582790e36 0x153c07c884b079e)) (q (w 0x235433a85570f86 0x15362a688691a66 0x153e35987fb1301 0x1454036848f16c6) (w 0xb2c15682af12e6 0x1c6c4bc8711058e 0x2ad463982350e2a 0x297c4f5802310d2)))))) (q (q (q (q (q (w 0x3d4425882b0a92 0x1fe407480f901f6 0x183c44285ef119e 0x2b22036c4b50a9a) (w 0x123e46882ad82f6 0xf842a4c0a30919 0x32145768a69134e 0xcd41a9871512f2)) (q (w 0x21a42ed80928aaf 0x183c442806d0142 0x15665fe88d10a9a 0x153c287844500b5) (w 0x20aa02dcbfd13d6 0x16e25a805b0ab2 0x1c544fc877b0369 0x3d4c00c89a70262))) (q (q (w 0x1b424784fb0ff2 0x16e44f805b11ae 0x9e463982350d5d 0x20ac4f5854f10d2) (w 0x221425a806d00b6 0x16e44f854d0c1e 0x16c46a81e70fe9 0x185c13b867c80b7)) (q (w 0x80c13b83f880db 0x123e1be891e836b 0x802287c7df0b91 0x282212c4250e92) (w 0xd544a840a181da 0x85c408454d8956 0x156622c86768a9f 0x156e0bd81f70885)))) (q (q (q (w 0x11e22aecd9715f5 0x1b3c242801b013a 0x1c444b68b1b0596 0x8f47d2871b0d3e) (w 0x11e676689208037 0x23e22afc65f1315 0x15860bd81f70c32 0x8dc18483150279)) (q (w 0x15c37b8f49175e 0x27c4371456584f2 0x7ac0ff80948ad3 0x15b60f4873c83d7) (w 0x34c22b7c2771245 0x1a1c18f8e030bf6 0x1a322b9c91b0ae3 0x248423c867705a2))) (q (q (w 0x185c13082630ae6 0x15bc34083d50cfa 0xddc46a837b10e2 0x2482168c91f0762) (w 0x185c2b883b108c6 0x15bc34083d50cfa 0xddc46a837b10e2 0x143448b4479923e)) (q (w 0x2a142c181311336 0x37c32d84f7061a 0xd94667885303b2 0xd0c1d8837d1066) (w 0x14361bd8871063e 0x1e8428680fd0b99 0x15a41ff873b12f2 0x214c0ec84791236))))) (q (q (q (q (w 0xd941be8833199e 0x235430b83d505a2 0x21c433e843f0d02 0xec448f837b06ee) (w 0x3f6491856f0686 0x2354343831f1555 0xb4607e88bf06ee 0x1a4a21fc37d1065)) (q (w 0x118a168c91f05a2 0xb4449084798796 0x14361e5867485a3 0x21c42b4cae71c05) (w 0x232419d83d706f6 0x95c1bb88d504c6 0x143449080fd117e 0x15a207ec2d10bde))) (q (q (w 0x16b212bc33b07ae 0xb462c188dd1cde 0x237207ec0fd123d 0x1564490456f84c6) (w 0x15c60b385148ab3 0x118a2b9c3791065 0xe842b94575876a 0x1bf420e45739246)) (q (w 0x1cf439f89790f2e 0x14ac1fd809b0e76 0x239c0ec822107aa 0x1076446831b0bfe) (w 0x1d1c04e833f0915 0x8a43c3829b17e6 0x1bf416584850b32 0x1cfc4bc870d0f2e)))) (q (q (q (w 0x8e42ff873b0e7a 0x2747018558813b 0x27618d880311ce 0x223404e83d50441) (w 0x123c41980fd083a 0x276491857310e2 0x21c44db827f0e79 0x10fc34389230742)) (q (w 0xed41d9892110a6 0x247c07e888d013a 0x5ec5df8982813b 0x22fa114c0fd111a) (w 0x107648d809d07ae 0x7740ec81d50965 0xaac20f841d1976 0xb1c16584850b32))) (q (q (w 0x30fc37d870d0f2e 0x17fc401822911f2 0x8e404e88bf0636 0x21c448d80fd111a) (w 0x20cc491891f0742 0xddc48f409d891e 0x27604e88d503ab 0x9944bc8da91c7d)) (q (w 0x33dc7a489170df2 0x158456488f9088a 0x248c07e8d9104f2 0x75404e837b10e2) (w 0x3f648f837d1066 0x1f0c2ad817b12ed 0x247c1bd80fd03ab 0x69c339409d813a))))))))) (q (q (q (q (q (q (q (q (w 0x7760fa809481fb 0x3f2114c26509e5 0x11f432042ab8bde 0x10763ab896d0b32) (w 0x13b221fc0b511a9 0x12ce132848f83ee 0x2a3a2accb510c89 0xa622b0c29f103e)) (q (w 0x80c0c1451d8a3a 0x42c07f87a68ae7 0x167e7b38fba8b37 0x21822d1c3b31681) (w 0xdec4a545a584a2 0xf5c19d8b1e8b4f 0x136c0e584328b5f 0x1c00781090f8a))) (q (q (w 0x3e07384e4800f 0x10632a83470081 0x1e9a2d8c0510fed 0xbec2038801095a) (w 0x218412883c903ce 0xdf4420821b03b2 0x8fc5f84407839e 0x16d6231894c8b67)) (q (w 0x25022dfc38110fd 0x17262ec85d31c52 0x17242f0c17b0cb5 0x233445a889b066a) (w 0x16d41d783c1078a 0xf545af45b5929a 0x17b634e898c8b93 0x10a2f8c0df1639)))) (q (q (q (w 0x4b40d1813d0e9a 0x187c31d40438262 0x18661a38eb88bf3 0x54c12a80a30921) (w 0x25ac38e8ac108ea 0x28e1b482f101da 0x8e47788ad70ded 0x11d60f38ec884ab)) (q (w 0x186e4a684490b16 0x5460a8854902a5 0xc7602a831d1635 0x422a4c5830b51) (w 0xac0d042818502 0x17a47bd402b833e 0x138a2f4c8291042 0x267a312c4a70266))) (q (q (w 0x140a316c22d0406 0x302404a463392e6 0x9dc21a80850386 0x7060e080948c6f) (w 0xfc41f981ed16b9 0xedc07f8a810a56 0x267c089801081ff 0x14cc4b9822d040e)) (q (w 0x10d2089c66f032a 0x19160f8820784ee 0xfa2333c325093d 0xbb4002466b85da) (w 0x9dc042468583f6 0xc6618283188d1b 0x52348c2ed0129 0x4200ac7d30b3e))))) (q (q (q (q (w 0x70c04a459f895a 0x72c2a641fb83f6 0x1a4e1a68e9a8a9b 0x13ba309c2c50c25) (w 0x3bdc48f469587b2 0x17ec32f87da8d2f 0xe5a34cc5790d0e 0xe521c8c3910c8e)) (q (w 0x359a1cbc64b0c86 0x1abe62e86ad88be 0x8b45d246b5899a 0x1afe2e0867c8d6f) (w 0x298236cc4430b95 0x1c7438d898712da 0x143e1a6850e8dc7 0x1bc673e8eb509ad))) (q (q (w 0x7c411682510869 0x1cce0bd89828e0b 0x263444947379dfe 0x35443cf89ab0e93) (w 0x22223a6c8930bde 0x2ec4468933187e 0x30923a7c885104a 0x105477f888d0a32)) (q (w 0x25b43a786b30d9e 0xf1c7d2871b0d3e 0x17bc78288451106 0x1d345b28893112e) (w 0x115467684348eab 0x57c6398b1b089a 0x146429e84dd111e 0x105477f8649111a)))) (q (q (q (w 0x1acc44486cf0b26 0x2d9444985ef0e9e 0x25b4367444d912e 0x14f444744558e36) (w 0x192439b82bb111a 0x1fb432d84f70b26 0x105438d896d1126 0x1d3e27e81528e6f)) (q (w 0xb94190888f025e 0x22345f982970a7a 0x222477f8057083e 0x105439b85d318da) (w 0xe0c41280ed08aa 0x25b422683af1106 0x1c6c3bd8ac10d3e 0x1d543a487150e3a))) (q (q (w 0x17bc4438b650e9a 0x4be44988970ce2 0x2094172c3a11135 0x225c1c08385110a) (w 0x11560978863089b 0x225a39bc2031a3d 0x146432d4749870a 0x3ac28e474d912e)) (q (w 0x1d0c38187d30806 0x10e42dd87ab0f46 0x19fc30b8e85111e 0x22241ea83dd07be) (w 0x1f0c2ec82791252 0xdf444080b51126 0x1fb418f86871136 0x14643a48863110e)))))) (q (q (q (q (q (w 0x1476412874d112e 0x14743aac3831109 0x4ba28ec825112e 0x80c69989cd0b42) (w 0x225c28c874910c6 0x151454a45a18e9a 0xdf42d088808e9b 0x209444b851d1132)) (q (w 0x154c730888e8a3b 0x16861ea8da91d0a 0x220401b89290efa 0x226c564837d1112) (w 0x1d2443188870fda 0x1f0c44c851d111a 0x1d5444b8825019e 0x22023adc825112e))) (q (q (w 0x225c1be875d816a 0x1d5444c874910c6 0x209444b875b1126 0x211471681868eab) (w 0x26ac3958b6b053e 0xe0c442874910c6 0x225c1be88810eaa 0x1d6e28e888d104a)) (q (w 0x2114322c2490c89 0x2d8c391895916d6 0x22243ad87830b42 0x1d2443181b10bb2) (w 0x22043aa889b0cb6 0x209444b80cf06fa 0x21122d0c51d111a 0x1e7c12489ab16d6)))) (q (q (q (w 0x17bc0978ad30cee 0x152c359888901fa 0x22042d088931d1a 0x1d2443187ed06fa) (w 0x225c3aa851d111a 0x30bc447451d904a 0x1f0c44484450ac6 0xb944318893067a)) (q (w 0x50c05d888d03ce 0x225c442889b0a3a 0x22041b089fc8b43 0x80c4e68d33025e) (w 0x22340f382e510c6 0x221428e81430176 0x1d262d0858b112e 0x1a943a083d5181d))) (q (q (w 0x1d5634381d9136e 0x24cc6c68bf91111 0x89c26e8b17082a 0x21144ca82510236) (w 0x2aac09881870eaa 0x50c05d888d03ce 0x218c63988971136 0x2214343851d05ca)) (q (w 0x1d2444c85a10bf6 0x1d763ae88988eb7 0x14ac128811b08b9 0x1d5474288451f5a) (w 0x61c27781271372 0x223c55582650952 0x1a1c2fd875d0eb6 0x79c172886318e6))))) (q (q (q (q (w 0x14740a180bb111a 0x226444b88851136 0x260205dc5a10e92 0x112461787c303ce) (w 0x2232172c28b09be 0xddc7c488810b1e 0x224c28e8143112e 0x117644780bb0892)) (q (w 0x60a2d0c65b112d 0x1bc4277418384a2 0x1a7444d853304ca 0x60c42280ed15ee) (w 0x17ec44081430952 0x9444fe41839126 0x343c06f80ed108a 0x60c447813109fa))) (q (q (w 0x224c746858f111a 0x218c02b84491102 0x11142b1889a8307 0xb9444784490b9a) (w 0x218c1bb85a10306 0x225c28e80bb0702 0x13cc132889a8ac7 0x3d427f8c71024e)) (q (w 0x223c2b186f1911a 0x1734172844504f2 0x147422480570306 0x2204199838110c6) (w 0x225c2d080bb06ee 0x226c68987948307 0x174c44985791af6 0x16840c188890bb2)))) (q (q (q (w 0x2204199838110c6 0x60e44b80bb06ee 0x222444682e51d61 0x7dc0bd81e7111e) (w 0xddc43188810306 0x225c05d851d0702 0x158e00c8e688307 0x22344e684551a65)) (q (w 0x14743f6844905aa 0x8f42c581831132 0xe0443183771102 0x117222ac8970176) (w 0x1154444844519ee 0x218c13c851d0b16 0x115644b80bb0702 0x1bc422ec7bb1a65))) (q (q (w 0x111467b8057111e 0x115444985d91112 0x218c44082790666 0x147432d838106ee) (w 0x2ec44b81831132 0x26ac7a9888088ab 0x1a6c431878306f6 0x7dc447851d185e)) (q (w 0x79c446817b1112 0x222222ac89708aa 0x7dc43c87c31d62 0x1c744c38b53111e) (w 0x220407a833517ba 0x34cc1e08533111a 0x218c28e86750ce6 0x399c4418455089a))))))) (q (q (q (q (q (q (w 0x225c0c188990176 0x163c4e6888c8b43 0xddc4498881025e 0x1134431851d0f86) (w 0x226422a87331112 0x168444b80bb0306 0x163c1bb8880825f 0x147439988891126)) (q (w 0x2ec22a844d10c6 0x225c09781e7111a 0x4bc2ad81e712ee 0x225c22a844d0e66) (w 0x4be13c8b108177 0x145c1ce835f0f81 0x12b42a783a28307 0x135a1afc4d709ba))) (q (q (w 0x9dc340439d86aa 0x11561a68d54889b 0x396445c8d6f0401 0x64e0db81928a3b) (w 0xa5a0dbc33f1c75 0x146a00bc0170042 0xcfe32484a51ede 0x19b4252c65d0401)) (q (w 0x35bc0c7454f92e6 0xd5421a418f9cba 0x19d640b83648b43 0x1a6e1ec8f9f09dd) (w 0x3c6a378c4ab069a 0xf7c28447498b0a 0x1d0c28988c71d9e 0xf7c1b645099356)))) (q (q (q (w 0x9f41ee8e168eab 0x9f63d0897912aa 0x135a3adc6850a55 0x1a423aec4a9069a) (w 0x7ac21a83e9059a 0x6f613b81bc8d23 0x50625684a90281 0x994742804508dd)) (q (w 0x132c1b7475f864e 0x12a41a686948ec3 0x1d9e12185988d2b 0x237a3b8c26f1621) (w 0x1a7c1264777878e 0xbf44cc871b10d2 0x79c3fa88db1c52 0xeec45b83350eee))) (q (q (w 0x27241e383cd113e 0x43c35b424d8176 0x27241e3824d1056 0x1ade70d88d4849b) (w 0x1ada223c443088d 0x294446f424d849a 0x27f23c6c6b70eef 0x79c528889f0236)) (q (w 0x1e3635b85510f1a 0x22dc19a8e291265 0x16c46d89c90776 0x2ec528834f11a2) (w 0x1ddc3c686b7049a 0x7940ee424d8d6e 0x1ade30780fc83bb 0x15e420d842109cd))))) (q (q (q (q (w 0x1dde1e280ba89cf 0x1e361e28e290175 0x153a3c7cca30cb5 0x259c45087f117ca) (w 0x10846368cb90fa6 0x17ec2bc87970b22 0x25c0f085aa8a9f 0x1a444238cad0122)) (q (w 0x25e05d85330a72 0x16cc30b80430e2d 0x1bec5c689550b62 0x15e413c87230f46) (w 0x13ec3af88a88087 0x22d22a7c8b50a9e 0x10c45a4097812e 0x1fc404b854f0b57))) (q (q (w 0xe0c41388a31142 0xe04432878f1a32 0x22843f885aa812f 0x12840ae84d48a9f) (w 0x57632f833b0d82 0x2a445a45ab8fa6 0x10542d58187075a 0x229c2a787970b22)) (q (w 0x15e41c18827012e 0x1e3c68c80bb0bf6 0x63204bc38110ca 0x346405d40a9878a) (w 0x25c45988b50152 0x25e1c088650f1e 0x228c04b8ac91159 0x9dc3ad8680812f)))) (q (q (q (w 0x153e1f883a28153 0x1cea2d5c3a11ea9 0x2ea13ececf04fa 0x17bc2ff86919d9a) (w 0x16ac05483868d83 0x228c04b889f116a 0x1bcc0368b8c8153 0x2a444e829f0e4e)) (q (w 0x16ac4328ac9115a 0x228c04b889f116a 0xfa2036c8a31306 0x190429981fb092a) (w 0x1f4c3ab83f10cde 0x2aac39e8741030e 0x3d544328e0b1c06 0x1a1c45a83d50286))) (q (q (w 0x1f4c78e40978bf6 0x2a639d873d12f2 0x227a04bc0971159 0x118a04bc0970706) (w 0x69c1fc45ab9de6 0x16ac4b2849f04ee 0x19ca1fcc06d0892 0x1c5e0d385ab8c26)) (q (w 0x22cc45a838307f2 0xa1a04bcc1d012e 0x128c20d84c1126e 0x14cc21a428789f2) (w 0x16c42d9813c87f3 0xeb405d475b86d2 0xc1c18b840b075b 0x1e3e0d388b28ebf)))))) (q (q (q (q (q (w 0x219402b83171bc1 0x209c1e280bb0702 0x22cc453858b012e 0x1e3e459878f0cee) (w 0x147c25080df0195 0x15c409e84d509ba 0x1664157801f082a 0x12145f582c70596)) (q (w 0x84c38687971742 0x2e8c37c86fb12f2 0x17fc18b8239108e 0x22843f880bb049a) (w 0x15c19d8203096a 0xabe1c08864803f 0xb6c44e8a1b003e 0x25c413878f0406))) (q (q (w 0x7e1fb858b1166 0x1e3e0778a4f108d 0x2f443cdca390175 0x1dd41c0896d10ca) (w 0x13dc459878f098a 0x22a425180cf104e 0x7c0f388a703ee 0x25a00fc8b3034e)) (q (w 0x11d445344c5819e 0x227c26288270002 0x162c4598449003e 0x13cc20288c0803f) (w 0x12cc13284b10d02 0x209c2228c2f1152 0x312262c06d0892 0x22723c7c89f0742)))) (q (q (q (w 0xf541f5836d0676 0x154c24a84408f4f 0x1dec3ac84e308c2 0x14d428d87950f3a) (w 0x106c25184c10a66 0x126432587608a37 0x554230895b035e 0x1a8c363896d09c6)) (q (w 0x1dbc3bc87750ef6 0x3bc42381e10a36 0x15c67c80f301ca 0x4c425188a10fe2) (w 0x25dc456851b8836 0x156c27b838110ca 0x5ec45181e7114e 0x192e3c781f71152))) (q (q (w 0x192c157cc2f055d 0x22a40bd88a30f1e 0xb94432464b83ee 0x14d428347618702) (w 0x13044ad80f301ca 0x128c4b387971ba6 0x1c8c325476f8836 0x1d84456801f0ede)) (q (w 0x229c27b878f0fe2 0x22a40bd88a303ce 0xabc3c7464b83ee 0x146a157c64b00da) (w 0x13f43f8876f0e46 0x22b41c08865003e 0x1b43c782af0f86 0x7c45642af8c96))))) (q (q (q (q (w 0xe044328c2f0f86 0x7e325878f00da 0x1b444bc87a70899 0x197c7ba451b8262) (w 0x1e9c44e87230676 0x60422683d507d6 0x211c28d815302aa 0x60602b813109fa)) (q (w 0x60412881e1040d 0x229c1c08865003e 0x192c036878f055e 0x13142e08558803f) (w 0x50c32d838110ca 0x7fc00280bd0cfa 0x994340846f0c96 0x7e3c7801f1152))) (q (q (w 0x2f600f8383104d 0x16e430b8c751c2d 0x6064bc87a10b76 0x1b6451852100d9) (w 0xabe00f80cf104d 0x80c0da868d093d 0x1c9c2288f18836b 0x49c30b837106ce)) (q (w 0x994279867d1b52 0x112422284f91152 0x185c2dd436784f2 0xf543bf867f0de6) (w 0x22a421c8d151cc2 0xd9c4a1855304ca 0x1b422481b5114e 0x9e405e889f1c16)))) (q (q (q (w 0x7c413838510ca 0x1d8c3d941b5855e 0x7ec00284950c7e 0x19f46d483050c2e) (w 0x17cc22f43678d02 0x185c31f8639092e 0xf7c1ee867f065e 0x11be3438d1507aa)) (q (w 0x185c33f83d51c05 0x203423784570c7e 0x1be439d87b30532 0x99445484390302) (w 0x22cc34383670aa6 0x21947058279036a 0x22843f882af070a 0x209c03680bd113e))) (q (q (w 0x1f0c04b406d803e 0x7c413806d019e 0x1b619f84c0803f 0x1d4c3cb8cb9067d) (w 0x13fc20d8ce108c2 0x32e4036409780ae 0x13fc20d89670f2e 0x2f600f88b480db)) (q (w 0x2ea0dac6f90531 0x2f445842af9daa 0x6bc0d58952867f 0x125e1be882a88df) (w 0x2ea262c05f1045 0x31f431d425984b2 0xc3c30e87691e92 0x31b42c8813d167e)))))))) (q (q (q (q (q (w 0x15e4094803b0bf6 0xee13c85b30b62 0x146e41a8001122d 0x13a230ec5870021) (w 0x441c464b8d5a 0x1d866818a8e8d1b 0x337a2b7c56f0175 0x180c683476384ce)) (q (w 0x4c43658f248ed3 0x185616286148d97 0x21f23c7c5bf11c5 0x251a3d3c93f0bb6) (w 0xfc418686f504de 0x9dc340867d1b52 0x2dac38a89790ab6 0x176c1bd80bd0cb6))) (q (q (w 0x20cc16d86ff070e 0x14a43a482c085b7 0x3c0c1da83430a4e 0x128c04988348583) (w 0x14cc32d84f70eda 0x20cc16d82c1017a 0x26c08b42c19042 0x208c2848f54822f)) (q (w 0x19bc3a887dd063e 0xb6e3f0882d0bf6 0x99e13385cf1579 0x2d2a131c2630175) (w 0x9e430686fb12b2 0x80c6aa84468a53 0x20cc2bb84150c76 0x164c3b3826f08a6)))) (q (q (q (w 0x1d5c3068b1b08b6 0xbf438d869f12da 0x1f0c41788390bfe 0x8d418b85290e66) (w 0xebc41483811046 0xf1405d83c1104e 0x329423942fd88c6 0x209c1e382431042)) (q (w 0x20bc41989e50cee 0x79c0fb883502f6 0x69c3cd81a705fa 0x111e0dc86ac875f) (w 0xe040ea85291045 0xf1405d82fd03ce 0x20e423183c1104e 0xa4441142fd875e))) (q (q (w 0xf4416085cd0bb6 0xbf4415884108c6 0x20e2160c34f058a 0x5fc65282c10c7a) (w 0xb8c22042c1896a 0x1a0433e830503ba 0x20841248a5f04ee 0xbf442084490582)) (q (w 0xc1418687c28583 0xebe4d58d3a85c7 0xb8c41c845b0f3e 0x7dc1328e850cfa) (w 0xb0642082c1106a 0x170430c89e109e5 0x19f47aa85e30b7a 0x7dc1328e850126))))) (q (q (q (q (w 0x1d12171c8271082 0x261c260853314aa 0x11cc3cf879d0e26 0xdec411823917a2) (w 0xb8c41a84a309f2 0xc6c41c841b0bfe 0x209c22482fd1056 0x10e43e642e38582)) (q (w 0x72472643c189f2 0x99474284b309e6 0xf5c1e0883503ee 0x20a40ea84450676) (w 0x118c1bd83b51046 0x1124160882705c6 0x12d417e882b1082 0x177c68c88228393))) (q (q (w 0x1ccc564865b1072 0x7260e4882f02f6 0x20cc160c6131a65 0x34cc32d87bb0392) (w 0x7260e4883303ce 0x724171c6b70175 0x2ec1dc846285fb 0x31921dcc1c9076b)) (q (w 0x92629982491692 0x208465286e31309 0x19cc33b85ef079e 0x20a40e480bb0492) (w 0x20bc20d84f70772 0x7dc41a84a302f6 0xbf441c81e71066 0xbf623c80ba8493)))) (q (q (q (w 0xc140e041c98392 0x1a0433e8435010a 0x209c12481a704ee 0x70641e88410392) (w 0x352a0e4c3d90869 0xf2c05d4249862e 0xf0632784e08773 0x37c21e2c5ff0035)) (q (w 0x70441f43cb868a 0x5c0db86c887a3 0x6de3e9851c802f 0x135a229c09d114d) (w 0x220a0c2cd0282 0x1114279400984a2 0x11e65418ab288e7 0x343228ec3d711c5))) (q (w 0xa403245298f26 0x13740b18469016e 0x8b4128810f07d2 0x1967538a4e8053) (w 0x2ea004c0090175 0x6ec0cb42d785ae 0x6ee15b80ba832f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(1,2150098839976533167854894152990724),(2,122060287901856),(3,8412706206641659748499),(4,972894630051029036),(5,37782916774056632907096084),(6,940937193163728710173769506836),(7,2150185503940454809112566510559238),(8,10872832132),(10,8458527414477184657564158392639494),(11,421999318121693563766699696621811818209286),(12,103064173140964010407174150),(13,2190750321031769030761083421663260),(14,1612420065151197225),(15,140204444123188),(17,16711630906),(18,76775977073486750261493813),(19,1121523864859893862),(20,7859069668109134798998),(21,8117414157133615939717),(23,125357748953229),(24,983017481616946023962196983814),(27,1032479774832113872271294406662),(29,61151709076823316137538308929512218647),(32,7969961822626210275480),(33,8438113775672696861977305472507910),(34,999917878022512785),(35,1121522214451314790),(36,16040583271),(38,1333090231465050120),(44,9740205143287027277828),(45,9335174023511216128064),(46,7969700589106730508421),(47,140192094945305),(48,1148556447806980121),(49,900803498022609028),(50,1144053406526316572),(51,900812294652502148),(54,69288544831580892699687180014222254086),(55,11068393247788337758237),(56,7464639826296054035629911291691032),(57,11400416625067064328217),(58,56825417187140972093513861),(62,465518653890705178656339263620),(64,1657395038864793647),(66,122060556402833),(67,1062975420436652134),(68,1031441426146566246),(69,1823983139865886726),(70,7969961830873688113301),(71,7084364962158684577836),(73,16712007895),(74,11678236816),(75,20771236185315939186819436293623324678),(76,4058747622507420131364),(78,14228562004),(80,2693463350283608498201),(81,1785010520489097245937727684419590),(82,421999318507146011408559947161235359842308),(84,97021019953563445360050217),(86,4722929483404561260564),(87,99135717629535929439035400),(90,563005483121025065),(92,93095110232458807612948508),(93,1409068),(94,16711581748),(97,1703885825068828578299368362262532),(98,105565197238297),(99,495452590638014505),(101,124824616366432827151122451),(102,117657945956501),(103,16711884953),(106,14362566807),(109,1004407183126257834),(110,1945614419430506532),(113,37782178872765186451062813),(117,7708107968794144530410048858595334),(120,1711438235534327853),(126,2072812),(127,9408681745840482754707),(129,959372284820365376),(130,210471871530302691900901326873),(137,4237453321762716889917495718296604071910490116),(139,6287906010876460477520558977957892),(143,6641571046246063448210),(144,38690238368600705240268832),(145,16712007893),(146,13209017296733722157097),(149,84628054391807927929430024),(151,1396172512890789910),(155,10256772556582583205911),(157,86871620378770),(158,19948973277232295430979588),(159,117658348617879),(160,77077249239200163920273556),(162,1441222253865197613),(163,15168061595),(164,76171514163677233965932569),(165,136904567332966),(166,20804182023),(168,46524764862987405681015556848033628166),(171,6936791021115491459205),(172,10805764245),(174,8458705704442456910734556513714235),(180,66497856896837970941870227),(181,68627115124944209421714900572740681747),(182,10330573032681254363144),(184,32642952709671524061315084),(188,99517144956952),(189,16711885001),(192,1860126840749342758),(193,9187509990133503271060),(194,693274532771876569179268227080),(195,1523770),(196,1062975417483559014),(198,1148557006153941095),(199,63144577098891860802585477897967943684),(200,1391672765245423664),(201,2324550989006577524742),(202,119697676243873786583597085),(203,170430678081567),(204,4612077878328374550553),(209,1783450743219552262),(211,2072797),(216,1121522215524966502),(218,1855509437507485704),(219,8458527414477184571988617841582086),(221,102816082649132),(222,140202229801141),(224,16979787800),(225,10805829785),(226,1396149972701143081),(228,120960776331424),(229,14564368585),(234,1121522215525089382),(238,11678261405),(240,12953329821),(242,10805829789),(243,16711885013),(244,15385147566807594008612),(245,12953436321),(248,10805813401),(250,10805813393),(251,16711885015),(252,1841997538375368710),(253,11678261401),(254,12953329817),(255,12953329809),(256,217710416461890),(257,16980353237),(258,4722929492203472855085),(259,140202498261152),(264,21270183501173806243136788480865271814),(265,124825317383253220443627555),(269,139652205051969),(270,12544348967910376710169),(272,1148522371202113708),(273,19948788832309556472315908),(276,1148536666665304214),(278,14564368537),(280,4612140932570844340265),(291,139102516584605),(292,13577380159482451304489),(294,1139505274261504064),(296,14832803997),(298,37782732347140043436269593),(299,563006582632701993),(300,125905424130092),(303,8560320698775009304709),(305,125906229436460),(306,17114587351),(307,8449626709787826757734),(308,1026915284316102803),(309,10920972451124988944420),(310,1148554254622400552),(313,11400551756148582719513),(315,2089183),(318,70375656923183),(319,15385161086952324571177),(320,761200156045508710),(321,96218610196582),(322,96218475946086),(323,38690238368600706716966985),(324,95668787273831),(326,1826975),(328,463906499304202281),(329,1121514519010812056),(335,1396172513696243753),(341,2072685),(342,16711983305),(343,8707894651363544571948),(349,6267482471272442496309275490680838),(352,139103523479597),(358,17114587295),(359,14967038111),(360,8707894643664815759462),(361,1751925545827958790),(362,2089338278756387937152903298621446),(363,6936768498718703976492),(364,1427417850672911681211428115825245742927421465),(365,41375304612015694313612412060629704728),(368,4722929488352766287920),(369,16980418604),(370,9187509920855679639577),(371,16980123829),(372,576529478558588973),(374,14027399313),(378,14832836817),(380,97318054715495),(381,959366238043398301),(382,16980025388),(383,9408857408767146664038),(384,8338788606713825362083),(385,31131795435154886860505108),(389,8412580083309285474341),(390,16040444007),(396,1076465876877131937),(398,89464237222583958740738065),(402,14564270233),(403,14564384969),(405,12483272827),(406,14564384921),(407,1765436344710070278),(411,983017480915911197966488092676),(412,396363501016621075),(414,136904567333065),(415,1474612),(422,14564384981),(426,1810645),(427,224307486228546),(431,4462664967282649281553711116886164),(435,631416523388215113078920314921),(455,1810589),(456,1414164371814563866),(459,1414184712981143578),(462,118761551708308),(464,140199074471961),(470,106115557187628),(471,238051045842989),(474,16980074540),(476,139100905971756),(480,302086991736597595949030228018),(482,250083837388624974780282773532),(485,1031427680908894356),(488,10201563160),(492,1827031),(493,792376530542399082087926087711),(499,7708107968794513469805570184945670),(500,120960776274080),(506,576529478558588964),(508,122060287508573),(515,9372067485269080154145),(523,1148539960971944082),(526,70617833691928500123793714037500542980),(530,32039633615105215064195076),(531,562166743030464524734323716443822037712900),(538,122060556402848),(541,842268798367260816),(542,179227241021511),(543,64080152552305135123341353),(544,122060556337312),(545,14362935495),(546,13423403111),(547,477433792404406295),(550,2089150),(553,14227767348),(554,120960709206212),(556,139103052660764),(557,13134536690777708732461),(558,1139538814199070933),(559,216061149020226),(561,2072764),(565,37783433323425292645736516),(566,220459195531330),(567,103374594954741094484811807),(568,213862125764674),(569,8191327264457475932263),(570,1139547610224959688),(571,222658218786882),(572,11438129861809314086953),(573,14500744178934093463588),(574,3099417835540070924292),(575,32039338422149743168847878),(578,107605466447052119063502884),(579,1855551770315964457),(580,1333121018059104294),(581,767542773920580879481858818052),(582,19344510362924130330869766),(583,1121518367436062918),(584,19345137664821423367127046),(585,32039744327097051387052036),(587,1121501872478748696),(589,940937193163728707974544465940),(590,52174673558423494105301199908495392791),(594,1783494180170465346),(601,1148554808607260870),(605,16980025501),(606,84628054184644544429211665),(609,12544200349122673844244),(610,1148510274157289512),(613,19948788832312304915841028),(614,196819762864198),(615,61147084221961577663922672458893819910),(616,3501320452976240419227020895364778458119012358),(617,1333091330976694280),(626,32040260790891270690193414),(627,59485042149653742106282959810253078532),(629,13903864545800483934175238),(641,14610114065644726231046),(643,3726688201035088969732),(644,1072094763373906562398652964870),(645,1697249090063535636489),(646,139104060088493),(647,990910129817165926),(648,22065331362853739311546377),(649,8782600301559042559174714501341190),(650,32039338422143145293692932),(653,963886878691082305),(654,139650862145595),(655,6287710403050372086551845613469700),(660,7121298991499581833373),(661,140200551866512),(670,1121517267924459716),(671,32039338422151393174601734),(672,217710617993282),(673,19646852498292229881921542),(675,59152694523985560365895729910858776582),(676,1062977070777532518),(677,31133566480214698714398726),(678,15369674953),(679,9408686257138100986026),(682,23488880670),(683,1764780104669363909871083326701574),(684,1148536666665304216),(685,16711884999),(686,463906499304169508),(687,4612172457768638652436),(688,3800322045599096840228),(689,2048741273713005832193074975154182),(690,732891635790322096520294506519),(691,9408708775686597681322),(692,4612149924927296127017),(693,1333090231464960005),(694,11843372704655360098340),(695,8707894637618642337836),(696,2150123604822501335320604474130436),(697,9335079440773759541448),(698,16980074677),(705,15369789542),(707,15235047526),(708,41875002483513201614377615823303934085),(710,139102516682933),(711,3726625148993387438105),(715,13134568224770857787428),(717,1144003376331301013),(718,8338730052221281853479),(719,117112149655684),(720,122060287942816),(721,66497819976327676002730131),(722,139652809531420),(723,17047134377),(725,139103523536941),(727,4722758331775314034713),(728,1333088032240377873),(729,10920927377740957687813),(730,1144051208040226940),(731,544758907139085297784979890212),(735,139654688415784),(736,131407277514854),(737,8560307172579944472678),(738,139102516633781),(739,1044959371652808806),(740,995398884292706367),(741,1071980969417031782),(742,136904835899494),(744,128108473950310),(745,136904835670118),(746,136904835407974),(747,13577380167727379226665),(750,6936791021115491426437),(752,16712007881),(753,1049464070926041191),(754,1117020814115668071),(756,64380908375745644525223960),(758,37782916814591226429120548),(760,842272647731773461),(764,911234489611508778457467584558),(770,2028404381750012643538557139468292),(773,1441220604597878829),(774,1333094629780037670),(777,15906668589),(778,16913375277),(781,9372067502857978159177),(782,124804368728166),(783,1648378493627318318),(784,140203772993638),(785,9408695264887715545191),(786,1540282755513507859),(787,15384967403578830790681),(788,6936818032816577216652),(790,139102516355219),(793,1338799979950018800216235059494916),(794,119989614136321549866778630),(795,140202498261145),(802,1148557007697191065),(805,6936846554034361970566570487037974),(818,3800484182882263572502),(819,119311038619792),(821,990910678767501457),(826,8449455562006669197458),(834,999917878022185105),(836,2028404381750012634529708617285636),(837,49183078907405711406854031606158688262),(838,1026904284635766849),(839,983017482207241834321506705414),(840,139104060137516),(841,140202162692294),(842,14430150806),(843,1116981778298609748),(844,4612149944718908203067),(845,990910679707435160),(846,11400650846886330859556),(847,3481897),(848,93394242494713510052266004),(849,3547417),(850,38690238400111059023429654),(853,982954919705807997295122317321),(855,6896281737245131670415812564598804),(856,25942680000359466078481550488527759928556655788036),(857,136902687793254),(858,487340843709928162987241472909180957605908),(860,126033542186047456325828627),(861,10330573032681254363156),(862,127242468005662085500534803),(863,1148546012983910502),(864,139100771164261),(865,1715938534814793778),(866,1945622115810689074),(867,3481929),(869,465523227389857548075788935195620968407046),(870,3252503),(871,13134568224770857803817),(874,3449113),(876,8781668110262699606118),(877,1711438235534573669),(878,111230473590450124854140973),(879,14124386225480493300498724078311587846),(882,169328347684889),(883,3514653),(884,391859898503299079),(885,770025001708317894620448235540),(888,120960709206168),(889,3481959),(890,170428463489062),(891,10920936402532599889945),(894,3449129),(897,3547433),(898,122060086157465),(901,229251731398681),(902,3416365),(903,11806492703664705363991),(904,3481901),(905,3547437),(907,16980410413),(908,38690238463172448319062045),(911,13577380159480572280849),(912,846776247359135892),(914,3449143),(917,3547447),(918,3383611),(919,3416379),(921,16711753830),(923,9335079440773625299144),(924,36876037982434019693109270),(929,3547457),(931,207996898847158477818741964804),(932,125908175773859),(934,139102718173380),(935,84628017435269385861365768),(936,38690238400125902631862304),(938,1396151621968453654),(939,3481969),(940,3514697),(941,6003843326518430612886709919227927),(942,120960709206164),(943,7121298999196162334761),(944,4722929483404561260580),(945,1117018613817434277),(946,3514711),(947,13134568224770857803821),(948,38690238463154855931650084),(949,102762089264516543759458309),(951,8458074320261191875940989834305542),(952,170435509919766),(953,3449173),(955,139101174472748),(957,3383639),(960,109412279795844),(963,10920688689159931633669),(964,12550824068),(965,9187509990133234810982),(966,76471679385074708387373106),(967,139654687359016),(969,106114751766686),(971,3416421),(972,3449189),(976,3383655),(978,3449191),(979,9298280537558256222248),(983,1026909785281298532),(984,66498890031626628634001540),(988,117110136389781),(991,1860053722890649650),(993,136904567357542),(995,864780198695960640),(996,136350314676356),(997,729666712316706840),(1001,3416445),(1002,3800322045598559969312),(1007,8375812720143709413478),(1009,170428463489046),(1011,8412471988114417819676),(1013,7969961829224621981798),(1015,990909029164671124),(1017,1031441426146426982),(1018,76473745600617078876274752),(1022,1391663967743156249),(1023,102262970523693),(1024,8117540287063797285021),(1028,10994736881380318601255),(1030,1333105624627855377),(1032,108312969625746),(1033,115460667629670),(1037,1612345296145473577),(1039,2548021),(1053,140203706032315),(1069,4722929492203472855076),(1084,136903627710566),(1096,881516071277998931781018525716),(1111,59156649995001017620999704524785786916),(1116,119997251088368065889673222),(1123,1441222253865050129),(1124,1121526064956604518),(1125,47283362398233),(1143,564565343267803087557919940633),(1152,8560307172579944448102),(1166,391847255998701593),(1172,4612149924927296151593),(1177,136903493492838),(1185,17114579047),(1186,75264081834669508272357478),(1187,1031433177661751398),(1191,8191327264457543041126),(1194,196819494387759),(1195,1121524407165583400),(1196,3416373),(1197,1603350193599430724),(1198,1711438235534458939),(1199,3449141),(1202,105565935583377),(1203,3416405),(1204,170434436251698),(1205,20669964308),(1206,3481957),(1207,11400574281844173340708),(1209,14647012050793696116740),(1212,3383607),(1213,1144051209919316070),(1214,1026913082406707240),(1215,15168135315),(1217,136903694819430),(1218,169328750534676),(1219,3514709),(1220,3121461),(1222,169331569106985),(1223,9408686257138100396095),(1224,1387164214124494893),(1225,1387137825644060713),(1228,136903694557286),(1230,125908175700070),(1232,3726634162791054221332),(1233,64683287197444554772152345),(1234,217899511581506993818880385046),(1236,999917878962200774),(1237,3547445),(1238,1612349146651181097),(1239,1657439569220304944),(1240,15168348338),(1241,267425576998862690459324809241),(1242,4706086072897495897051788842696806),(1243,11806492703663296061465),(1245,124259109585043),(1247,4722929492202869096496),(1248,15385147562956887007273),(1249,1873567818092773408),(1251,16040419431),(1254,16980287676),(1258,37782916814591226429079572),(1260,125908175700131),(1261,1044961020786016419),(1262,117109935071334),(1263,250090487513794652300986621972),(1264,105013562237074),(1265,12147957800),(1267,37782658411531216999448588),(1269,11342651456),(1270,11342651444),(1271,4722821382170298720301),(1272,139103590326445),(1273,14020088513050138288157),(1275,14020102025498287841309),(1276,12544177830023884120084),(1277,139103590424749),(1278,120960776315028),(1279,140202632290491),(1283,316950433490412276672071237644),(1284,38690238328066110912897049),(1285,1873567820978716720),(1288,454917442998018084),(1289,30528992813381748808515604),(1296,14020088492706287280157),(1299,1441187618846277664),(1300,139102516633773),(1301,138555109154881),(1303,16979435613),(1305,9335097462319832539309),(1309,107606942186586264648130580),(1310,614076294861681139665842929812),(1315,8707705475438841536675),(1321,1022438076189417620),(1327,139102986395805),(1328,881516070650809631075870474260),(1330,102815948365981),(1337,1414197357566189594),(1338,8707908163813708046537),(1340,855787295844180131),(1341,1117018063993380901),(1342,196266382737444),(1343,553998284067610660),(1350,1603340847884836900),(1351,169328750534692),(1352,8449581680390569140357),(1357,139102516707476),(1365,4722929492201056985136),(1366,881488572200419183259267137589),(1367,563009331411771440),(1368,68723839295533),(1376,3514649),(1377,102761941677051505598177305),(1379,84627943648301887787311124),(1380,136904567357641),(1385,13134568224771998818340),(1386,13134568225872584286281),(1388,463899901898891305),(1390,3800322045598761295880),(1391,8449455562006669402260),(1392,38688024520593040350642184),(1393,60449279695584556868681744),(1396,13208332681419566948390),(1397,9372067513856114532461),(1398,1396163717401821209),(1402,11363649259700249575429),(1403,1387164214124421140),(1405,20669964324),(1408,1121518367436087494),(1415,139103120826522),(1416,170427859386390),(1417,215423631687444204203330945044),(1418,26598323611591230288461832),(1419,3984960646211441074212),(1421,10920927384338698674184),(1422,842272647731773588),(1426,14020102025498287956060),(1427,27808540860944495759736852),(1430,136903694819497),(1432,118761685827734),(1435,1711438235534450789),(1437,10330573011789795188744),(1438,10330573045874991202312),(1440,66497856896837421186056339),(1443,12617969311019002544150),(1445,169328347815977),(1446,1026913077574344741),(1447,4612172462718655569956),(1449,12544200349122673451028),(1451,16020112000496532172603412),(1453,9408708775136103604384),(1457,1396172513494868009),(1461,169330495365149),(1463,8412471985915394564120),(1465,15237560102869279588402),(1469,13135468948546837192740),(1470,8449410519962276364451),(1472,140203706007647),(1473,99135643847065983007637512),(1476,1540282755446382617),(1477,93394242494713510253731860),(1478,1612349146651205673),(1481,34088417411092),(1488,170428262113321),(1489,10920927381589718278152),(1495,1333090231465041928),(1497,139654688317504),(1499,990910679572963476),(1501,10920801279150615986201),(1503,3984960646211441106985),(1504,13134568225872583958569),(1509,9298280537558256238664),(1510,11806492703664705478697),(1512,13134536690777708666921),(1513,2251510887994791519974630409420804),(1521,3984960646211776675881),(1523,105564391800885),(1525,90673421170501635002310673),(1529,10920801280799883427865),(1531,16980344941),(1533,881516070392483148200272928788),(1534,136904567349449),(1541,1657456063102681136),(1552,534854479687616651637969551493),(1559,463918595274252313),(1560,1261056275853246471),(1562,1121515617112473664),(1563,1603406818917769252),(1566,94905178111042243969392659),(1567,10920801290145732263961),(1568,17113669695),(1569,38688024543115987095158816),(1571,195720251220004),(1572,1387155418434150425),(1574,7221379648655221950065982755250196),(1577,98967322034241),(1581,1531272257522393108),(1588,1333091880732508165),(1590,1603340847750127651),(1592,26598212877079744010682376),(1593,105564659392553),(1596,84628054184644544429195281),(1597,10920675176161690656776),(1599,7464243679437673132342718285201424),(1601,122060555853971),(1602,170428261982233),(1604,10920927381589449711621),(1606,1603336998922854436),(1623,11806492703663296028689),(1628,126034243333491479996997637),(1629,250085953230210760012963512345),(1634,31133086873885327973728278),(1635,1603340848153272388),(1636,84628054148616846921859080),(1638,14020102025496744124445),(1640,1603340297994346537),(1641,38690238368600704434978861),(1644,255046176864330879080394727460),(1645,15168086163),(1647,136351590015108),(1652,292766414929051668),(1657,1116992224732946578),(1660,217903139613466025860607934472),(1664,13134644785966536302633),(1671,250090486259217870514773196808),(1672,16980082845),(1676,56631627194409),(1684,4501446951832549498916),(1689,16980476117),(1694,3984960646212581957673),(1695,382840056743927830),(1702,136904567234713),(1704,13134568225872584024105),(1706,990910679707459780),(1708,14315015690164528848900),(1710,7969961829224420671637),(1712,1603389776487817314),(1719,208915800236139),(1721,38690238400130850635554852),(1725,13134644787066249322537),(1726,4612140911130032021512),(1731,1603350193733672996),(1734,1603350193599184932),(1736,954868685662224433),(1738,1333122118912909348),(1747,11363649242107862163476),(1748,17114579007),(1750,309521886043736399437541646361),(1751,302086991515232160715303698454),(1758,1117009816449163413),(1759,13577380159482920968209),(1767,36875853451942888619786265),(1768,76774906955189633609343124),(1769,12544240881519320178708),(1771,3800484181232996130836),(1772,564558692994865780672390742057),(1773,7010605019008093888666),(1777,1042421682784182024677563334681),(1778,119988322805682997972582406),(1779,316950433490317721422740561940),(1782,37782658519623655907237908),(1786,8449599694786998206597),(1789,139102986395821),(1793,1441220604597878825),(1794,37782658434051964116738073),(1795,1396163717401845785),(1798,8781668110263303856294),(1799,138555109965933),(1802,3800308531501344301092),(1804,139650862686333),(1806,13134644785965663854597),(1808,1860043275114029097),(1810,8412670144302153113621),(1812,463926290513543213),(1813,56631627259949),(1815,3984960646211776692265),(1818,170426852646931),(1820,3210026235240055545881),(1822,10920927384338228887560),(1825,1396172513494769686),(1826,1031427131153162388),(1836,1711438235534204957),(1838,1711438235534270541),(1840,12618036868861838139465),(1842,391859900986597401),(1844,102762421292397422382063641),(1845,1117014211944939548),(1851,15827702745755375796232),(1854,990910679573217413),(1857,16980353052),(1860,105564390989849),(1863,139102516519069),(1865,1026941675816788168),(1867,92363339243545),(1870,4612149944717901447209),(1871,139103590260893),(1874,16979959965),(1877,1144051210186719272),(1878,623990696393527666154492207129),(1888,136904835653801),(1891,1657456061760274480),(1892,1139536064547561672),(1893,1116981778567078037),(1895,175930450911279),(1897,17114710231),(1899,842272647731814548),(1900,9297888682611179692156),(1901,1116992224263086229),(1902,12544457061998149673033),(1907,7379400247656378327068),(1916,1878071421747036219),(1921,139103590375597),(1923,24482445096286304323436550),(1925,1117018613817319570),(1927,38688762466928728410947613),(1931,8191327264457341788313),(1945,1117009817724272789),(1946,11068816619138860818468),(1947,1523763),(1949,7221275663808132390701008557531177),(1951,1116992225001382034),(1956,10920801280799883444249),(1957,5030582332148796657468059751227538),(1958,195720318328899),(1961,169330495365145),(1971,169330495365139),(1973,61147084221944954860115995012903403526),(1977,11806776465076047421481),(1986,11806492703663296061457),(1995,279252315901468694),(2007,31132238197543403268579353),(2011,1387155418031357981),(2012,1387155418031431685),(2014,84630747607461879957626900)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2442044 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xade067849f0009 0x168a2dec0e90dbd 0x99421a416982d2 0xae0bb802a8b47) (w 0x2ea2e7c6670881 0x25e45884619948e 0x1f4c089463d8e2a 0x193e0728b3a8227)) (q (w 0xc244b9816d0345 0x2ebc11b8e43062a 0x15c37b85651e92 0x14463d416d84f2) (w 0xc2619387ea846f 0xf4a18ac9f10175 0xef405d43d3858a 0xf261e480ba877b))) (q (q (w 0x2ea1dbc3b70175 0x98405d43c38786 0x93e12780ba84c3 0x2ea1d8c3b10175) (w 0xb7c05d45658c1e 0xb7616e80ba85bf 0xaf215fc2c5057d 0xb1403f42bd858a)) (q (w 0xca619480ba80ff 0x2ea1e7c3cf0175 0x1ec05d42b98572 0xad615a80ba80f7) (w 0x2ea03bc0770175 0x1f405d407980f2 0x183e1628aac80fb 0x2ea333cb1d0175)))) (q (q (q (w 0x1e4c05d46ad96b6 0x1b261628c728d6f 0x2ea36fca330175 0x29e405d46e393f6) (w 0x1bfe6e880ba8def 0x2ea17dc2fb0175 0x391405d474595be 0x1e4e53280ba8edb)) (q (w 0x2ea3cdce9f0175 0x3cfc05d47bb9d1e 0x1f067a580ba8f7b 0x2ea3e2cf030175) (w 0x3a9405d415782ae 0x16262c480ba8f9b 0xc2a3e7ca3d0175 0x1c8405d430b858a))) (q (q (w 0x9a616282688e43 0x8823edcddb0175 0x37ec05d4221858a 0x1fb61628d908fd7) (w 0x2ea2eec5dd0175 0x17c405d47f19452 0x3fe07f80ba8be3 0x2ea203c4070175)) (q (w 0xb1412647f79dae 0xb1628680ba849b 0x135a05dc5290175 0x1436128811b03ce) (w 0x12b426e881106c9 0x94408d82fb0caa 0xbee0f383c90a1a 0x1f0c3a284450081))))) (q (q (q (q (w 0x386416c450d86fa 0x14a61dc89cc85b3 0x25042bc82d9129a 0xddc2248ac90e66) (w 0xdec43f88f5080e 0xbec43084b51082 0x2ecc1be821b03ce 0x53c24c822285b3)) (q (w 0x1d5c2f882990c82 0x89c11f86d50dfa 0x2b8439f8741030e 0x38642fd89b71556) (w 0x17c602b88f5063e 0x24bc0c3808d0ccd 0x178c6178add04c6 0x241c02b821b088a))) (q (q (w 0x186a046c84110fe 0x2343e189410be2 0x218416c8907063e 0x21040f382fb0cb6) (w 0x2ecc203821b10fe 0x2361bd837d06ee 0x446b8dad1095 0xbee34688da85b3)) (q (w 0x170c4b6857712b5 0xdec2608cd90eea 0x61a203c41b044e 0xc7c3438aab02d2) (w 0x14cc29c88210bf6 0x20d441784a3080e 0x7dc0bd855b0cb2 0x20fc1bd882309ee)))) (q (q (q (w 0x20d20b4c36306fa 0xf7c769840108de 0x18e428884570c2e 0x1edc14a829b0c82) (w 0x25e43bd87430e06 0x2b4c3ca879f0f32 0x1a1c58b8983105e 0x3040b485fb063e)) (q (w 0x98412782fb0f96 0x20ac046822704c6 0xdec411882d06ee 0x380a060c37d107e) (w 0x1f741f487430b92 0x26fc33781cf092a 0x23c410853905b6 0x2aac0c383430cce))) (q (q (w 0x20ac2fd831f0d0e 0xdf41bd882306ee 0x5a6060837d107e 0x208470185390151) (w 0x1db4311808f07aa 0x95c34381870686 0x2340b488390f86 0xdec41183771056)) (q (w 0x121a054c37d107e 0xd0c311818107aa 0x10e413c8257030e 0xddc415808d03aa) (w 0x20bc41f837b1046 0x23c333416986fa 0x2aac29c81871042 0x17ec18f8687050e)))))) (q (q (q (q (q (w 0x20d4417816905f6 0x30405481f702f6 0xddc4158823107e 0x2a625a837d06f6) (w 0x126424684cb09a5 0x2e240aa8461035e 0x1d4c07780e501e6 0x33e43be86d30df6)) (q (w 0x425181310ede 0x30620d805709fe 0x331c29a864f0a29 0x1b465c8ac118da) (w 0x13fc37d87010f2e 0x102072c41b00ae 0x10dc5c140418d7e 0x12c43ce84b30eb2))) (q (q (w 0x55c11387c715a6 0x234047872106ca 0x3ef400240f386ee 0x25c03684950da6) (w 0x3cc425853901de 0x24c13281f70082 0x15c2fd80c111ae 0x75446882fb09fe)) (q (w 0x12d41be808d0e66 0xdec43487f9119e 0x492020c3770002 0x263c0c340c184ca) (w 0x16cc01d851f06e2 0x1ecc71a87970b62 0x1e8c3d0872b0e06 0x3ce13c80c10f56)))) (q (q (q (w 0x12cc27980d3082d 0xdf4564850d088a 0x34e0fb808d04ca 0x1e5c3d9803b06dd) (w 0x1e84198872b0e06 0x30407987ab0f46 0xdf404680d305f6 0x21a40208279119e)) (q (w 0xee1bd83770002 0xcc41a1832b0e71 0x3ce4b3804281a7 0x89c6c387970085) (w 0x874425808f06ca 0x2b2417d80d301e6 0x4c461788d102f6 0x10401d88d70946))) (q (q (w 0x233c3fc88e110d2 0xddc04680a90002 0x2e3201dc37d06f6 0x25e43d083711882) (w 0x235a020c13104f2 0x1063d080410182 0x20e2021c2610b3d 0x25e43e98aed0db6)) (q (w 0x1a1c701873b0e7a 0x361c0988838811f 0x1bec4bc87971c86 0x6f2054cd950df2) (w 0xec04e80c183ce 0xb8201dc2fd011a 0x75417d8687063e 0x131404e8001107e))))) (q (q (q (q (w 0x131441f856906f6 0x41eb833b06f6 0x61c1dc8377013a 0x2341be803b0762) (w 0x2bc02b886881a7 0x98c464837b0d8e 0x379c46d87750c5e 0x23442f785fb043a)) (q (w 0x7dc0bd82d911ae 0xee4470865f09ee 0x212c07783b1030e 0x125c04e803b0792) (w 0x8a2057c37701a6 0x30bc63888d7024e 0x111446884ff00ae 0x1043e840f384f2))) (q (q (w 0x2b2446d85fb0cda 0x106c235404181e6 0x75446888db09fe 0x21a419d80410e66) (w 0x14e407780af06f6 0x125c470884b0cbe 0xddc046809d01a6 0xec40c383c90772)) (q (w 0x35840ae403b8076 0x1f4c3cb85790bf6 0x234060803a8083 0x23618f81208077) (w 0x2be42789a31041 0x10e390804306c9 0x306130824f0b3d 0x34e08e82611841)))) (q (q (q (w 0x3ce3f7804309b5 0x246a08ec42309cd 0x95c490412185f6 0x12d412687ba824b) (w 0x55e282855882ab 0x375c01f823d05a9 0x128c2b1415d81ea 0x16f4539416989fa)) (q (w 0x2d1c0dc86af01f2 0x1cb43bd89871cc2 0x16042bf87150e3a 0x10e46948a8f0826) (w 0x14aa0d7c4f90946 0x65c3408da9022e 0x25e43bd8e610aa6 0x449041178666))) (q (q (w 0x9e443541b9907e 0x93609a8754837b 0x369a127c0f50aad 0x1dd44d5896d0b2e) (w 0x98612186090ef2 0x1934324896f1b4d 0x3d412182611cd2 0x3d4a130c6090836)) (q (w 0x30bc483427384e6 0x169426e42d590fe 0x1d1216cc0df01da 0x3d4a16dc3470212) (w 0x38409542e18ffa 0xbee2a982e08257 0xcae11c860903d1 0x306060836309b1))))))) (q (q (q (q (q (q (w 0x1e4c7658b410f81 0x212c1d0886086e3 0x10061c283811042 0x215406f84fd1a1d) (w 0x107c22a84dd0446 0x101e02b884d082a 0x26a46ae852509ad 0x2b6220bc5050952)) (q (w 0x36c20483ad0ebe 0xfac4ff883b138e 0x2e206dc4011086 0x111437d815712b2) (w 0x208422489a31e92 0xccc200884304f2 0x214c12788548173 0x20843f2833d17fa))) (q (q (w 0x102413280ae8813 0x10de1fb84011086 0x1e3471785fb10bd 0x1a02235c4011086) (w 0x10142358859086e 0xe1c06d80230666 0x11ae4308401069e 0x31c458a812d0919)) (q (w 0xc3c19080f509fe 0x2c0402b80b910a6 0x10dc42780af088a 0x9e441087e50812) (w 0xfdc19984011086 0x2e474e88588173 0x8c19984011086 0x2e40c6885e8173)))) (q (q (q (w 0xd3c1c380db08d6 0x55a05cc8610802 0x216419e80af088a 0xec20088431a32) (w 0xddc425800110a6 0x218441080b9003e 0x11c10f878a803f 0x9c48085c30b8e)) (q (w 0x10040ea85cd0b06 0x1aec35740af803e 0x2e2462384a309f6 0x261c4b688551c0e) (w 0x21e44bc877b1582 0x213c38a871d0e36 0x3d43f3858f15ee 0x44258377017a))) (q (q (w 0x216400f8821109a 0x2e62008843015e 0x1b3c1908355080d 0x1a7c4b68e3d1636) (w 0x217c2fd898d0e36 0x15c42c847503ce 0x10044218933109e 0x2e442980af017a)) (q (w 0x137206dc821003e 0x55e4e6845906c2 0x79c0ab89c110bd 0x1bec3cb8599082a) (w 0x17fc11c884b17e6 0x36c01d8377062e 0x2e44298933109e 0x2bc42c801f1042))))) (q (q (q (q (w 0x217a00fc4011086 0x212c2008843016a 0x2e618281fa815f 0x218406786710c6d) (w 0x36e07e8463003e 0x1cac01b801712d5 0x1eac3d186f90e2a 0x3b9c30b85bb0302)) (q (w 0x36a413288550cfe 0x1574494822b07aa 0x21643e18ac904f2 0x33c06d885f015e) (w 0x1004421884d0fca 0x21841be80bd0286 0x2be00f83831096 0x36e02b864f02d9))) (q (q (w 0x2c920abc66116e5 0x1f4c3cb8d010c12 0x35bc018820082db 0x1ada018cf671cba) (w 0x7ac34086ad059a 0x6362b381bb07d6 0x1744100c6150a91 0x12ac4ce421f84ba)) (q (w 0x25ac13c8016859b 0xc3e1a289d8802f 0x174a057c0af10b9 0x241c00f80231f5e) (w 0x186c2e282470cb6 0xec2d3887f0cc6 0x279a00fc1e70286 0x175c345847d0902)))) (q (q (q (w 0x100c4db8c3f0f0e 0x1bec3da8caf1c06 0x253470c827f0e7a 0xfdc000821b003e) (w 0x8e40a18317103a 0x252c2d3887f0076 0x25ea00fc94b1766 0x105c497844305aa)) (q (w 0x169c0a584450286 0x1ee41b189da8047 0x8c2ec81830852 0x7c4a08bb30436) (w 0x210200fc94b0286 0x7e4a5801f06fa 0x2ba011c1e1015d 0x14cc337414b8976))) (q (q (w 0x86e3cd80ae8307 0x1be18b823500dd 0x27520dbc959036d 0x241a123c53901f2) (w 0x7c45a85b50142 0x10066f28a8e86c3 0x1da2018c7d30061 0x124a203c3350cbe)) (q (w 0x10643d087bf099a 0x257432f86990fa2 0x102621c85790bf6 0x16d220bc251015d) (w 0xf7c26744378cc6 0x7260d381c888d7 0x22d2237c77708c5 0x252a23ac01f12d6)))))) (q (q (q (q (q (w 0x17ec24d44818f1e 0x12046268906890f 0x252c243894d086e 0x238c00f88b501ea) (w 0x8f42df44818002 0x10dc4a685fb048e 0x261c24084ff120e 0x1c6c4af896d0fae)) (q (w 0x3d44a584750e3a 0x4471801f116a 0x238c1c0894a886f 0xd8437144758002) (w 0x32240c94b129a 0x13fc7a48b8b0c62 0x2d4c4978bfd120e 0x261c34f87d704f2))) (q (q (w 0x1c7438d895f03aa 0x21fc24085391ea6 0x252c21b894108ea 0x7c45a80f5096a) (w 0x11ca21bc00111c6 0x24bc1678bfd03ee 0x183409381310176 0x388413c812f07aa)) (q (w 0x252c00f88b503aa 0x2ee43f897903c2 0x5ec49782fb0869 0x2754483853310f2) (w 0x17ec6bd823d17f6 0x12d443f80bb1282 0x238c0f0894b01ea 0x1c5421b80af0002)))) (q (q (q (w 0x25b434f871d130e 0x7c45a8f530e36 0x44a588e30702 0x2ec032894c8177) (w 0x10dc057800111c6 0x3aac71785d280cb 0x7c45a89070666 0x21fa05dc94b0bf6)) (q (w 0x20741c287330a96 0x21044a5801f116a 0x3aa0f0c90700ca 0x250217dcb6b1312) (w 0x33c48381e11592 0x78603288411296 0x1e4c2cd838f0dfd 0x14743018437919a))) (q (q (w 0x150c78383fd0c82 0x2bc0f883f7103a 0x1cf476787b51082 0x147421b44738d0e) (w 0xfdc20183ff0636 0x6ac3f1443783e2 0x1c8c21b847307be 0x7c45a88410e7a)) (q (w 0x21fa21bc0af0d0e 0x23d440e8037070a 0x11ce4a5801f116a 0xbec0e983df1e1d) (w 0x11cc39e84371d9e 0x210447a881d0d0e 0xbee00f88b500ca 0x238a1e1c3c3015d))))) (q (q (q (q (w 0x21044a582fb0706 0x15c453942fb80ca 0x1b043e688cd015e 0x2b4c5e8804f0bfa) (w 0x1cb434f896d1636 0x1c5438d857d0af6 0x8f44c68a1114fe 0x22d447a881d0836)) (q (w 0xa7a027c31f003e 0x2bc4668b6b103e 0x6c4148879b0f8a 0x238c25a801f116a) (w 0x252c1c2887f0706 0x10dc0278940886f 0xe0c1c288e310fe 0x21040f082fb129a))) (q (q (w 0x241a027c94b00ca 0xccc30d8e2f1266 0x34cc2f7801f116a 0x3b22032c94d1296) (w 0x2504032887f0bbe 0x252c0f3865b129a 0x1594148887e80cb 0x22d403285db0f86)) (q (w 0x196c4a68d33003e 0x21fa032c94b03ce 0x1ddc057884106c2 0x238c0aa83830702) (w 0x252c4a689cd00ca 0x88c3a7892e80cb 0x105420f82d91aaa 0x1a7c4b68e3d1b1a)))) (q (q (q (w 0x1c6c29983211582 0x263434e8d7d0e3a 0x250402b85fb047a 0x23d449987c3120e) (w 0x7c45a894b03ce 0x1c8c38580ae82ab 0x49c3ae8b1104a2 0x24bc25484f11aba)) (q (w 0x252c0f382d5088a 0x786420801f116a 0x112419e80bb1281 0x21040aa827903c2) (w 0x248c0f3865b00ca 0x2ee145894b009e 0x68c3ee89ab1171 0x6dc39e8f8501d6))) (q (q (w 0x23341ef8009015e 0x9f414882571252 0xe0c4718e19004a 0x19447a881d0176) (w 0x79c32d801f116a 0x264a5804f1246 0x9607681d91625 0x20042cf81190b11)) (q (w 0x9405782510f26 0x9141198409119a 0x24bc174885b0262 0x21044718e191282) (w 0xa9414982a30542 0xe042ed8aeb0baa 0x2443f8eab070a 0x79c199881d0cb6)))))))) (q (q (q (q (q (q (q (w 0x248c03286631296 0x2600f88b5009e 0x396407583df07cd 0x7e39f87d71d9e) (w 0x196a012c5030805 0x2ba027c1e708ba 0x7c40574065821e 0x46668880ae8177)) (q (w 0x55611e8a7d17a1 0x208a0f0c4770e11 0x88e43d800106fa 0x204a150c30f0021) (w 0x131400442a3868a 0xdf4152c37710d2 0x46e08d80ae85ab 0x21da0c6c18d0011))) (q (q (w 0x270a16cc87d1b0e 0x24fc48d831f006e 0x2342174c80f11da 0x1d217dc8db0cca) (w 0x1d6295839b073e 0x1d41b0c44d0011 0x1d608581f10012 0x221cdc2770011)) (q (w 0x1d4008439f8d02 0x2c9a03ac34b0692 0x3d427d84a30016 0x564ac80148017) (w 0x27dc23686ef00e1 0x1ed43018d6f1cba 0x1cf41fe8403035a 0x1a1c3f0882d002a)))) (q (q (q (w 0x2ac415940718636 0xb2c164822f0bd6 0x180c0418dbf013e 0x5439e84030f6a) (w 0x1c1c38986870636 0x20b43f08f67066e 0x1c43ee89ab1f72 0xacc04081a28567)) (q (w 0x100c0d687b50c06 0x1a1c00a873d07fa 0x1f847b383370636 0x1f744d58fb9105a) (w 0x21c2038c83f00e2 0x164a040c8690002 0x4fa159c57b0bee 0x4fe0df81590eba))) (q (q (w 0x56607780ed114d 0x6fe29a86070cd9 0xe4c0f0c1e10561 0x7c41c783708563) (w 0x23c428480af076e 0x7c41b84337902a 0x257c3474349876e 0xd24057801f032a)) (q (w 0xcdc3ee866f0a66 0x1a1c199881511e2 0x9b4331858b1c1e 0x65646f8009016a) (w 0x257410885130fb9 0xb2a136c33307ae 0x120c388847f013e 0xf7c1ee8c430cba))))) (q (q (q (q (w 0x334c3b48d730e36 0x90c57d89ef0636 0x1841368187032a 0x243438e0f016a) (w 0x2054478858b11be 0x20e2030c3330cc6 0x6560ea8833048e 0xaba19bc1b911c1)) (q (w 0x1a4c00442af885a 0xdc61c780ae8697 0x36f4068835d023d 0x2df43e440d18432) (w 0x2ba08fccdf1e16 0xf8400141a5834a 0xe19d83970732 0x1bdc08f83010511))) (q (q (w 0x3b6c08085850572 0xd0c1d886670bba 0x1f2180c26306f2 0x47c17c82890122) (w 0xc544a4407d84c6 0x1f415483930cbe 0xde408681110202 0x1c8c39783d70676)) (q (w 0x278c1808187053e 0x179203ec37511be 0x24636f8565055e 0x337c04882571291) (w 0xde403e87450ca6 0x237c4f18301030e 0x28844a4407d86ea 0x1f41e483b9015e)))) (q (q (q (w 0x61c14f87230fa6 0xdd446f89e30602 0x1a1c77c873c80fb 0x2bc4a485391c06) (w 0x3b6a048c3c90772 0xec433382dd0572 0x444218410184c6 0x1f42b785830b5a)) (q (w 0xb0a088c263096a 0xb7c17b81110796 0x98c168810105ba 0xf5c04884b500fa) (w 0x278c1688101030e 0x98c25a837511be 0xae41d4409180fa 0xec433381471db6))) (q (q (w 0x1a1c55581870686 0x2442f785651292 0x278c03e8583063e 0x1f6131837511be) (w 0x2464a48e0f155d 0x278c080c31f058a 0xdd446f818700fa 0xb74058852a8223)) (q (w 0x2c615c86f70c32 0x14e408fc349015d 0x3b6c33341478a66 0x2c600481110162) (w 0x51c2fd856d1c05 0x278c113837511be 0x162088c07d127a 0x1a9c14d8e1d15a6)))))) (q (q (q (q (q (w 0x2ac16986fd0f32 0xf7c1ee801f011a 0x44434385fb137e 0x20544788143063e) (w 0x89c03e893d13c6 0x243de80ff015e 0x25240a3837511be 0x242055c0b10d22)) (q (w 0x4040c34091863e 0xdd446f89e30156 0x2440c340ab80fa 0x278c05583b10772) (w 0x24603e837511be 0xbf4048807d0c21 0x12ac116839c80fb 0x247c055c1150123))) (q (q (w 0x2edc021407d80fa 0x1cf41fe404389ae 0x237a058c31304fe 0xc7c1e241019556) (w 0x45641d80088223 0x1cec1ff854307f9 0x1b0c33441478d0e 0xd3c0ac835884c7)) (q (w 0x16542fe842482b3 0x23e439985791aa2 0x25b46448c3f188e 0x2bc0ac871b0d3e) (w 0x8f405a89210f9a 0xec05e84c5063e 0x239c0a1891f0742 0x61a0acc91b0012)))) (q (q (q (w 0x21c2144c3d7076a 0x2484157c43f070a 0x246c144803b017a 0x564419891f07ee) (w 0x2c6c09985108513 0x1a7c3f1824d0dea 0x263438a871b12f2 0x245c1998871063e)) (q (w 0x244738ed3070a 0x564419891b0573 0xa2448f803b017a 0x20cc157891a8513) (w 0xfdc01d80bd02b2 0x26bc1f442af923e 0x1c6c0fd81a70eae 0x178c18f898d0c42))) (q (q (w 0x33c32d838510e2 0xb1630b891b0012 0x24841558449123e 0x5644198289055e) (w 0xa2648f803b017a 0x260c438823d0ab9 0xa2447c8521070a 0x2f40ac88331236)) (q (w 0x153a0acc91f0076 0xe1441942898376 0x114c21f88710742 0x247c00483f71242) (w 0xf5415c42ab9236 0x5642ff82c50cfe 0x1ccc47c800908a6 0xabe48d891f0556))))) (q (q (q (q (w 0x6c22c8a5f030d 0x20cc02f80a1015e 0x114c39988f9055e 0x1fb400488e70556) (w 0x246c48f85ff07ee 0x38ac48d401b82b2 0x6e22981590036 0x6c4092829105c5)) (q (w 0x114c00d838510e2 0x1cac0db8016824b 0x1eac3d186f90e2a 0x185c21c85bb0302) (w 0x8ac132867f122e 0x24a42ae836707aa 0x239c40189210d0e 0x23e4067814308a6))) (q (q (w 0x6c413c831f1a9a 0x2400d838510e2 0x5c14887c4802f 0x6c44388125030e) (w 0x5e229801b070a 0xfdc1d0809d070d 0x5e00480171066 0x2ba00dc3b3015d)) (q (w 0x39c3194125876e 0xaae00b891e82b3 0x342157c3d706d5 0x34610c84b50d2e) (w 0x3de07b80e70a29 0x25220e2c3dd0389 0x7b4314421983ce 0x7b63c98ed900f2)))) (q (q (q (w 0x14ac144843b0fb5 0x7b60f680750012 0x70215cce1510f5 0x1072162c2ab0002) (w 0x1a7c18f8c3f1912 0xd3c62942d1995e 0x704004805f0516 0xb763dd80ae85a7)) (q (w 0xb8e30b8b810011 0xbde00083550555 0x2402f828b1d2d 0xbe62cf865680bf) (w 0xd4c4c980f90435 0x86e02780170666 0xa443e2829f030d 0x1c544bc804f0362))) (q (q (w 0x128c35a421b8436 0x398427c8439049a 0x8a46d4896885fb 0x261c17e887304ca) (w 0x1c744bc877b0f42 0x2bc07c8b6b0e2a 0x5c06786450666 0x86c435886d088a)) (q (w 0x13c0d88d4d070a 0x13e02f81c10012 0x36ba018c9590061 0x10e42bb83c1088e) (w 0x18042f981890b52 0x197c1eb82110bde 0x20bc343882d0fc2 0x38c0388259055a))))))) (q (q (q (q (q (q (w 0x20fc04988350946 0xccc0f38017009e 0x17c2ed865b09ee 0x86e13b89428363) (w 0xbfc4a281dd0055 0x20a41db821b0b06 0x38c057838f0362 0x5c03884a304b2)) (q (w 0x20d427b81e70666 0x20fc2ed80930cb6 0x17c00482ad009e 0x2f4a015c3f717ce) (w 0x95c0c341b185de 0x78610581e083bb 0x1d8443985330b45 0x1fa432f8009035e))) (q (q (w 0x51c387836c835f 0x1cc439687250e76 0x7c40d781e10726 0x84405786010be6) (w 0x2ac41eb871904fa 0x21ac3f4886d0d0e 0x33c02f865f03ba 0x26b20d7c333030e)) (q (w 0x6a41cb83910362 0x289c6f286ed03be 0x1bcc39d8f6716d6 0x25e402a89590e5e) (w 0x8ec11587230e4e 0x15841eb829f15ba 0x241443e831f0522 0x5c0d7881911e6)))) (q (q (q (w 0xa202ac18700be 0x1c1408782510282 0xd54103402983e2 0xe1406787c300aa) (w 0x13c0158009055a 0x43c0af8090821f 0xe1415687c300aa 0x156027802b019e)) (q (w 0x21cc104820d15d1 0x8407386930d12 0x1e945b583530556 0x1fa4435801f12be) (w 0x352010c3330d0e 0x66c02e830d1da6 0xa24085807b0a56 0x1d407f80110c46))) (q (q (w 0x2bc0f883b70f26 0x1543e184450042 0x196c2c5804f0f4e 0xe14156886d019e) (w 0x3b4a010c02b0012 0x4c08b8873061a 0x3fc00880170512 0xedc3c9802900ea)) (q (w 0x1c544af801f015e 0x1543e1802106a2 0xab443687e910d6 0x162c02787a70d0e) (w 0xe1419980cf0cb6 0x182a010c02b0012 0x1d5c39f801f08d6 0xd44621871b12be))))) (q (q (q (q (w 0xc6c199868700be 0x54505405d8c06 0xa41f48017092a 0x33c1c281f1071e) (w 0x180c18d86870012 0x39c089873c80f7 0x2dac1a983fd0556 0x7c110895f07aa)) (q (w 0x90403d80af07a6 0x8418d860300ba 0x21ac3f486870666 0x162c1a783f70f4e) (w 0x196c3e18385009e 0x154004802b019e 0xa642278ae28043 0x180413c827d0b76))) (q (q (w 0x19fc30b86390c7e 0x231c20183d5035a 0x1e8c37d87b51c06 0xc7c00481b70e7a) (w 0x6040da405d8d0e 0xf601f8039007a 0x185c27084570c7d 0x1d9433f88e90532)) (q (w 0x154c13286f90f66 0xd9c0c087a907aa 0x23940de85b91252 0xc7c20784110826) (w 0x1cf4701403f8d0e 0x5c311803107aa 0x2bc1db802900ea 0x1a1c148803f00ba)))) (q (q (q (w 0x33c18f803d070a 0xedc0f640298012 0x8401480af0522 0xab406787c300aa) (w 0x24b2018c04f0056 0x1c544bc811708f2 0x5c2ae8b6b0476 0x5e19988f30012)) (q (w 0xfe0e2824d0345 0x68c0ac83df07f5 0xfc39386f31036 0xccc18f83531172) (w 0x20346ca8c690456 0x60437c87150e76 0x5c349892d0872 0x23cc48282790062))) (q (q (w 0x13c18f803d0052 0xac06787c3088a 0x840048055055a 0x1a84206801e802f) (w 0x3e43438b6b12be 0x2ac430240218a72 0x180424e4029855e 0xf5c32f895d06da)) (q (w 0x1cb44bc83330d0e 0x2bec4af87d70e2a 0xf7c04f84ea8057 0xc6c30582cb1886) (w 0x1c6c388833300be 0x2bec4af873f1d9e 0x32453940318d0e 0x25e4396802906da)))))) (q (q (q (q (q (w 0xa632f83d70666 0x6ac398872506d9 0x1cec0a383ff07b6 0x17c1eb865f0052) (w 0x25aa014c3330d0e 0x256400a836d0186 0x182c39d873d12f2 0xccc343805f045e)) (q (w 0x160c04486d8807b 0x13e15588d4807f 0x1f202ac0b3093d 0xdec152405d8076) (w 0x1ee2cf87b080eb 0x1a1203ec4ff0ed5 0x160c133409f864a 0x30e1a082128167))) (q (q (w 0x19d2003c4ad000d 0xdec0ea40c98caa 0x3fe2c7815c81cf 0xaba085c40d0849) (w 0x13ec00c410f8676 0x44e27d8dac8033 0xd7a08bc0010a95 0xec3e74141976e)) (q (w 0x566000824e828f 0x1dba046c6870119 0xec1c6415d89f2 0x66e00086ea8303) (w 0x1aba0a8cc3102a1 0x1a1c00f41a998b6 0x29611e80a4803f 0x2206dc4ff01b5)))) (q (q (q (w 0xfac00441ab8cf6 0x6c63108008835f 0x220dac3ed0011 0xfcc00441bd87de) (w 0x7761f88008838b 0x220efc6830011 0x19f400441e18cfe 0x5ce0b980ae8013)) (q (w 0x2ba0bac175015d 0x5dc057416f82de 0x43608680ae82ef 0x2ba083c107015d) (w 0xf1c05741ed877e 0x81e1e680ae83e3 0x2ba104c3bb015d 0x7bc057420b8aa2))) (q (q (w 0x7ce0f980ae83df 0x2ba03cc079015d 0x7d405741e383c6 0x7960f280ae83eb) (w 0x2ba106c3cf015d 0x67c05742138792 0x6760ce80ae833f 0x5f2057c1a1015d)) (q (w 0x79404a417d82fe 0x235a0bfc435010a 0x6862a983d91cc2 0x125c46787f901b5) (w 0x1c0c351879512f2 0x236c2ff8ad50f3e 0xdf403a88d10076 0x13b406b89e081b7))))) (q (q (q (q (w 0xf640fb84f3073e 0x35c17288d681af 0x123a06bc49706fa 0x35c468421b87b2) (w 0xe7a06bc0db088a 0x21a2024c0090092 0x236a06bc0d706f6 0x2b2443480db9a32)) (q (w 0x35c0bd803b06f6 0x88639988d081af 0xc2c2ff89b3092d 0xec1bd88690d92) (w 0x88606b822111b6 0x88406b84b501cd 0x235c0fb869a81af 0x2b0c4fc85330942))) (q (q (w 0x25ac38e89870992 0x35c44f80f50286 0x11c20a88d109fe 0x251c04984428443) (w 0x8862ed8221053a 0x1ccc11083851055 0x196c1398c348443 0x176c06b889f0442)) (q (w 0xab446883851056 0xf542a9839e8443 0x8be2ef85e08453 0x235c0fb8ad51331) (w 0x8bc46887f902d2 0x88446d89eb1056 0x86a11dc0d7113e 0x39a425080931d82)))) (q (q (q (w 0x235c11d879d130e 0x236c4f5882b02d2 0x35c44f87f90442 0x1502049c22f11a2) (w 0x15e419c8a130c6a 0x233c0fb80931332 0x1fe40b488d70666 0x27ac41580f509fe)) (q (w 0x236c11788d10836 0x24e06b889f0442 0x4f43f186bb02a1 0x24c06b80c482d3) (w 0x3e43158b56818b 0x118c10680c71c5e 0xccc11e8d1904f2 0x2b4c51784c68443))) (q (q (w 0x284c4c3896d0c92 0x263407c871d0e36 0x106c0aa8463041a 0xccc110873311a2) (w 0x21a406b889f047a 0x29f456941558126 0x23842fd823d11a2 0x35c44f86b30666)) (q (w 0x20ac049886902aa 0x64c5f14221818a 0x1fe45478dd905f6 0x26ac2fd823d0b16) (w 0x227c1108d7b0f3e 0x2384049886901ae 0x2bd4052419382aa 0x112444f87f90666))))))))) (q (q (q (q (q (q (q (q (w 0x25e44d587030326 0x8846bd87950f3e 0x35c44f815511c2 0x296062809310d2) (w 0x752062c52f0749 0x29446d8093096a 0x316062865682ab 0x64e05282ad11b5)) (q (w 0x13fc02b8cc9158d 0x8be0fb8b308443 0x16ea11dc61703bd 0x235c21c8e6105c6) (w 0x4bc1ea8127045e 0x1c8c3d1877d16c6 0x111446880d7113e 0x554049886904f2))) (q (q (w 0x58c06f84c2845f 0xadc21a80b70a66 0x124205bc0cf000a 0x203440d81a30802) (w 0x1cac38186f316c6 0x2dc0d087830efe 0x259c4ac88cf0ff2 0x4d40998127045e)) (q (w 0x2ec13c8439198a 0x21a40aa8c2f1056 0x13e425180e30126 0x35c44f833311a2) (w 0x235c257821a8127 0x5540c984450126 0x185c0f0409391c2 0x35c02d8092816f)))) (q (q (q (w 0x13a049c0a511b6 0x16da052c0930a9a 0x24c02785450956 0x15e4049804f03ce) (w 0x145c59640d7847a 0x38c3fa8ec881c7 0x13c0f38093009e 0x55674481358126)) (q (w 0x55441585191d91 0x21a406b89330b16 0x35e049804f026a 0xd3c06b805b11b5) (w 0x17342c189b480b7 0x234446b8443185e 0x13c3fa833d0a0a 0x125c09a88690126))) (q (q (w 0x13a06bc05b067e 0x13720aac09303ce 0x13f40a980df0406 0x235a0a9c0570262) (w 0x10540aa81530ae6 0x1c043cb8ac10b32 0x13c2248bf30df6 0xc2c36484970126)) (q (w 0x236c2ff813510d2 0x16c19f803b01ae 0x23445df893282a7 0x35c46d85ff02a6) (w 0x16c19f803b0d92 0x4d44348093009e 0x35e20a874c80b7 0x2cf209ac5330655))))) (q (q (q (q (w 0x235c06f815389fa 0x105409a8d5509ba 0x1c043cb8ac10b32 0xc2c02b8ba30df6) (w 0x24cc3e188d111b6 0x125c0aa8093009e 0xa2c02d88e10c06 0x86a0c9c03b0d92)) (q (w 0x13c61788d70952 0x111446884970126 0x64c06d8193014a 0xdf403a40a58076) (w 0x105c26e40a5814a 0xd544fe40db80ca 0x1261cd80488327 0x5540498193009d))) (q (q (w 0x86e11e85ec8343 0x8be02481550f85 0x93e11e8a7d0d9d 0x27f2117c22f0865) (w 0x24c027822f0066 0x24c027835502aa 0xcc02489328067 0x13a019c093009e)) (q (w 0x8be02480931266 0x275411e899910d1 0x37c052889f02aa 0x236c02d88e10bf6) (w 0x13c0d08103008e 0x94601980490126 0x4c44b5826f0c79 0xe142ea882b0b8e)))) (q (q (q (w 0x37c02480a5113e 0x235c26a86510342 0x9442998d550886 0xcc0aa8093009e) (w 0x2941c38257845e 0x13a4225862484cb 0x10d427285530266 0x31b4623826502be)) (q (w 0x1c6c3bd896d0d9e 0x21a411e83590e2a 0x355425088d704ae 0x17ec128853309aa) (w 0x37c081804711b6 0xcc11788d10342 0x554052889f0092 0x24c027805b11c2))) (q (q (w 0x1e405740338ff2 0x16e01988de808f 0x24e221852709dd 0x2960de81b50129) (w 0x22057c243169d 0x1e645bd410387b2 0x1f743eb89ab02ab 0x5564af81548343)) (q (w 0x1ee20dac02f0349 0x105c021422f8dee 0x1fda128c11b0426 0x82433b422f845e) (w 0x95e0da80da8413 0x64a0ddc1bb0745 0x4ac28f426583ce 0xcfa095c6a30e56)))))) (q (q (q (q (q (w 0x184c1dc426780be 0x1ee46fa86730cee 0x441fb8001009e 0x9ce1338345068e) (w 0xfdc0008219009d 0x4432a8e7d0ffe 0x40278345068e 0x9cc133834307ee)) (q (w 0x73c0ec81a48433 0xe3414588cb0b5e 0x446fa842b005e 0x13c3dc87ef0286) (w 0xd1c1a283f70002 0x9ce13382190076 0x7642d7834d1255 0x195473e82730426))) (q (q (w 0xfdc000804f0022 0x86401d8347068a 0x99c1a1818704ce 0x9de1dc867684e7) (w 0x9dc133803b1455 0xbdc10c827304ce 0x8be1d8822e8433 0x9ce196828d1e2d)) (q (w 0x5be092816f0749 0x9de086811b0241 0x5ba0ddc1dd0375 0xf5405b416f838a) (w 0xa2620b800684fb 0x8ba148c03b1279 0xdf449e422f87aa 0xa7e10c8839053b)))) (q (q (q (w 0x92e12d824b0f5d 0xa741fb82890241 0x82e105867684b7 0x24fa125c25b0495) (w 0x6c10388c51562 0x9dc148824b06ca 0x23a125c3f7053e 0x1d74493833b07ae)) (q (w 0x48413b865f082e 0x92c43b83f7053a 0x6ac2e986d8811f 0x77410a817f0152) (w 0x196c493881107aa 0x1d7426e8a530282 0xfdc090841703ce 0x9a4113893d10ee))) (q (q (w 0x23c0c3801b06ca 0xa741fb829f04ee 0x82a047c2910496 0x484047893f040e) (w 0x1a92047c3f7053a 0x1b7430b81e107aa 0x1d043ab893f0c06 0x4c40ec831b0806)) (q (w 0x61c1fb81210b8a 0xc6c14e88391c72 0x1102054c08f0522 0x60c1ec8495027e) (w 0x50630185d70d2a 0x1cdc09f84650881 0x1a541a583d90406 0x50449f81838952))))) (q (q (q (q (w 0x249c46585050cb6 0x1d043e987570152 0x4840ec84030e7a 0x23c1fb829d1072) (w 0x2a6148893d0636 0x23140c18e39124d 0x4842e2812303ce 0x1a1c1be893f1072)) (q (w 0x23c49e831b0152 0x236a047c3f70522 0x102a047c08f06ee 0x5bc35b809503e6) (w 0x2a60f683430376 0x105c07981cb0369 0xe7a090c11b04a2 0x50620586b7051a))) (q (q (w 0x24f20d5c1b103c1 0x645a9408f811e 0x3f4309846e8033 0x6d60d7839e81fb) (w 0xe7a105c39b0869 0x2942054215814a 0x94670685ca8497 0x41447f83030e65)) (q (w 0x21dc41c891b1c4a 0x41604788ad0666 0x7aa00cc0f50031 0x83408c425b8362) (w 0xe6c0af84348233 0x33c0afc2030122 0x236c02f8839127a 0x9de04788ad01fa)))) (q (q (q (w 0x289c0e781a70415 0x257c39f83b5118a 0xc7c13b82ab16d6 0x20e41c280cf10ee) (w 0x46404788ad00be 0x3f649e80fd11b6 0x9de21a81c302f9 0x1ada07ec71701f9)) (q (w 0x502144c40b051a 0x236c0118291835e 0xdc39e429d824a 0xe1443b429f9c06) (w 0x203c1ea829f054b 0x20e407e893f11da 0xab604788ad00be 0xf7c1ee8f070c7d))) (q (q (w 0xba401b829f0f6a 0x78430b82a5063e 0x23b440782ab055a 0x20e407e893f0d0e) (w 0xa7404788ad00be 0x9960328264806f 0xa7402f8839006e 0xde49e808f115a)) (q (w 0x253c21a809309e5 0x25e40fb83d916c6 0x34fc38a8927024e 0x20e443b8c4902b2) (w 0x22b440783830702 0x246c1ea8023011e 0x249c167839e8127 0xe0c35b883902b2))))))) (q (q (q (q (q (q (w 0x22b440780930816 0x246c1e18023011e 0x105c1768e928127 0x105c1f480a5053b) (w 0x231404981e70046 0x79c20b84350512 0x23141e180230126 0x1c54396849c8127)) (q (w 0x180407d898519d2 0xa7c01582110052 0x1a1c02f865f066a 0x203c155802987ae) (w 0x22b407e893f11da 0x14b40ce402b811e 0xfa432d8467005e 0x105c03280db086a))) (q (q (w 0x20e405d80cf0056 0x231404988db00be 0x24f404788ad006e 0x8b403282568057) (w 0x8b41054037882e 0x236a07dc4170127 0x3daa0cec93d0706 0xf4201814507be)) (q (w 0x54120873d0f6a 0x180c18d86870062 0x24fc01588ed101e 0x50c04788ad01fa) (w 0x3ea01ec19d1236 0x2d3401840fb83de 0x22b44078603070a 0xac07e893f011e)))) (q (q (q (w 0xf449e80fb11b6 0x2d3418b81048063 0xac04788ad10ee 0x22b402f88db0702) (w 0xf649e8839011e 0x2fcc56c893311fd 0x1c6c34f8b4d062e 0x23c45688771696)) (q (w 0xe0449e40fb927a 0x23c456805f11b6 0x20e4015803d01f6 0x3b3c012402b8062) (w 0x6dc4af873d1172 0x203c343831f003e 0x22b407e893f11da 0x236c43b802b011e))) (q (q (w 0x14e427f8a08804b 0x45412d82908063 0x1c7c0fc403d875a 0x2e84642861f0a7e) (w 0x48c2f1803d118a 0x1c8c47f80311236 0x21dc40781b70f6a 0x396422f87ad06ae)) (q (w 0x257c3eb8d6f11da 0x941c188390dca 0x24fc04788ad0056 0xf640da403181fa) (w 0x333449388c501f7 0x1f5c38e8987043a 0xac49f86e512be 0x41604788ad01fa))))) (q (q (q (q (w 0x49c0988695124d 0x246c097c933025e 0xe0c41c8031020a 0x24fc0db8723004a) (w 0x22b440788ed01fa 0xc643b802b011e 0x101c4628c0b0229 0xc45a68603062e)) (q (w 0x23b440781b70f6a 0x21dc01580fd127e 0xc604788ad004a 0x3426586310531) (w 0x88403e864f18f2 0xe0c41c805709fe 0x9443b88ed11fe 0x2b0407c85390062))) (q (q (w 0x1c6c34f871d130e 0x24fc5b5895f0fae 0x23c456802b01fa 0xc60228214801b) (w 0x20e400c892707b2 0x14e4006817b0706 0x24fc456802b101e 0x36047802501fa)) (q (w 0x49c0ef83d51f2d 0xd2c34a83d90b82 0x178c02b8153124e 0x2b04076887711fe) (w 0x22b401586e50e3a 0x1c544bc812f011e 0xe0c09188390dca 0x21dc015808f115a)))) (q (q (q (w 0x3448d4019804a 0x20e2006c93d0032 0x23c456805f070a 0x641c088da8033) (w 0x6c40fd400d801a 0x36006893c8033 0x141c31a84a504c5 0x13e414383390a6a)) (q (w 0x91420d85fb0946 0xae1b88434804b 0x216c012887307b2 0x17ec43587e910da) (w 0xccc05d800d016a 0xff413e8dbe804b 0x3b3c0d183230806 0x25e43a18757049a))) (q (q (w 0x63c3e887dd0fb2 0x17ec1998f670c6a 0x5aa022c2450466 0x145437080e90266) (w 0x93472e8d6f08da 0x1c544af89790fae 0xfd41198245008a 0x252022c3330946)) (q (w 0x27c047c305038a 0x21cc1ec8103073e 0x1fa41368867008a 0x50c05a85fb10d6) (w 0x1a1c067800d004a 0x960198265009e 0x9446f80b510f5 0xbcc2854025801a)))))) (q (q (q (q (q (w 0x122414d8639035a 0x1cf437d87b50806 0x1824343827f0162 0x21ec074c3130472) (w 0xcfc02e837d11be 0x960a1800d004a 0x10d40b183d901a9 0x3f6106867681ab)) (q (w 0x25403c83710349 0x6ec0b780df020b 0x26ac0c38359024a 0x93c3cf8331066a) (w 0x4be11e841b15a6 0x4120b1c1191209 0x61c19881bb02de 0xd64547835101be))) (q (q (w 0x3b744964105847a 0x10d402a83d9034a 0x19e44a480cf07d2 0x41438e898706e2) (w 0xcfc0b1812f0bde 0x82a082c0bb00ba 0x2524067812f86e2 0x3405d8105041a)) (q (w 0x18ec30b8250820b 0xfa421a849507b2 0x164c6a8857706e2 0xc940974163847a) (w 0x2522082c0bb020a 0x13c20b826501fa 0x21f207ec025020a 0x3f601280fd0232)))) (q (q (q (w 0x24140888209030d 0xebc3cf845b1e9a 0x19da082c3710bfe 0x52c4a44111840e) (w 0x82a097c33f06fa 0x52e19283710176 0x4120b1c5ff02c5 0x416006812f0296)) (q (w 0x8e41d785ff01b9 0x13c11680db082a 0x4bc00680fd020a 0x16aa06ec05b004a) (w 0x3f406e887d1d06 0x2d419f4025804a 0xcdc41e803b01bb 0x3f602d84b50002))) (q (q (w 0xcfc02f80b5107d 0x41602d800d0302 0x3a0c0e0811104cd 0x9402d81050223) (w 0x3400080e8820b 0x3a6074800c825f 0x1cf40c38f730745 0x44386865f042e)) (q (w 0x9a401682cb140e 0x8e40d2836500d2 0x86400686090626 0x1f643a182d0805b) (w 0x182411c895d0fba 0x1c3479a83a280d3 0x100c04a873d03ba 0xb40e781e503ea))))) (q (q (q (q (w 0x8e403481870036 0x105c00686090626 0x3a434382190236 0xcfc082812f009e) (w 0xb6006805b016a 0x1c0c5f98d951795 0x137420a85990f3e 0x17c19f85ff0236)) (q (w 0xf4420b81e70cb6 0x44401681b91292 0x8e4012805b0626 0xe32016c00d020a) (w 0x208c02f886505aa 0x960168869004a 0x40c21a80b9073d 0x29c2fc402d87b2))) (q (q (w 0x1aa43d680590106 0xb2034c47b00b3 0x29e1968083834e 0x277a05cc1a70869) (w 0xcfc495890301f2 0x69c5fb8ad281d3 0x201c08b873311f6 0x41611e892d1256)) (q (w 0x241cf83190869 0x24140d3839b0fd6 0x53408b89828223 0x8f47db871512f2) (w 0x4146e981110712 0x1c744c380f912da 0xcfc11e8fb70e36 0x44602d8025001a)))) (q (q (q (w 0x93c5f586ab0345 0x17fc199824d04ea 0x1c4438a89790002 0x1c744c380f91ba6) (w 0xc4c58d8039052a 0x8f47db871b0d3e 0x1c6c4b681050222 0xcfc006823d1f6e)) (q (w 0x3a201cc05b004a 0xe427b80cf064a 0x3eda01cc025001a 0x37401c40e9847a) (w 0xe602d804f001a 0xb2082c0dd0019 0x44632484c70a66 0x3e4196841b0b2a))) (q (q (w 0x25b411e871d130e 0x2412074c0e90e36 0xcfc19680e90106 0x253c32d82b88107) (w 0x1409c827308ca 0xf5418281fb012a 0x8f41968103073e 0xc7c1ec809f001a)) (q (w 0x94006833f0106 0x16c01c810500b6 0x2f4463f4039809e 0x1c4c3cc8295090a) (w 0x1f743eb86fb0f6a 0x3c40b681db03a6 0x8e429c8687011a 0x174041c6090626)))))))) (q (q (q (q (q (w 0x13c02d8025001a 0x1254002408d8072 0x2540d3866a813f 0x3a619281b103f6) (w 0xdf44a4871700b9 0x3f201cc08d0072 0x41e881c10106 0x94006804f0072)) (q (w 0x3cec163403980b6 0x1f5c38987990202 0x22c07587090fba 0x100c24481d305e2) (w 0x9fc39e86fb118e 0x23c440a82390162 0x1a1c19f837d00ba 0x20e18f80b50bf6))) (q (q (w 0x1554312845109d1 0x7e425381330f22 0x2c6c14a82750a22 0x32045c77b047a) (w 0x20e02d80250106 0xc74496824d0115 0x1ccc0ad89050d2a 0xccc18f894911e6)) (q (w 0x1c6c34f823d0aba 0x263438a8979029a 0x17bc06b824e8117 0x8b4048808b1a66) (w 0x20c006833f0666 0xe4055805b0072 0x37413383d08107 0xf5405b82488117)))) (q (q (q (w 0x60413f80b10f6a 0x3404186870116 0x378c39f408d80b6 0x8e469e83fb0e66) (w 0x2692048c5ff0626 0x26449940b189fa 0x24b409880b1120a 0x7841cf861707b2)) (q (w 0x8e42e2809107aa 0x60c47d40998626 0xf5c71c8cbb0122 0xc4c1e881d9001a) (w 0x1f5439981e70cb6 0x6040ec8099030e 0x34045808d07a2 0x16c01280390106))) (q (q (w 0x1f54287892a8123 0x80c2e281871c72 0x24418981d91292 0x22c04683d10302) (w 0xe40418025001a 0x14a44a4403980b6 0x14243ee40838076 0x21ac4be868713ee)) (q (w 0xb5405e800d0fd2 0x164408888728117 0x1c744c3841b1342 0x2364b5871b12da) (w 0xb423f824d10e5 0x47435881570a66 0x9ec2c882450842 0x2344ab8579151a))))) (q (q (q (q (w 0x289c31883230622 0xccc3f4886b1e1e 0x1b9c3d080cf0cb6 0x1cfc38d896d0e3a) (w 0x61c08783d712be 0x25ac38a8979076a 0x2f402f882301f2 0x724439402d85aa)) (q (w 0xb5405e89571342 0x28ea048c0cf0cb6 0x4dc0ab847f0a6e 0x15e44aa85030d9a) (w 0x73c0ed81d30122 0xed40c38ce9005a 0x1c6c3d0898712da 0x25ac19987150e3a))) (q (q (w 0x9407c808b10fa 0x208c00687e910d6 0x21a416a80bd00be 0x35bc07b402d8072) (w 0x8cc3ee896b1cb2 0x7c0aa850912be 0x1fa4435897d0d0e 0x57c43e408b801a)) (q (w 0x33c016804f0116 0xb5405e805f1046 0x21ec01c8869004a 0x1a1c102402d8072) (w 0x21ec30482d5017a 0x34016803910d2 0x38ac04689568117 0x2f406780f90cb6)))) (q (w 0x17fc434887b0446 0x940408823009e 0xb04016800d0072 0xe4016808b10fa) (w 0x8b43168276804b 0x23c1cf402d8406 0x18201cc3d90206 0x20602e833f070a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,5704785945),(1,3501383071578644317318093191937761021559619588),(2,122060287901856),(3,1026941675615199379),(4,1949918),(5,37782916774056083151298585),(6,1867876),(7,2150185503940454809112566510559238),(8,10872832132),(10,1032480683002303678082615451654),(11,136904566120501),(12,131402445299814),(13,103916399665180),(14,1612420065151197225),(15,15495828008157690699782),(16,4612068860133399306246),(17,12953329692),(18,15302394024),(19,1121523864859893862),(20,2535548814156424808843400788017158),(21,122060287508508),(22,76472749404363007955509277),(23,125357748953229),(24,122060287844545),(25,16711680064),(27,68916630931832553533022236),(28,14429937808),(29,16711589932),(30,106115422273580),(31,71939535839743625263366246),(32,126038486647600381009109051),(33,66498890031614534005981228),(34,174245343099693429831525219771351828758534),(35,66497856775236931906011164),(36,103),(38,1333090231465050120),(39,14228652116),(42,14027391117),(44,65139635987622110370324562193359642628),(45,1572928),(46,12147957804),(47,4362510361),(48,1116998269093584949),(49,900803498022609028),(50,117108257234972),(51,900812294652502148),(52,275402812115154554220129321079252352975721175105740804),(54,69288544831580892699687180014222254086),(55,11068393250537116868637),(56,76167934828761751721713688),(57,11400416625067064328217),(58,136901345607720),(59,79724056453164),(60,79724055724060),(61,8117540287061851127940),(62,12544200348022356516869),(63,79174300631085),(64,7084310916762522394668),(65,117110136078380),(66,122060556402833),(67,1062975420436652134),(68,1031441426146566246),(73,120960574554265),(74,11678236816),(75,20771236185315939186819436293623324678),(78,14228562004),(79,122060287508561),(80,2693463350283608498201),(81,1785010520489097245937727684419590),(82,12953575568),(83,16980304025),(84,7121298999197571579932),(85,14295670937),(86,4722929483404561260564),(87,4612172462718655569965),(89,1031434827734229094),(92,139103120851104),(93,10805780508),(94,16711581748),(96,7969952814327443791916),(97,15237465500885067309091),(98,1017917982008369330),(99,495452590638014505),(100,8449559148646590742674),(101,124824616366432827151122451),(102,117657945956501),(104,1117009817590079637),(105,65289853477492267045396524),(106,66498889792905609934438536),(109,972894630654976028),(113,136903493492905),(114,49350124912141035239219530874247913478),(115,1121522215525195878),(116,9335128972119497711718),(120,1711438235534327853),(121,66498779274588898083373100),(125,14429987003),(127,3800484189479333339161),(128,74960484942360792328003632),(131,117107988783132),(133,3911088087781398323204),(134,99516071190556),(137,37783433354947741056475161),(138,15973490875),(140,16978903068),(141,117110136283164),(143,9150575955292564324380),(144,68916630877785509712986140),(145,16712007893),(146,103916398542876),(149,4828231129331729319765740437316749296266182660),(154,15385579921717670027305),(157,86871620378770),(158,19948973277232295430979588),(159,990909026815639703),(160,869299194304921644),(162,1441222253865197613),(163,58035376132523314467995692),(164,76171514163677233965932569),(166,20804182023),(168,5679292585813892295045844341800980),(169,10330568534578782437384),(170,1896074823529308196),(171,15237492545575058890802),(172,26297272788852232125882374),(174,1032479775422504269218633162758),(177,500954799134845365816994464982845937229852),(180,28319716447404398912777223511268060222220205686788),(183,842270997523824668),(184,32642952709671524061315084),(185,102814740275228),(186,10403078172),(187,12550627356),(188,99517144956952),(189,16711885001),(190,837756402512576541),(191,999920078052245532),(194,693274532771876569179268227080),(195,1523770),(196,1062975417483559014),(198,869298094726357036),(200,1391672765245423664),(201,14497259668),(202,338956465402964194848493265789230556356632),(203,170430678081567),(204,4612077878328374550553),(205,93997192591334753989500948),(207,8117414157133414563868),(208,1715930838434488356),(210,8117414157133011845148),(211,2072797),(212,841831266753556112111304949780),(213,12752117862),(215,12953575611),(216,16040452198),(221,846779546229661740),(222,12953575583),(223,14020088513049668526157),(224,16979787800),(225,10805829785),(229,14564368585),(234,1121522215525089382),(238,12819325103),(241,106113677910044),(243,16711885013),(244,15385147566807594008612),(245,12953436321),(246,106115557138460),(248,139101174472732),(249,106113677795356),(250,10805714972),(251,16711885015),(253,11678261401),(254,12953329817),(255,12953329809),(256,9298203974168252039213),(260,139102986395676),(261,14765719712),(265,103915995889692),(268,12013019161),(269,4612172462718655569961),(271,9298190436981426405421),(276,778303),(278,14564368537),(279,7859155248047731499052),(280,4612140932570844340265),(283,10920675176161690722321),(285,14899724399),(291,37782916814587378138382365),(293,869298093987987600),(294,1396163717603147807),(295,3984951620870580092969),(298,37782732347140043436269593),(300,125905424130092),(303,8560320698775009304709),(304,37782658488106155097038873),(309,10920972451124988944420),(310,21270183501184686723114299280358309894),(320,761200156045508710),(321,96218610196582),(322,96218475946086),(326,1826975),(328,869298094726185004),(329,1121514519010812056),(334,8412688192243082862620),(336,1031439775536660612),(337,115460868956262),(344,427414925729758034899672418378553712017442),(345,1603340297994346532),(346,96218744381484),(349,6267482471272442496309275490680838),(350,95668988559405),(351,102266259726381),(352,139103523479597),(354,139102449238081),(358,125908377026662),(361,139098421993525),(363,6936768498718703976492),(364,107603696131628227092611108),(365,8449568155845845475372),(366,139102515462172),(367,8707709976288884260908),(368,423386199433322521),(371,16980123829),(374,14027399313),(378,14832836817),(380,1017930625720795268),(388,968389382095683686),(391,125908175724707),(402,14564270233),(403,14564384969),(404,106114751733804),(405,15385147562958698946601),(407,1765436344710070278),(412,396363501016621075),(415,1474612),(421,14430150854),(422,14564384981),(426,1810645),(432,190),(440,1810460),(461,223),(463,1818814),(470,106115557187628),(478,106115557138476),(481,106115556016156),(485,1031427680908894356),(488,10201563160),(492,1827031),(500,120960776274080),(508,122060287508573),(523,14832803868),(531,562166743030464524734323716443822037712900),(538,122060556402848),(542,179227241021511),(544,122060556337312),(545,14362935495),(546,13423403111),(554,120960709206212),(559,216061149020226),(561,2072764),(567,16980123692),(568,213862125764674),(571,222658218786882),(573,14500744178934093463588),(574,3099417835540070924292),(575,32039338422149743168847878),(580,1333121018059104294),(581,767542773920580879481858818052),(606,84628054184644544429211665),(613,19948788832312304915841028),(614,196819762864198),(616,3501320452976240419227020895364778458119012358),(626,32040260790891270690193414),(643,3726688201035088969732),(650,32039338422143145293692932),(653,963886878691082305),(655,6287710403050372086551845613469700),(670,1121517267924459716),(671,32039338422151393174601734),(675,59152694523985560365895729910858776582),(687,4612172457768638652436),(690,139104127590444),(693,1333090231464960005),(696,2150123604822501335320604474130436),(698,16980074677),(705,15369789542),(707,15235047526),(710,139102516682933),(711,3726625148993387438105),(718,8338730052221281853479),(719,117112149655684),(720,122060287942816),(727,4722758331775314034713),(736,131407277514854),(737,8560307172579944472678),(739,1044959371652808806),(742,136904835899494),(743,8191345279952812712080),(744,128108473950310),(745,136904835670118),(752,16712007881),(756,64380908375745644525223960),(775,881488572200130949032610013229),(778,16913375277),(782,124804368728166),(786,1540282755513507859),(787,15384967403578830790681),(805,6936846554034361970566570487037974),(842,14430150806),(847,3481897),(849,3547417),(850,38690238400111059023429654),(859,106114751643692),(860,126033542186047456325828627),(862,127242468005662085500534803),(866,1945622115810689074),(869,465523227389857548075788935195620968407046),(871,13134568224770857803817),(882,169328347684889),(883,3514653),(884,391859898503299079),(888,120960709206168),(890,170428463489062),(902,3416365),(904,3481901),(907,16980410413),(914,3449143),(918,3383611),(919,3416379),(924,36876037982434019693109270),(929,3547457),(930,8449455562006669197356),(931,207996898847158477818741964804),(932,125908175773859),(936,38690238400125902631862304),(939,3481969),(941,6003843326518430612886709919227927),(942,120960709206164),(945,1117018613817434277),(946,3514711),(947,13134568224770857803821),(952,170435509919766),(953,3449173),(957,3383639),(960,109412279795844),(964,12550824068),(972,3449189),(976,3383655),(978,3449191),(996,136350314676356),(1001,3416445),(1007,8375812720143709413478),(1015,990909029164671124),(1016,139102516633644),(1017,1031441426146426982),(1028,10994736881380318601255),(1069,4722929492203472855076),(1084,136903627710566),(1096,881516071277998931781018525716),(1111,59156649995001017620999704524785786916),(1124,1121526064956604518),(1125,47283362398233),(1143,564565343267803087557919940633),(1166,391847255998701593),(1177,136903493492838),(1187,1031433177661751398),(1195,1121524407165583400),(1196,3416373),(1197,1603350193599430724),(1199,3449141),(1202,105565935583377),(1205,20669964308),(1206,3481957),(1212,3383607),(1214,1026913082406707240),(1215,15168135315),(1219,3514709),(1222,169331569106985),(1224,1387164214124494893),(1228,136903694557286),(1230,125908175700070),(1232,3726634162791054221332),(1237,3547445),(1240,15168348338),(1245,124259109585043),(1251,16040419431),(1262,117109935071334),(1270,11342651444),(1273,14020088513050138288157),(1328,881516070650809631075870474260),(1338,8707908163813708046537),(1341,1117018063993380901),(1351,169328750534692),(1352,8449581680390569140357),(1357,139102516707476),(1368,68723839295533),(1376,3514649),(1398,1396163717401821209),(1403,1387164214124421140),(1405,20669964324),(1415,139103120826522),(1416,170427859386390),(1435,1711438235534450789),(1445,169328347815977),(1447,4612172462718655569956),(1451,16020112000496532172603412),(1461,169330495365149),(1463,8412471985915394564120),(1476,1540282755446382617),(1481,34088417411092),(1488,170428262113321),(1489,10920927381589718278152),(1499,990910679572963476),(1501,10920801279150615986201),(1504,13134568225872583958569),(1510,11806492703664705478697),(1529,10920801280799883427865),(1559,463918595274252313),(1563,1603406818917769252),(1566,94905178111042243969392659),(1571,195720251220004),(1572,1387155418434150425),(1590,1603340847750127651),(1592,26598212877079744010682376),(1601,122060555853971),(1602,170428261982233),(1604,10920927381589449711621),(1606,1603336998922854436),(1635,1603340848153272388),(1640,1603340297994346537),(1645,15168086163),(1647,136351590015108),(1657,1116992224732946578),(1676,56631627194409),(1695,382840056743927830),(1704,13134568225872584024105),(1708,14315015690164528848900),(1726,4612140911130032021512),(1731,1603350193733672996),(1734,1603350193599184932),(1767,36875853451942888619786265),(1782,37782658519623655907237908),(1786,8449599694786998206597),(1794,37782658434051964116738073),(1795,1396163717401845785),(1799,138555109965933),(1806,13134644785965663854597),(1812,463926290513543213),(1815,3984960646211776692265),(1822,10920927384338228887560),(1842,391859900986597401),(1845,1117014211944939548),(1851,15827702745755375796232),(1857,16980353052),(1878,623990696393527666154492207129),(1891,1657456061760274480),(1925,1117018613817319570),(1945,1117009817724272789),(1947,1523763),(1958,195720318328899),(1973,61147084221944954860115995012903403526),(1995,279252315901468694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2442044 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x20604083851291 0xe14030c0611291 0x5bc0dd80948117 0x84022408d824a) (w 0x17ec343833f04da 0x20b41e8883d0076 0x146c02780010fc2 0x20401240458102)) (q (w 0xdc40424081801a 0x9b401081870072 0x7dc3f0882d07b2 0xf4434385fb107a) (w 0xec19f804f0002 0xe60278001107a 0x112047c61105bd 0x16c00680250072))) (q (q (w 0x22c4f640398102 0x209a022c00d004a 0x114038800102f2 0x13c00080250072) (w 0x70c05c403980b6 0xc941cd800901d2 0x2684481804900e3 0xcfc1c280f91256)) (q (w 0x40e0811900ba 0x20600081c1014e 0x69402a839b0881 0x13c040803880ab) (w 0x1c5c006802500b6 0x7d40d240398072 0x13745db802f011a 0x13e09284170bd2)))) (q (q (q (w 0xd4c4ad84cd001d 0x7c4af87990f4a 0x61c42d8233009e 0x20bc13685790872) (w 0x38c2fd86871332 0x20b43f0883503ce 0x17c199806107a2 0xe402d8025001a)) (q (w 0x46c0a3400f808a 0x8bc0c3404f8426 0x17ec34385af0d4a 0x86402781d90262) (w 0xec041883d1256 0x94006800f067e 0x3e022803900b6 0x137c14988cb1079))) (q (q (w 0x16c012828b001e 0x2662007c0450072 0xccc0308e2903ce 0xd940038cf2809f) (w 0x1e00d84170236 0x1c241b788090591 0x11fc23b864700d6 0x1c343e98b370cd2)) (q (w 0xf741ef853b0e7a 0x1c9435287510806 0x61c003801f03b2 0x23c43438ab10636) (w 0x343048219102a 0x20f44a4892b0262 0x13c19f828b00ea 0xe4007800d008a))))) (q (q (q (q (w 0x232a003c02500b6 0x1d441e800709be 0xa2c006804f067e 0x11401c805b004a) (w 0xb45874007801e 0x1fc419f82d30736 0xb0433182dd0106 0x1e01c800700b6)) (q (w 0x24aa007c5530c49 0x10f42a983d909c2 0x11ec192874b086a 0x12dc3bd896d1206) (w 0x1c6c29984b90836 0x2d3c717824f0e2a 0x383c1488187151e 0x23c41998007001a))) (q (q (w 0x21ec48f8a7b1292 0x1c1e180230706 0x3c41a401f867e 0x109c0bd8879086a) (w 0x12dc3bd882f02ae 0x14cc25c841b0846 0x93c7178715037e 0x197c54781a1169e)) (q (w 0x20cc2fd8291030e 0x2dbc41f883d0fc2 0xcfc199801f1046 0x1c1e18023001a) (w 0xec02e883c801f 0x2632007c00f003f 0x3994391887112b2 0x1ba40ac40259c0e)))) (q (q (q (w 0x3814438402d81ea 0x102c183802d11f2 0x34477802507aa 0x54409485148073) (w 0x38746368c470972 0x8f41278ba1190a 0x14d44bc8ac112da 0x1c6c43988e9100e)) (q (w 0xb42af87150e3a 0x17ec19980f51892 0x1adc1468434805b 0x14cc1ea80458816) (w 0x245c0bd821b004a 0xe4016891f10e2 0xf0c148818707ee 0x17ec19f80070046))) (q (q (w 0x106c4814025801a 0x10d427b81f714c2 0x1c6c299898712da 0x3d4624855f0e3a) (w 0x7dc1fc821a805b 0x34016891f10e2 0xc61938030805b 0x17ec01283d9005a)) (q (w 0xa440c3833f001a 0x9600380230786 0x13ec6428ba102a1 0x24b44bc8ac10262) (w 0x2bdc43c87150e3a 0x3fc75680f5120a 0x9443e89491242 0x3419f8291030e)))))) (q (q (q (q (q (w 0x1c1e1802307ee 0x154c04f4025801e 0x1df43a98b8908c2 0x148c02b841b02ba) (w 0x13ec40a81431206 0x6bc054402d9256 0x15f43b286ca8073 0x2bb46e787290336)) (q (w 0x128c098873909f6 0x13c1ea8140809f 0x23c41e180230892 0x34495802d102a) (w 0xb643d80070046 0x10d424a8533012d 0x4c2454005800a 0x1b405f872300ce))) (q (q (w 0x26c0a1853305ea 0x6941b1808e809f 0x29435b8079009e 0x8c00683d5037a) (w 0xe7c003809d0786 0x23c40118903000a 0x197c01683d9102a 0x27401c81870676)) (q (w 0x344a4800f000e 0x16012803b10f6 0xf6401183270055 0x197c01680050057) (w 0x252401c81870676 0x1c012803b013a 0xa741254005801e 0x10d41f4828d0d6e)))) (q (q (q (w 0x8c1e1841703ce 0x11a406a400f800e 0xdc06d83e9033e 0x1c011822d00ca) (w 0x484007838b082e 0x1400380230786 0x3e20d824e800b 0xccc4118833105e)) (q (w 0x182419f80070706 0xe0c0034025801a 0x11ec6688058805b 0x35f421187b712da) (w 0x346412781550e36 0x20b44198b4b062e 0x94224802d1046 0xccc00682430c12))) (q (q (w 0xe0c1e84025867e 0x960028007004a 0x11c411b8d5902e1 0x3d4130842310da) (w 0x323415987670d3e 0x1c6c4b68609015e 0x23e201bc2431322 0x1a7c01b88711776)) (q (w 0x264438d896d186e 0xde00686090486 0x8dc13a84b902d1 0x15ac057876718da) (w 0x25e430482430912 0x1a7c38e8ac10e2a 0xccc4c8871b12da 0x65c0d4403981ea))))) (q (q (q (q (w 0x8a4576404f8566 0xb6443c887305c2 0x25e400383f70072 0x1c6c4b68c370e2a) (w 0x182412183331322 0x3b1a01cc00d000a 0x1d9c11b88af08fa 0x38bc18b856b0ba6)) (q (w 0xdc224803910e2 0x1c6c34f896d0eae 0x1412186091322 0xcfc0128333001a) (w 0x25b43ab8162806f 0x2d5c0bd871b04de 0x3d418b890515ee 0xdc43e89211d5a))) (q (q (w 0x90c0038023004a 0xcfc199800d000a 0x340078902804b 0xacc0348d7c801f) (w 0x38bc12183171c3a 0x1d5c4b683330c12 0x11244788b4b0e36 0xb8407a804e806f)) (q (w 0x24ac251803709f6 0x261c4b6800f0056 0x1c5438e871b12f2 0x252448f8b4b0c12) (w 0x90c199802510f6 0x14003800d067e 0x15c072804c801f 0x8e440a88f11206)))) (q (q (q (w 0x9600689490c12 0x2e2201bc1af06c1 0x55c4c386cb0352 0x1e543ce877b0186) (w 0xe619d84fb0946 0x12fc36581e90ef9 0x1a7c11b404d89f6 0x1340a886d708fe)) (q (w 0xacc2cc8c6d0842 0x6641f083e30072 0xfdc68c8037030e 0x182411c881511e2) (w 0x24ac27d81311292 0x94224802b013a 0xddc43d8375107a 0x1c006800f013a))) (q (q (w 0x79c105400f800a 0x1c0078023082e 0x105c049883c804b 0xe40a1838a8073) (w 0x3c01280070046 0x19442e18364804b 0x110c01784db0fde 0xd403f402f8bce)) (q (w 0x2edc26e82ed06ca 0xba01ac1cb07d2 0x20f401a890304aa 0x6941bb887b1292) (w 0x7b408d83750eba 0x140078417004a 0x16003800d0046 0x361c007c3830329))))))) (q (q (q (q (q (q (w 0x25b411e80070bf6 0xcfc006898d0e36 0x14fc0288d7c804b 0x117c5d08c85065e) (w 0x311c646803d030e 0x17ec6c38b4f1e9a 0x53438d896d047a 0xbe4c6871512f2)) (q (w 0xcfc003800d004a 0x21cc07d8186804b 0xe0c411800b0abe 0x21c44be853901f2) (w 0x2e19f8007004a 0x9611e85fb048d 0xaea01ac02d107d 0x21e449684a309f6))) (q (q (w 0x163c01e8905030e 0x3457b803501fe 0x3e440c887d000e 0x140058921000a) (w 0x38bc007400b867e 0x343048243000e 0x91c438400f8666 0x1824121800f006b)) (q (w 0x94006400f801a 0x3634159810a8073 0xe4050856b00de 0x25b401a800d0486) (w 0x1b9438d869f0e22 0x343048243001e 0x2e002833f0016 0x52475685e11209)))) (q (q (q (w 0x21f4490802d07a2 0xddc002833f0016 0x9419f400b800e 0x20f2007c87b001a) (w 0x632012c00706ea 0xc4481402d877a 0x1e6449583d91122 0x44c33687d70ee6)) (q (w 0x197c48f80ef0a72 0xb40c38e0f0063 0x3c0128007001a 0x140058949123e) (w 0x24ac3be8b88806b 0xe7c2a983d903d2 0x14e40188187035e 0xd43048239123e))) (q (q (w 0x252448f800f004a 0x1c006800b10f6 0x9d41f2400b800a 0x2e4c58881670366) (w 0x117c09980cb0e6a 0x1924283883501be 0x14f426e8c47083e 0x25e44b6882f0b26)) (q (w 0x14cc29d8933082a 0x38bc12787150e36 0xccc4c685fb169e 0x20b43f0882316de) (w 0x340f3838307ee 0x3e0038377067e 0xcfc007802f0019 0x42a012c00706ee))))) (q (q (q (q (w 0x334424180a10ad6 0x94304860f0462 0xd6438d869f12da 0x3409184b5047a) (w 0xddc19f800f01da 0x5941d34025800e 0x4540e789c70316 0x6bc1d68291007a)) (q (w 0xbe19f855f030e 0x11fc2a384a702ad 0x381c0a983e100a6 0xc64bc8c850666) (w 0xf6434a813f0869 0x13f401880a2806b 0x4c45888e0701da 0x129c362403192f2))) (q (q (w 0x91408587470cba 0x15e416c827b0b22 0x4c4588803112ae 0x14cc29d803510e6) (w 0x79c1c184b507ee 0x25f43f4886b0246 0x1c544bc89ab0666 0x1c6c4b6871d1582)) (q (w 0x1400780250dca 0x1c0058377067e 0x2bc0174031801a 0x1b9438e86e70062) (w 0x3c076802512fa 0x2c1bb833f000a 0x132a007c00d000e 0x15c4158875b0196)))) (q (q (q (w 0x32145d08e3d0642 0x15c20c8bf3083e 0x24cc01e8905030e 0x1b3c63686430c92) (w 0x23cc40c85931aa2 0x1c5439689790666 0x1c6c4b68c470d3e 0xe0c1e880ed15ee)) (q (w 0x961bb833f047a 0x7601e801d0229 0x2064482853f17e5 0x25b4623869f11e6) (w 0x942fe823d0e36 0x1e8400e8187190a 0x3b457b871512f2 0x21f4002838307a2))) (q (q (w 0x3c1bb833f001a 0x31a00ec00b000e 0x9400e893304d6 0x2bdc38d869f047a) (w 0x141c183d101da 0x1c0058377067e 0x76006800f10fa 0x2f0405089331209)) (q (w 0x1c6c4b6801d0bfe 0x21f41e880ed15ee 0xe0c1bb833f001e 0x2c0028007001a) (w 0x171c0998770801f 0x240c2f3844309ca 0x764958815001a 0x112421e850109c1)))))) (q (q (q (q (q (w 0x1d2c3c2892b003a 0x10d422f855307b2 0x15dc32485330a76 0x164c623821b18da) (w 0x20f40fe88f11b1a 0x1c543bd8979000e 0x263438d896d1aa2 0x29ec00ec87b001a)) (q (w 0x383c43d801f067e 0x2c41e822d096a 0x96002800f1292 0x940a1834f0715) (w 0xf8c23f402f801e 0x612018c33b0562 0xe6098815309fa 0x14cc01c86f11255))) (q (q (w 0x1e6435187d70cda 0x1af201ec1430f3e 0xac4001836901c2 0x1bec3968ba1052e) (w 0x7a43e887d70e46 0x192432f833b0cda 0x1b4c0a940038ae2 0x37c49581290d72)) (q (w 0x14cc079845509ca 0x107c32485710006 0x164c62384150832 0xcec40a88f11b1a) (w 0x147a001cc6d00ae 0x54c27e84bd01c2 0x1f444bc80570262 0xd2026c7dd0d46)))) (q (q (q (w 0xd9201ac34d06aa 0x171c32985871e66 0x1b444bc836f04de 0x110c026866d0072) (w 0xf40018227047e 0x23c448185e700ae 0xcec1de887b001a 0x4c401681870cbe)) (q (w 0x1c0a180351256 0xf60f580448007 0x1ec1b18225056a 0x9bc29987df0086) (w 0x2bb41b7866d07aa 0x1e543cc89790fae 0x61c32f833b077a 0xd44958131005a))) (q (q (w 0x732026ccdf0286 0x59420586b7051a 0xaa415a839903d6 0xd9479980cd044a) (w 0x164c20a85770182 0xb40c3865f1b1a 0x30f428f404f877a 0x187411281d70552)) (q (w 0x37c0848f33029e 0x89c11f828f06ca 0xdbc1ea826f009e 0x25e439686a315da) (w 0xef447887d10fba 0xb40c3865f0676 0x50c01a892b0262 0x192a027c04d19be))))) (q (q (q (q (w 0x4c44bc877b190a 0x32240e8853e80a3 0x14436886f9029e 0x42c3a5804b087a) (w 0x164c623864908be 0x331a025c1311b1a 0x1460b385710e8e 0x1cb41b7859d0731)) (q (w 0x112029c33b12f2 0xf54147814f039e 0x1160988aed06de 0xaa411282850079) (w 0x1cbc1ca839907aa 0x14c36880450e46 0xd8c025823f00a2 0x1f7c021807b01be))) (q (q (w 0x13c33685330a76 0x34c66f804d18da 0x4c400184490396 0x23c425a80351256) (w 0xcec1de8143102a 0x1c01681870cbe 0x24aa001c87b001a 0x240c2228c2f0696)) (q (w 0x4c434a892a807b 0x1043914043824e 0x9e401e836f0396 0xcec43d800d0006) (w 0x10c003802d030e 0x14017833f1c1e 0x9400789490016 0x21ec11c801c8007)))) (q (q (q (w 0xcfa00ec00d0c12 0x1c25a801d06ea 0x2c002883d045a 0x76001800f1292) (w 0x1c041958ac10071 0x2e8a012c0570df6 0x240c02b8025062e 0x50c01a892b001a)) (q (w 0x6bc79b8aec804b 0x4d41f4402d87aa 0xb40ff82ed0e46 0x24ac1b081cb014a) (w 0x340128143006a 0xc00e887b000e 0x14005800f1292 0x584296817e8007))) (q (q (w 0x1603c81a5008e 0x20f2005c39b0b41 0x1c001838106fe 0x6fc17584d0801f) (w 0x1cb43eb836b0726 0x1c544af812d0e46 0x312469f86270672 0x23c448f84ff0836)) (q (w 0x7619d865f102a 0x741a684170109 0x7604d802b1206 0x83c17585f50561) (w 0xe4c4f981bf1bda 0x1cb43eb853906d6 0x1c544af891f12f2 0x3b47cb86e50086)))))))) (q (q (q (q (q (q (w 0x23c41b9833f003a 0x61c1c0833b0cbe 0x105c0b2819e803b 0x1cbc48f80df072a) (w 0x1c8c48e8e651726 0xdcc202802d067e 0x197c05281ff07aa 0x4c40d781870676)) (q (w 0x294007801d1256 0xe6c1c083d5035e 0xd84001800d000e 0x320c0be8530801b) (w 0x3e1aa84ab0326 0x1c00183811291 0x10142314003801a 0xd840038003001b))) (q (q (w 0xcfc05089028007 0x12bc184400790f6 0x198c7358676803b 0xae2c58002804b) (w 0x21ea016c21f0005 0x37d2017c33f06e6 0x1d8c17c403986aa 0xc2c187f30166)) (q (w 0x105c0118054807b 0x7b408d83cb007a 0xe43e440238006 0xc1e582db0e8a) (w 0x3ccc25582a28073 0x18542d640398072 0x160c1b28cdf085e 0x26ea01ec0030072)))) (q (q (q (w 0x160c01e8f0b0ec6 0x6c415f403d8006 0xd14137803f044a 0x37c7998c7104a6) (w 0xcec27e8039007a 0xd40c380571256 0x10c04480371206 0xde00181430b06)) (q (w 0x2543c1809b0255 0x4c2a9828d09c6 0x12842cf839f0356 0x61c2c184050cae) (w 0x13f402b80430756 0x277400180891206 0x50c01a892b06b6 0xbc19f8023006e))) (q (q (w 0x227c10c89b08027 0xa82011c0030b06 0x174412f84ab19b6 0x50c1c680030b06) (w 0xa009c0130046 0xb3400140238402 0x4c055883c805f 0x10a40014013867e)) (q (w 0xe612e8002806f 0xa01ec25f0005 0x2a44001403f94ea 0x11678580028083) (w 0xa023c5cd0005 0x1fcc001404b9192 0x13e4a38002809b 0xa028c5830005))))) (q (q (q (q (w 0x174400140538312 0x166043800280ab 0xa02dc99d0005 0x1d24001405d8192) (w 0x196073800280c3 0xa033c1d50005 0x96400140698aca 0x1b6187800280d7)) (q (w 0xa037c3cb0005 0xac0144003802e 0xec30a804a802f 0xa401385c28053) (w 0x11c028803b005a 0xa9a009c013017a 0x7cc03180950506 0x105c0ba819f03c6))) (q (q (w 0xca4028803d0786 0x14a013c10700aa 0x17c46f40298c2a 0xa042e3402b907a) (w 0x110c02a803d004e 0x14420b86f10716 0x3640be4027809a 0xe7c29881bd005b)) (q (w 0x26c41aa839b0f12 0x14402a803d0956 0x1c7402b8e768077 0xec37280ed10f6) (w 0x13f4021834f004e 0x240c01580351256 0x1ca013c83d009a 0xa443d8b4b046a)))) (q (q (q (w 0x4c41e8903004e 0x1ac1c54027809a 0xa60138013069e 0xe01980030179) (w 0x13c2218615007d 0x162019c05100aa 0xc5c5f989030c2a 0xdbc137803310f6)) (q (w 0x1c6c01a89790d3e 0x2bec19980430e2a 0xa40098227107a 0x4e4788663004e) (w 0xe7c58781c70059 0xa62c68948804f 0xa446f8219005d 0xa6009883d067e))) (q (q (w 0x12ac54d80d100b5 0x92016c037009a 0x1e24013402583e2 0xf4255805b0736) (w 0xb4012800700aa 0xa41a7802b08de 0x12d40288949107a 0x11c09140078026)) (q (w 0x1040084007800e 0x46255897f00c2 0x440e1800f0175 0x144116800b0736) (w 0xe40294007800e 0xea40ee82bc8017 0x1bc02e8173018a 0x14432b810d0036)))))) (q (q (q (q (q (w 0x9c41158294801f 0x3e1a1800e8023 0x4e74181f10ced 0x822006c00d06c1) (w 0x64004401b9d06 0x660d3839b086a 0x4f4298853300f9 0x240c175820f02ca)) (q (w 0x7437a8393072a 0x12bc4bc872d130e 0x24ac38a871d024e 0x197c0cc8c491a7e) (w 0x6bc05281870136 0x23c41cd839f07aa 0x20f41998007123e 0xf0c002401d867e))) (q (q (w 0x6445a5400583fa 0x21ec0028603062e 0x6c4052849506fe 0x241cf84410c2e) (w 0x7f419f839b06e2 0x440184005803a 0x25e4396869f1742 0x18c430185f30c02)) (q (w 0x157c05687150e36 0x197c1bf887b12d6 0x6bc05281870136 0x23c440a839b073e) (w 0x247c07c8539003a 0x252419f8005000e 0xef435b82d6800b 0xb0c3c0802300ee)))) (q (q (q (w 0x12bc27a806d0b82 0x61c09d81991256 0xf540d781bd014a 0x241cf80450362) (w 0x247c028839b19b6 0x1441e8949000e 0x3daa002c00506ea 0x1ed40a28403049a)) (q (w 0xc6c00a873d0e46 0x12bc495811f0c06 0x5c0c381770a62 0x23c440a833f0666) (w 0x441e89490d0e 0x1c48f800511be 0x61a008c3710736 0x180c18d800f0202))) (q (q (w 0x25243438011003e 0x1446f8001107a 0xcfa007c007123e 0x8ea008c8150042) (w 0x21ec5e6863907aa 0x1f6400587430eae 0xc6c07886150fba 0x14e4008801f0c06)) (q (w 0x247c000839b001e 0x1446f8687000e 0xe6c2e740059292 0xb144b280190176) (w 0x4c00d88df06c2 0x2e00280071d06 0xcfc002800d0055 0x460388004801f))))) (q (q (q (w 0x2daa006c00d0009 0x3446f831b0322 0x6c40fd8441092a 0x242f780690c2e) (w 0x247c0d3839b0ce6 0xcfc0058005000e 0x7ec220400b801e 0x244b281b1093e)) (q (w 0x440d3839b073e 0x15d446f8001107a 0x247c002800b05ce 0xe040334001800e) (w 0x19400080070006 0x248001000e 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h48 h52 h56 h58 h59 h60 h63 h92 h109 h120 h122 h123 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2442044 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3916,(R u1 Z6 1),(R u1 Z6 1)⟩,Z805,(R Z1631 u28 28),(R u56 Z2767 56)⟩,⟨⟨(R u7 Z303 7),Z3999,(R u7 Z303 7),(R u7 Z303 7)⟩,Z947,(R u37 Z1909 37),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z469,Z4109,Z469,Z469⟩,(R u71 Z1172 71),(R (R Z2249 u48 48) u60 60),Z3514⟩,⟨Z653,(R u92 Z1438 92),(R u57 Z2503 57),Z3722⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3939,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u65 Z854 65),Z1729,Z2850⟩,⟨⟨(R u7 Z338 7),Z4020,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u92 Z1011 92),Z2064,Z3337⟩,⟨⟨Z488,Z4138,Z488,Z488⟩,(R u56 Z1201 56),Z2269,Z3572⟩,⟨Z702,Z1487,Z2579,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3959 u63 63),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z881,Z1799,(R u56 (R Z2885 u52 52) 56)⟩,⟨⟨Z387,Z4057,Z387,Z387⟩,(R (R Z1074 u69 69) u117 117),(R Z2138 u58 58),Z3395⟩,⟨⟨(R Z545 u91 91),(R Z4157 u63 63),(R Z545 u91 91),(R Z545 u91 91)⟩,(R u57 Z1253 57),(R u109 Z2358 109),Z3617⟩,⟨(R u71 Z739 71),Z1539,Z2626,Z3835⟩⟩,⟨⟨⟨Z188,(R Z3979 u63 63),Z188,Z188⟩,Z907,(R Z1844 u52 52),(R u57 Z3123 57)⟩,⟨⟨Z441,Z4077,Z441,Z441⟩,Z1129,(R Z2191 u59 59),Z3446⟩,⟨(R u92 Z588 92),(R u92 Z1326 92),Z2418,Z3665⟩,⟨(R Z782 u48 48),(R u27 Z1564 27),(R Z2695 u120 120),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3924,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z814 1),(R u92 Z1644 92),Z2771⟩,⟨⟨(R u7 Z316 7),Z4005,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z968 u91 91),(R u37 Z1914 37),Z3317⟩,⟨⟨Z476,Z4114,Z476,Z476⟩,Z1183,Z2255,Z3524⟩,⟨Z670,(R u92 (R Z1442 u91 91) 92),(R (R Z2537 u97 97) u117 117),Z3750⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3944,(R u65 Z65 65),(R u65 Z65 65)⟩,Z865,Z1752,(R u56 Z2862 56)⟩,⟨⟨(R u7 Z342 7),Z4026,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1023,(R u121 Z2093 121),Z3352⟩,⟨⟨(R u27 Z496 27),Z4142,(R u27 Z496 27),(R u27 Z496 27)⟩,Z1219,(R u109 (R u101 Z2311 101) 109),Z3578⟩,⟨(R u7 Z707 7),(R Z1498 u125 125),(R Z2589 u122 122),Z3791⟩⟩,⟨⟨⟨Z141,Z3964,Z141,Z141⟩,Z891,Z1818,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z398 1),(R Z4062 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1100 u30 30),(R Z2143 u58 58),Z3412⟩,⟨⟨Z555,(R Z4165 u60 60),Z555,Z555⟩,(R u121 Z1279 121),(R u109 Z2365 109),Z3635⟩,⟨(R u71 Z748 71),Z1543,(R Z2645 u123 123),Z3854⟩⟩,⟨⟨⟨Z247,Z3984,Z247,Z247⟩,Z913,Z1857,(R (R Z3180 u30 30) u58 58)⟩,⟨⟨Z450,Z4087,Z450,Z450⟩,(R u7 Z1139 7),(R Z2196 u59 59),Z3458⟩,⟨(R (R Z621 u5 5) u45 45),(R u27 Z1358 27),Z2472,Z3689⟩,⟨Z791,Z1582,(R u37 Z2710 37),Z3899⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3928,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u1 Z830 1),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2800 u102 102) u117 117) u120 120)⟩,⟨⟨(R u71 Z321 71),(R Z4010 u48 48),(R u71 Z321 71),(R u71 Z321 71)⟩,Z976,(R u37 (R u7 Z1973 7) 37),Z3322⟩,⟨⟨Z480,(R Z4126 u60 60),Z480,Z480⟩,(R u56 Z1191 56),Z2260,Z3531⟩,⟨Z680,(R Z1468 u30 30),(R (R Z2562 u52 52) u58 58),Z3757⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3949,(R u65 Z69 65),(R u65 Z69 65)⟩,Z871,(R (R Z1760 u97 97) u102 102),(R u56 Z2874 56)⟩,⟨⟨(R u71 Z363 71),(R Z4031 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1046 u5 5),(R u121 Z2106 121),Z3375⟩,⟨⟨(R u27 Z503 27),(R Z4147 u48 48),(R u27 Z503 27),(R u27 Z503 27)⟩,Z1235,(R (R u109 Z2325 109) u125 125),Z3593⟩,⟨(R u7 Z716 7),Z1531,Z2594,Z3824⟩⟩,⟨⟨⟨Z158,Z3969,Z158,Z158⟩,Z897,Z1827,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z421 65),Z4067,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1109,Z2158,Z3432⟩,⟨(R Z569 u28 28),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2374,Z3652⟩,⟨Z759,Z1547,Z2677,Z3873⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3990,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u27 Z919 27),Z1868,Z3204⟩,⟨⟨Z454,(R Z4097 u60 60),Z454,Z454⟩,(R u7 Z1146 7),(R Z2220 u123 123),Z3475⟩,⟨(R u109 Z629 109),(R (R (R u27 Z1366 27) u28 28) u59 59),(R Z2485 u128 128),Z3708⟩,⟨Z797,Z1594,(R u56 Z2754 56),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3935,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z845 65),Z1724,(R u56 Z2807 56)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z4015,(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,(R (R Z995 u28 28) u52 52),(R u56 Z2030 56),Z3327⟩,⟨⟨Z484,(R Z4133 u48 48),Z484,Z484⟩,Z1196,Z2265,Z3566⟩,⟨Z691,(R Z1472 u30 30),(R (R Z2567 u52 52) u58 58),Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3954,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z877,Z1773,(R u56 (R Z2881 u52 52) 56)⟩,⟨⟨(R u71 Z368 71),Z4051,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1054,Z2128,Z3385⟩,⟨⟨Z526,(R (R Z4152 u48 48) u63 63),Z526,Z526⟩,(R u57 Z1245 57),Z2348,Z3613⟩,⟨(R u7 Z723 7),Z1535,(R (R Z2618 u52 52) u59 59),Z3829⟩⟩,⟨⟨⟨Z163,Z3974,Z163,Z163⟩,Z903,(R Z1839 u52 52),(R u92 Z3098 92)⟩,⟨⟨(R u65 Z430 65),(R Z4072 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1124,(R Z2167 u122 122),Z3437⟩,⟨Z573,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u109 Z2411 109),Z3658⟩,⟨Z770,Z1555,Z2687,Z3877⟩⟩,⟨⟨⟨Z287,Z3994,Z287,Z287⟩,(R u27 Z926 27),(R u37 Z1880 37),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z459,Z4105,Z459,Z459⟩,(R u71 Z1161 71),Z2225,Z3508⟩,⟨(R u109 Z641 109),(R u92 Z1434 92),(R u57 Z2490 57),Z3715⟩,⟨Z801,Z1614,Z2762,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3921,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z806,(R (R Z1632 u28 28) u30 30),(R u56 Z2768 56)⟩,⟨⟨(R u7 Z305 7),Z4001,(R u7 Z305 7),(R u7 Z305 7)⟩,Z950,(R u37 Z1910 37),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z470,(R Z4111 u60 60),Z470,Z470⟩,(R u71 Z1174 71),Z2250,Z3515⟩,⟨Z654,(R u92 Z1439 92),(R u121 Z2516 121),Z3724⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3940,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z856 65),Z1732,(R (R (R Z2855 u103 103) u117 117) u120 120)⟩,⟨⟨(R u7 Z339 7),Z4022,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u92 Z1014 92),(R u57 Z2067 57),Z3339⟩,⟨⟨Z489,(R Z4139 u63 63),Z489,Z489⟩,(R u56 Z1202 56),Z2273,Z3574⟩,⟨Z703,(R Z1495 u125 125),Z2580,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3960,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z882,(R (R Z1813 u97 97) u103 103),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z389 1),(R Z4058 u48 48),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1075 u69 69) u117 117),(R Z2140 u58 58),Z3401⟩,⟨⟨Z546,(R Z4159 u60 60),Z546,Z546⟩,(R u121 Z1268 121),(R u109 Z2359 109),Z3619⟩,⟨(R u71 Z740 71),Z1540,(R Z2641 u123 123),Z3837⟩⟩,⟨⟨⟨Z189,Z3980,Z189,Z189⟩,Z908,Z1847,Z3158⟩,⟨⟨Z443,(R Z4078 u63 63),Z443,Z443⟩,(R u7 Z1132 7),(R Z2193 u59 59),Z3449⟩,⟨Z594,(R u92 Z1328 92),(R u109 Z2420 109),Z3666⟩,⟨Z787,(R u27 Z1565 27),(R Z2696 u120 120),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3925 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z817 1),(R Z1656 u128 128),Z2772⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4006,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z970,(R u37 Z1915 37),Z3318⟩,⟨⟨Z477,Z4116,Z477,Z477⟩,Z1184,Z2256,Z3525⟩,⟨(R Z675 u30 30),(R u92 (R Z1444 u91 91) 92),Z2541,Z3752⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3945,(R u65 Z66 65),(R u65 Z66 65)⟩,Z866,Z1753,(R u56 Z2863 56)⟩,⟨⟨(R u7 Z343 7),(R Z4027 u48 48),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1025,(R u121 (R u109 Z2096 109) 121),Z3353⟩,⟨⟨Z497,(R Z4144 u60 60),Z497,Z497⟩,Z1220,(R u109 (R u101 Z2313 101) 109),Z3579⟩,⟨(R u7 Z710 7),Z1527,(R Z2591 u122 122),Z3792⟩⟩,⟨⟨⟨Z155,Z3965,Z155,Z155⟩,Z892,Z1820,(R u57 Z2927 57)⟩,⟨⟨Z410,Z4063,Z410,Z410⟩,(R Z1102 u30 30),Z2145,Z3417⟩,⟨⟨Z557,(R (R Z4166 u60 60) u63 63),Z557,Z557⟩,(R u121 Z1280 121),Z2367,Z3644⟩,⟨(R u71 Z749 71),Z1544,(R Z2646 u123 123),Z3861⟩⟩,⟨⟨⟨Z261,Z3985,Z261,Z261⟩,Z914,Z1861,(R (R Z3181 u30 30) u58 58)⟩,⟨⟨Z451,(R Z4089 u48 48),Z451,Z451⟩,(R u7 Z1141 7),Z2201,Z3469⟩,⟨(R (R Z623 u5 5) u45 45),(R (R (R u27 Z1363 27) u28 28) u59 59),Z2476,Z3691⟩,⟨Z794,Z1583,(R u37 Z2716 37),Z3900⟩⟩⟩,⟨⟨⟨⟨Z35,Z3930,Z35,Z35⟩,Z833,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2802 u102 102) u117 117) u120 120)⟩,⟨⟨(R u71 Z327 71),Z4011,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z991 u28 28),(R u37 (R u7 Z1974 7) 37),Z3323⟩,⟨⟨Z481,Z4128,Z481,Z481⟩,Z1193,Z2261,Z3534⟩,⟨Z683,(R Z1469 u30 30),(R (R Z2563 u52 52) u58 58),Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3951,(R u65 Z70 65),(R u65 Z70 65)⟩,Z873,(R (R Z1761 u97 97) u102 102),(R u56 Z2875 56)⟩,⟨⟨(R u71 Z364 71),Z4032,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1049 u5 5),(R u121 (R u109 Z2109 109) 121),Z3380⟩,⟨⟨(R u27 Z509 27),(R Z4148 u48 48),(R u27 Z509 27),(R u27 Z509 27)⟩,(R u57 (R u27 Z1239 27) 57),Z2329,Z3596⟩,⟨(R u7 Z719 7),Z1532,Z2607,Z3826⟩⟩,⟨⟨⟨Z159,Z3971,Z159,Z159⟩,Z899,Z1831,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z422 65),Z4068,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1112,Z2161,Z3433⟩,⟨(R Z570 u28 28),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2382,Z3653⟩,⟨Z761,Z1552,Z2681,Z3874⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3991,(R Z270 u5 5),(R Z270 u5 5)⟩,Z921,Z1869,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z455,Z4099,Z455,Z455⟩,(R u7 Z1148 7),(R Z2221 u123 123),Z3477⟩,⟨Z631,(R u92 Z1431 92),(R Z2486 u128 128),Z3710⟩,⟨Z798,Z1595,(R u56 Z2755 56),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3936,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z847 65),Z1726,(R u56 Z2810 56)⟩,⟨⟨Z334,(R Z4016 u63 63),Z334,Z334⟩,(R (R Z996 u28 28) u52 52),(R Z2033 u48 48),Z3328⟩,⟨⟨Z485,Z4134,Z485,Z485⟩,(R u56 Z1197 56),Z2266,Z3568⟩,⟨Z699,Z1474,Z2571,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3955,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z878,Z1787,(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R u71 Z369 71),Z4053,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1060,Z2130,Z3386⟩,⟨⟨(R Z540 u91 91),Z4153,(R Z540 u91 91),(R Z540 u91 91)⟩,(R u57 (R u27 Z1248 27) 57),Z2349,Z3614⟩,⟨(R u7 Z725 7),Z1536,(R (R Z2619 u52 52) u59 59),Z3830⟩⟩,⟨⟨⟨Z164,Z3975,Z164,Z164⟩,Z904,(R Z1841 u52 52),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z431 65),Z4073,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1126,(R Z2168 u122 122),Z3439⟩,⟨(R u92 Z575 92),(R u92 Z1315 92),(R u109 Z2412 109),Z3660⟩,⟨Z772,Z1556,Z2688,Z3878⟩⟩,⟨⟨⟨Z290,(R Z3996 u60 60),Z290,Z290⟩,(R u27 Z932 27),(R (R u37 (R Z1888 u5 5) 37) u45 45),Z3257⟩,⟨⟨Z460,Z4106,Z460,Z460⟩,(R u71 Z1167 71),Z2227,Z3509⟩,⟨(R u109 Z644 109),(R u92 Z1435 92),(R u57 Z2493 57),Z3716⟩,⟨Z802,(R (R Z1627 u28 28) u30 30),(R u56 Z2764 56),Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3922,(R u65 Z19 65),(R u65 Z19 65)⟩,Z809,(R u92 Z1633 92),(R u56 Z2769 56)⟩,⟨⟨(R u7 Z306 7),Z4002,(R u7 Z306 7),(R u7 Z306 7)⟩,Z956,(R u37 Z1912 37),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z472,Z4112,Z472,Z472⟩,(R u71 Z1175 71),Z2252,Z3519⟩,⟨Z665,(R u92 Z1440 92),(R u121 Z2523 121),Z3726⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3941,(R u65 Z63 65),(R u65 Z63 65)⟩,Z859,Z1734,(R (R (R Z2856 u103 103) u117 117) u120 120)⟩,⟨⟨(R u7 Z340 7),Z4023,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u92 Z1016 92),(R u57 Z2074 57),Z3341⟩,⟨⟨Z492,(R Z4140 u48 48),Z492,Z492⟩,Z1209,(R u109 (R u101 Z2304 101) 109),Z3575⟩,⟨Z704,(R Z1496 u125 125),Z2583,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3961,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z884,(R (R Z1814 u97 97) u103 103),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z392 1),Z4059,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1076,(R Z2141 u58 58),Z3403⟩,⟨⟨Z547,Z4160,Z547,Z547⟩,(R u121 Z1270 121),(R u109 Z2361 109),Z3620⟩,⟨(R u71 Z742 71),Z1541,(R Z2642 u123 123),Z3840⟩⟩,⟨⟨⟨Z190,Z3981,Z190,Z190⟩,Z909,Z1850,Z3166⟩,⟨⟨Z444,Z4079,Z444,Z444⟩,(R u7 Z1135 7),(R Z2194 u59 59),Z3452⟩,⟨Z599,(R Z1339 u122 122),Z2427,Z3668⟩,⟨Z788,(R Z1577 u63 63),(R Z2698 u120 120),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3926 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z821 1),(R u37 (R u1 Z1666 1) 37),Z2773⟩,⟨⟨(R u71 Z319 71),Z4008,(R u71 Z319 71),(R u71 Z319 71)⟩,Z971,(R u37 (R u7 Z1962 7) 37),Z3319⟩,⟨⟨Z478,(R Z4118 u48 48),Z478,Z478⟩,Z1187,Z2257,Z3528⟩,⟨(R Z678 u30 30),(R u92 (R Z1445 u91 91) 92),Z2547,Z3754⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3946,(R u65 Z67 65),(R u65 Z67 65)⟩,Z868,Z1754,(R u56 Z2868 56)⟩,⟨⟨Z360,Z4028,Z360,Z360⟩,Z1028,(R u121 Z2100 121),Z3372⟩,⟨⟨(R u27 Z499 27),Z4145,(R u27 Z499 27),(R u27 Z499 27)⟩,Z1222,(R u109 (R u101 Z2317 101) 109),Z3589⟩,⟨(R u7 Z713 7),Z1528,(R Z2592 u122 122),Z3820⟩⟩,⟨⟨⟨Z156,Z3966,Z156,Z156⟩,Z894,Z1822,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z415 65),(R Z4064 u63 63),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1103,Z2150,Z3425⟩,⟨⟨Z561,(R Z4167 u63 63),Z561,Z561⟩,(R Z1282 u91 91),Z2368,Z3645⟩,⟨Z754,Z1545,Z2675,Z3866⟩⟩,⟨⟨⟨Z263,Z3987,Z263,Z263⟩,Z915,Z1865,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z452,Z4091,Z452,Z452⟩,(R u7 Z1143 7),(R Z2217 u123 123),Z3471⟩,⟨(R (R Z625 u5 5) u45 45),(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z2482 u128 128),Z3696⟩,⟨Z795,Z1588,(R u37 Z2719 37),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3933 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z840 65),Z1712,(R (R (R Z2803 u102 102) u117 117) u120 120)⟩,⟨⟨(R u71 Z328 71),Z4012,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z992 u28 28) u52 52),Z2011,Z3324⟩,⟨⟨Z482,(R Z4130 u63 63),Z482,Z482⟩,Z1194,Z2262,Z3563⟩,⟨Z689,(R Z1470 u30 30),(R (R Z2565 u52 52) u58 58),Z3775⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3952,(R u65 Z71 65),(R u65 Z71 65)⟩,Z875,(R (R Z1763 u97 97) u102 102),(R u56 Z2879 56)⟩,⟨⟨(R u71 Z365 71),(R Z4033 u63 63),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1050,Z2117,Z3382⟩,⟨⟨(R u27 Z512 27),(R (R Z4150 u48 48) u60 60),(R u27 Z512 27),(R u27 Z512 27)⟩,(R u57 Z1242 57),Z2346,Z3608⟩,⟨(R u7 Z720 7),Z1533,(R (R Z2615 u52 52) u59 59),Z3827⟩⟩,⟨⟨⟨Z160,Z3972,Z160,Z160⟩,Z901,Z1833,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z424 65),Z4070,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1120,(R Z2164 u122 122),Z3434⟩,⟨(R Z571 u28 28),(R (R Z1312 u28 28) u58 58),(R (R (R Z2406 u45 45) u48 48) u63 63),Z3654⟩,⟨Z764,Z1553,Z2682,Z3875⟩⟩,⟨⟨⟨Z284,(R Z3992 u48 48),Z284,Z284⟩,(R u27 Z922 27),Z1870,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z456,(R Z4101 u63 63),Z456,Z456⟩,(R u7 Z1149 7),(R Z2222 u123 123),Z3488⟩,⟨(R u109 Z632 109),(R u92 Z1432 92),(R Z2487 u128 128),Z3712⟩,⟨Z799,(R Z1600 u91 91),Z2758,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z3937 u63 63),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u65 Z849 65),Z1727,(R u56 Z2813 56)⟩,⟨⟨(R u7 Z335 7),Z4018,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u92 Z998 92),Z2055,Z3333⟩,⟨⟨Z486,Z4135,Z486,Z486⟩,Z1199,Z2267,Z3569⟩,⟨Z700,Z1476,Z2574,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3957 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z879,Z1788,(R u56 Z2883 56)⟩,⟨⟨(R u71 Z370 71),Z4054,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1072 u69 69) u117 117),Z2132,Z3388⟩,⟨⟨(R Z543 u91 91),(R Z4155 u60 60),(R Z543 u91 91),(R Z543 u91 91)⟩,(R u57 (R u27 Z1250 27) 57),(R (R Z2351 u45 45) u48 48),Z3615⟩,⟨(R u71 Z733 71),Z1537,Z2621,Z3832⟩⟩,⟨⟨⟨Z178,(R Z3977 u60 60),Z178,Z178⟩,Z905,(R Z1842 u52 52),(R u57 Z3110 57)⟩,⟨⟨Z436,Z4074,Z436,Z436⟩,Z1127,(R Z2169 u122 122),Z3443⟩,⟨Z583,Z1322,Z2414,Z3661⟩,⟨Z775,(R u27 Z1558 27),Z2689,Z3879⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z3997,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R u27 Z935 27),(R u37 Z1906 37),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z462,(R Z4107 u48 48),Z462,Z462⟩,(R u71 Z1169 71),Z2232,Z3510⟩,⟨(R Z646 u69 69),(R u92 Z1436 92),(R u57 Z2497 57),Z3718⟩,⟨Z803,(R (R Z1628 u28 28) u30 30),(R u56 Z2765 56),Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3923,(R u65 Z21 65),(R u65 Z21 65)⟩,Z811,(R u92 Z1638 92),Z2770⟩,⟨⟨(R u7 Z315 7),Z4003,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z964 u91 91),(R u37 Z1913 37),(R u56 Z3279 56)⟩,⟨⟨Z473,(R Z4113 u63 63),Z473,Z473⟩,Z1182,Z2254,Z3521⟩,⟨Z667,(R u92 (R Z1441 u91 91) 92),(R u121 Z2529 121),Z3746⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3942,(R u65 Z64 65),(R u65 Z64 65)⟩,Z864,Z1735,(R u56 Z2861 56)⟩,⟨⟨(R u7 Z341 7),Z4025,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1019,(R u57 Z2080 57),Z3351⟩,⟨⟨Z493,Z4141,Z493,Z493⟩,Z1210,(R u109 (R u101 Z2307 101) 109),Z3577⟩,⟨Z705,(R Z1497 u125 125),(R Z2588 u122 122),Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3962,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z887,(R (R Z1817 u97 97) u103 103),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z396 1),Z4060,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1098 u30 30),(R Z2142 u58 58),Z3405⟩,⟨⟨Z550,(R Z4161 u63 63),Z550,Z550⟩,(R u121 Z1271 121),(R u109 Z2362 109),Z3632⟩,⟨(R u71 Z745 71),Z1542,(R Z2644 u123 123),Z3841⟩⟩,⟨⟨⟨Z191,Z3983,Z191,Z191⟩,Z910,Z1856,(R Z3179 u58 58)⟩,⟨⟨Z446,Z4085,Z446,Z446⟩,(R u7 Z1137 7),(R Z2195 u59 59),Z3456⟩,⟨Z605,(R u27 Z1352 27),Z2470,Z3670⟩,⟨Z790,Z1581,(R Z2699 u120 120),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3927,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z823 1),(R u37 (R u1 Z1672 1) 37),Z2797⟩,⟨⟨(R u71 Z320 71),Z4009,(R u71 Z320 71),(R u71 Z320 71)⟩,Z973,(R u37 (R u7 Z1971 7) 37),Z3321⟩,⟨⟨Z479,Z4120,Z479,Z479⟩,(R u56 Z1189 56),Z2259,Z3530⟩,⟨Z679,Z1447,Z2560,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3948,(R u65 Z68 65),(R u65 Z68 65)⟩,Z869,Z1758,(R u56 Z2873 56)⟩,⟨⟨(R u71 Z362 71),Z4029,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1032,(R u121 (R u109 Z2102 109) 121),Z3373⟩,⟨⟨Z500,(R Z4146 u63 63),Z500,Z500⟩,(R Z1233 u120 120),(R u109 (R u101 Z2320 101) 109),Z3591⟩,⟨(R u7 Z714 7),Z1530,(R Z2593 u122 122),Z3823⟩⟩,⟨⟨⟨Z157,Z3968,Z157,Z157⟩,Z895,Z1825,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z418 65),Z4065,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1106,Z2156,Z3427⟩,⟨(R Z567 u28 28),Z1288,Z2371,Z3651⟩,⟨Z758,Z1546,Z2676,Z3868⟩⟩,⟨⟨⟨Z267,Z3988,Z267,Z267⟩,Z917,Z1866,(R (R Z3184 u30 30) u58 58)⟩,⟨⟨Z453,Z4093,Z453,Z453⟩,(R u7 Z1145 7),(R Z2219 u123 123),Z3472⟩,⟨Z628,(R (R (R u27 Z1365 27) u28 28) u59 59),(R Z2484 u128 128),Z3707⟩,⟨Z796,Z1589,Z2753,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3934 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z843 65),Z1723,Z2806⟩,⟨⟨(R u71 Z330 71),(R Z4014 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z994 u28 28) u52 52),(R u56 Z2023 56),Z3325⟩,⟨⟨Z483,Z4132,Z483,Z483⟩,(R u56 Z1195 56),Z2263,Z3564⟩,⟨Z690,(R Z1471 u30 30),(R Z2566 u58 58),Z3776⟩⟩,⟨⟨⟨Z87,(R Z3953 u48 48),Z87,Z87⟩,Z876,Z1765,(R u56 (R Z2880 u52 52) 56)⟩,⟨⟨(R u71 Z367 71),Z4050,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1051,Z2122,Z3384⟩,⟨⟨Z515,(R Z4151 u48 48),Z515,Z515⟩,(R u57 Z1244 57),Z2347,Z3610⟩,⟨(R u7 Z722 7),Z1534,(R (R Z2616 u52 52) u59 59),Z3828⟩⟩,⟨⟨⟨Z161,(R Z3973 u48 48),Z161,Z161⟩,Z902,Z1836,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z428 65),Z4071,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1123,(R Z2166 u122 122),Z3436⟩,⟨(R Z572 u28 28),(R (R Z1313 u30 30) u58 58),(R u109 Z2409 109),Z3656⟩,⟨Z769,(R u27 Z1554 27),Z2683,Z3876⟩⟩,⟨⟨⟨Z285,Z3993,Z285,Z285⟩,Z924,(R u37 Z1873 37),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z457,Z4103,Z457,Z457⟩,(R u71 Z1158 71),Z2223,Z3505⟩,⟨(R u109 Z635 109),(R u92 Z1433 92),Z2488,Z3713⟩,⟨Z800,Z1606,Z2760,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z3938 u63 63),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u65 Z851 65),Z1728,(R Z2832 u63 63)⟩,⟨⟨(R u7 Z336 7),Z4019,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u92 Z1005 92),(R (R (R Z2060 u102 102) u103 103) u120 120),Z3335⟩,⟨⟨Z487,(R Z4137 u60 60),Z487,Z487⟩,(R u56 Z1200 56),Z2268,Z3570⟩,⟨Z701,Z1485,Z2577,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3958,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z880,Z1791,(R u56 (R Z2884 u52 52) 56)⟩,⟨⟨Z386,Z4056,Z386,Z386⟩,(R (R Z1073 u69 69) u117 117),Z2135,Z3390⟩,⟨⟨(R Z544 u91 91),Z4156,(R Z544 u91 91),(R Z544 u91 91)⟩,(R u57 (R u27 Z1251 27) 57),(R u109 Z2356 109),Z3616⟩,⟨(R u71 Z736 71),Z1538,Z2623,Z3833⟩⟩,⟨⟨⟨Z179,Z3978,Z179,Z179⟩,Z906,(R Z1843 u52 52),(R u57 Z3112 57)⟩,⟨⟨Z440,(R Z4076 u60 60),Z440,Z440⟩,Z1128,Z2170,Z3445⟩,⟨(R u92 Z584 92),(R u92 Z1325 92),Z2415,Z3663⟩,⟨(R Z780 u48 48),(R u27 Z1559 27),Z2693,Z3881⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R Z3998 u63 63),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,Z940,(R u37 Z1907 37),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z467,Z4108,Z467,Z467⟩,(R u71 Z1171 71),Z2238,Z3512⟩,⟨Z652,(R u92 Z1437 92),(R u57 Z2499 57),Z3721⟩,⟨Z804,(R (R Z1629 u28 28) u30 30),(R u56 Z2766 56),Z3915⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
