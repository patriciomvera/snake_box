import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109962706092076) (lf 57349) (lf 57349)) (lf 1071953480082866342) (lf 9076798002144061472918) (lf 208915598884972)) (node (node (lf 15944596496403) (lf 15033172035) (lf 15944596496403) (lf 15944596496403)) (lf 106115288719529) (lf 69825364451415) (lf 3309867)) (node (lf 88521223397517) (lf 8523309087) (lf 8121000009) (lf 3228009)) (node (lf 29140078370853) (lf 7315529805) (lf 1974385) (lf 15301640199))) (node (node (node (lf 1630343) (lf 12080242740) (lf 1630343) (lf 1630343)) (lf 132504104607919) (lf 136904298930377) (lf 140204243271902)) (node (node (lf 47830433718291) (lf 125357748158536) (lf 47830433718291) (lf 47830433718291)) (lf 7084382990303170461848) (lf 1585320401457348640) (lf 3211583)) (node (lf 10671579287) (lf 869298094524989600) (lf 15906726059) (lf 3375481)) (node (lf 127005875364007) (lf 1712335) (lf 679987) (lf 102264782405656))) (node (node (node (lf 112711552966797) (lf 125356540198966) (lf 112711552966797) (lf 112711552966797)) (lf 12282405043) (lf 9224371956933029675162) (lf 3244301)) (node (node (lf 1261025489527685140) (lf 131955757547606) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 106115557187741) (lf 15839568068) (lf 3424585)) (node (lf 53328528744465) (lf 98530627489893313900199942) (lf 132507057873125) (lf 3383707)) (node (lf 10994736881380318601250) (lf 132506252353737) (lf 16577781975) (lf 13087506460))) (node (node (node (lf 5435957257) (lf 138550948364346) (lf 5435957257) (lf 5435957257)) (lf 103366241173652) (lf 15101305037) (lf 3375385)) (node (node (lf 1269787) (lf 136355548954736) (lf 1269787) (lf 1269787)) (lf 139100905971869) (lf 135255433986214) (lf 3195229)) (node (lf 123708011454617) (lf 114912455598217) (lf 9298226494919463764140) (lf 12214919222)) (node (lf 97318390292621) (lf 14832672917) (lf 8523833451) (lf 109962437656616)))) (node (node (node (node (lf 872488965) (lf 125355869110316) (lf 872488965) (lf 872488965)) (lf 62126769446959) (lf 16711885015) (lf 139104127525053)) (node (node (lf 29139004497941) (lf 15435874371) (lf 29139004497941) (lf 29139004497941)) (lf 136901614297257) (lf 140202833862875) (lf 3178801)) (node (lf 121508719763613) (lf 11732696719620588290078) (lf 8121098281) (lf 3309933)) (node (lf 55528894341157) (lf 14027432133) (lf 62129856716849) (lf 16107044871))) (node (node (node (lf 22541666230281) (lf 126455917625396) (lf 22541666230281) (lf 22541666230281)) (lf 132504104607917) (lf 1794139) (lf 3195139)) (node (node (lf 47832447049751) (lf 138551887888456) (lf 47832447049751) (lf 47832447049751)) (lf 9150449853405299277976) (lf 1013431976714764496) (lf 3350935)) (node (lf 18144022470681) (lf 680003) (lf 68727060930667) (lf 3473785)) (node (lf 1384489) (lf 1712209) (lf 2023603) (lf 117657945423896))) (node (node (node (lf 1187975) (lf 138550679928886) (lf 1187975) (lf 1187975)) (lf 1482805) (lf 68725718605853) (lf 3260687)) (node (node (lf 84122774184073) (lf 126458870415456) (lf 84122774184073) (lf 84122774184073)) (lf 139100906021045) (lf 15839568068) (lf 3244363)) (node (lf 106113677910173) (lf 8486430125394151096454) (lf 139104127639725) (lf 3539327)) (node (lf 128655344107691) (lf 1728595) (lf 2039929) (lf 123155772080156))) (node (node (node (lf 82209907429036952849055752) (lf 109964048269376) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3691307031) (lf 123709890863261) (lf 3522841)) (node (node (lf 10404369013426501148690) (lf 139654620758136) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4362559543) (lf 8121016421) (lf 3318163)) (node (lf 8265006124671624773776) (lf 972891882211803272) (lf 69826572574767) (lf 12886007872)) (node (lf 8707709976289488486540) (lf 120960373522580) (lf 17114833147) (lf 125355600674856)))) (node (node (node (node (lf 1105927) (lf 138550008840236) (lf 1105927) (lf 1105927)) (lf 35737416572945) (lf 119311441666201) (lf 1139548160517701820)) (node (node (lf 10182836931262867980292) (lf 16643981379) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 136902151184565) (lf 122610245099679) (lf 3424565)) (node (lf 8117414157133615939724) (lf 106115557171361) (lf 1925227) (lf 3309935)) (node (lf 30239321546787) (lf 13758931085) (lf 132507124990128) (lf 16912449543))) (node (node (node (lf 92919001391241) (lf 139650057355316) (lf 92919001391241) (lf 92919001391241)) (lf 1466419) (lf 8255168603) (lf 3326211)) (node (node (lf 118209782161559) (lf 15301640271) (lf 118209782161559) (lf 118209782161559)) (lf 846779546229620890) (lf 6913040483) (lf 3473729)) (node (lf 53330676293663) (lf 1728707) (lf 68727060930661) (lf 3219847)) (node (lf 828759099802173576) (lf 62128917192777) (lf 137455463973042) (lf 138548666662936))) (node (node (node (lf 1433735) (lf 109963645616186) (lf 1433735) (lf 1433735)) (lf 1387137825643986964) (lf 68725718491165) (lf 3358995)) (node (node (lf 88520954912905) (lf 126459138850916) (lf 88520954912905) (lf 88520954912905)) (lf 106115557138605) (lf 7449927719) (lf 3178833)) (node (lf 123708011454623) (lf 44535120453641) (lf 139104396091565) (lf 10470088732)) (node (lf 59926403964965) (lf 1794259) (lf 136905708208312) (lf 138548935098396))) (node (node (node (lf 11879587985) (lf 136352327729216) (lf 11879587985) (lf 11879587985)) (lf 1107986675685277846) (lf 16980353181) (lf 3522845)) (node (lf 119857371906203) (lf 4362526767) (lf 7584145481) (lf 3440993)) (node (lf 6644080675) (lf 1679555) (lf 132507192090855) (lf 13422362631)) (node (lf 385067) (lf 1540282755446358086) (lf 17114816747) (lf 138549740404776)))) (node (node (node (node (lf 581639) (lf 105565196386356) (lf 581639) (lf 581639)) (lf 91882494649641645491159056) (lf 15101272217) (lf 1720444884832075870)) (node (node (lf 12147990677) (lf 17047249022) (lf 12147990677) (lf 12147990677)) (lf 106115288604825) (lf 1843297) (lf 3359031)) (node (lf 6375596055) (lf 106115490054320) (lf 7449960547) (lf 3482023)) (node (lf 88859811084653856798556166) (lf 663631) (lf 1007715) (lf 92369177608216))) (node (node (node (lf 1155085) (lf 109963377180726) (lf 1155085) (lf 1155085)) (lf 3557187603) (lf 16846135515) (lf 3514795)) (node (node (lf 963870386419851398) (lf 16912449615) (lf 963870386419851398) (lf 963870386419851398)) (lf 9224218816401005428890) (lf 1876069) (lf 3227973)) (node (lf 35736342732817) (lf 15369609413) (lf 68726792429613) (lf 3441021)) (node (lf 828759099802173576) (lf 101553901283135817486237712) (lf 16712130743) (lf 100066027552796))) (node (node (node (lf 2214731789) (lf 123157785346106) (lf 2214731789) (lf 2214731789)) (lf 103916265447573) (lf 123709890977949) (lf 3211543)) (node (node (lf 7969714099905612644488) (lf 139653278580836) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139101174472877) (lf 13208364209366475784230) (lf 3408215)) (node (lf 106113677893777) (lf 12101424440460528091144) (lf 130307497500845) (lf 11543830572)) (node (lf 90673421184014633310388236) (lf 14832787653) (lf 8523849851) (lf 102265856147496))) (node (node (node (lf 1812127763) (lf 1597519) (lf 1812127763) (lf 1812127763)) (lf 106115288719541) (lf 53332690034775) (lf 3227943)) (node (lf 51129237020685) (lf 8523358239) (lf 6912811049) (lf 3195235)) (node (lf 24741763391523) (lf 1925315) (lf 140203907735727) (lf 14362001415)) (node (lf 16040468655) (lf 9076798002144061571270) (lf 16846119099) (lf 102266124582956))))) (node (node (node (node (node (lf 286739) (lf 11543371820) (lf 286739) (lf 286739)) (lf 1450033) (lf 9076798001593970114710) (lf 208915598884956)) (node (node (lf 29138736029715) (lf 15033983072) (lf 29138736029715) (lf 29138736029715)) (lf 106115288719513) (lf 69825364418591) (lf 3391789)) (node (lf 121506840682651) (lf 8523276335) (lf 8120999977) (lf 3441003)) (node (lf 29139809902597) (lf 6241755205) (lf 7584211053) (lf 15301927012))) (node (node (node (lf 1122313) (lf 117659824472116) (lf 1122313) (lf 1122313)) (lf 106114751766697) (lf 123709622395033) (lf 1148555360443678942)) (node (node (lf 30238650343447) (lf 126457259802696) (lf 30238650343447) (lf 30238650343447)) (lf 9150449853405433594024) (lf 1585320401457250336) (lf 3244351)) (node (lf 14966579355) (lf 1597507) (lf 16040943787) (lf 3408249)) (node (lf 819750800968704134) (lf 1695943) (lf 1666398938913718322) (lf 105563317338136))) (node (node (node (lf 112160656195725) (lf 126456051843126) (lf 112160656195725) (lf 112160656195725)) (lf 12550840499) (lf 1810525) (lf 3162383)) (node (node (lf 1261021641035644936) (lf 136353804124246) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 139101174472891) (lf 1933541) (lf 3490121)) (node (lf 53330676293657) (lf 98531217785703672605851654) (lf 139104396091627) (lf 3408255)) (node (lf 102816082665643) (lf 123709085524113) (lf 16577781943) (lf 109961632350236))) (node (node (node (lf 3288604689) (lf 139650460008506) (lf 3288604689) (lf 3288604689)) (lf 103366442524820) (lf 16980386013) (lf 3408153)) (node (node (lf 32437673631771) (lf 138554572243056) (lf 32437673631771) (lf 32437673631771)) (lf 139100905906333) (lf 1108016365720617126) (lf 3277149)) (node (lf 123708011454609) (lf 972891882211819716) (lf 1957999) (lf 12482723847)) (node (lf 846773498580123788) (lf 120960776290500) (lf 8523833435) (lf 11274936360)))) (node (node (node (node (lf 1409359877) (lf 126455380754476) (lf 1409359877) (lf 1409359877)) (lf 35737416605737) (lf 14564384921) (lf 139105000063196)) (node (node (lf 29138736029701) (lf 15436636262) (lf 29138736029701) (lf 29138736029701)) (lf 136901614297241) (lf 140202833862871) (lf 3309873)) (node (lf 6936696433977169445004) (lf 11732696716321784971294) (lf 7583899689) (lf 3211631)) (node (lf 55528894275589) (lf 15906513101) (lf 13577312605488510795824) (lf 16107233392))) (node (node (node (lf 40133852274697) (lf 131953475846196) (lf 40133852274697) (lf 40133852274697)) (lf 106114751733905) (lf 6376104027) (lf 3227907)) (node (node (lf 84022336846697872777953286) (lf 139651399532616) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1531963) (lf 1013431976714764448) (lf 3375425)) (node (lf 35736342749213) (lf 811075) (lf 68726792478821) (lf 3506553)) (node (lf 26940786663461) (lf 53331750395977) (lf 2056403) (lf 125354526933016))) (node (node (node (lf 1302673) (lf 105565599039546) (lf 1302673) (lf 1302673)) (lf 1387137825643986964) (lf 68725987057741) (lf 3293455)) (node (node (lf 119307280507029) (lf 131956428636256) (lf 119307280507029) (lf 119307280507029)) (lf 103916399599773) (lf 15839568068) (lf 3260747)) (node (lf 123705863954589) (lf 8486466157489704943750) (lf 139104396091621) (lf 10200743943)) (node (lf 128655344124075) (lf 6107619411) (lf 3080313) (lf 125354795368476))) (node (node (node (lf 10805715081) (lf 117660629778496) (lf 10805715081) (lf 10805715081)) (lf 1396146124410372118) (lf 139103322218653) (lf 3195163)) (node (lf 102815008792731) (lf 4362559535) (lf 6913040457) (lf 3342687)) (node (lf 8265006124671624741008) (lf 745549) (lf 69826438324327) (lf 1597447)) (node (lf 1062952877763674252) (lf 120960776175764) (lf 16980599019) (lf 126455112319016)))) (node (node (node (node (lf 73735) (lf 139649520484396) (lf 73735) (lf 73735)) (lf 62126769446953) (lf 136903762043033) (lf 139104060407996)) (node (node (lf 99516339658901) (lf 16644595832) (lf 99516339658901) (lf 99516339658901)) (lf 101716973658265) (lf 8265145767599913156766) (lf 3473717)) (node (lf 8117414157133615890572) (lf 106115557105825) (lf 7449976939) (lf 3342703)) (node (lf 30239724216359) (lf 15906611405) (lf 1085498367919390896) (lf 16912539772))) (node (node (node (lf 110512261243017) (lf 102266795671606) (lf 110512261243017) (lf 110512261243017)) (lf 3691421747) (lf 6376087579) (lf 3350935)) (node (node (lf 118209782210711) (lf 15435874383) (lf 118209782210711) (lf 118209782210711)) (lf 1126003273486450858) (lf 7181475939) (lf 3506497)) (node (lf 18143888220177) (lf 11953940561512599404548) (lf 68727060930637) (lf 3375485)) (node (lf 101166882300070) (lf 53331750363153) (lf 17114800375) (lf 92369446043676))) (node (node (node (lf 1433759) (lf 12482895930) (lf 1433759) (lf 1433759)) (lf 169328347742228) (lf 12839366271999406604316) (lf 3178773)) (node (node (lf 119309428007061) (lf 131956697071716) (lf 119309428007061) (lf 119309428007061)) (lf 106115557138589) (lf 6912794663) (lf 3211601)) (node (lf 88521223381137) (lf 4899528713) (lf 132507057627309) (lf 11274616839)) (node (lf 59926672416805) (lf 14698602707) (lf 136905708208312) (lf 94569274638376))) (node (node (node (lf 14027202705) (lf 138551351017536) (lf 14027202705) (lf 14027202705)) (lf 9076626847213796245654) (lf 139103053652125) (lf 3178785)) (node (lf 119859250970779) (lf 4362526751) (lf 7584145449) (lf 3490145)) (node (lf 6644097059) (lf 1794253) (lf 140203907735787) (lf 13422878792)) (node (lf 385063) (lf 1540282755446358038) (lf 17114816731) (lf 139649252048936)))) (node (node (node (node (lf 1122439) (lf 12080144436) (lf 1122439) (lf 1122439)) (lf 106114751783085) (lf 16711885001) (lf 140204511772910)) (node (node (lf 98966516727957) (lf 13422420040) (lf 98966516727957) (lf 98966516727957)) (lf 136902151184553) (lf 53332690051153) (lf 3408183)) (node (lf 778271) (lf 106115490054304) (lf 7449960491) (lf 3359091)) (node (lf 100617059377319) (lf 647239) (lf 1007699) (lf 94568200896536))) (node (node (node (lf 9887797121270329483268) (lf 12214460470) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3959873587) (lf 14832853147) (lf 3547567)) (node (node (lf 1253401) (lf 123159664394326) (lf 1253401) (lf 1253401)) (lf 1126002723126591642) (lf 59930162520101) (lf 3211591)) (node (lf 53328528777233) (lf 1026932878649893058) (lf 68726792233005) (lf 3506557)) (node (lf 101166882300040) (lf 123709085556937) (lf 17114783975) (lf 102265050841116))) (node (node (node (lf 5435957261) (lf 125356808634426) (lf 5435957261) (lf 5435957261)) (lf 103366442524850) (lf 16980353243) (lf 3227927)) (node (node (lf 7969822186296669536392) (lf 131956831289446) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 139101174472861) (lf 135255904018630) (lf 3424599)) (node (lf 123705863938193) (lf 114912455614661) (lf 139104127393965) (lf 12080021511)) (node (lf 11068532859376786292748) (lf 14832836805) (lf 8389615723) (lf 105564391079976))) (node (node (node (lf 3422740499) (lf 1695939) (lf 3422740499) (lf 3422740499)) (lf 101717107974313) (lf 69825498701915) (lf 3522857)) (node (lf 10477894764999764770828) (lf 3959873567) (lf 8121098341) (lf 3391845)) (node (lf 29139809902627) (lf 1925339) (lf 140203773485287) (lf 14362402902)) (node (lf 11745452199) (lf 8191327264458147414166) (lf 2072701) (lf 105564659515436))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117659287601196) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 35737416622125) (lf 15101272279) (lf 208915598770268)) (node (node (lf 29139004465171) (lf 15301640259) (lf 29139004465171) (lf 29139004465171)) (lf 136902151184567) (lf 105785658228184424664121374) (lf 3440941)) (node (lf 121506572230805) (lf 8523276319) (lf 6778593321) (lf 3178861)) (node (lf 55528894308389) (lf 7315628109) (lf 7584211025) (lf 15435874311))) (node (node (node (lf 22541666164741) (lf 123157382692916) (lf 22541666164741) (lf 22541666164741)) (lf 132503030833321) (lf 136904298930329) (lf 3162371)) (node (node (lf 47830836387863) (lf 131954818023496) (lf 47830836387863) (lf 47830836387863)) (lf 9150449853405433594008) (lf 1585320401323032608) (lf 3277119)) (node (lf 14966579351) (lf 565315) (lf 16846250155) (lf 3424633)) (node (lf 1035923583082487942) (lf 1827023) (lf 2056439) (lf 13087473688))) (node (node (node (lf 112161729937549) (lf 131953610063926) (lf 112161729937549) (lf 112161729937549)) (lf 12550856883) (lf 68725987057755) (lf 3211535)) (node (node (lf 1261025489527685128) (lf 138552827412566) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 103916399665325) (lf 15839568068) (lf 3162443)) (node (lf 53330676293649) (lf 127008023060679) (lf 139104127639781) (lf 3441023)) (node (lf 129205167038635) (lf 132505178546321) (lf 16577650871) (lf 10469629980))) (node (node (node (lf 5436088337) (lf 12885450816) (lf 5436088337) (lf 5436088337)) (lf 1499191) (lf 15101304989) (lf 3424537)) (node (node (lf 10404368998033204142098) (lf 139654083887216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 7084401006900703232156) (lf 1108016365720617126) (lf 3211615)) (node (lf 7084274890716363292816) (lf 972888033719779464) (lf 69826572574827) (lf 12483354682)) (node (lf 1062952877965025450) (lf 120960776290452) (lf 8523833403) (lf 117659019165736)))) (node (node (node (node (lf 2483101701) (lf 131952938975276) (lf 2483101701) (lf 2483101701)) (lf 35737416605713) (lf 136904298930391) (lf 139105000063164)) (node (node (lf 29139004465157) (lf 16107044931) (lf 29139004465157) (lf 29139004465157)) (lf 106115288703145) (lf 140202833862815) (lf 3375413)) (node (lf 8117288054694580748428) (lf 1581121) (lf 8120770601) (lf 3244399)) (node (lf 88255274378863047984037892) (lf 14832738501) (lf 132507192107217) (lf 16643981319))) (node (node (node (lf 40134926082057) (lf 136351522422836) (lf 40134926082057) (lf 40134926082057)) (lf 132504104607913) (lf 6241869907) (lf 3252619)) (node (node (lf 84023517546408279781031942) (lf 14362001487) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3959775259) (lf 1013431976446263456) (lf 3408193)) (node (lf 35736342749209) (lf 1614019) (lf 59930565189677) (lf 3539321)) (node (lf 3288670245) (lf 62128917192781) (lf 2056371) (lf 131951596797976))) (node (node (node (lf 1433745) (lf 12482797626) (lf 1433745) (lf 1433745)) (lf 169328347856932) (lf 53332555702301) (lf 3326223)) (node (node (lf 88520954929289) (lf 136354475212896) (lf 88520954929289) (lf 88520954929289)) (lf 139100906021037) (lf 1892455) (lf 3293515)) (node (lf 106113677910169) (lf 1646665) (lf 132507057823917) (lf 10201653272)) (node (lf 1417261) (lf 5839151123) (lf 16712122584) (lf 126454307012636))) (node (node (node (lf 11879456905) (lf 125357211287616) (lf 11879456905) (lf 11879456905)) (lf 828762948696850582) (lf 16980353229) (lf 3244315)) (node (lf 120409073885339) (lf 4362559519) (lf 6913040425) (lf 3375457)) (node (lf 2617548835) (lf 876621) (lf 110620845065368920025317422) (lf 1105987)) (node (lf 1062952877965025420) (lf 1761367) (lf 16980599003) (lf 131952670539816)))) (node (node (node (node (lf 188423) (lf 100067638165556) (lf 188423) (lf 188423)) (lf 62126769446929) (lf 15101272265) (lf 2089087)) (node (node (lf 10537345173) (lf 16912449603) (lf 10537345173) (lf 10537345173)) (lf 136901614280873) (lf 9371954918371161129118) (lf 3506485)) (node (lf 270367) (lf 106115288670369) (lf 7315742819) (lf 3441009)) (node (lf 56628540153895) (lf 14832738445) (lf 132507124760752) (lf 17046757502))) (node (node (node (lf 756688309946753158) (lf 12214362166) (lf 756688309946753158) (lf 756688309946753158)) (lf 3959857203) (lf 14967087323) (lf 3416479)) (node (node (lf 819742003801809030) (lf 16107044943) (lf 819742003801809030) (lf 819742003801809030)) (lf 1126003273486450842) (lf 6778806307) (lf 3522881)) (node (lf 35736342732825) (lf 13758963909) (lf 68727060930605) (lf 3391869)) (node (lf 96768366002312) (lf 62128917192721) (lf 16712130791) (lf 94568469331996))) (node (node (node (lf 927837191354318982) (lf 13893058618) (lf 927837191354318982) (lf 927837191354318982)) (lf 101716973740181) (lf 12839492372788972978204) (lf 3195157)) (node (node (lf 119309428072601) (lf 136354743648356) (lf 119309428072601) (lf 119309428072601)) (lf 139101174472885) (lf 61029808365639) (lf 3244369)) (node (lf 106113677893785) (lf 44535120437257) (lf 139104127590605) (lf 11275395112)) (node (lf 11068262641749675245580) (lf 14832836819) (lf 16711876792) (lf 98967321215016))) (node (node (node (lf 1543675923) (lf 13422362691) (lf 1543675923) (lf 1543675923)) (lf 1107986675685179542) (lf 9298167940976811278492) (lf 3457315)) (node (lf 1286173) (lf 8523358263) (lf 8121016393) (lf 3514795)) (node (lf 6644129827) (lf 1925325) (lf 140203907735783) (lf 1105999)) (node (lf 909359) (lf 1540278906820018198) (lf 17114816699) (lf 98967589650476)))) (node (node (node (node (lf 1237127) (lf 13087703092) (lf 1237127) (lf 1237127)) (lf 106114751783081) (lf 14564270233) (lf 140204511772894)) (node (node (lf 1237015) (lf 117661166649416) (lf 1237015) (lf 1237015)) (lf 136902151184537) (lf 53332690051105) (lf 3522871)) (node (lf 10805829787) (lf 106115489988768) (lf 109412288176133265261609002) (lf 3391859)) (node (lf 127005338443943) (lf 778319) (lf 1007667) (lf 98966247473176))) (node (node (node (lf 9887797121271134789636) (lf 117659958689846) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3691405347) (lf 14967070875) (lf 3178761)) (node (node (lf 18143619768341) (lf 125358687682646) (lf 18143619768341) (lf 18143619768341)) (lf 106115557187765) (lf 7315693605) (lf 3227975)) (node (lf 53330676293661) (lf 1630279) (lf 110016824881924623630630988) (lf 3539325)) (node (lf 1400875) (lf 132505178579145) (lf 17114783959) (lf 105563585773596))) (node (node (node (lf 2214731785) (lf 126456320278586) (lf 2214731785) (lf 2214731785)) (lf 846777897163571348) (lf 14832853149) (lf 3277079)) (node (node (lf 7969822190145161576584) (lf 136354877866086) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103915996946589) (lf 135255904018598) (lf 3490135)) (node (lf 123708011454621) (lf 119310502125765) (lf 8855504637150434525356) (lf 12080701492)) (node (lf 11068532857727317475340) (lf 14832836757) (lf 8389615707) (lf 11274838056))) (node (node (node (lf 82814444134824463330082835) (lf 14362001475) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 101717107974297) (lf 69825498701911) (lf 3195179)) (node (lf 10478164982626875818004) (lf 8523309111) (lf 7584129097) (lf 3457381)) (node (lf 29140078338083) (lf 1053962173398220994) (lf 9372026984762365821102) (lf 15033171975)) (node (lf 16040452267) (lf 9076798002144061571222) (lf 68727732019293) (lf 11543273516))))) (node (node (node (node (node (lf 1589382) (lf 123156845821996) (lf 1589382) (lf 1589382)) (lf 35737416622121) (lf 14564384969) (lf 139105067180221)) (node (node (lf 15944596496389) (lf 15302418532) (lf 15944596496389) (lf 15944596496389)) (lf 101717107875993) (lf 105785658223678075989245982) (lf 3522861)) (node (lf 103914654638229) (lf 11732417493144888000542) (lf 8121098313) (lf 3195245)) (node (lf 29140078338053) (lf 6241755149) (lf 7584210993) (lf 15436144742))) (node (node (node (lf 40133852209157) (lf 125356405981236) (lf 40133852209157) (lf 40133852209157)) (lf 106114751766673) (lf 9150593986187843141784) (lf 3187075)) (node (node (lf 47832447000599) (lf 136352864600136) (lf 47832447000599) (lf 47832447000599)) (lf 9150418326558640242840) (lf 123710025212121) (lf 3326271)) (node (lf 1318945) (lf 581699) (lf 1941613) (lf 3449251)) (node (lf 1035927981531652230) (lf 1958095) (lf 2023635) (lf 109961363914776))) (node (node (node (lf 9961593105864873607174) (lf 136351656640566) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102266796671155) (lf 53332555816989) (lf 3244303)) (node (node (lf 1261025489527668744) (lf 125359358771296) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 103916399665309) (lf 1876164) (lf 3195211)) (node (lf 87045020344130017658339344) (lf 7896134315035445444742) (lf 130307900350637) (lf 3506559)) (node (lf 128654538801323) (lf 8265082710607389065360) (lf 9372063017957162926262) (lf 117658213859356))) (node (node (node (lf 5436219409) (lf 13087801408) (lf 5436219409) (lf 5436219409)) (lf 3691405335) (lf 139103322218701) (lf 3490073)) (node (node (lf 10404369013426501156891) (lf 138555109113976) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 9298023808193998979228) (lf 7584145509) (lf 3277151)) (node (lf 8264866511433774596240) (lf 972891882211819656) (lf 69826572574823) (lf 12885426183)) (node (lf 1062946280693907596) (lf 118761350267028) (lf 8255266875) (lf 123156577386536)))) (node (node (node (node (lf 2483200005) (lf 136350985551916) (lf 2483200005) (lf 2483200005)) (lf 62126769446957) (lf 136903762043081) (lf 139104999932092)) (node (node (lf 10182728842672787832836) (lf 16107724912) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 106115288703129) (lf 140202699612375) (lf 3391797)) (node (lf 8117414157133615939732) (lf 175926222913568) (lf 13282160192310947151912) (lf 3285391)) (node (lf 1368103) (lf 15906480325) (lf 132507124990160) (lf 16644104312))) (node (node (node (lf 79791760605864921497911300) (lf 138550545711156) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 132504104607889) (lf 6241869851) (lf 3285391)) (node (node (lf 100615985504407) (lf 15033172047) (lf 100615985504407) (lf 100615985504407)) (lf 11585104749883086422042) (lf 1013430876934635680) (lf 3440961)) (node (lf 53328528793625) (lf 1630403) (lf 68726792478765) (lf 3187075)) (node (lf 10920688686960707141640) (lf 53331750395921) (lf 1728691) (lf 136349643374616))) (node (node (node (lf 1302663) (lf 13087752250) (lf 1302663) (lf 1302663)) (lf 169328347856916) (lf 68725987057693) (lf 3457297)) (node (node (lf 119307817394327) (lf 138553498501216) (lf 119307817394327) (lf 119307817394327)) (lf 139100906021021) (lf 7449927751) (lf 3342667)) (node (lf 123705863954585) (lf 5436416071) (lf 139104396091597) (lf 10469212167)) (node (lf 59926672416811) (lf 1761491) (lf 16712122552) (lf 131951865233436))) (node (node (node (lf 14026940553) (lf 131954281152576) (lf 14026940553) (lf 14026940553)) (lf 1107986675685277862) (lf 14832738461) (lf 3490077)) (node (lf 102265185861787) (lf 8523358267) (lf 8121098343) (lf 3408225)) (node (lf 2885984291) (lf 12175328519692063703106) (lf 110621361574202983892762670) (lf 1597575)) (node (lf 401455) (lf 47834326425623) (lf 16980598971) (lf 136350717116456)))) (node (node (node (node (lf 319495) (lf 102266661453876) (lf 319495) (lf 319495)) (lf 91882494582086001678942224) (lf 16711950553) (lf 8523833455)) (node (node (lf 12147957909) (lf 16913031292) (lf 12147957909) (lf 12147957909)) (lf 136901614280857) (lf 9371950412022486253726) (lf 3522869)) (node (lf 253975) (lf 869298094524989600) (lf 7315742763) (lf 3457393)) (node (lf 56628540137507) (lf 15906480269) (lf 132506990543024) (lf 85772107743256))) (node (node (node (lf 900803498022609030) (lf 13087719478) (lf 900803498022609030) (lf 900803498022609030)) (lf 3557187619) (lf 14832853203) (lf 3449251)) (node (node (lf 963857191877664902) (lf 16643981391) (lf 963857191877664902) (lf 963857191877664902)) (lf 1126003273486385306) (lf 106993846205060452603936802) (lf 3547567)) (node (lf 53328528777241) (lf 15369576645) (lf 68726792429645) (lf 3416479)) (node (lf 101166412513416) (lf 101553310987325458780586000) (lf 16712130775) (lf 98966515908636))) (node (node (node (lf 1187857) (lf 117660227125306) (lf 1187857) (lf 1187857)) (lf 103915996995733) (lf 15101305051) (lf 3227925)) (node (node (lf 6789122479188201341064) (lf 138553766936676) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115557073053) (lf 61029808136231) (lf 3359063)) (node (lf 123705863938201) (lf 5436416009) (lf 139104127590573) (lf 11543085063)) (node (lf 11068532859376786292772) (lf 14564352197) (lf 2056315) (lf 100066832859176))) (node (node (node (lf 5570207763) (lf 13423370312) (lf 5570207763) (lf 5570207763)) (lf 1107986125593821334) (lf 1826911) (lf 3178789)) (node (lf 51129505521677) (lf 8523358255) (lf 8121016361) (lf 3539297)) (node (lf 87650737709102135901454371) (lf 1794243) (lf 132507192058031) (lf 1695879)) (node (lf 11879702695) (lf 1540282755446259734) (lf 16846250171) (lf 100067101294636)))) (node (node (node (node (lf 1368199) (lf 109963242962996) (lf 1368199) (lf 1368199)) (lf 132503030849705) (lf 16711884953) (lf 140204511707358)) (node (node (lf 30238247673875) (lf 123158724870216) (lf 30238247673875) (lf 30238247673875)) (lf 136901614182553) (lf 1585320401457348688) (lf 3359035)) (node (lf 10805829783) (lf 106115221553312) (lf 16040960235) (lf 3252619)) (node (lf 127005875314855) (lf 909391) (lf 811091) (lf 100065759117336))) (node (node (node (lf 95118293082253) (lf 123157516910646) (lf 95118293082253) (lf 95118293082253)) (lf 3691405331) (lf 16846119067) (lf 3195149)) (node (node (lf 18143619751945) (lf 126458199326806) (lf 18143619751945) (lf 18143619751945)) (lf 106115557187757) (lf 13134568224772871192612) (lf 3342663)) (node (lf 35736342700049) (lf 56630687899719) (lf 110016382146554406048989228) (lf 3359103)) (node (lf 58827831861283) (lf 132506252353741) (lf 17114783927) (lf 10469531676))) (node (node (node (lf 3288473609) (lf 131953878499386) (lf 3288473609) (lf 3288473609)) (lf 101167217918100) (lf 139103053766813) (lf 3326231)) (node (node (lf 7969822190145161560200) (lf 138553901154406) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 139100905971885) (lf 130857387475110) (lf 3539287)) (node (lf 106113677861009) (lf 119311039013063) (lf 9298240007368015970476) (lf 12214255623)) (node (lf 11068532859376786243596) (lf 14564237461) (lf 8389615675) (lf 13087604776))) (node (node (node (lf 1220629) (lf 14362894422) (lf 1220629) (lf 1220629)) (lf 136901614297269) (lf 53332690001951) (lf 3244331)) (node (lf 10478164982626875817996) (lf 8523309103) (lf 7584129065) (lf 3359079)) (node (lf 55528894275619) (lf 6241787981) (lf 9372022478413690945710) (lf 15033491552)) (node (lf 16040452263) (lf 9076770979996205891734) (lf 1711436586065690716) (lf 13087637548))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23ae27d84e911b5 0x23ac46884ef11a5 0x23b619b83e291d7 0x23be22384790941) (w 0x23c61d6844d0949 0x6e2479c0a707e9 0x52c02a48f5833e 0xb4412d414b82b6)) (q (w 0x190c397868882b7 0x1a3a47bc047042e 0x23ee39188f98e6e 0x18c600286330c61) (w 0x1a4247ec5df0c01 0x118c30548ff8c6e 0x18ac38f86c89203 0x982481c00506de))) (q (q (w 0x152c261490580fe 0x1ad631d86b4920f 0x6d2484c233049d 0x63c011890b8406) (w 0x1bf638c86fc921b 0x18ae002862d0c55 0x11c31487310c89 0x1c9c357462d800a)) (q (w 0x97a488c725121f 0x21dc003491384fa 0x1d0434c48778ee6 0x1bfe3a086fe922b) (w 0x97a48bc2950b9d 0x107c2e84919812e 0x247639b87349237 0x8d4127491f8d5a)))) (q (q (q (w 0x248e47f87389243 0x173a492c1850499 0x153426149278b66 0x24ae14d85ce9253) (w 0x24b60a8816300a9 0x932497c1890499 0x113c25049318302 0x11c319864c9267)) (q (w 0x24d604c82608c9b 0xbc321872f0c79 0x53418f4937808e 0x1c6c2d14939845a) (w 0x1a3c39b86628e37 0x24f61e783f89277 0x16c234bc63b0d2d 0x1c9c36d493f87a2))) (q (q (w 0x67c27047458e8a 0x250e23886109283 0x12824a2c135061d 0x48405a494788fa) (w 0x1c9639387249293 0x9c24a5c5ef0b61 0x90412d494d8482 0x1cfe3a0873e929f)) (q (w 0x7b24a8c13d0941 0x18ec34e41ed8072 0x254e2dc85d28d3b 0x136a4aac2c904b5) (w 0xf3c1ff49578a3e 0x256e356830e92b3 0x257639a87370ddd 0x1bd4379495f8942))))) (q (q (q (q (w 0xc3a4b0c6b30de7 0x16d42e74963923e 0x259e23183e492cb 0x183a4b4c5e90c19) (w 0x11941f2496b88e2 0x25be2a384c292db 0x131a4b8c5a70b99 0x16d42e6497387ae)) (q (w 0x25de20b85cc92eb 0x25e6120827f04bd 0x173a4bdc37b08e9 0x1b1a4bec25f0b52) (w 0xdbc322897f8e62 0x1d043304981808e 0x10242e846998d32 0x48c07849838b6e))) (q (q (w 0x261e39f86ec930b 0xa542ea49898c32 0x263613f89529317 0x6da4c7c22d0b29) (w 0x16cc48b4991851a 0xa3c14987da9327 0x265e1168590932b 0x1a4ccc09704c5)) (q (w 0x12ba427c84f0eca 0xf041b3499b8782 0x267e121825a933b 0x20624d0c33706c9) (w 0x1a4d1c2930532 0x131a3efc7df0eaa 0x1cc433e49a5866e 0x269e47c86ac8cfb)))) (q (q (q (w 0x20324d4c5570c19 0x21ba4d5c7fb045a 0x26ae4d58223044a 0x6c24d6c2250369) (w 0x17524d7c223051a 0x1c9c34249b1853a 0x1e3c44980068d0b 0x1e2c44780069127)) (q (w 0x1a424d9c22d111f 0x1cdc34146858d0a 0x19ae398866a8d07 0x1a4dac34509c1) (w 0xff2433c76910ce 0x3624dbc48b0b7a 0x18dc37849b982c2 0x26ee1e883e48c6f))) (q (q (w 0x131a4dec5510c19 0x1cdc37d49bf865a 0x1d643ff80068df7 0x270610e80548fff) (w 0x6da338c63b0ce1 0x16a413a49c3803e 0x27160cd827584da 0x1c196832f06c9)) (q (w 0x27262df861a938f 0x9424e5c0230375 0x1e9400349cd8466 0x1bbc25147a58e9a) (w 0x27462d282b4939f 0x16dc1a549d384e2 0x177c30149d58b6a 0x26fe4df800693af)))))) (q (q (q (q (q (w 0x27662ec85390c01 0x1a4edc911061d 0x17041ff481d903a 0x17a430549dd868a) (w 0x27862ba861a93bf 0x256e347863512b5 0xe3430549e384a6 0x8940dd438f871e)) (q (w 0x279e2a8861293cb 0xcdc4f4c54b0995 0x27b62d985cc93d7 0x1cca4f7c19b00a9) (w 0x1d4400349f18e7e 0x20763ae881c8ea3 0x172a3a8c7c10ea1 0x1a3c31ac6350e46))) (q (q (w 0x11c416d860e8d1f 0x27ce2f6837c8f83 0xeec25749f58bd6 0x1dfc441800693ef) (w 0x77c28b81c09107 0xb3c30741d583aa 0xdbc31986ce8a2f 0x3ac4e946338cbe)) (q (w 0x55c06c465f848a 0x27e61e783e493a7 0x187241bc837000d 0x21ba4fdc48b0b7a) (w 0x1a4fec86d0a96 0x276c2e5487b90f6 0x18e631c866e93b7 0x100a337c6c706dd)))) (q (q (q (w 0x70c15949ff868a 0x280e07582b49403 0x180a500ca0100aa 0x15ac30c4a058b3a) (w 0x7fc0fc81b8940f 0x15e410f859483f3 0x48c21e8494843f 0x150c2a789f29413)) (q (w 0x1ce24f9c6130c1e 0x17643004a0b8e4e 0x283e3988628941b 0xdba508c2350499) (w 0x152313c6270d8a 0x2782117c22f0442 0xd1426d46c58bd2 0x284e1e883e293c3))) (q (q (w 0x183a50ac0af00a9 0xf441f44a1785aa 0x189439786529433 0x152329c005011e) (w 0x1c3c3524a1b80e2 0x11c1858a1d8c92 0x267e15e899e943f 0xad2510c43b01e1)) (q (w 0x1d0436b4a23848a 0x286622d8a188daf 0x28960a189630c01 0x27cc306838d13e9) (w 0x5400b826a93e7 0x289e47d824e93eb 0x24c24dac5c11369 0x7140f54a29846a))))) (q (q (q (q (w 0x243c33241eb859a 0x13162a684c4921f 0x1cac333c6f50ccd 0x4840794a2b8182) (w 0x22643ca8006945b 0x72e0fd81ca9133 0x1b8c1b7862f0d95 0x1b2e11685968c5f)) (q (w 0x2262066c0cd0361 0x289c2e546e38bd2 0x28be01680c6944f 0x28ba518c4210b99) (w 0x2c41384a33826e 0x28de16d8612946b 0xffa207c40f0b99 0x1b241b74a398162))) (q (q (w 0x28ee1d884a48d93 0x173a51ec28d04b5 0x67c1374a3f8b4a 0x290e01181b49483) (w 0x11c368872f0c85 0x48c0794a458772 0xf8c06983e8948f 0x26412e40d38b56)) (q (w 0x292e04b825c9493 0x1732526c29f1235 0x24ec0634a4f883e 0x8d40c2824b14a3) (w 0x191632280468497 0x26a31dc63b0cd1 0x1c9c3324669820e 0x294e29886008ccb)))) (q (q (q (w 0x89e113821b00a9 0x18b252ac1851399 0x93252bc0a3013e 0x8c0d84a598466) (w 0x2976169826294b7 0xfaa31ac6350e69 0x110239ac465082a 0x11c41f24a5f88b6)) (q (w 0x298e119826a94c3 0x93a532c29b0ba9 0x29a60638a679276 0x29ae062890f061d) (w 0x9da4a6c27f1299 0xb141304a6d831e 0x1b3c1b74a6f8486 0x29c614682628d9f))) (q (q (w 0x177c539c44f0c05 0xfac1e7842694eb 0xe540214a7787d2 0x29ee2da85d294f3) (w 0x29f603580d1006d 0x98a53fc5b90b9d 0xf4c24a4a81852a 0x2712541c3ff0802)) (q (w 0x153c30549c58502 0x18de31b86da950b 0x1b6e2dd857509b5 0x1235cc71f0d71) (w 0x44a312c72f0c4a 0xfc201fc03f02a6 0x71a543c3cb08f2 0x11dc1fe4a898a46))))))) (q (q (q (q (q (q (w 0x18d45024a8b813a 0x1a445058602951b 0x282e5468a268d23 0x180a3b2c76500a9) (w 0x932546c5d90c6a 0x21fc003468f8d1e 0x2a3e01981b690ff 0x1652548c6350c09)) (q (w 0x130a549c3a70742 0x169430f45418a82 0x6243d5461f8c42 0x2a5636b87208c43) (w 0x1dca4e0c22b1381 0x228a54bc7550a1a 0x1faa54cc7e109ee 0xd8a54dc50d09ea))) (q (q (w 0x2a6254ec32d065e 0x8cc4984a999536 0x6240c087e89537 0x27862e089e0953f) (w 0xfe2550c56309b5 0xdf221bc437086a 0x16542cb83930a3e 0x1a462ec86909547)) (q (w 0x27ba552c19b04dd 0x27be138826f015e 0x20da445c88b000d 0x110c54648378ec2) (w 0x2aa614c8320954f 0x1a555c2bf0639 0x2a74551437786ee 0x218c23e8856953b)))) (q (q (q (w 0x10ec15a4aa390b2 0xb5c18e44398872 0xe540224aad8452 0x61440443958216) (w 0x2ac60c781b4955f 0xac615b85ad0561 0x11a15bc70f0c91 0x1c3e1848649943a)) (q (w 0x100250ec02301b1 0x180a559c5c1068a 0x169c2004ab58bb2 0x110c30143fb87f6) (w 0xe8425644018bb2 0x15ec30d44ad874a 0x190c3978672956f 0x100a0a3c047028e))) (q (q (w 0x8a418e46738b52 0x120c24089809573 0x120e07882b48903 0x138a4f2c03313c9) (w 0x71415944e38aea 0x2af61228abb8bee 0x2aee12282cb1575 0x1d9255fc03301bd)) (q (w 0xa0c18d476590aa 0x2b06245862290ab 0x7c3ca85bf04ed 0x2cc1384ac3803a) (w 0x1cfc3904ac58b8a 0x1b1c398870a958f 0xaca363c36f0ada 0x3941574ac98bee))))) (q (q (q (q (w 0x1c6e3a0871a81cb 0x17fa565c03310d1 0x1a7a566c5d90c6a 0x18d4300469f8e82) (w 0x2b4611a8a26959f 0x234a569c07f1399 0x1256ac5030a12 0x25fc37246298c52)) (q (w 0x29c13546e586de 0x2b5e140831692ff 0x18aa183c649060d 0x192611c82370306) (w 0x1962311c5630c45 0x11a002c005141e 0x122c25542b7856e 0x221e44380068cb3))) (q (q (w 0x25221e1c3c300a9 0xe945044949803a 0x283e00d8a7c9413 0xd220fec1fd1511) (w 0xe9c2bf4349865e 0xd1e19783468aff 0x124a1a5c32f0695 0xe9424b4493874a)) (q (w 0xe9e1d3857c892f 0x125219dc32d0675 0x7c0d343a5874a 0x68e00f81a2834f) (w 0x2d20d2c01f0349 0x7405c40b5803a 0x2de00e80b68173 0xda1d0c3a1078d)))) (q (q (q (w 0x6c01a40378036 0xf1e19789d4806b 0x28fa24ac5b91299 0x54056457d8536) (w 0xede1cc83b6815b 0xd0a1a0c0190681 0x4c01743438032 0xc961928332805f)) (q (w 0x121a199c39d0909 0xe7c2b74485873a 0x15b61cf856c890f 0x12da1dcc3990771) (w 0x5c0cc44b78656 0x2ae00a80aa8333 0x297a0f5c54903d5 0x8a4555456f87a2))) (q (q (w 0x24e614c8938929b 0x24da4eac28914fd 0xcb44f949378026 0x1b1e1cf86c693e7) (w 0x295a500c2451401 0x2a4c54e4a3f802a 0x27be14389ee94af 0x11a323c647008d)) (q (w 0x192c02346438c86 0x1a63278068808f 0x5da03ec65100f9 0x1b341b741778cea) (w 0x12de37c84b686df 0x168a28ec7030a39 0x1d0403e45a38e3a 0x192e38c871680fb)))))) (q (q (q (q (q (w 0x5da034c71900d1 0x1bd436141778e32 0x194637a86dc8c9f 0x1b022d1c7370b45) (w 0x1adc34346758e4e 0x19ee35b867a8d0f 0x18fa321c72f0c85 0x1cc432a463f8e62)) (q (w 0x1ade39886e08cab 0x18a2360c7310e0d 0x1cc433746298e62 0x12de39884b68cdf) (w 0x195a35ec71f0d79 0x1c7c32d46578e3e 0x19e638f86788cb7 0x11a361c71f0e01))) (q (q (w 0x1ba41b740478dd2 0x1a9e35486a686df 0x1a196c32d000d 0xcc4003437186e2) (w 0xde61bc80068663 0x1a191c323000d 0x1dac003432f865e 0x1b3643c80068d53)) (q (w 0xdf2003c897000d 0xc9c1a0437d8ede 0xd0e19383428683 0xd0a1a0c39b0681) (w 0x1ddc43d43438736 0xd261d183488dbb 0xd2a1a3c3a3068d 0xe8c1e3434b8746)))) (q (q (q (w 0xc8e3b683228747 0x1aa2197c021065d 0x1dd436643c78022 0xdf63bb837c8d53) (w 0x221a2b7c5ed0add 0x1e1c44546cd8f06 0x1ba63bd887e8dc3 0x2802003c793000d)) (q (w 0x170c4a046f58596 0x1b2429b818c8df3 0x636312862b0cee 0xfa233bc6dd00a9) (w 0x16bc1f44701865a 0x35c20580b88e07 0x16ac1f3470781be 0x11442ed86c88e2f))) (q (q (w 0x1c6630286010892 0xad238ec5a913a1 0x17d4159471f8bea 0x1cbe1c883e88e4f) (w 0x1cc611b82390c55 0x69239bc5f90881 0x91413682710b86 0x9b61118aa8834b)) (q (w 0x86c11380af0349 0xafc141826d062e 0xf442448736834b 0xc8c354862c8437) (w 0x1dae32686ea8e83 0x1dbe10485291301 0x31a3bbc5ab07c9 0xba43fc4879921e))))) (q (q (q (q (w 0x21fe23b861c90f7 0x1372443c2e9109d 0xeb44c044dd8ac6 0x222e16c89e6875b) (w 0x225e32386bd0685 0x173a487c3310b61 0x1d141f849d1850a 0xb6c08949e78c32)) (q (w 0x136c0ff81a29403 0x13840ff83a694bf 0x9fc4a743a789b6 0x2cc1d283f8929f) (w 0x29f636b86608167 0x1f22207c5b7081d 0x1b42544c143026a 0x191a549c3b90c4e))) (q (q (w 0x2a8254ec2f705f2 0x2a861f88619067a 0x2482059c0b307fd 0x604557495b92b6) (w 0x2abe2a8888e9557 0x20dc56cc5b913a1 0xb86170860e95b7 0x2b762f585450c21)) (q (w 0x186256fc27904b5 0x49405b45678ace 0xd8c037803495c3 0xcac38d436586ca) (w 0xe7430c4ae38652 0x140564ae5873e 0x4b408c80c0800b 0x2b9e2ab86108233)))) (q (q (q (w 0x2b7a574cad11039 0x84c4ed4adf8482 0xe641ce84a295d7 0x2bbe08b80c095db) (w 0x312578c55711a5 0x1912009c0150026 0x2022579c3050606 0x2bc257ac80d0a96)) (q (w 0x152c4474af18aa2 0xa409980c695ef 0x2bee177886695f3 0x184c57bcaf70d99) (w 0x2bfe2a5860a95fb 0x191a488c9110b95 0x28ac2e54b01827e 0x27fe2e089fe9457))) (q (q (w 0x2602581c20f0fa5 0x2c1645888850f02 0x114a583c9f50ebd 0x9e452e44538c5e) (w 0x2c2609f830e8c5f 0xdbc3844b0b8422 0x5ec314436f8a7e 0x14fa384c6450a7f)) (q (w 0x93432280830116 0xbac1768b0b1242 0x14fe11a86b50d2e 0x2c363a787bf1301) (w 0x2c3e36484b50c55 0x172a582c4c31609 0x2b1c2e547258e4a 0x2c4619786da958f)))))))) (q (q (q (q (q (q (q (w 0x38e071812901f9 0x97a4a2c2131289 0x16cc5184b138482 0x26264c4849e9463) (w 0x297e2da8a5f09c1 0x2c5611482d10641 0x2a8636b873f1541 0x1bc258bc47d0c31)) (q (w 0x158c30d4b198cca 0x2c7616987ba9637 0x24f24b1c9630c09 0x8fc3144b1f8916) (w 0x2843164b21847a 0xf344814b23814a 0x9f41394b258796 0x68450a4b278482))) (q (q (w 0x2856141826f04e2 0x31a594c089049d 0x1dda595c025010e 0x12aa38bc717071a) (w 0xf0a596c4570912 0xf0e25584af091a 0x9c2384c1830e11 0xb1412d4b2f848a)) (q (w 0x942599c2431663 0x7ec0e34b358316 0xc3c006887883f7 0x2cca43cc08b13c6) (w 0xb040784b37852a 0x212259cc2bb0566 0x130a59dc8330bbe 0xe3c19d495792ae)))) (q (q (q (w 0xf941c6833a967b 0x2cfe231860e871b 0x13024bec29512f9 0x3024f9c54b13e6) (w 0x17a42d84b41826e 0xf3c2d84b438b66 0x2d1e20b85d0968b 0x17324bfc19512fd)) (q (w 0x8ac1904b498812 0x2d2e20d85cc8457 0x116c3074b4d8b6a 0x8cc4924b4f8bda) (w 0x2d4614485ce924b 0xfca5a9c33d07ed 0xed41d64b558b42 0xed622d83e4875b))) (q (q (w 0xf8a5abc5e31301 0x17845ab4b59879e 0x2a0c2d78ac496af 0x25842514ac587fe) (w 0x2d6e09280b492c3 0x2d7637b86b5061d 0x2d6e1ff8b5b07f1 0x138a5afc3b10945)) (q (w 0xb4456f4b618b76 0x11f423f8a1e95bf 0x2d961a18a8696c7 0x2d9e2dc828b0ba5) (w 0xf345b4c65b0155 0x2db603a80aa96d7 0x24ca4f8c9f11419 0x1a5c1264b6f826e))))) (q (q (q (q (w 0x257e4af860296e3 0x19261298649049d 0x15a62b485651301 0x18025b9c41b0ba5) (w 0x1dbc4c08b758bb6 0x14a45ba4b778412 0xbdc17c898096eb 0x2dee144896496f3)) (q (w 0x2df63988083049d 0x2dfe32286470c52 0x9345c0c08b0e61 0x110c1f24b8384a6) (w 0x29465288252970b 0xfd25c3c089026a 0x11e44c04b89867e 0x247436c4b8b88fe))) (q (q (w 0x2e3e2d985d0971b 0x2e461088145061d 0xbc45c9c1451301 0x1b225cac30f05e6) (w 0x180c3008385088a 0x2e662ee8602972f 0x180a5cdc2230365 0x2e362ee8a87171a)) (q (w 0x13825cecb2104d5 0x2644b64b9f8b6a 0x10242db8b5a9743 0x2d6a5d2c3cf1747) (w 0xa440ad4ba7879e 0x2ea636b83f682b7 0x6460c981910c59 0x1dba316c33f07ed)))) (q (q (q (w 0x2eae10a876f8a66 0x216e3fc853910b5 0xc3a5d6c5b312ed 0x14ec10b4baf8286) (w 0x176c2ee876f1302 0x190c34486030c0a 0x176c29786008edf 0x2ddc36782171763)) (q (w 0x1a243b784450896 0xbc4179864d0c86 0xf3c20483e48edf 0x2ed60be8b7e9767) (w 0x2ede135818f036d 0x2ee6030805d0945 0x43a554c1551551 0x52402a4395872a))) (q (q (w 0x8b414681b280ab 0x2ef62e084e09777 0x184202ac15900a9 0x85a5dfc4730a9e) (w 0x5fc31542178312 0x85e0c282169783 0x18a45e1c085049d 0x2f160bf818b0e62)) (q (w 0x2f0a362c5bb0d89 0x16f41fc4bc78e62 0xa1c47a4bc98916 0x28562e18a1491eb) (w 0x14e4126859d0c01 0x11245cc4bcb8312 0x113c0448a0a8893 0x171420589589733)))))) (q (q (q (q (q (w 0x16ac1f44bcd8162 0x2c3e2598b0e979f 0x12825e8c3b1093d 0x180223dc44708f6) (w 0x24d25e9c5db0a56 0x10544cd4bd585ba 0xdf4123890e9337 0x2f662ab896897af)) (q (w 0x186208ec11d1435 0x255c1d34a1b8b36 0xcbc4a049578b6a 0x29ce2ec8a729283) (w 0x6da5edc44f12bd 0x18720d9c1b300da 0x259a5eec4890be6 0x9c0634967880a))) (q (q (w 0x48405b4bdf8116 0x2f860a18a2e816f 0x98a5f1c51f0afd 0x15e430d4be585ba) (w 0x296e0c78a5a8af3 0x20125f3c32d07c5 0x253a435c86b041e 0x27f4261494f858e)) (q (w 0x110c30749fd90da 0x90c16482b497d3 0xbbc4274beb8bde 0x2fbe493889897db) (w 0x113c252895d0c09 0x7c139495d826e 0xe341f34bf1803a 0x25761d8895c871b)))) (q (q (q (w 0x2f8e2cb8be30b29 0x6da5f9c5d90c31 0x2f4c5cb4bf5806e 0x2fe61d984a297ef) (w 0xfa20d9c1b317e9 0x24743024bf58676 0x2ff6121884e97f7 0xf7c263425b84b6)) (q (w 0x2a921efc98b12fa 0x841a3497d848a 0x1d163a28b16868f 0x9ba4c5c5c5016d) (w 0x18c2c54aa5848a 0xf3c4614bff80ca 0x300e27888a09803 0x302602c5b31131))) (q (q (w 0x14d45fd4c0794ce 0x30262cd860097f7 0x2d02482c9050181 0x15243064c0b814e) (w 0xae60e282b8981b 0xd22607c2d513e5 0x841a543498042 0xe8e01083a28697)) (q (w 0x1ffa578caf115e9 0x115c10d4af5955e 0x28e62e28a388437 0x2ca2560c5bd1581) (w 0x17140594b29846a 0x2c363e28b0c8167 0x1d02592c3291649 0x12b41e14741878e))))) (q (q (q (q (w 0x12061ce84808787 0x642256c0151645 0xe745c54017802e 0xe661cc83ac8323) (w 0x2d8a1d6c39f0ad1 0x8545bb4569873a 0x7c01084de9647 0x2dde2fa884e96c7)) (q (w 0x259a5c5c5c31281 0xe8c2e64967879e 0x304e12088369823 0x3056371845b0c15) (w 0x1cda60bcc050b99 0x148415d473781da 0x2ddc30e4c198bee 0x15642644c1b85d2))) (q (q (w 0x60c0bd862a8ab3 0x9345c08bf6983b 0x2e0647c891d04a6 0x260260fc02d0189) (w 0x28343018537088a 0x24fa610c5d917a6 0x17141e780b30bf2 0xbd442040b3848a)) (q (w 0x1974056493f91b2 0xbd441b40ad856e 0x308e0c2818c8cbb 0x309616382431269) (w 0xad2290c5211591 0x78a564c5f901da 0x16dc5a44c278386 0x30a612182609693)))) (q (q (q (w 0x312615cbfd04c1 0x7d430c4c2d8052 0x9340e88600985f 0x1a7c34b891d055e) (w 0x8d4390872d0e46 0x16541c5859083a3 0xe2e1c483ea855f 0xb8c2ab85ed0c21)) (q (w 0x28cc49d82529863 0x2343984c338112 0x9341088a9d186b 0x25ea61bc30f04a6) (w 0x2814127497b86ea 0x1fb261cc8f9123a 0xe4c3074c3b89e2 0x4d44f14c3d8c1a))) (q (q (w 0x141445249e38112 0x142c4504c3f91a6 0xf9a61fcc3f09fe 0x1faa082c3e3020a) (w 0x31063f487ed09ce 0x310e27684ff11b5 0x310c46884f311a5 0x30ec3f54c419882)) (q (w 0x17bc4b54c3b8fc2 0x24ee49d80c09887 0xd1a622c5051071 0xd1a623c421081a) (w 0x305a624c98316e6 0x300c4684c4b882e 0x313619b83629807 0x19bc102820d0c89))))))) (q (q (q (q (q (q (w 0x314609a89da989f 0x1dba629c20d1301 0xa344cf4c55841a 0x69e26681a698af) (w 0x18ba62cc09714e1 0x30745cb462f8132 0x31760cb862898b7 0x2eba62fc44f1519)) (q (w 0xb2412e4c618416 0x3196033898098c7 0x1d4251ac5c51469 0x10ac3014c67812a) (w 0x29760498a5c98d3 0x2d7a635c2431491 0x2d760a1821316ba 0x159a636c5ef0c21))) (q (q (w 0x30d41294c6f8b36 0x31c60aa8316986b 0x262e137898b04e9 0x1802639c28f1495) (w 0x5c1354c758a6a 0x14cc228860498ef 0x31e60b6826a8a67 0xc3a63dc09d04e9)) (q (w 0x2dfa63ec145042a 0x7b407f4c7f82fe 0x7b6144895281ff 0x1842526c5b51499) (w 0x11c43a84c8195e2 0x12841bf84a29907 0x212423887b8990b 0x3226122894a990f)))) (q (q (q (w 0x2ce41b832f0165 0x23b2645c32d16b1 0x1a441264c8d880e 0x31b61668c6c8d23) (w 0x1be03780730371 0xf8a039cc4909c1 0x2a2c5af41b9967a 0xb3c6214a8b8182)) (q (w 0x323e0bf818c967b 0x10e4648c37d121d 0x324e52f86e08873 0x42c089843b01e5) (w 0x52e36e814a8217 0x24b237ac6dd0de9 0x1b74117492d8dba 0x2a0e36e8a82845f))) (q (q (w 0x6924f7c6dd13dd 0x1b7411341a58dba 0x285636e8a14844f 0x1524f9c6dd13e5) (w 0x1b7456240558dba 0x47636e811c958b 0x2702607c6dd181d 0xf3c64646dd8dba)) (q (w 0x32362048c169383 0x132a64ac8f30909 0x2aac3e94c9787b6 0xb8c4b54c99953e) (w 0x13b44514c9b8bd2 0x1faa64fc505193b 0x327e64f87e109d6 0x26a20dcc4630371))))) (q (q (q (q (w 0x83c5d749a985c6 0x1ce0cf80729943 0x1b82651c1ef16fd 0x45c062407380e6) (w 0x329e371896a994b 0x32a600e801f04e9 0xf0a655c50511ad 0x841ff414b8296)) (q (w 0xef42c743c3803a 0x9142d8458f8a9e 0x2740624cad8bea 0x2bc42614caf8c76) (w 0x32ce48388e09963 0x259c30786690955 0x17a4245840508c6 0x259e2ba8ac08cd3))) (q (q (w 0x13222acc3390ab1 0x15544ef45478a8e 0x2b062ba89c88aab 0xcb265ac44313ad) (w 0x32e619c8cb786fa 0x131a62dcb7518b5 0x32f62f98cbb9972 0x32fe28685031141)) (q (w 0x27da2aac4670aa9 0x12ba660c461082a 0xcbc49e438b8716 0x2ca4427493d880a) (w 0x331616782b49987 0x1a663c19b0ced 0x13ec4504cc99906 0x91413b4ccb8a0e)))) (q (q (q (w 0x333e5578610999b 0x332c46985011149 0xf941ae83e891a7 0x332e2f885b086bb) (w 0x1392668c55b038d 0x27ec374457b8af6 0x335665c84c099a7 0xf9a536ca6d035d)) (q (w 0xcbc5e64cd7865a 0x27be5f889ee979b 0x186a311c6230b15 0x24044414cd98bd2) (w 0x1836166860c99b7 0x33760af814d0ced 0x337e20185ed0749 0x9d255bc5f1156d))) (q (q (w 0x2b12670c287033e 0xcbc4ac4ac5865e 0xf9422184a099c7 0xff61e783fd08ee) (w 0x224a672cc7d1301 0x17645ed44138826 0x33a6145896499cf 0x9c2675c5ef121d)) (q (w 0x1b1c30c40cf819e 0x4f46734ced985e 0x33a6674889299df 0x9c2678c47d19dd) (w 0x7c13b4cf38b86 0x33de177881699eb 0x22aa67ccad1109d 0x214267dc7f30a1a)))))) (q (q (q (q (q (w 0x1f6267ec2ef0a1a 0x218a67eccfd05de 0x20c43f988131452 0x1a5c17182cf19fa) (w 0x2182409c5cb0e5a 0x1434454486385de 0x34061c8833a99ff 0x17ac2f680d31972)) (q (w 0x25ac23880950226 0x28b408740d381aa 0x16b42f680cf19e6 0x11c4069896b0b86) (w 0x33a44098c43012a 0x34e2868800819f 0x110c06aca8d000d 0x28b600e8cf49027))) (q (q (w 0x28b437a85ab0e01 0xfe04a8245007e 0x195c0238001011d 0xe40ea867f0d02) (w 0x4c40a28ae50226 0x167411b8239024e 0x604498830f04a6 0x204c01f80d30416)) (q (w 0x170c05d82f7012a 0x1c8439f82ab01ea 0x1cb434386970d6a 0x667488990b96) (w 0x144c01cc53519d9 0x1114225847d0fa6 0x28343f2803f162e 0x102c40985d9151a)))) (q (q (q (w 0x43f987dd0fe2 0x1c84391873f123a 0x33a42e184cd0b96 0x31f46764001819e) (w 0x111422585131302 0x30bc17c8a8d141a 0x1ad448e847d162e 0x1cb439188230e7e)) (q (w 0x172c2ec840b0e42 0x206c4108831105e 0x33a426680010eb6 0x33f467d4001819e) (w 0x33b4550887c8263 0x1114225849d0a6a 0x33fc5468a0d1762 0x24c4187859d0b42))) (q (q (w 0x170c26680d30416 0x1ad4390873f0596 0x1c8c48e872d0d2e 0x112c01c40d38b96) (w 0x28345d8847d088a 0x1f943e985d9151a 0x102c06987dd0fe2 0x1c8439f82cb099a)) (q (w 0x33ec2e58723123a 0x1f54286881e8073 0x4c4000803901a7 0x3262000cce9019e) (w 0x30dc57581851962 0x1d5c3fe8803027a 0xf542d840398f6a 0x170c12285ef0c1e))))) (q (q (q (q (w 0x1f0a067cce90262 0xc3c09e81d58a1a 0x93201cc0390416 0x241c54f43d5986a) (w 0x83c54e87ed07aa 0x1ecc09e89db041a 0x1f8c3ee87530fa6 0x1cb434b86b50072)) (q (w 0x4c41668cfb0b96 0x34c067800119d2 0x317c67f403999d2 0x317c3d940cf83aa) (w 0xe467d80cf0fe2 0x225a000cce90002 0x1ec51340398736 0x1b1a03dcb6d0156))) (q (q (w 0x1114225851319ca 0x620e80008157 0x289a067c2cd15cd 0xf52069c239010a) (w 0x4e43234131983a 0x84454e412b8256 0x600088828cff 0x219a03ec0e700f9)) (q (w 0x5ec32940018002 0xf34513824d0306 0x172c39686970b42 0x194e09d8bf881cf) (w 0x67c2e184dd0c31 0xb8c65344dd88fa 0x65c5800085c7 0x1a0613e824119e5)))) (q (q (q (w 0x237ac20b061d 0x32c12f46818d02 0x413e82410d02 0x32e09e8bda8003) (w 0xfca340c45f021d 0x17bc28b4813952a 0x420e8a988a2f 0x5400c83f69063)) (q (w 0x1f3419f87c2912f 0x2a5619f8ba8945b 0x2ec454ccb930de9 0x21f423e83f09543) (w 0x1ea5b6c3270652 0x2a725c9cb970cb6 0xa2c53f4b6996d2 0x1832418c8311126))) (q (q (w 0xb1c427460d8bde 0x13e44554a7f85de 0x2176177885c9157 0x2ea66548cc704e9) (w 0x2f6e018815301ad 0x254261ac3310e01 0x32a461a87510886 0xa1c2e5872b0de6)) (q (w 0x310e27a881e92a3 0x11ec30c856b0d9d 0x1de43e38b570c9a 0x21da64ccc8515da) (w 0x85c4684ca789ea 0xf54023868b120e 0xbe454e88db05ee 0x4f432989db16be))))))))) (q (q (q (q (q (q (q (q (w 0x1a5c3798b3d0f9a 0x21742e5872d0e56 0x1e1444488b31146 0x1a2e0008ca71052) (w 0x227246dc2ef1545 0x102c551c8bf09ea 0x43458cb188fa 0x2d5c50389808d17)) (q (w 0x1a2a503c2f700ce 0x18b442b468b883a 0x1c8436b82ef10a2 0x236c316c85d0b96) (w 0xbe417b8c9890a3 0x22743e3813d0ca6 0x128c6428c6491b7 0x4f417c856b13b6))) (q (q (w 0xe6c516861905ee 0xfcc1fb859b0796 0x1bcc5b688db112e 0x1c8439586d70e7e) (w 0xd3c2514c658b96 0x1cac36b86f307ee 0x1f3409e85cb0e42 0x319663288a3117e)) (q (w 0xaec165837903f5 0x9c4075865f0b4a 0x2f6c65482751752 0x197e04a8245050e) (w 0x1114572856b0c65 0x17645f9807b070a 0x218c17c8a0d156a 0x1b5c39f891d16da)))) (q (q (q (w 0x33dc2e587210e46 0x22a2316c62d10ba 0xfc42b5833f172e 0x16742d08b1715ca) (w 0x196c4a8807f144e 0x2db417c88db00f6 0x1b5c39f891d0de6 0x172c39087230e56)) (q (w 0x1ee13280bb1886 0x1ec46f8cef0f99 0x2ec316865f18ca 0x102c658807b84ca) (w 0x18b634588310002 0x15ac4c0814517f1 0xbdc17c844b088a 0x1de444e8a8d17e6))) (q (q (w 0x1862319c8ad118a 0xfcc1fb859b099e 0x1cac379873f0c66 0x172c39086d716da) (w 0xbe461780aa8c67 0x17645468bf3141a 0x18cc3c288b311be 0x1cfc35a891d16da)) (q (w 0x1c8439687230dae 0x310c41440ab8b96 0x2ac23e8aa28c67 0x1074316809d0162) (w 0x219c44980010d16 0x18b614389188003 0x600082411062 0x25c120828704bd))))) (q (q (q (q (w 0x600088828cb7 0x16e441882870b9d 0xfd2000c8990002 0x2a0a32fc3cd00ea) (w 0xcbc51c468b865e 0x13dc3ef48318b5e 0x844323485d9126 0x29b40938a1c90c7)) (q (w 0x236e10581810dea 0x10060038401007d 0x2a740c18bc70261 0x22e444a8791186e) (w 0x4f4187821114e6 0x2014165803e9233 0x25461228cea807f 0x281a50ec0670945))) (q (q (w 0xbe42518c8511de 0x1c84395873f0de6 0x4f423e85cb13b6 0x111454c836e940f) (w 0x176455a86010896 0x2b1251cc2f905ee 0x42e28a6d8162 0x4f45768a069507)) (q (w 0x2c441882709533 0x2a8e47789809063 0x19fc1874ac5990a 0x2f0a095c2f70256) (w 0x4ac098c1310472 0x1714058868a8cff 0xb3c12285ef1406 0x1ad446d468b8dd2)))) (q (q (q (w 0x110c4fc48db8cf6 0x400389f9956a 0xfa501c723123a 0x110c22283851542) (w 0x283455a82f905ee 0x1de443e88c50b86 0x1ad450188bf115a 0x1a2c391891d0e5a)) (q (w 0xad201fc85d0002 0x2c41228ab31412 0x280e64183e48d17 0x17bc166868b03a9) (w 0x7544fc87d083ab 0x170c05888db0f6a 0xfc3e687b70f8e 0x1cb4122885d0002))) (q (q (w 0xfca01fc723123a 0x39e07385131726 0x17645068bf305f2 0x22cc41488df03ab) (w 0xfb45b6847d112e 0x28340738bf28d17 0x225c40888030bb2 0x39e1f68b6d08fa)) (q (w 0x236c498809d16a9 0x2ec17c80e711b7 0x39e23e869704ca 0x39c16585c30801) (w 0x99434585c3048a 0x459e881d0176 0x2474396873f10ba 0xfc39086d70e46)))))) (q (q (q (q (q (w 0x100634b88da81cf 0x1a2e16685ef0569 0x1a2c078804f121d 0x170c1228a0307a2) (w 0x1a2e3e687b50bde 0x100434581d50fa1 0x1f343db87c50b86 0x11f444b8b6d01ce)) (q (w 0x1cfc48e803f07da 0x1c8439687230dae 0x217400082650176 0x19fa01fc5cb048a) (w 0x1ad43c288891166 0xf3c4a540e78d2e 0x19fa0eac5c3048a 0x1006456877910fa))) (q (q (w 0x1a5c35a80e703aa 0x170c05883fc81cf 0x4f407388291046 0x75639586f30e5a) (w 0x1cb434b86b51231 0x20ba1fec723123a 0x1c8c48e83fd14e6 0x1fd41668cce87fb)) (q (w 0x110c33f86f515d6 0x128444b8b6d15da 0x17bc0ea83ed08fa 0x1ad434b86f307fa) (w 0x1c84396872b0dae 0xfc2e5813d0002 0x2fb4122891310ba 0x8440a289da807f)))) (q (q (q (w 0xfe01f87de83ab 0x42e280b119c5 0x39e07387c68d17 0x319c09e8aed0cfd) (w 0x39c23e889716da 0x207435a8697012a 0x1cb439586d70de6 0x1a2c01f885d0e42)) (q (w 0x19fc3a840e78b96 0x214c3b1884d012a 0x1ad434b8cf71242 0x39c01f807f0e5a) (w 0xff463340e78b96 0x25c01f80e70b96 0xfe44987df007e 0x39e35a86970cfd))) (q (q (w 0x219a1feca730e7a 0x45c1f9403f807e 0xfe01f88828cff 0x1a2e40084f11019) (w 0x1a5c35a84010f8d 0xa2c00085d28803 0x1f0a01fc03f0b72 0x21763e687cf09e2)) (q (w 0x271a345c68b1015 0x18cc41648db8066 0x20c614388308c67 0x22f2489c2871505) (w 0x1e0444287cb140e 0x2fb248cc8d11162 0x13a4414495192a2 0xa1c6548950938f))))) (q (q (q (q (w 0x244c01f4951807e 0x27e604a8a609227 0x36a501c5c50dd1 0x44fc4a078036) (w 0x1f0a4fcc9510b4e 0x11f444b8a9909ea 0x2db439586f31406 0x17142e587210dae)) (q (w 0x34c17c8b6894c3 0x1f3423e865318ca 0x1e1445988bf1146 0x172c39586f314c2) (w 0x18cc2e282650176 0xcc4d089188c67 0xd2c01f80010c66 0x18ce4fc89510b8a))) (q (q (w 0x26823c2c4f11965 0x1e1445389198066 0x431988dd11aa 0x25442e2834b007e) (w 0x1e1650189508c67 0x1a2458b8565042d 0x2a743218b5707aa 0x276c03382f7158a)) (q (w 0x4f42518c8505f2 0x225c27488b30f9a 0x1cfc34b86f316da 0x1c84396872b0dae) (w 0x1e144e3847d0b96 0x18cc4fc89510b8a 0xa1c53642179126 0x2e2c10b46338b86)))) (q (q (q (w 0x31ec1f94217807e 0x1b5c39f84dd0b36 0xa1c0cf85cb0e42 0x215a26ec47d007e) (w 0x170c14382ef154a 0x85c4334785833e 0x9c42d78cd6842f 0x214246ec095050e)) (q (w 0x54c33b897d11b6 0x27404a828701be 0x21420a9c8dd015e 0xc4019867712fa) (w 0x237404e80af02a6 0xfc14380011952 0x7419640319226 0x2541f3828701b6))) (q (q (w 0x6c19641538b4e 0x169c04a83e702a6 0xc601f80010062 0x54e4628c5f0f8d) (w 0x9c422185a717cd 0x8c437984a11952 0x21462e58a270e56 0x23763db8cef105d)) (q (w 0x37403f812710a1 0x291206dc28701b6 0x128c64280570b12 0x37c093816913b6) (w 0xe6c1278b1700fe 0xfdc1a685a10b36 0x2740578c6507e6 0x1a5c39f828701b6))))))) (q (q (q (q (q (q (w 0xbe439586f30e5a 0x1c8436b889705ee 0x54c23e88dd0b96 0x1ec04e80aa815f) (w 0x54c23e80af0066 0xfc00089130062 0x13743c24031842e 0xfc00080310c66)) (q (w 0xc644188671126 0xc203dcc6f07e5 0x401f828712a6 0x904316803e8003) (w 0x13a437040018002 0x600088988063 0x276a01fc2eb0e11 0xbbc41940ab841e))) (q (q (w 0xbd43eb40af85ea 0x54e17a883881b7 0x197210bc2f51079 0x18c50e40018002) (w 0x1376121894a80c7 0x213a2c4c0ed0d01 0x90c631462d8bde 0x600088668c67)) (q (w 0x2552340ccb907d1 0xbd441f47098486 0x21461648c288f0b 0x1b1c38983af0c99) (w 0x211246ec3990ada 0x17645714913937a 0x11f45e8494b912a 0x254e491890892a3)))) (q (q (q (w 0x271e398817d0499 0x20722c4c2cf0b11 0x5f431449f9966e 0x191c5e283d49407) (w 0xbd440a43d58c8a 0xed61e883b4943b 0x2762522c2cd0c1d 0x2262530c92f1246)) (q (w 0x4c443140018002 0x218e35a8697061e 0x1a02536c20d13b5 0x1a062d585f90bee) (w 0x2f92541cc4f1729 0xbcc54140938126 0x17c0068b7e9507 0x11cc2ad86109533))) (q (q (w 0x33140768c9088e7 0x11cc2dc82451576 0x1ffc41b84738bde 0x290e0c78a429543) (w 0xdba552cc390cc5 0x30721b7c1850302 0x23e448e8b9716fa 0x2ebc51286ad0a52)) (q (w 0x1a2294c2130306 0x144c01e86190936 0x2ad45cb844b1762 0x1ac4512873f123a) (w 0x84401486ab0d5a 0x190454e808b1616 0x17640a18b8304a6 0xf65dc80c48053))))) (q (q (q (q (w 0x2552034cbb118a5 0x846427824104fe 0x2552320c5c509b9 0x24da4aac24104f6) (w 0x24a44024ab38016 0x2b8e49487fe9577 0x1fda316c62d0c1d 0x67c37049139226)) (q (w 0x2b600a80ac833f 0x1b1a59bc6f315d9 0x4fc32246c78a32 0x2bc384884896ab) (w 0x170c5204b6985ea 0xdec2fb84829483 0x2df637c86e08907 0x15fa5c9c4670c15))) (q (q (w 0x15fe2ca85970a86 0x914598894f0f69 0x2e5628588a29663 0x2ea609f802b14d5) (w 0x2c025e1c27f1039 0x13e44214b01825a 0xe7c1ce89e6978b 0x13e444449e78736)) (q (w 0x11ae2358516978f 0x22a228bc12d16a9 0xbf44274b5589d6 0x2f6e2a8860c97a3) (w 0x1b825f2c2950365 0x4e41874bf98b86 0x8e611c824e8273 0x30a63e58ae70f69)))) (q (q (q (w 0x30de1438a410dc1 0x1a621cc471821 0xe8c6244c478aa2 0x29761478a5c8747) (w 0x15ea624c2d114e1 0x16ec55b457b8b76 0x2cbe2df8b2e956f 0x3362627c5bf1999)) (q (w 0x118c4414c538b66 0x2f6616c8bd898c7 0x32b222fc45f1861 0x16a44a04c318b7e) (w 0x31962f78cc49283 0xe2637c5e90c1d 0x11841c540198032 0xe2e14389ee8073))) (q (q (w 0x2c3a239c2cf08e5 0xb3c55049ef8656 0x20c62e288309543 0x236a587c4451719) (w 0xe7c46e48db883a 0x2ce20480b2873f 0x1f0246ecaed1589 0x177c0e84ac58bd2)) (q (w 0x1046208883083a3 0x1ed2034c20500d1 0x8425c6c2cf059a 0x2c0c187421185de) (w 0x2c4a4a2c135128a 0x10940004b038132 0x197430a830d16ce 0x33a589c8930f4a)))))) (q (q (q (q (q (w 0xf2c1f840cf8bde 0x26c5d94b678856 0x2f0c2e94c7b8886 0x180a5e1c5b9082e) (w 0x25d263dc73d18f6 0x16e45a34c99882e 0x29fc5244cad84fe 0x32c604c875094ff)) (q (w 0x213a659c4091319 0x2202662c2ef0166 0xfca663c87d19e2 0x29fc3e14ccd8796) (w 0x326444f8cf114ff 0x32cc13f8241113a 0x1414451881f02a6 0x18c5d74ccf89da))) (q (q (w 0x1b845bd87de99af 0x1f525bdcccf09d6 0x32ce2048cb303da 0x227c23e80cb14fd) (w 0xa2444e85d9195a 0x2dec40f82410fc2 0x2872065cccf1966 0x36c2ea8a7f852a)) (q (w 0x33c43c24b7b882e 0xb1c5244785842e 0x2bc3dc8cad8486 0x28743c2829505ea) (w 0x32c6678b7b01b6 0x36c53f8a7a8f0b 0x1e145d283490812 0x2c4c05d8ccf0196)))) (q (q (q (w 0xcc42328be68197 0x1c06586cc8f0b 0x141464c8c9c8197 0xa44918c20943b) (w 0x4c53e889694ff 0xbdc17c8a7e96f7 0x2e041fe86ad1616 0x226c43a8771113e)) (q (w 0x2c4c0c28a1d0a0a 0x1f2a53fc0cb0bb2 0xb43c18b870f0a 0x1abc0954c21882e) (w 0x29a4095c6650e62 0x1f2c09a8089018e 0x1e0461081830f0a 0xb43c188b1110a))) (q (q (w 0x308645084171626 0x2c5c67685131419 0x23fc39f8739193b 0x32ce23e85d90d1a) (w 0x2dfc5c883b312c1 0x32cc014818302f6 0xbe417b844b088a 0x13e423e8b5d12be)) (q (w 0x3084463814307fa 0x221445888a1117a 0x17645898a7f0f02 0x120430c43fd8196) (w 0x28345e985370ada 0x1a3447f873f0e72 0x2a740238b830e22 0x258617b82f90bb2))))) (q (q (q (q (w 0x13ac64c89d50fd5 0x29fc0f687e094ff 0x30861fe841714ff 0xa2452084eb117d) (w 0xecc4e74cb38fca 0x4fc2ec8b8108fa 0x23241448a40939f 0x273c4b04ccf8fce)) (q (w 0x333c0a1847d16f6 0x91427e8cb309d6 0x1d242d08b7099b3 0x279e57288ad13ce) (w 0xa2452084eb1111 0x91466c8b718fba 0x17644f382ef109e 0x20c53449e79626))) (q (q (w 0x2de4398862b0056 0x18c5bf4cd98d92 0x1cec51286970de6 0x33645e9852b0e7a) (w 0x257c225844519b3 0x333c0a1847d16f6 0xbdc17c85d909d6 0x50c59b4ccf848a)) (q (w 0x176457288af0e8e 0x32cc5b88cce95cb 0x2b94177884f048a 0x279c0c5817f1626) (w 0x3040318ab293cf 0x198c3778baf018a 0x168a559c1430d5a 0x62c0bf8731164a)))) (q (q (q (w 0x24745c08bf717a6 0x228c04e84b11566 0x213c1228a4104e2 0xbbc17c82f70896) (w 0xa240a1847d12be 0x21d43b8889d113e 0x30844f387e11136 0x32c2ec8b130b72)) (q (w 0x13ac42144b187fa 0x226e0a982f51932 0x13f44e784eb12c1 0x62c0bf8cd892c3) (w 0x257c225844512c2 0x20f441f814308fa 0xbe417b88350ebe 0x54c57285d905ea))) (q (q (w 0x32c58984b11136 0x12c620b81ec82a7 0x1a444dc06311ed 0x24743768961975e) (w 0x1b7c36c86d70d6a 0x300c04e833f07ee 0x914520827111a2 0xbdc2258445109e)) (q (w 0x11f44af82ef05f2 0xa2425888c70286 0x22143c085d90b72 0x2c4c45e87e91162) (w 0xff40a9893f1142 0x185405941538c2a 0x213c50e83fd85ea 0x102453f44b185de)))))))) (q (q (q (q (q (q (q (w 0x12c4177884f07fa 0x2cc05743fd82a6 0x2e9462182f50c2a 0x54c58980bb07fa) (w 0x1f2c0738c7a815f 0x176412480bb0f0a 0x1e042db83cf0786 0x2c4c20488b1110a)) (q (w 0x2ce0658153015e 0x31458580830159 0x23fc33386af17c2 0x32e0a1802d0d2a) (w 0xbd430a80b31989 0x7b43f440b382a6 0xbd405788410166 0x2be00381530812))) (q (q (w 0x29a406381830255 0x2ce09a8089170e 0x2e0c60e80830c91 0x1a5c5858a9d01cf) (w 0x9fc598412b8d6a 0x60e5e1865c82a7 0xff627884f30fc1 0xff61fe8b950fd5)) (q (w 0x105c258c5b90b99 0x13cc15085d489e7 0x105c58980bb061a 0x19720c1c1830492) (w 0x60e0c1841703da 0x2a24535802d10ed 0x201c324c20b03db 0x9fc24a8b33013a)))) (q (q (q (w 0x12523c2c8250fce 0x208c39e802d195e 0x33c453987e5113a 0x24fe27c882891a3) (w 0x27424a89cf903e 0x23443c241ed83da 0x82c0f648d19512 0x23443db87b302a6)) (q (w 0x24fc3ea41538812 0x54e0a9894f103e 0x11f458b898716dd 0x27432441ed8bb2) (w 0x2ccc24a88050c93 0x7b43f2882304fe 0x1ed20f6c0f50f0a 0x9fc59984950c92))) (q (q (w 0x207224ac7b70f66 0x10240f68495129e 0xd1c0a984db0ac6 0x2ca0a9c5b90812) (w 0x227c3f381ed805a 0x100439e44958efa 0x12546788a730fca 0x100657280f5198e)) (q (w 0x125644f84f91191 0x14a440289291181 0x1de406580290302 0x9942ec889d10fa) (w 0x3272294c2f705f2 0x4ac27c873d0e92 0x2f1c23e8b5d0bb2 0x257c222844b16f6))))) (q (q (q (q (w 0x19262ec814308fa 0xdbc51c89a70051 0x283458b85670ad6 0x228c095873d0e92) (w 0x112c222864910ea 0x14a423e8b7b12be 0x176425c84950286 0xd621b7c40115ca)) (q (w 0x18ec33a8bdf064a 0xecc25186f70de2 0x1b244c086b90056 0x2ebc5d8889a864b) (w 0x1d1c35a891d0de6 0x15ac30c87490e86 0x257c587844b064a 0x50c23e8581067e))) (q (q (w 0x1f9c3f28c3b0fd6 0xdbc3a987dd0fc2 0xbe457285d90972 0x1cdc65c432585ee) (w 0x110c23b84c107ae 0x283455a86190a4e 0x1f24095873d0e92 0x2b942ec877d1102)) (q (w 0xa40c08aba86df 0x227443e87790196 0xa617b82f904ca 0x1d1c095865116d9) (w 0x11f45bd8b170e92 0x17641b781430052 0x136c2b8856315ca 0x10241a3861512ae)))) (q (q (q (w 0x1bcc4b040298b72 0x112c22286b5123a 0x257c3a487430e8e 0x1f940a1847d162e) (w 0xa43a987dd0fce 0x136c4ab85630b02 0x185417c82f7064a 0x2b942dc83470bb2)) (q (w 0xa60a984090802 0x147c2d885f91971 0x136c2618973098e 0x90c27c88430b6a) (w 0xbd43eb88151072 0x32e0148409068e 0x125417a86491071 0x297c06580db042e))) (q (q (w 0x10241a3802915ca 0x60c0578b1317da 0xc944c689ce8053 0x263419287d48197) (w 0x32ea065c9750196 0xf3c2d885f70bf2 0x32e2dc82450196 0xbd43eb8bc51071)) (q (w 0xa45f680cb12ea 0xa60c180af1626 0x11f43708a9510ed 0x149c50686e90e66) (w 0x17dc2fc8cb90982 0x914138809d121e 0xe8c37c88831952 0x19742dc82891306)))))) (q (q (q (q (q (w 0x36e1978ba48197 0x60c01480cb17d9 0x128a014c007015e 0xa444940af86ae) (w 0x32e04c82628053 0x4ae29d852f0d9d 0x2ad45d8838508a5 0x10145d04153941a)) (q (w 0x100c4a484408307 0x5f4318812a842f 0xbd41088836864b 0x22f428287e486af) (w 0x1f54282882686df 0x14840fd827687af 0x319430882b3016e 0x9142f78471059e))) (q (q (w 0x231c28287e683f7 0x14143e5440189e6 0x12fa220c02d170e 0x2844f783550a5a) (w 0x3214251847b11ba 0x199c37986fd0182 0x83401386950d26 0x2244f18b8704a6)) (q (w 0x1fa43f187dd0f66 0x2dec1eb8a9f0882 0xbe4200814308fa 0xd5c1b781fb05ee) (w 0x28605d81cd0b72 0x2aac0fd89e30f85 0x2843f0881f0416 0x7341ab80bb0b72)))) (q (q (q (w 0x210462287d68143 0x2ca050c2f50142 0x6143c088851162 0x7ea059c02d170e) (w 0x1d420fdc5b908e6 0xf52059c7df0166 0x1bdc35a869718fa 0x2a84059435596be)) (q (w 0x84c4f140b387ae 0xb344de87c3114a 0x20e4400818503f6 0x2cc3f0881f1142) (w 0xbd405d83570142 0x2da2050cb490bde 0x2ce2fd82950422 0x22f2108c9d51029))) (q (q (w 0xac44288b1095a 0x31c060818902fa 0x21721b7c08913c6 0xdba1eac7b91716) (w 0xc3c43c86af0cca 0xb34345436f841e 0x2e2c13880b7056a 0xd5205bc289048a)) (q (w 0x1d7c41e883f08fa 0xd56420883b106a 0x17bc20b89710371 0xd542dc80b687af) (w 0x2ec2c083d506de 0x2ba05bca890bde 0x294412986950de6 0x6243dc847d0112))))) (q (q (q (q (w 0x2be420883d107e 0x2bc3fb82cd1225 0xf5c54480b713aa 0x8442f782f705f2) (w 0x2be17a80a10166 0x2ec05781fb106d 0x275441c40af85ea 0x2be05082f5015e)) (q (w 0x2ce107818913c5 0x260c144832f174d 0x28405785b70812 0x22d40f640a18176) (w 0x229444687890f9e 0x18544ab8c3b07fa 0x325c57f40af868e 0x7ec05785cd0a96))) (q (q (w 0x20742f780bb0b72 0x213c32e80a106ae 0x286589802905de 0x152c57f8c970ba9) (w 0xf3c2db8c88815f 0x7b61a48ba4816f 0x102405b82a114f6 0x2ec18680a106ae)) (q (w 0x2c4c01482ef109e 0xa44ea88368053 0x224528402985ea 0x2de0c28a108143) (w 0x2a020fdc18114a1 0xf7430742118132 0xd5e164863306ab 0x224a1b7c46b0135)))) (q (q (q (w 0x176452940298052 0xf5e20d84b087ab 0x2f9a1fec2e9107d 0xcdc1b2440187a2) (w 0x11061988be686cb 0x32da239cc250f71 0xd9223dc3e3066a 0xf5c01443658836)) (q (w 0x243a014c8930cba 0xb2430843d78b56 0x2fa425044958bde 0x140441c44b18bde) (w 0x13ce31a89d88973 0x21da294c5030fbd 0x12f4506452d8a02 0x19264e3862a8c67))) (q (q (w 0xea15cc5f70571 0x1304366403b870e 0x5ce0b9826a8ca3 0x243a32ec9fb1185) (w 0x1de44c04675980a 0x17742d1468b90fa 0x18ac590833302e6 0xadc32386450dce)) (q (w 0x1a4e21e898482e7 0x14d42c587250e29 0xba441b46b9841e 0x26045918b088d9f) (w 0x1a458489808de3 0x264c3eb40699762 0x194629386508def 0x1a2a37ec0a71275))))))) (q (q (q (q (q (q (w 0x176c378468b915a 0xd4c1a046f18bba 0x454577434189b2 0x3960df80e486a7) (w 0x6fe2f485f510c1 0x30f430785230871 0x90c16482b30c36 0x4fc10a89da8873)) (q (w 0x1c563b5848489b3 0xd021fec3fd10b1 0xac38a43418d7e 0x8cc41b46bf96be) (w 0xda2392ca270e2b 0x1282035c16500d6 0x156c4ef41658dde 0x82c49b446788ce))) (q (q (w 0x9ec3aa420b80be 0x1b6a39bc24117e2 0x1b9c19947439886 0x1d2636d86e08e8f) (w 0x1b823b5c5bf16a1 0x123c10b47819622 0x2c6c2c5421787a6 0x123e1198a2687a7)) (q (w 0x1e1611982351065 0x1ba244dc54f1725 0x11641be48a3814e 0x62c5e0445988d2) (w 0x304053865c8317 0x20b448486950cce 0x11a646685f5184a 0x230c6008405136d)))) (q (q (q (w 0x31232ec09d014e 0x2454333826b14b6 0x1e34324868d0d2a 0x83432382331122) (w 0x1e3645b878d0406 0x1aac0118915176d 0xbcc3c6830f14d6 0x8cc041808b05e2)) (q (w 0x2ec612882d054a 0x233432e880f061a 0x52a234c84708d2 0x11a43f7414b843e) (w 0x11a65d68824843f 0x191a32ec6fd1211 0x1a5c1878649041a 0x20c04586df0d6a))) (q (q (w 0x232419f8c0707ee 0xbcc60d86db08ee 0x22ec1a380a705e2 0x2d2c60b889f0812) (w 0x2204457877d1196 0x18546028233175a 0x312c41f46fd88d2 0x20b662588068f1b)) (q (w 0x18544c9878d0dfa 0x2d1c61282a08dfb 0xc3405d86fd0fce 0x1bf630a821f180a) (w 0x121a108c2c70421 0x162c178826b09a2 0x22ec386837f014e 0x17745d9862b1206))))) (q (q (q (q (w 0x5f40c3807f0106 0x29644848b750c02 0x245447c891d0c96 0x110c35586ad0d62) (w 0x8cc1078963061e 0x22bc3be88070a6a 0x2eb446788251102 0x8443c6837f8c2a)) (q (w 0x312c3f344878c2a 0x87c37e848709a3 0xba4423421f8c2a 0x18546028b46890f) (w 0x121c5d683fc8dfb 0x2dfa10fc21f109e 0x2c7a1feca59030e 0x5f41fe4487880a))) (q (q (w 0x138446443fd94b2 0x9ac1fb818f067e 0x22ec1a3889f014e 0x305c23b84090836) (w 0x224630a8c051836 0x76c0ef816f0381 0x181430086f1070e 0x22420b7cbb10a6a)) (q (w 0xff434689150dae 0x220409f812d05e2 0x2094119877d115e 0x201a108c211175a) (w 0x18543c68211175a 0x1bc662588ce8423 0x84442782e90f19 0x25dc3f342118c2a)))) (q (q (q (w 0x87c4498c050422 0x248c1fe42118c2a 0xbcc178820d0ede 0x240c2258962843f) (w 0x18c45cb85dd0256 0x5f40c380830c56 0x247452c89091762 0x50c5d786ad11f2)) (q (w 0x1ab447c83fc8c63 0xba4612884e9123 0x18c610f8630914b 0x223445a8789043d) (w 0x87e6508baf1056 0x223445a87890c61 0x2fec35648b19056 0x323245bc21f1162))) (q (q (w 0x1de431848c38c2a 0x231e456887d1046 0x2c466c351126d 0x31457684a3041a) (w 0x1bcc1fb8baf0182 0x1cec36b86b50c76 0x23460a187330e7a 0x1ad43768c851505)) (q (w 0x2c3c1fb86df0dae 0x206c40f8829067e 0x22c46648219042 0x3040628aed0946) (w 0x1b6433186ef07ee 0x314521826a8db3 0xfcc36f863b0d3a 0x29640e986010b36)))))) (q (q (q (q (q (w 0x80c10686d911f2 0xbcc05388d10286 0xff236cc23305e2 0xfdc5768bb9064e) (w 0x1acc36b88f90de6 0x2ebc53586ab0d5a 0x23445d888210db2 0x186c23b857516f6)) (q (w 0x30140a18b4b1836 0x17d417982f10c2a 0x1b6605382e9109e 0xfcc23b849b0c45) (w 0x247432586010b36 0x1ac429a820f0dae 0x22c445b86ab0d5a 0x185460286d9043e))) (q (q (w 0x29c174884f0bea 0x230c311c8c70937 0x1d4c31887d48db3 0x18c636c87e30fba) (w 0xc3c062890d04d5 0x8cc35a863b0d3a 0xfdc19f88de8db3 0x186c45484770aea)) (q (w 0x18546028b4b1836 0x1a0dfc2e9037e 0x84444988a50c62 0xfdc19f880a8423) (w 0x186c40084770aea 0x18546028b4b1836 0x18c6174884f0bea 0x1f8e5d78c7d0edd)))) (q (q (q (w 0x31fa108c2110ffd 0x1a5c4848a590116 0x202e63e87e30e7a 0x29c31886d90dbd) (w 0xbcc178880a8c63 0x177422589029017 0x20c324482182fe 0x20a63648649849e)) (q (w 0x112c222859d0bb6 0x258c512887911f2 0x112c41448a58d5a 0x2ec430086050b3a) (w 0x20da458c5dd1053 0x17a457f42118422 0x231e0c48a58916f 0x221a170c47105c1))) (q (q (w 0x234610888cd967a 0x1ac41d8864b07a5 0x106c41f8baf1072 0x21144f68c4b041e) (w 0x149c30a8c05116e 0x210a1e9c5e90c16 0x20e446ec4eb0d8a 0x1e3465088451696)) (q (w 0x62450888ff0d5e 0x2cf442783d31082 0x3d44688c87102a 0xb8430a8c050bf6) (w 0xb8610885e91126 0x84417088cd0fed 0x93c04588288423 0x16742ee88f9123a))))) (q (q (q (q (w 0x83c6508a250d5a 0x20c50142e18a6a 0x248450886450116 0x834102869705da) (w 0x177c3008a250e7a 0x128c1a8802e87a7 0x18ec37983f7018a 0x1ccc39e873b0dae)) (q (w 0x23344588600919b 0x2dfc312847f0c7a 0x22c041817d095a 0x287a312c24f049a) (w 0x1ccc36b85690cfe 0x22c62ce85a10c02 0x15a450f859b0cfd 0x23fc36b87390c02))) (q (q (w 0x81445886250d1a 0x2eba312c143041a 0x18960a18625114a 0x1674364844512bd) (w 0x19fe0a1824d1706 0xfdc06283510771 0x287c33781170da6 0x1bcc25184a1088a)) (q (w 0x1a3434a86d70cce 0x8140e981910cfe 0x14bc1708143041a 0x1cc432443518a76) (w 0x111417689808c93 0x834102819112be 0x64629d852f0bbe 0xd421e9c3d30c49)))) (q (q (q (w 0x1f7a0c8c1430322 0x846108889313aa 0xd4636d8967068d 0x2c843148c7903bd) (w 0x9c04080f90c8a 0x245453580c11752 0x199435686830d56 0x3e609a830f0d5e)) (q (w 0x22ea297cc4b0f91 0x29c20b86258812 0x242434a86670182 0x11a429781350112) (w 0x18546028c17122e 0x2eb45d288ba8cff 0x18546028b4b0692 0x1a0e05380c08693))) (q (q (w 0xd243a1862513d9 0x199c09a80bb0d06 0xd2604489090d2a 0x19fe30a867f0f19) (w 0x305c204849b0f8d 0x18543da87b91326 0x1024311449b8422 0x188e30a8993182e)) (q (w 0x1a0e2fa82430b61 0x1ab41e98191175d 0x2242048c39107a 0x20ec37b881513da) (w 0x185431188350ebe 0x224c33f849b089e 0x18c440241918422 0x264c4f687f50812)))))))))) (q (q (q (q (q (w 0x50c0c887f7101a 0x64610888930cfe 0x29c6058a7d037d 0x20bc2048089118a) (w 0x1f44471899313da 0x84433f81911092 0x185429741919126 0xbc417980f8837f)) (q (w 0x1df44c188bb014e 0x1bf444f8881115e 0x181430a8c0516e6 0x83c18786ad123a) (w 0xdfc14a8535026a 0x1bf440340f9826a 0x4d41bf829501f2 0x6fc37886150f1a))) (q (q (w 0x136c3e640f98c2a 0x162c27885630746 0x192c5b987c30762 0x32843db86b1052a) (w 0x1ed41708535041e 0x1f443df874f0f8a 0x328448f860485c3 0x130c404437f8a6a)) (q (w 0x20044ae85270a62 0x113c1bf829516e6 0xec639c87e28747 0x93c61c88ff0d5a) (w 0xe8c3fa82330112 0xdfc40187fd0eae 0x113c1bf87f7089e 0x1fc118825e86ff)))) (q (q (q (w 0x23140538c0b04d6 0x2dcc5f28983031e 0x245442480bb052a 0x328435786650d56) (w 0x132c1c9855e8747 0x22a44e0833712f6 0x231420483cf1516 0x2cc04488d71816)) (q (w 0x199437983a3105e 0x212465086af0d66 0x50c170837f1022 0x6442c080f90932) (w 0x84430a8893180a 0x46417886be8167 0x213a07ccb5f018e 0x111c07c411990a2))) (q (q (w 0x1acc37981351476 0x328435786651816 0x64664188b681f3 0xb8623b8a2d07ed) (w 0x1a3436b8c1b0d8a 0x29c0c887cb118e 0x27b43db84090f8e 0x1ee43e78b4b1326)) (q (w 0x64630a8c050f6a 0x2241bfc0a7180d 0xd2446543a38466 0xd2630a84691896) (w 0xf4e2a58c97116d 0x2241198a671815 0x1ba41e9882b088f 0x12d41a0446993da))))) (q (q (q (w 0x28fc3268563117e 0xbc41348c530d8a 0x28c43e88ad0ef2 0x199c013802b0182) (w 0x1a3434a8a690dfe 0x22741198089118e 0xd0609a8823117a 0x11a41a084471039)) (q (w 0x23021a0c9ed0836 0xd241a0882b088e 0x237442043419186 0x27b45a583d31072) (w 0x18546028341108a 0x111c40243419326 0x1fdc41689ed0812 0x6444c983410fea))) (q (q (w 0x2cc44986150422 0xa541ab8b8e8323 0x2ee449b43418bd2 0x306c379847716be) (w 0x21e435982f105e6 0xd043db8ca114d6 0x230c3e380a7110e 0x1ee40df820f0286)) (w 0x301410887c50f6a 0x64405988930c2a 0x167 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139653010686105),(2,1744450650320982405170890815881220),(3,2064508),(9,153933775577095),(11,1582191373794258791636246970105860),(12,3763460089245669244944),(20,8523808833),(23,9740205152083120300036),(24,15436030053),(26,92369178460297),(27,109961364504713),(28,1013428677172789396),(29,9887873682463994781700),(30,871594416043372443829702672401),(31,106179065928800743338298495913529268371462),(35,14942214005766452543494),(42,869290396399935622),(49,1585320401456996369),(52,34714232175996848064678108447668795430939390058502),(53,4381515518200857953858624232325272),(55,941353488532947089),(57,9187586535383041908838),(61,945889557857589538928645038102),(62,562193327265861663952377045139369488449555),(73,828761848849604761),(80,1955517018993930215432),(85,544997681681244192),(86,212949262803023434589264822288),(87,9335178538109248512184),(89,5172465111095521619920272796909593),(90,100066162573463),(91,1387164214527172649),(92,117659959279767),(101,103366442524829),(102,55617081717386495095152791),(103,1139536614571597997),(105,66524010487827),(106,138546988916828),(109,136903627554968),(113,85837127659277656353087508),(114,427441510614269046411437111562647818698770),(115,119997251088368065889640454),(124,1405100771255749179702318295329918320847781894),(127,5760788691961624654865603942916122),(130,972892981387567259),(133,56826376431345803499569292),(140,139100368830522),(142,797232802361991302),(149,123315045777652445849600045),(152,119997251088368065889673222),(156,1441187618107924497),(163,1582186419313723367543556622385158),(165,42374030983498190069811248720491290758),(169,7707630123940087290875945656098844),(173,1121502422235496621),(178,1873550777609060384),(183,19084351094381691215771870333007561653911516129289759868788742),(185,171559418085510786334216233446670658293483856239706852891857829892),(187,128451984121095870547787811),(193,1013428127752691869),(197,119989614136321549866778630),(198,11419197076555677939049360733958707010131013451780),(200,5172465111095521619946112997982233),(204,10847144907794660253730),(207,100616656707686),(209,100067236446375),(210,58337570702943275355152518),(211,100067236438119),(217,900821091886612632),(220,76473782489606574671806664),(229,128655344099495),(232,13909408013969573388314),(234,544988885588189201),(245,1139539910891774092),(246,9187514494832575168664),(252,1076461477756739720),(253,16019927501525649010622472),(254,16040427691),(261,1582206232097339944674742583238660),(264,77075367387525082530512921),(267,5172633493307874108342654270357656),(269,1148541614735974554),(271,53173988055397707970615000391938801689),(275,869292046472691846),(277,7121289990348245041297),(279,1085473624947933318),(284,169328347611155),(293,250081721547025668301748600840),(301,103366442524730),(310,7121289984300931088537),(314,101167352037526),(343,132507124736176),(344,103366643761306),(347,14794640053176776130566),(348,8670816494189718904986),(368,846820508333976611776226361366),(369,139099832033406),(387,193137991081698689172025507846),(401,67),(402,170159296017521804134466056760737304461316),(406,1613958),(407,199),(408,1728646),(409,12913288357932669026334),(413,125358017413317),(417,179227241021511),(419,14362935495),(421,15436792007),(424,9408965510005369086152),(425,153933708468244),(426,1139548159242371221),(430,990907380232937620),(434,9187509983536232071320),(439,9335065914029609517205),(440,1679494),(443,1794182),(444,1925254),(446,128657491853447),(447,26296165957184562789556244),(453,9076622340864785719440),(454,1026939476390772884),(455,139104999809221),(458,56825859922511189674983568),(460,2292174757820739162940200003551238),(463,18445188629502782599727253331441336326),(464,1008921229187940496),(465,3209981195944173215769),(466,1144037465621479582),(467,9372054006909886062790),(470,2576145827663652890332513010057222),(472,4683592073892569247564201219742800479873343494),(474,139102919524500),(475,12396644407632368042000),(476,12396716465226405969936),(481,1108004270019068039),(483,7),(489,1148557009375502553),(490,1711437685778686053),(491,135254091645062),(495,136904567070889),(509,999917878962077846),(510,419240837358330313181934381312629085962246),(512,120960977666182),(519,16711868617),(520,968384433085554841),(521,119311441272952),(539,9076793500193768792262),(540,9408979025753059844277),(544,14765719686),(547,3579060193707361017881),(548,208915598630941),(553,262472305979671133941301526556),(556,1053966022695166087),(559,1139536614504374429),(563,1148557008301564077),(565,139103321940125),(569,842273198023557148),(573,8634067138275356328137),(576,2576128491667288936085706539925510),(577,8670816494189718782108),(578,12913288357382577635358),(579,1148553160010948806),(583,66524144902164),(585,1008928926708973726),(586,1139540462862295221),(587,1144036915530088606),(598,1764762774112797123438590556241924),(600,106394807025368205200441376),(603,14499618279578013556770),(604,900819989153226806),(610,132506520682669),(616,1121488674648490024),(620,544997681681080337),(622,1139545959749345461),(625,9408947495606859382950),(633,572025880273788973),(651,118477608307068424572575750),(654,126941712560545388294848554),(656,1067482316921069746),(660,11275280485),(662,13422764133),(665,1711436585461456925),(671,8782476496976976179004525519249414),(672,16175161573),(675,129207985799341),(682,1148557008570163405),(684,15369609389),(691,14093884496544566927454),(692,240189082819574328067079929862),(694,13503521126143666995246),(695,139103120875674),(700,1148555360443703471),(701,1148547113099509926),(702,138005420974249),(703,76776124683524217620529326),(708,9335038892430503157908),(711,1139543212849471689),(721,1878068121400131634),(774,139104060137645),(783,17114710238),(784,8412399873894994190360),(786,1121519467080974422),(787,14352044320389790793794),(788,14499438098204019703812),(789,14647012050793696116740),(790,139102986403898),(791,106115154485405),(793,1711437685778587685),(794,3121273),(795,2892119),(796,3514653),(797,3547417),(799,3219725),(800,9335020890678189547701),(801,14351918195407746891782),(802,14462598659850004201478),(803,14610172612439680614406),(804,983017480915911197966957854724),(805,3481969),(806,15089787958356128956422),(807,3514697),(808,13154230372),(809,12986944728737324965905),(810,3219733),(811,3252501),(812,9408852908468806017184),(813,100617462030489),(814,3209981195944173182996),(815,1540278906014310419),(819,3514649),(820,9408979012007084064920),(821,3219739),(823,14499618272979467206722),(824,3547421),(825,8191322758108935512214),(826,1126036807986757758),(827,95668115996806),(828,3252519),(829,3547433),(830,3219755),(832,1130529415316856980),(833,1148553159004086453),(834,2531629),(835,3547437),(837,529870376669163829950157144080),(839,66524010659876),(840,4686035995256739479588),(841,14966554779),(843,3547445),(844,2547993),(846,3547447),(847,3383611),(851,3350847),(852,79),(858,3547457),(859,3219805),(860,37783396483990235822694445),(862,3252551),(864,3219821),(865,3252585),(867,277332120255001184419984195630),(868,14610298737421724516418),(869,1085497266528592041),(870,1867876),(871,12214345787),(875,3383639),(876,1072107153535342492846225825814),(877,140203907670214),(878,869292046204256390),(880,1884262),(881,16980598910),(882,12950091770787864870978),(884,1753174),(889,3514721),(890,1441187617906696224),(892,127006882062505),(893,3416421),(894,140204444491960),(896,120960373129350),(897,120959433859220),(899,55617303037778584380014728),(900,139100771778741),(903,311984466314842790047477006342),(906,12214247475),(907,138003206480020),(908,119697676230353639839383581),(909,1860053722890649650),(910,135802304028826),(911,1148521271623303322),(914,100063678734356),(915,1148521271623303338),(919,990907380500955277),(922,1013420430231576724),(923,1107986125794893864),(927,3383679),(928,1697253593662491852804),(930,12655038458795020525655),(931,14757962765303624187934),(932,140203907399782),(936,1277980),(946,837765198806908986),(949,140204444147881),(951,517249968874847473924858423823256049025030),(955,138003475005588),(960,17114734694),(962,102266795630643),(978,1245208),(992,139104999710877),(1007,1376296),(1009,4237577169921956784733486854289833249753735174),(1023,1409068),(1029,29231426697017379847317882835073332582858556121094),(1033,1697908742404325398),(1038,1474612),(1040,11419353181773895727338197251643776348635954987012),(1044,34714098371528648029330223711369305666582933979140),(1048,972895729294319769),(1051,1490998),(1063,1523770),(1066,869298094457749657),(1069,8412553061708635938874),(1070,1080990367829164060),(1073,589382020818824303714407374620712511971334),(1075,1572928),(1077,7896071249241727221809),(1083,1638472),(1085,837764093053427756),(1087,140204511772767),(1089,1835104),(1091,12482781239),(1093,1139543211641413805),(1095,1966192),(1096,436935520438219113282029860899081032957958),(1097,2031736),(1099,188022797295623),(1100,2080894),(1101,1139548160853287117),(1105,117651435364375),(1109,1144024264971444265),(1121,17114800343),(1129,131956697792633),(1133,110512261243014),(1141,131956832239737),(1142,1031445275444134089),(1143,12986944727088997072925),(1144,12987016787980898795549),(1145,12617964804669589348377),(1146,8523220017553987543176),(1147,2271823009066154195719340926566406),(1148,3416373),(1149,3088693),(1150,208915598770235),(1151,3449141),(1152,139105000063201),(1153,2150158270771006118228631549427716),(1154,84631744164045148257460246),(1155,16980517093),(1156,169328482099220),(1157,92919873732657),(1159,137455463710854),(1160,2629753),(1162,3383607),(1164,8449581673792694198425),(1165,136905707946137),(1166,3416445),(1168,169328750534676),(1169,3121461),(1170,1387164214258737193),(1171,17114800312),(1172,16175112365),(1173,136905708019881),(1174,1013416030708703366),(1175,1387164214124494893),(1176,1387137825644060713),(1177,12987070831177568092189),(1178,103366241173661),(1179,193140408490553001469529890820),(1180,1085473624411070617),(1181,1391629878721429524),(1182,135255031529687),(1184,127005875396777),(1185,1139548160517439645),(1186,96720412005798554229776409),(1187,12987079838376689066016),(1189,1860125193092489266),(1190,1085473625619144864),(1192,106390158108042179981795401),(1193,209460656513044),(1194,1139513522344337577),(1196,1108004270018969750),(1197,2398342471100536193044),(1201,4612172457769041264672),(1202,16711999672),(1204,140204713017532),(1205,139104999669917),(1206,1013428677508309140),(1207,15772459181),(1210,16711999704),(1212,136901480063124),(1214,9076640358562769789097),(1215,93695551441256352714137625),(1216,2150158270771006118235229424582662),(1217,16711868600),(1220,38387896273767753061204048),(1221,6789226075724600008856),(1223,1085498366040219817),(1224,869294245227577480),(1225,140204444131497),(1226,833265447134036008),(1227,1085498367919268009),(1228,103366442524825),(1229,1085491220020011168),(1230,8892344072204908544136),(1231,106115422945461),(1232,1031443075414147208),(1233,833258850064269364),(1234,1876169),(1236,1139548160047554717),(1237,797230050293841964),(1238,1085462629294850184),(1239,7121258459103539544200),(1240,136903694753945),(1241,106114751733872),(1242,127008023060646),(1244,68010047216041584393093256),(1245,120960977666196),(1247,1876102),(1249,101166412267655),(1250,869295345141883030),(1252,140204511707319),(1253,101166882299913),(1254,1387138925356941332),(1256,136905708019895),(1257,68010047053911997807755400),(1258,16711606441),(1259,208915598639163),(1261,66524815949856),(1262,8523368657784919367830),(1263,140204713017564),(1264,130857387614409),(1266,8892235968219786322073),(1268,139104396026052),(1269,139104396026057),(1270,17114800344),(1272,210565000568940),(1273,139104396026044),(1274,170427993702407),(1275,8302025743848334500000),(1276,1121499123163668532),(1278,1139516266358014016),(1279,8523395679382683590806),(1280,76472675527300427052908684),(1282,208915598639155),(1283,7969822186296669536391),(1284,139653010940059),(1285,563016480049242132),(1286,208915733127276),(1287,109961968525449),(1288,169328750534692),(1289,120960977666244),(1290,69822587350213885338714246),(1291,1139548159443738805),(1292,139102919360660),(1293,1720444884026638419),(1295,311984466093463846764452904966),(1296,121506639347867),(1297,1126003273486491802),(1299,66524010659860),(1300,1387141124380270633),(1301,544953148775776276),(1303,10330505466592283009044),(1304,140204444491977),(1305,84628386370159656615223316),(1306,968375087236792473),(1307,1139540462862344349),(1309,12987016787981905764384),(1310,869298094323679401),(1312,1040432681274720425),(1314,1139548159443689645),(1315,122610177753243),(1316,846777897163571357),(1317,846777897163571353),(1318,136904701190297),(1319,16712122521),(1321,1711436586065731685),(1322,11363649243207575085076),(1323,72845935074565467380719792),(1324,169328482099236),(1326,106115020071065),(1328,4686036000204541804589),(1329,1396146124611698710),(1330,136903694753961),(1332,1955580069388444925960),(1334,544971292059893777),(1335,102816485318804),(1336,869298094323605652),(1337,1711437685778554909),(1338,1711436584387567645),(1339,74961665948353913049776276),(1340,121506505031821),(1341,136904701575352),(1344,1121499673456353428),(1346,1139548160853246157),(1347,1540284404982276166),(1348,1008892082800304153),(1350,69827377963100),(1351,905324691513983129),(1352,68727597793372),(1353,2271892346101135253292025345753104),(1355,109962438172793),(1356,3434420939639401350863678538959279347046883334),(1357,1387138925357015081),(1358,14610393306415956623366),(1359,1026913077574344741),(1361,32154218092819401625501988416508792478412572852230),(1362,1265580220942295060),(1363,121504558719097),(1364,7121289985950198505625),(1366,1085473624679514269),(1367,139104127131760),(1368,96768365756455),(1370,208915733127260),(1371,17114685671),(1372,1085473625686253728),(1374,1058449279075934381),(1375,65289410679062857581273236),(1376,1148555360108077239),(1377,100617260425342),(1378,140204712665245),(1379,3137657),(1380,986391685037965469),(1381,7084310916763327463488),(1382,572025880273846364),(1383,68727665008748),(1384,66524413337620),(1385,1387190602537803812),(1386,131956697145385),(1387,7121289989798959063200),(1388,16711688375),(1389,16711688246),(1390,1139539913710731452),(1391,106115154485421),(1392,122609909039255),(1393,16175112236),(1395,9335178527112722612397),(1396,98964167155732),(1397,544997681681211424),(1398,193520556695584),(1400,1139541005369638956),(1401,14462819353825609121798),(1402,139104126631980),(1403,139104126632036),(1404,10330361344806667583505),(1405,12885942331),(1406,1139531664621174884),(1408,119686534126683053747281926),(1409,101167352160413),(1410,584339738766673457918419124240),(1411,170436516528135),(1413,1441187617638129681),(1414,386269332112014665571836854288),(1418,8892199939423304261792),(1419,14093884496544365551703),(1420,2892057),(1422,7121294495048188510236),(1424,14499438109751106387972),(1425,517249969199395741771411336494911381028870),(1426,262469585527588075253608267780),(1427,9076622342513851834518),(1428,1387141124380139545),(1429,10330361346456203501573),(1430,1148541614736212128),(1431,1148520721666203798),(1434,11363649242107861958661),(1436,75565907375628005150113950),(1437,1135009372893569078),(1438,16980074653),(1439,139104999973052),(1440,10330613546385800347668),(1441,1148557009912217778),(1442,137455464014002),(1444,2040023),(1445,16712122569),(1446,16711999689),(1447,16980336828),(1449,1540340480276619286),(1450,1135017065582485605),(1451,2576170576490284032236265043787782),(1452,120960776331460),(1453,74356907868128918665347224),(1455,12987016787982039982112),(1456,1148550411634393254),(1457,15973802119),(1458,103375185313607347478388808),(1459,1540282205959020614),(1461,119989097704049228950732823),(1462,1540348728828502083),(1463,12987070831177568067609),(1465,136905708085432),(1466,208915598811243),(1467,17114816570),(1468,2576128490155799620174094574682118),(1470,108863933456486),(1471,419240837358325359305714266051415610802180),(1473,119997251088368065554096134),(1474,118761349873757),(1476,12618036865013211799574),(1478,1139514622123278364),(1479,140204444418232),(1480,1441205211434917905),(1483,980563363679120083354257047618),(1484,4612231007312170688537),(1485,869295894763479206),(1486,973114565064546966433114931204),(1487,136904701427878),(1488,1013428677508505757),(1489,9187446938089251324056),(1490,1121514518004285592),(1493,20771479616322655426023469252228661254),(1495,1441205211434975257),(1496,208915598762029),(1498,3434420939639401343435736071774076892465905668),(1500,1585320401456734217),(1501,1085473625216458918),(1502,127008023036070),(1503,9335178533708785746077),(1508,9408852906269715611846),(1509,14020912673430744506413),(1510,14429905049),(1511,138003474841748),(1512,12483289143),(1513,208915598762085),(1514,99517749108893),(1515,619044377214654560521313239220),(1516,1148557008569901229),(1517,139104395681965),(1518,140204243165403),(1519,10330505473189352775685),(1520,84628386370172851560062996),(1521,9372031483412445790382),(1523,120960776290438),(1525,139100771754138),(1527,16711614590),(1528,1107986675685277831),(1529,1720444885033402462),(1530,8412706204991989809300),(1532,16577388646),(1534,12148170810),(1535,13577312605488510410769),(1538,16712130686),(1540,208915598770259),(1541,84628386433217747979804692),(1542,1139548160450330797),(1543,1139543212245393589),(1544,16711876807),(1545,12148170806),(1546,139104060399742),(1547,16711876734),(1548,1067482316853887130),(1549,1148553159808393271),(1550,119988322805682997972582406),(1551,10330505466592283009046),(1553,93546062451159088094922321490890741448934485527674884),(1554,12550840477),(1555,6936818041613878403212),(1556,626473225859542488353142571036),(1557,103366240927802),(1558,10330361346455935041553),(1559,1720444884831944751),(1560,140201826934967),(1561,29319144589002841736323097),(1562,14765162630),(1563,824256599686324326),(1564,1878069770264682516),(1566,139104999809212),(1567,131956697792553),(1568,131956832239784),(1571,132507057365116),(1572,869294245496037524),(1573,16711950462),(1574,1031443075883933894),(1575,1148520721598955670),(1576,544971292261195801),(1577,140204713124078),(1578,517249968874847473924858423823256384765958),(1579,106115422920873),(1580,869298094323605657),(1581,4237311749177297954312641969703057930632445958),(1582,973052003153381909922811265028),(1583,572025880273756189),(1584,11806353092075116109849),(1585,16980353120),(1586,1139513522008596634),(1587,10268876828),(1588,1711436586065584219),(1589,846779546632364189),(1590,1139540462862295213),(1591,140204712886460),(1592,7121289990348714778777),(1593,869298094323679385),(1594,1711436586065731629),(1595,421963096293697819982762478461981328277508),(1596,11437229051169701388310),(1600,76473782453557429707505708),(1601,16980353052),(1602,1585320401457225760),(1605,120960776331398),(1607,93546062451159088094922321490890741462446933677228036),(1608,9224480051020600803506),(1609,1121505171081592934),(1610,58160661711664123519741492488445345817),(1613,140204712501405),(1615,126457260343397),(1616,11806425167262682292249),(1617,419240837358325360212408630762387491831812),(1618,1261025489930362888),(1619,13422764135),(1620,12349530247),(1621,1135032458745028649),(1622,102816686710941),(1624,12147925020),(1626,208922041360443),(1628,128658230165701),(1629,15705350362),(1630,140204578783461),(1631,125357748330537),(1632,123708817088672),(1633,1387210943368503321),(1636,14832074780),(1637,1148553160681996466),(1638,1540282755714834454),(1640,9335119983065339117739),(1641,140204511600726),(1642,129758077427930),(1643,106397278479195386750902289),(1645,139105000063072),(1646,869290396399902854),(1647,42208120937321059761590064915854639254),(1648,1040432130579177622),(1651,4686035998008269864989),(1654,63473212966840620113051787593081520194),(1660,102262701989908),(1664,125357748953229)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22720dfcc4b1175 0x2240df80f91696 0x30144118779115a 0x105c1d1882481f3) (w 0x11dc60d41bf826a 0x207c3798b5f0683 0x6fc65084470d66 0x301407c89ed0836)) (q (w 0x1fd207cc1350c2a 0x4d407c88050746 0x2cc4c988371186 0x7b2059c8930322) (w 0x30145a5840912ea 0x1b5c1a083f681f3 0xd045b74191814e 0x1bb460b84170fce))) (q (q (w 0x1b6c3f5833f0322 0x1f8407c87e5068e 0x1f5c05d87ed1696 0x64630a87ef180a) (w 0x2474302844f09a1 0x64429a89450d5a 0x1ecc3e986150fde 0x10e20c8c2110166)) (q (w 0x7b62f48615180a 0x221c0f683a30fa9 0x6443f888c30fca 0x1fbc3eb87b3026a) (w 0x2482059c2110166 0x2ca0c8c9d71246 0x2ce3ef88930ed6 0x22451d8c390ddd)))) (q (q (q (w 0x1abc1d841ed889e 0x1054232814a8423 0x30e40b2414b8782 0x24220b2c089089e) (w 0x85450f43419276 0x27e405943498412 0xba440a43579126 0xd5c42789930763)) (q (w 0xd5e449876b1126 0x224c05d861501f1 0x1ba432e883681f3 0x84221cc14300fe) (w 0x23fc46088ad10fa 0xd044848015014e 0x13f443b42118286 0x224a1a0c88f0d9a))) (q (q (w 0x10e4441446993da 0x126e20b88828873 0x1b3443b84eb0e91 0x24a407c841b068e) (w 0x12d6059889308d2 0x5ac22e80ed021d 0x26fc024804f06fa 0xd04165855912de)) (q (w 0x105c20d8439096a 0x2cc18680bb08d2 0x5ae07c83571126 0x8cc108837f1189) (w 0x258c23f83488423 0x20f4227853102ca 0x1ee442488451082 0xd06108875f1076))))) (q (q (q (q (w 0x2a24108808910b9 0x32e400f83768423 0xd264b784c709c2 0x2dd452988210c09) (w 0x1ab447c891d049a 0xdfe29882331016 0x1abc39c876f061d 0x21f445d889d0056)) (q (w 0x23fc4628779115a 0x8cc484865d14d2 0x6fc31244399512 0x6fe20b82490f92) (w 0x224c20d84170422 0x1b7c36d82e08423 0x1f1c05386d91836 0x185460284390112))) (q (q (w 0xd5c44983471512 0x20fc43f816485c3 0x301417087b91092 0xd5c2fa80f90c2a) (w 0x11a420b8a890836 0x20e20b2c16b1126 0x2124422883f03da 0x1f2a0f6ca890f72)) (q (w 0x1d3c3e287cf06fe 0x22c04187d10f7e 0x8441a483410112 0xd1c0b281ed037e) (w 0x11a420b841b1512 0x301405982ab02d6 0x3e41ab86151126 0x43452384aa81f3)))) (q (q (q (w 0x20dc07c888682cb 0x3e63ef88930ed6 0x5ae44989931039 0x2f5a0f6caaf0c19) (w 0x30542c8846d0ae6 0x30142a8822513be 0xe8a108c5e90c2a 0x21143e788c1026a)) (q (w 0x7b412488c30422 0x5ac4ea861505c6 0x5ae07c80b31126 0xb7c5c783551501) (w 0xec4108c5e9052a 0xa564fc884f13aa 0x20dc64183a30dd1 0xb3459f860f1512))) (q (q (w 0xb8630a82e30bd2 0x15240dc83d117ad 0x119c4808a310aae 0x17a430a8c05082e) (w 0xd06174883c8373 0x27b21a4c2e90f71 0x3ea0dfc83f037e 0x2d7c15689370012)) (q (w 0x12cc2b184770a3a 0x2604629861d0bce 0x18e437988f105da 0x1a5447f8209042a) (w 0x2104127895b14d2 0x111c41a875f1076 0x10a41a083490112 0x155c2ad854917ae)))))) (q (q (q (q (q (w 0x213c2f48c050a4e 0x6e40df8a890f0a 0xa5446182e10422 0x3e4059861505c6) (w 0x2a8a004c16b1126 0x18e437980e311e2 0x256c34a8209042a 0x20d43af883b049e)) (q (w 0xd041a48089088e 0x110c2368bd70a22 0x6fc00489df182a 0x213c3c281b91512) (w 0x17a460288c305c2 0xa54108861505c6 0x2cc44980f902d6 0x263ef889313aa))) (q (q (w 0x834391891d0edd 0x2ce0a189db0b96 0x1a1c48e867d02dd 0x1cb439185170d6a) (w 0x10bc29d845281c7 0x7444eb8b290c02 0x2ec439686970bbe 0x38a0b5c723123a)) (q (w 0x276c2e582f105e6 0x1a140b740e385d2 0xbcc09f867d07fa 0xba4178830f0a2e) (w 0x122c2de893c82df 0xadc3a383f28373 0x6fe3e387c5014e 0xe6c005808102e5)))) (q (q (q (w 0x30406283f3064e 0x114434580a707ea 0x18ec34e8b07037e 0x1c8439186d70e5a) (w 0x16742cd85dd0b96 0xfca040c6010c0a 0x29c2ee83cb18d2 0x32e20b9c7c7161a)) (q (w 0x2c120e8c4cb17ba 0x1c8436b81730892 0x149c29c853b0b96 0x2ec424c86150102) (w 0x29b4040c2f105e6 0x2e240cc4209984a 0x9ac0488003079a 0x24dc59086570cf2))) (q (q (w 0x2c323864501ea 0x30406282f30102 0x1cb448a86d70c76 0x172c10682050e42) (w 0x1d8c42980a713b6 0x9241048857109a 0x5da040c0090c6a 0x74c0e78b251562)) (q (w 0x167c301860108a2 0x2c01185a10b36 0x46c1a980c507e6 0x1b5c31d8a1f022e) (w 0x1ca4101820d040a 0x172c4ed87210e5a 0x20cc41e8c250f72 0x1854040875f1076))))) (q (q (q (q (w 0x8e00486351762 0xdac29d8c09037d 0x2063a78bb102e6 0x166c2ee833307e5) (w 0xf2c21583f28123 0x24430186010256 0x5ce15b864d0dce 0x1d8c4298177814e)) (q (w 0xbc46128857109a 0x1d442e587210dae 0x6fe31a84990c2a 0x4fc0df84731065) (w 0x240118135025a 0x10a42a08cd48047 0x149c29c812b1082 0x247417686010c9a))) (q (q (w 0x276c391820d040a 0x20d43af883b0b96 0x210a0dfc5df05d2 0x114c36d8b67067e) (w 0x2ec430186010a76 0x1c8439186d7123a 0x52c2e583471072 0x20d441d883d0f72)) (q (w 0x6fc09a82e90ec2 0x2424c80230bbe 0xbc417988f68047 0x6fe06289db00be) (w 0x4d43da8c2510f5 0x1cb431d81bf039f 0x1fdc40280a70b96 0x2401187571006)))) (q (q (q (w 0x83c07140238b02 0x217c426876310a6 0x22d40bb88c081c7 0x8341798789111a) (w 0x2474178830f041e 0x1cb439186d70d6a 0x21120bbc5cb0e42 0x2020e9c1770156)) (q (w 0x1b5c48e82f1184a 0x38c2e587210e46 0x4d424c861505d2 0x1802040c13f025a) (w 0x1c8c612891d1676 0x21143dc85350b96 0x18540e981350102 0x30943da40818932))) (q (q (w 0x2443008bab0892 0xbcc3fc82b70dce 0x1ff43ab89db05d2 0x247439086d71006) (w 0x73c2e582f10e46 0x203440280a709b2 0x185401180810fee 0x8e00481b90932)) (q (w 0x81434b82f307f9 0x172c4ed872d041a 0x22b443e88230103 0xca41fa40918ef2) (w 0xe741fb40e3864e 0x38c0b9c1730736 0x18ec48e801305e6 0x1c8c10682050dae))))))) (q (q (q (q (q (q (w 0x172c4ed87210e5a 0x126430a8091014e 0x1a5c17883fc8123 0x21f441185cb0e5a) (w 0x27d20e7c779115a 0xbc40b9875b0466 0x245436b891d01c6 0x29c2e587210e46)) (q (w 0x4b409f81cf03a7 0x24624c86150122 0x287c08b89cb0189 0x276c101820d040a) (w 0x73e2e5872d0c76 0x61e32481871705 0x20e41a884f51085 0x73c09a87b90296))) (q (q (w 0x172c0b588330bea 0x20d43af883b102a 0x126430a80910ec2 0x172418680bb054a) (w 0x5bc17888908123 0x22b443e88230c6a 0xc343bc88c110d6 0x4fc0e9813f025a)) (q (w 0xeda0a5c177025a 0x18141c385070daa 0x24740ed86b9030e 0x7c40fa86970d0e) (w 0x1cb4391816b143e 0x2ac26c85cb025a 0x2054422820f0a6a 0x52c41a875f1076)))) (q (q (q (w 0x24624c86150122 0x2dfc09f84d9037d 0x296417882f302da 0x245434b863b04d6) (w 0x172c04587210e5a 0x201411980a7144e 0x1ff440187f70fea 0x6e401180910eae)) (q (w 0xf3431540238012 0x237c19f819707ea 0x9ac1a3818f16c2 0x19141058b21069a) (w 0x81400582f30c8e 0x31406088e3041a 0x225445c80ab061e 0x1b5c48a80a70f22))) (q (q (w 0x1cb431d86b50e42 0x2182048c8c50b96 0x1f44174814b984a 0x6e40048091026a) (w 0x5ae01188491022 0x1a5c52c82f11769 0x172c513872d0116 0x6e4048812d027e)) (q (w 0x21240b5882f0466 0x22e444a87911022 0x2ca011c0090046 0x24642c884d10a6) (w 0x232444488b30165 0xba43418090825b 0x18ec1e785bd0026 0x5ae00485cb0e5a))))) (q (q (q (q (w 0x2a241748c2510b1 0x21fa0b5c16b0286 0x1dbc3fc80630bea 0x1cb435a8baf05d2) (w 0x1cac3798723123a 0x1ff43ab80090b96 0x5ac0b7c8071006 0x232a0b5c0230b7a)) (q (w 0x276c44688b518aa 0x1cb431d80ab0026 0x5de2e58723123a 0x209444088af0101) (w 0x172c396863b0026 0x1b4427a83b88103 0x2bb464284a30c86 0x276c096820d0102))) (q (q (w 0x1cac379863b0026 0xbcc2e5872d05e2 0x22bc3be83fc8103 0x4fc0a188251102) (w 0x18742ba84770102 0x1a5c2c082f30c36 0x242e5872d05e2 0x4b60c38b008103)) (q (w 0x2042fa87630121 0x16f40b7800905d2 0x22bc3be812c8103 0x87c0bb88251102) (w 0x172c39686970d6a 0x204004816f05e2 0x20601185bd02d6 0x5ca048c13f14d9)))) (q (q (q (w 0x22043be88bb014e 0xca4479887c825b 0x2bb400980b3064e 0x18ec39086d70286) (w 0x172c39586f30e5a 0x1b5c1788091025a 0xbcc391891d0e42 0x50c0df40b38b96)) (q (w 0x200c4028807014e 0x1cb431d80b30eae 0x1f8c403412d8b96 0x4b43ab87fd1006) (w 0x247439686b50166 0x185404085cb0e46 0x1c41b80090046 0x2061e781828047))) (q (q (w 0x9ba059c1151949 0x37a08ac24104f2 0x21b206fc0970832 0x24d2096c7db0a06) (w 0x31843d8416b8482 0x18142ef885a82df 0x1b6c44741778c06 0x60e366832f09f6)) (q (w 0x60c018c0310d99 0x332c65e8c908307 0x11742df82410306 0x25e4449418388de) (w 0x2fc20c1c1830132 0x904449890f04fe 0x60c2d585bf0373 0x20440b787f0837f)))))) (q (q (q (q (q (w 0x1ad448e8177119e 0x4b42e5872d0e46 0x5be28f861a825b 0x9f409685bf0992) (w 0x32440df8b0304f6 0xb740c185ab07b2 0x1174237816b058e 0x904221847108ca)) (q (w 0x2022096c5bf0c5e 0xf5a0b5cbd31762 0x26438085bf0482 0x90430a8ac3025a) (w 0x5de20a83e4825b 0x219a0c1c01b1385 0x304c5fe81bf85d2 0x73e04c8a5d04be))) (q (q (w 0x13820e9c01d140d 0x17b407941f18b76 0x1b9c64a41f58bde 0x260415b8a1f064e) (w 0x166c2ed811b00ce 0x2dbc2528aed0702 0x29d422486050c06 0x18ec48e86f30026)) (q (w 0x1cb4391872b0dae 0x2ebc0f785cb0e42 0x50c2278911151a 0xc2c05380e2840b) (w 0xe042ed85df1302 0xadc35286050c06 0x247439086d7090a 0xadc37384a50e46)))) (q (q (q (w 0x2bb4396863b0026 0x1bcc0a184a10236 0x2ec45cb40138e56 0xfc4054801881c7) (w 0x118c1f140a987e6 0x10145ac42098b4e 0x83e2f7860e8417 0x84620d8c1106c9)) (q (w 0xac210ac13d061d 0x87e16580550386 0x44a12fcc250f2d 0x2912137c2d30132) (w 0x11f41fb427d8bde 0x1ccc319824c852b 0xf142ca42ad8d1a 0x6ae0d5826a856f))) (q (q (w 0x1ef216ec13719cd 0xf145f142e1858e 0x6ea036c06d009a 0x305a0ddc1891356) (w 0x302a185c61507a6 0x50406243278112 0x1cfc03d43418056 0x3c5bf407b8dae)) (q (w 0xf942d38c908693 0x1e542004351876a 0x118c1e084a90912 0xdf42204355882a) (w 0x226c2a1835506af 0x118c20a86e31202 0x312c27d88e886ab 0x3ba1b5c8d911ca))))) (q (q (q (q (w 0x2cb42b7809b029e 0xb34171836b0912 0x2404307855d05be 0xdec1b983550dc6) (w 0x118c20a83d111da 0x16fc39b890e81df 0xba409a883715d6 0x1e943a888671126)) (q (w 0x95c5c7888f109e 0x183c50b82c904b2 0x1b8c04b80991132 0xb7e1aa8463082a) (w 0x41c660816f06ad 0x18721b5c5bf082a 0xdac1728b2f15c2 0xeec035437f8b7e))) (q (q (w 0x147c1ab838f13ee 0x105430e861b091a 0x23aa035c90108c6 0x33041ab8545156e) (w 0x10541b782e5020e 0x734231860f1202 0x41e20a8b8f1126 0x118c233854906ad)) (q (w 0x289c11987f686df 0x41c40787f506fe 0x118c307807f171e 0x19a420a890106de) (w 0x16fc1b5806a820f 0x118c30785c9054a 0x224a035c1071202 0x26a035c06b1462)))) (q (q (q (w 0x186a035c06b158a 0x12bc06e83610412 0x12ac24689c90172 0x10540b084630cb2) (w 0xa6455b8c408173 0xd5c2a2851f0172 0x105448081611982 0x16a460c40b988c6)) (q (w 0x1a4c083c51f0c36 0x3c408342098956 0xda2083c209029e 0xe3c4fb83bb01a2) (w 0x2e4172810706ae 0x183c1b7806b012a 0x226423184151202 0x1b8c1aa80ef05be))) (q (q (w 0x22640b7890080d7 0x16bc2d3833506a2 0x118c03583e507d6 0x932035c4150dc6) (w 0x16cc5a540b98f0a 0x2604591813881a3 0x3be5ba84490a66 0x26c2083c07f144d)) (q (w 0x25045204139883e 0x5be21e8a46829f 0x1c6a104c4bd0c09 0xe1422984bb085a) (w 0x8d44eb8bd30c02 0x1c8c48e87210bbe 0x8e6041823885bf 0x1c6a172c3370e69)))))))) (q (q (q (q (q (q (q (w 0x15c42c843358a2a 0x2a740c58b8286a3 0xd5634b84d90472 0x18ec1298a99018d) (w 0xbe417b82370d2e 0x172c51389db0e5a 0x31e21b0c1350112 0x8cc4848349017a)) (q (w 0xdae00c83f68693 0x285a1b7c0951401 0x88418c437f88c6 0x28c09480c08443) (w 0x1aec0c98b9c8147 0x31da094c3430032 0x4a41fa85a1079a 0x28c28680c3004a))) (q (q (w 0x982012c0a715f2 0x4cc61640a3857a 0x1cb431d83528253 0xf0420a8c4c8327) (w 0xe3e1218726870f 0xe6e2ee84450bfd 0x328a14bc2971235 0x276c08b805f001a)) (q (w 0x94c0a180c1018e 0x191a08bc24f046e 0xe7647b80e781ce 0x111433580e50cdd) (w 0x191405684ad0896 0xbb417589d705d2 0x1abc39c80c51722 0x1a5447f869f0cce)))) (q (q (q (w 0x20c04585df0d1a 0x2b611a814314d2 0x28201fcb91007d 0x152c51b40a1805a) (w 0x61c07140e588e2 0xf3c20583e481c7 0x70c08081e8830f 0xc620f4c055043e)) (q (w 0xb6c55443a38586 0xede11683188763 0x2ab21ddc2990631 0x3ac63243c582aa) (w 0x88402a43d38cee 0x183a110c2c10636 0x2f3a1ebc5ef0586 0x2b7422f8ae71972))) (q (q (w 0xff620e891887b3 0x247411c8c5b1421 0x3032200c5df11f2 0x914159441f85b2) (w 0x11444814429854e 0x234042820902fe 0x2f4c224890914b2 0x20c04f807c810b)) (q (w 0x1a8c350862b0cd6 0x1d843b680110612 0x7400f8899189e 0x13c02480510eca) (w 0x23627b875480fb 0x170c37082098502 0x1d84216c5b90f1e 0x111466b8a92885f))))) (q (q (q (q (w 0x251c2518c850ad6 0x1ad43798bf30ace 0x1c84396872b0e7e 0x1dd43c985d90b96) (w 0x219c0a1847d0eda 0x1b844aa808c8873 0x11062dc878f0b86 0x2efc564852106f9)) (q (w 0x1e2c3a882cf1286 0x9f43ac80ab06c2 0x1cac37989470886 0x10e4220875d0b96) (w 0xd3421788670286 0x1db43ba8011084e 0x170c37085a5048a 0x1d9462787951952))) (q (q (w 0x7c027804900a2 0x16e43c78883003a 0x2ec3b085c50ef6 0x10be03f811684fb) (w 0x50c4a3844307ca 0x1db43ba801110ce 0x1bcc396863b0d2e 0x1e5444185cb0e56)) (q (w 0x1d9462782090f1e 0x7c027804900a2 0x170c37085a7003a 0x17143bd85b90f1e) (w 0x10e613e87611952 0x1d9421c84410eb9 0x1d84027804900a2 0x50c22189468873)))) (q (q (q (w 0x9e404c886707ca 0x11062e2877b0b4e 0xdf408283390061 0xb2c55e871d1592) (w 0x11043ae80e30ffe 0x24743798b6f0ea2 0x1cb4391872b0d2e 0x10e43c985d90b96)) (q (w 0x1db43ba801104fa 0x32a42e185a7048a 0x220c23e85b90f1e 0x1443b28c4f0f2a) (w 0x7400f804f0092 0x4163b085c50ef6 0x4143a682830001 0x1240288765189e))) (q (q (w 0x32a400e801f009e 0xa1c04641058ec2 0x1e3c2e186e10e9a 0xdf213ecca90b72) (w 0xacc564852119a2 0xce602882cf1286 0x26843c583550f05 0x13d43b98415133a)) (q (w 0x6c3b687750022 0x1d742e5872d0042 0x2321aac78f10ce 0x313c3ca835504f6) (w 0x170c370801d003e 0x16e43c7827d1952 0x1e3c1048ca8811b 0x2342e186e10b72)))))) (q (q (q (q (q (w 0x1443b281050ec2 0x91413b804f0092 0x12400f801d0eca 0x2363b08051009e) (w 0x1d42082cc1304ed 0x55c17682eb10c6 0x1fc39680d9024e 0x4400e8a270b96)) (q (w 0x8d400d876d0eea 0xa1c13a42098832 0x1d74104827b8eaa 0x7c3b0801d164e) (w 0x1dc19a4209811a 0x75401f82eb1302 0x289c3b687750022 0x111413d823505da))) (q (q (w 0x28443008603070a 0x1c8c35a8697123a 0x220c2e587210e5a 0x1d7404685df0412) (w 0x7c3b0801d164e 0xa2c13a403f8f26 0x7c00e803f0f1e 0x32a43b0403f8ec2)) (q (w 0x1ffc494878280ef 0x100407180b70f16 0x1db43ba801111f2 0x3443b941d58bbe) (w 0x84c1ce80ad005a 0x1ab45d78b0b18c2 0x1dd40088a7503aa 0x172401488990eda)))) (q (q (q (w 0x39a0eac2ed05d6 0x1cf435a86971616 0x4417582ed03aa 0x39e046876d0eea) (w 0x1db43ba80110a7d 0x17240148c4a83ab 0x1d743d280e70efe 0x1d8403b827f01f2)) (q (w 0x226401f87a50f26 0x1dca073c5c90052 0x1be417286e109ea 0x1dd424c82df0f06) (w 0x1d443b080210eda 0x1cb434b808d1652 0x220c4858bae8413 0x28443aa807f0412))) (q (q (w 0x6c11a81d5144e 0x1cb435a8697003e 0x2343c787a50b96 0x754082875c83ab) (w 0x7c00e803f01ce 0x2fc201fc7930ec2 0x39e3b08c1304f2 0x149c0eac4c30f05)) (q (w 0x24745088601030a 0x172c39687230d2e 0xa0414287550f1e 0x9d404685df0ec2) (w 0x1d743b0801f003a 0x1e4c01f876901ce 0x826493878e807f 0x9ee2a28bdd06f9))))) (q (q (q (q (w 0x8443c5850b0ee5 0xdf213ec7550616 0x15cc3058c1508da 0x1ffc30d878b0aa2) (w 0x1abc18786f50426 0x9f43c180b711fe 0x1d5462588830286 0x82414582890f4a)) (q (w 0x1d843c781b90eba 0x22642f48867011a 0x41415440b7807e 0x17243b0801f003a) (w 0x140c05b4105816e 0x4f417688628413 0x28a43ff89a90ea2 0x172c396869705d6))) (q (q (w 0x4400e8b270eba 0x1d8400f876d0eea 0x1e0c082803f011a 0x17a443381a90412) (w 0x41601f80b71132 0xbac0be820d16fd 0xb8c1768a110eb2 0x276c39687510d2e)) (q (w 0x50c2e580890116 0x1d743d28235144e 0x4143aa8737050e 0x1d843b687750022) (w 0x2dc433803f011a 0x5f60c58782820b 0x6243c1855504f5 0x1a5c1718a110eb2)))) (q (q (q (w 0x172c044872d0ea2 0x1d743d28235144e 0x1d843aa8737050e 0x22642f48901011a) (w 0x1ac3b9850d007e 0xfc082877f016e 0x1d8400f801d04ea 0x1ae046886705de)) (q (w 0x1d4205bc1550ea1 0x27443b0410585b6 0x224513418b80d6 0x1ffc1ec87828413) (w 0x1a5c1268a29030a 0x289c2e5807f0e5a 0x1d4416d8471046a 0xa0c3aa87a50412))) (q (q (w 0x62c3c78ca90502 0x1d7411a803f0ec2 0xfe046806b01ce 0xfa035c55b06f9) (w 0x1de03b8761085a 0x16fc03b8afb0f29 0xfe3b0808d007e 0xdf203bcb630f0d)) (q (w 0x183c61e854508b6 0x1b8c44c82d512d2 0x25c14981d2811b 0x616247875c81cf) (w 0x10d40c3807f012e 0x25641fd85bd074a 0xfc0278021003a 0xa8c48589da830f))))))) (q (q (q (q (q (q (w 0x99400f815510ce 0x36409381d30b92 0xfc00d801d00fe 0x3a429380fe8317) (w 0x29d4227871908fe 0x19b45ec87931266 0x24c409887830ffe 0xc4418a87550a06)) (q (w 0x5a406988ef0532 0x1dd4008818b0ea2 0x220c02780490eda 0x1a5c11981870ef6) (w 0x1c8c48e872d0ce2 0x1d742e5872b0de6 0x36409381d3007e 0x3fe00d801d00fe))) (q (q (w 0x4c622d841f06f9 0x1d7411980ff144d 0x7ac1be40ff807e 0x62e024846d14f2) (w 0x62c636854900d5 0x62e247803e80d7 0x1fc06c81270961 0x317c3c982c30316)) (q (w 0x1cac379801b003a 0xfc2e582fd0eca 0x7ae027804900a2 0x1d4404a815501b1) (w 0x1e54000847d03d6 0x6c00e875d01fe 0x3fe0c3877b1106 0x2f540c3c6f50eb1)))) (q (q (q (w 0x1ad43aa83e50b5e 0xae20f5c5cb0e5a 0xdf4174876517fa 0x42422e8103030e) (w 0x1cb435a81eb08de 0x49c2e5886702d2 0x74c06c8755051e 0x7407f809701ce)) (q (w 0x14402780490036 0x2ac3ac40ff807e 0x1fc48440ab8f16 0x340b687408207) (w 0xf9404c875d139a 0x16841e6826b03e6 0x17424e83f30792 0x64c06180c10ea2))) (q (q (w 0x245401f80a71816 0x18ec34b87210dae 0x71a02ec4430e5a 0x1da438e82bb057e) (w 0xdec2d285a905ea 0xfc084c2fd0eca 0x61e027804900a2 0x1e541d28a090211)) (q (w 0x13c02489590b7a 0x741fd803f00a2 0x187444c41098042 0xf941e483f308fa) (w 0x1dec36b88830886 0x29c390804f0926 0x220c3bd805d00fe 0x3fc3d285cb0212))))) (q (q (q (q (w 0xb5c3ff4193807e 0x2245f5875c83a7 0x7ae027875101e2 0xe5c1be85490089) (w 0x110c4dd81928413 0x4243bd805d00fe 0x220c07f87a50b96 0x83622187768327)) (q (w 0x8340c985a707c9 0x4243bd805d00fe 0x1e942e588830886 0x6543aa405d81fe) (w 0x16ec12e86e1051a 0x1874084c03f0b52 0x1e2c27386e08327 0xdf43c185430af6))) (q (q (w 0x25a450b846d011a 0x1854010801f076a 0x3c451089ba811b 0x84e62487fe841b) (w 0x1e4c13089d717f9 0x172c391891d011a 0x29d43a8408d80ba 0xb54169884f0f26)) (q (w 0x14441cf4275857a 0x10ec23784d706fa 0x1d441f2826b162e 0x16842cd83cb056a) (w 0x1d945fe81370792 0xc0c4a3849f07e6 0x11f417e8295060a 0x4413a808d0f2a)))) (q (q (q (w 0x1b5c48a88830eda 0x1c8c48e87210e7e 0x1742e5872b0de6 0x3fc3d2803f014e) (w 0x2360248051009e 0x2c5c2b184d700ed 0xa541f9859b00ef 0x9ac39f86d708fa)) (q (w 0x1c8448a80a70466 0xf9213dc03f0b96 0x1e4c5cc875108ba 0x187213ec3b507a2) (w 0x13c2dd827d0926 0x1d7413d889907da 0x220c07f87a5011a 0x22c59a427d8ed2))) (q (q (w 0x1f44d087830513 0xcfc23f84790ee6 0x8400d88f307e6 0x9ac0cb81f30dae) (w 0xfc05389150466 0x314005862a80fb 0xc240a086a30182 0x1db43ba80110e1e)) (q (w 0x46c09784a08517 0x275c03e83cd0516 0xc9c3a88ac50f26 0x226413e86e1032e) (w 0x8cc13581f304f6 0x220c3b4808d0eba 0x18ec34b8721122a 0x1bcc391891d0e5a)))))) (q (q (q (q (q (w 0x29c02e85cb0e56 0x1f607f87a5007e 0x1e4c23882cf18dd 0xbc43a887650026) (w 0x13c024832705d2 0x1cb431d889900a2 0xce40f5408d807e 0x2ff40098793076a)) (q (w 0x12417482f10eca 0x1d7401f8051009e 0x129423c8061011a 0x251c06080c50942) (w 0x220c053807d0286 0x1cac379872d0c76 0xfc07f87a50b96 0x10d4087401380ba))) (q (q (w 0x256203eca09074a 0x1d92046c021003a 0x1e5403e82fd0582 0x1da43a8808d0b7a) (w 0x12840938143026e 0x4c3bd83fb08ee 0x13c0248021003a 0x1cac379888300a2)) (q (w 0xfc07f87a50b96 0x24243ae401380ba 0x1fc0c2803e83d7 0xfc6058cb0830b) (w 0x61c1d2427b80fe 0x2342de87951412 0x61413d877b07f6 0x220c0278021003a)))) (q (q (q (w 0x1e942e5872d0c76 0x2f443ca408d81fe 0x3fe01f85f10bee 0x1d942fc871706f9) (w 0x144027804905fa 0x1e4a07fc0ff007e 0x3fc37181858c06 0x17404680130bae)) (q (w 0x4e2e58723123a 0x16842cd807704d5 0x29c23e829507e6 0x7c43c3405d807e) (w 0xf203bc021003e 0x134c03b403d8282 0x1cfc02e889907ee 0x29c13588830dae))) (q (q (w 0x172c39089150b42 0x2b140c2408d807e 0x4dc24e87690ea2 0x172c391891d0286) (w 0x5c01740ff9132 0x3fc06080c50016 0x1dd400886430c7a 0x172c396863b0eda)) (q (w 0x7c2005c1f3007e 0xfa200bc021003e 0x110c00b8031066e 0x5040628061094a) (w 0x9ac046847f0016 0xf242d0859b079a 0xd34053872b0de6 0x1cb431d805d1132))))) (q (q (q (q (w 0x1c8448a86d70e7e 0x2e01f88830b96 0x2eec4f4802310cd 0x9ac26282330eba) (w 0x134c3aa878b066e 0x7c27b84ef0062 0x2264266803f04ca 0x23cc48a873f00ba)) (q (w 0x4c1f684270016 0x1c8436b80a70b92 0x220c01f87a50b96 0x1cfc02e889900ee) (w 0x172c39086d7122a 0x62005c8830f4a 0x29c13581f3032a 0x1d4404c81ea802f))) (q (q (w 0x220c005807f1816 0x172c396863b0d2e 0x19ca005c03f0f4a 0xe54635825d02de) (w 0x6c00e89af051a 0xf3c0248021003e 0x7c403e402f8132 0x6543c385c10806)) (q (w 0x26413a802f0eaa 0x13c010801f003a 0x50c3b48127007e 0xf3c44181370ea2) (w 0x2ef43c340318ef6 0x22c0418741032e 0x504010801f0186 0xc43ae877b025e)))) (q (q (q (w 0x1c8c48e800b03e6 0x2454396863b04d6 0x1e9401f85cb0e42 0x2fc484405d9106) (w 0x9ac018875d00ba 0x1cb434b8721122a 0xfc2e58723123a 0x1e1a018c7a50016)) (q (w 0x2f40c5405d936a 0x2642018c7a50062 0x172030c01b003e 0x1843aa801f09ee) (w 0x50c3b4800b0ef6 0xc43ae87a51106 0x9bc1c88a7680bb 0x3ca030c09908de))) (q (q (w 0x9bc087804514de 0x18404c804f0092 0x15ec27686e080ef 0x742d4840300fa) (w 0x24d40278021003e 0x12402285470f06 0x1f604c877b079e 0xf6c03e8c250215)) (q (w 0x264027837d00ee 0x247413a802f0eaa 0x2c3bd85cb0e46 0x4dc3a8801300c2) (w 0x1e9444181430ed2 0x982017c5c9024e 0x1174087843d0ce6 0x1741e78099005e))))))))) (q (q (q (q (q (q (q (q (w 0x1d44018875d04ea 0x49c0a181370ed2 0x24744418021003a 0x1dec3d285cb0e46) (w 0x29c454b402f8016 0x101c00f81b28063 0x1fc5178755051a 0xbc396863b0062)) (q (w 0x1dec00984070ee6 0x1c8c48e82750016 0xc644187a50b96 0x22645bb85bd042d) (w 0x99401082f505d2 0x6d454b405d807e 0xc402e886680c3 0x1da2018c00b0ef6))) (q (q (w 0x8142d487650146 0x1d443c9840314ea 0x11741ee845b086a 0x124010801d0062) (w 0x24744418051009e 0xf3c3d285cb0e46 0xc6005877b0026 0xe945af84e30f15)) (q (w 0x742e0840308ee 0x220c0278021003e 0x13d4370405d879e 0x1cac379805d00ef) (w 0x101c3b9802f0b96 0xc4005877b0026 0x17617a87948063 0x1b8203ec03f0b7a)))) (q (q (q (w 0x11dc20185c109e2 0x236010801d16be 0x1ffc364854d02f9 0x20a42ed844b0f16) (w 0xe6c3008605011a 0x1db43ba80110a4e 0x26b43aa40a38472 0x1e2c3ff86c9183a)) (q (w 0x23441485db0896 0x441cd86010c0a 0x7c00d876d0eea 0x14040ea40bd8472) (w 0x22642de8402817f 0x742508a8d08ee 0x172c39586f30042 0x1a3c05180be81ff))) (q (q (w 0x247434b88830f26 0xf3c39586f30e46 0x18ec018875d17be 0x101c3b985cb0e5a) (w 0x1e94005877b0026 0x169466f40a3805e 0x8400e89df0c22 0x1c743b240bf809e)) (q (w 0x3c423b8b290806 0x116c23884a10ea2 0x8400e80bf0886 0x220c028804f0092) (w 0x1cac379872d0d2e 0x1dec1e787a50b96 0x2b4c50c40bf8016 0xdf43c1833b0312))))) (q (q (q (q (w 0x150c2a7854b0eb2 0x2fc046878b0aa2 0x1cb434b88830146 0xfc2e5872b0de6) (w 0x101c3b983cf005e 0x1d74005877b0026 0x221c433408d8062 0xfc16d82cf0147)) (q (w 0xb5c16580a2817f 0x2f42fe80e30ffe 0x1d4405f879301fe 0x234513824d0112) (w 0x1dcc018875d17be 0x1dd400883cf080e 0x1a5c00988830eda 0x1c8c48e872d0c76))) (q (q (w 0x1e942e5872b0de6 0xbc005877b007e 0xc66128750805f 0xf3c20185c100ed) (w 0x1dcc0108477003a 0x2c3bd8013080e 0x9c203877280ef 0x21c018408d8186)) (q (w 0x99c01e8741011a 0x220c03b8c2f060a 0x18ec390873f0026 0x172c39586f30e5a) (w 0x1674005877b0f4a 0x8cc3ae823f047a 0xfc017823b0eca 0xc6027804900a2)))) (q (q (q (w 0x1dec2de82311689 0xc444c85f50016 0xfc017823b0eca 0x2e027804900a2) (w 0x2c04b828f04c5 0xbc1898060805f 0x6c00e828f01ae 0x25c009841d003e)) (q (w 0x73c0b4402f8016 0x12400d801d01ae 0x1d92018c097009e 0x1bd417487ff058a) (w 0xfc028804f0092 0x1d44163888680c3 0xa4c3aa8061027a 0x1cb435a800b0062))) (q (q (w 0xbc44188670b96 0x6fc01f4031807e 0xbc00580971856 0x6c485402f8062) (w 0xcfc0cc4031803e 0xc03a865f04d6 0x191c32a8679011e 0x276c10a81450c8a)) (q (w 0x93400782f10062 0x1dd400881a9144e 0x8cc20e87730176 0xbcc39686970d6a) (w 0x102c3bd891510ce 0x1c8436b80130016 0xfc017875d0b96 0x14343aa40039106)))))) (q (q (q (q (q (w 0x4c20e87730006 0x4419240038016 0x632018c76d0eea 0x1db43ba80110a1a) (w 0x181401886030bb6 0x247422480d3089e 0x934513800f0e46 0x172c39686970466)) (q (w 0xa645cd4061807e 0x1ffc030817b0eaa 0x112406986050062 0x1dcc441801f089e) (w 0x2474009800b083a 0x93400780030e46 0x289c2e5872d0d2e 0xfc017875d0466))) (q (q (w 0x1c1c14c8a96801f 0x1fc007875102aa 0x994027801b144e 0x8cc009800b083a) (w 0xc01f802f0eba 0x104076837c801f 0x822018c113021e 0x7d43b289430b12)) (q (w 0xdbc3ca810f05fa 0x2540aa8ac508e2 0xfc028804f0092 0x2864067833a8083) (w 0x186035837308b6 0x17a43078c3d0261 0x18442782fd1132 0x6da030c03f05b2)))) (q (q (q (w 0x1d6449887550532 0x7c00d80f500c2 0xc009800b083a 0x1a5c03f800f0f26) (w 0x8cc51385cb0e5a 0x4e01f802f0eba 0x4c3a882db0081 0x2c001800f0f26)) (q (w 0x2e53787fe8007 0x10141e7807d0785 0xaf438e400f8006 0x3c3b482fd0eca) (w 0xfec2de86930f2a 0x2041e784050786 0xc01f8021003a 0x3e0248051009e))) (q (q (w 0xefc2a982290b25 0x71c37085670f16 0x14942fc84e506fa 0x7c158871d056a) (w 0x9ba009c0510042 0x11940ae80990e5e 0x10fc2fb80f106fa 0x171a017c04f0b56)) (q (w 0x3c41e885b116c6 0x158c009802f184a 0x1d945fe8619057a 0x9943ca82fd0bb2) (w 0x13c001803f0b92 0x1cfc007804900a2 0x1b82009c5cb0e42 0x26bc2dd875509ee))))) (q (q (q (q (w 0x120c34981c70c3a 0x2ff42fa838f0e3e 0x12400f801b0eca 0x5da017c051009e) (w 0x13d4060877300fe 0x49c0b087a5014e 0x18ec007877b007e 0x10600185cb0e5a)) (q (w 0xa343d2897f0ea9 0x10418d803f051e 0x1c8448a800f0ef6 0xa3c06f40418b96) (w 0x33543c1406182c2 0x2d845ee878b14a6 0x7c3c3857b0b76 0x247430085270042))) (q (q (w 0x172c00185df0e46 0x1ac221804080d7 0xbc11d85df0c06 0xf240098723123a) (w 0x1843d280a707e6 0x1b5c01f801b0006 0x3c3bd85cb0e42 0x2f742bd8cb8805f)) (q (w 0xfa408487871a02 0x26413784150082 0xbc5d0846502ba 0xf240098021003e) (w 0x1b5c1f985a104d6 0x29c2e58721122a 0x6c00180610f4a 0xbe007877b007e)))) (q (q (q (w 0x1e2c0948bbb0ea9 0x1d4417d8c7502e6 0xb44169884f0eb2 0x9ac0f9802f057a) (w 0x18541f985a10b36 0x7c3b680110026 0x1c8436b89150932 0x1c8c48e872d0c76)) (q (w 0x1843d280a70b96 0x1dec01f801b0006 0x11443724013801e 0x2ec422486030666) (w 0x1d4417e85df05f6 0xb44169884f0eb2 0xfc3b68775057a 0x1d542d78a3c805f))) (q (q (w 0x1ac22181950082 0x177c13588990c06 0x4c017823b05fa 0x1e94007877b014e) (w 0x1c8c48e801b00c2 0x12642e58721122a 0x2a5a020c03f0006 0x1e2c3c183871776)) (q (w 0x8400f85350a72 0x13dc012406b8006 0x1dd40088a6f00fe 0x1c8436b89150eda) (w 0x1e942e5872d0c76 0x1dec01f800300c2 0x7c4d78755001e 0x180403587ff0036))))))) (q (q (q (q (q (q (w 0x1d942e58723123a 0x13c02480510082 0x1a9c37540258ea2 0x46c0f983330612) (w 0x16742ec843104d6 0x245424c8041004a 0x1e9405385cb0e42 0xfc00d800300c2)) (q (w 0x1da4009800f0ef6 0x946128764804b 0x1060248051009e 0x9ac44c85f30325) (w 0xaac11d82fd01e6 0x57404c810f0082 0x11dc017802508ca 0x1c8448a84990026))) (q (q (w 0x29c2e58723123a 0x13c3b480610f4a 0x1dec01f801b0006 0x2f443714013801e) (w 0xb54231837f041e 0xfc3b480130f26 0x4d448240138006 0x17bc19c80258ea2)) (q (w 0x24d4012402f8592 0x1dec05382e917fa 0x172c396863b001e 0x5ca012c013007e) (w 0x1d64178809105ea 0x1e4c01282c505e6 0xba43b28bfd005e 0x12643b68011014e)))) (q (q (q (w 0x124028804f0006 0x1c8436b800f0ef6 0x1c8c48e872d0c76 0x3e01f80130b96) (w 0x2a012c04f0419 0x7406c81270dea 0x172c39686b50036 0x106407387550026)) (q (w 0x3c3a680970006 0x2e01f8013110e 0x1fc06c8161037d 0x2ca43a68a270832) (w 0x8cc001801b003a 0x1d742e5872d0d2e 0x274a007c03f0016 0x112009c01b003a))) (q (q (w 0x594087802f85ae 0x12ac01c8b2d02de 0xbf43b4889902ba 0x119401f804905d2) (w 0xc427800f0ea2 0x149c0e887828073 0x180416f857b0b76 0x13d42ef8a110f0e)) (q (w 0x1da444c8ac50f26 0x10543b982e905fa 0x8400f876d0eea 0x1cb434b80030932) (w 0x1d742e58723123a 0x3c3a8803f0016 0x3c0818038801f 0x1d742e5872d0d2e))))) (q (q (q (q (w 0x3e427803f0016 0x2243a684191371 0xe603f801b003a 0x25b2020c4190025) (w 0x1140e28b390b5e 0xfac3bb839106fa 0x3b4089804f0092 0xb040ae8465021e)) (q (w 0x18603f80390ea2 0x57455c85070f15 0x18420a87730582 0x1da401c8751001e) (w 0x1d740018233144e 0x2ce2030c03f0016 0x1e0c0e387030d02 0x11449783750722))) (q (q (w 0x44c07680610eb2 0x13c0248465021e 0x172c396869700a2 0x1d44160815d00fe) (w 0xfc1198a270072 0x1da4001800b0eba 0x2540094039801e 0x88c15340138832)) (q (w 0xdf2022c31d0636 0xf9423082b10a46 0x1c7415a861b0b5e 0x1e4a027c21b0bea) (w 0x186c04281fd059a 0x16bc2d387830576 0x11841f583e51972 0x17d4391891d06fa)))) (q (q (q (w 0x1064012804f0436 0x1cb434b80890e9a 0x443b682f51132 0x289c03f85cb0eea) (w 0x1d7411980390ea2 0xc007803f0016 0x15cc0f380aa80a3 0xbd444c85230a3e)) (q (w 0x36409389db0406 0x7403f80030832 0x289c044874d0036 0x2c3ae87510466) (w 0xdd4021803f0072 0xb9a00ec04900a2 0xaec1f281c508c6 0x7430d85a90b4e))) (q (q (w 0x1064012804f00a2 0x22444c874d0bea 0x1d4451382f500fe 0x2c3ae82330006) (w 0xe4186800f007e 0x1dcc27c8754803b 0x25b415284150362 0x99400f801b0026)) (q (w 0x17244ed8203007e 0x7401c830d0006 0x1d741198a2700fe 0xd22012c03f0016) (w 0x1e94179813f05e2 0x4412680250026 0x8cc001876d0eea 0x1cb434b8721122a)))))) (q (q (q (q (q (w 0xfc005875d0b96 0x169c008c01d0072 0x9ac26983f4804b 0xf2400987a5014e) (w 0x245411980030022 0x1d742e587210dae 0x1b8400e803f0016 0x46010801f0af6)) (q (w 0x9400884870ef5 0x8400f857b0dc2 0xe401f805d0006 0x29c0d587548023) (w 0xa941018cd30362 0x49c0ab89db0f4a 0x1724132801f0036 0x17d4119824d061a))) (q (q (w 0x1a5c00e82f51132 0xc39089150e5a 0x2c3ae85cb0072 0xc2009c00f007e) (w 0x1043a640258596 0x24c43aa82650046 0x11ac01f82330eb2 0x1fc44c8013004a)) (q (w 0x4422c8a2705ea 0x1a5c0078039003a 0x1d7411985cb0e5a 0xe01f80030016) (w 0x7c27c8b9f0f0d 0x2e001878f0042 0x6da007c15b0ffd 0x6c001878f0536)))) (q (q (q (w 0x2444c4011803e 0x60a009c0030052 0x1d34001878f053e 0x1d52009c8670026) (w 0x2594370400b8016 0x76266834a8037 0x1b8200fc5750dc1 0x1384370402589b6)) (q (w 0xe626f86e08063 0x1b8201fc5b50dc1 0x16ec37040418b82 0x13e2b886e08093) (w 0x1b82028c5770dc1 0x674370405d868a 0x1ae0d086e080c3 0x1b8203ac9750dc1))) (q (q (w 0x2854370407793ba 0x20653d86e080fb 0x1b82042cb4d0dc1 0x27843704087874e) (w 0x23e4ff86e0811b 0x1b82048ca4d0dc1 0x338437040a39582 0x2f64a086e08157)) (q (w 0x15fa05fc4cd193d 0x23d437040cf899a 0x35e0a786e081a7 0x1b206cc3510dc1) (w 0xc3c7406d899a 0x39e2b1803881bf 0x249a076c0291131 0x34444c40f18522))))) (q (q (q (q (w 0x3ce005887701be 0xd9407fc4ed0d99 0x37c00588770042 0x219c06f81390fbe) (w 0x21400180f30052 0xe06f800b10ee 0x4400181a90025 0x176407140038006)) (q (w 0x110c63180d48017 0x2f2444c849917ce 0xc1978331080a 0x4e04489088023) (w 0x20dc2818b7d0fbd 0x2246648c348043 0x1d4206ac00300fe 0x30c439240df967a))) (q (q (w 0x37c1b0889901c7 0xcc435483c70646 0x17ec40e886701aa 0x17ec06a8cf90006) (w 0x26c61a40df903a 0x17a406f860f05b6 0x1ffa079c0030176 0x326c016814303f6)) (q (w 0x105c04d88771106 0x3541ab8c350836 0x91c56c88670012 0x207407988931686) (w 0xcc41b8837706f2 0x3ce00180bb0bf6 0x304a081c5bf0d9d 0x40c487810985d2)))) (q (q (q (w 0x17a40798a1710ce 0xd5a079c003109e 0x42e24c841918c6 0x207420b81071125) (w 0xcc4232809917ce 0x1942083c0030462 0x224c2ef8acf09f6 0x9541bf86fd000e)) (q (w 0x226419681070136 0x41e001888f0b5a 0xc7436e81fd0851 0x123420b80450636) (w 0x5742328be70582 0x30c404d861b0c3a 0x16a4198884f17fa 0x224a022c0030b5a))) (q (q (w 0x21dc051811389ea 0x2f9c4cd8247082e 0xaac19884650132 0x16a42d68579125a) (w 0x95c18d40a38006 0x24b4051809b04aa 0x226402281070af2 0x11600185ad0b52)) (q (w 0x224a051c1090135 0x2074083c417144e 0x28c232809917ce 0x219c118807f0662) (w 0x41c5f340a38006 0x2ff440e809b08ca 0xcc411880450146 0x38a022c00300fe)))))))) (q (q (q (w 0x2074427807f0662 0x19d2051c0030132 0x29c51540e38006 0x30c42de88370dd2) (w 0x28c3a88135121e 0x213c5bb80e31126 0x11403f88990662 0x2262051c0030f4a)) (q (w 0x304c48785e905de 0x37c26e884f05d2 0x38e001830d0662 0x132443b85010d99) (w 0x1fc08b8883082a 0x2a342218357186a 0xddc1bc8a0d0a4e 0x1aa41e38323065a))) (w 0x1cb431d869706e2 0x41e0018723123a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139653010686105),(1,135),(2,1744450650320982405170890815881220),(3,2064508),(4,1148483880039546905),(5,517280375573839717718348803775105830428678),(7,1121502422235496492),(8,15101255801),(9,1387138925356883993),(11,51509349584585833890109376881471201296),(12,3763460089245669244944),(13,16711614566),(14,14362927207),(15,140203907735654),(16,891779253518770230),(17,631425589077569216715839307801),(18,135255903748198),(20,8523808833),(23,7527140880715965661325),(24,135253219131494),(26,92369178460297),(27,109961364504713),(28,130855172620390),(29,9887873682463994781700),(30,106395802739669487302393873),(31,16712130662),(32,16577650790),(34,1013408332650815614),(35,14942214005766452543494),(36,17114783846),(39,132507192090726),(40,132507191599206),(42,869290396399935622),(46,118210990497894),(48,96218610196582),(49,1585320401456996369),(52,34714232175996848064678108447668795430939390058502),(53,100617059360870),(54,9372031467465299009639),(55,941353488532947089),(57,9187586535383041908838),(58,16711876710),(59,7969961829224621981798),(61,124826276857168573565165590),(62,58337423106461691351711846),(64,136903694680166),(66,16711753830),(67,9372054006909885792358),(70,130856313757798),(71,8191322758109136601190),(72,136900540309606),(73,828761848849604761),(80,22064851747506173730070553),(81,8301719462234731061306),(84,6936836652629852366313405983080464),(85,824251650810232934),(86,28226644299570490448838019947504142408891693596678),(87,9335178538109248512184),(89,153933708468232),(90,100066162573463),(91,106113677860892),(92,1387210952025743396),(94,100617327812710),(95,109962437910629),(101,103366442524829),(102,55617081717386495095152791),(103,76776124683512120845123687),(104,17114800329),(105,6752301057431114416230),(106,68173277896725),(107,101167352062054),(108,1085497268340392038),(109,136903627554968),(111,1139516270921588761),(113,1139545953775656985),(114,1139543212245393565),(115,108862792130662),(118,17046634561),(119,517282369375238859581071599976497635631110),(120,140204444229813),(121,1148557007965863961),(124,9408974450673028759577),(127,15301664809),(129,140204308963387),(130,139101174472732),(131,113945944534690000179470361),(132,99517815332923),(133,9335106467319527342233),(137,16643842121),(138,1107991623487627430),(139,419274401480860405028391380140109166968838),(140,139100368830522),(142,797232802361991302),(149,123315045777652445849600045),(150,140200014946461),(156,16711688345),(163,1582186419313723367543556622385158),(165,1135006622436786234),(169,7707630123940087290875945656098844),(181,1711493214270103659),(200,563000534916046868),(207,100616656707686),(209,100067236446375),(210,58337570702943275355152518),(211,100067236438119),(220,1126035159055245432),(221,455613016590917505982405189669),(229,128655344099495),(233,106115556941868),(244,4787126568143371773737453927768198),(246,139100771688560),(252,1076461477756739720),(258,4612231007312975994905),(261,123709823836356),(264,1121522214786891928),(265,869294245227429932),(271,58337570657900681810362502),(272,8892199941072772898950),(275,869292046472691846),(277,7121289990348245041297),(279,1085473624947933318),(284,169328347652115),(293,250081721547025668301748600840),(301,103366442524730),(303,842272646321373208),(310,7121289984300931088537),(324,11363649242107861999621),(330,12618144956902162350102),(331,136905707921561),(342,15200689142615601750066),(343,132507124736176),(344,103366643761306),(347,1085498365570318481),(366,4686035998008269840409),(368,7084401007450525270044),(387,193137991081698689172025507846),(401,67),(403,84628386433217749590450201),(406,1613958),(407,199),(408,1728646),(416,10330613570575056158737),(417,179227241021511),(419,14362935495),(425,153933708468244),(427,1053963273715253452),(430,990907380232937620),(437,6936836652629852321263114380296208),(440,1679494),(443,1794182),(444,1925254),(453,9076622340864785719440),(454,1026939476390772884),(460,2292174757820739162940200003551238),(462,3434467220035408273401358179711294466330591238),(463,18445188629502782599727253331441336326),(464,1008921229187940496),(465,1139516821147680944),(466,1144037465621479582),(470,2576145827663652890332513010057222),(472,9334921792793481552025),(475,1085473625686343849),(476,12396716465226405969936),(477,869298093988061337),(482,1085473624679489689),(483,7),(489,76471457974645264393306246),(490,1711437685778686053),(491,139102986444987),(495,136904567070889),(510,1031434828875374745),(519,16711868617),(520,968384433085554841),(521,119311441272952),(535,419274402048827300795364219801283546259462),(539,9076793500193768792262),(548,208915598630941),(573,8634067138275356328137),(576,2576128491667288936085706539925510),(586,1139540462862295221),(587,1144036915530088606),(589,16711884896),(603,14499618279578013556770),(604,900819989153226806),(622,1139545959749345461),(633,572025880273788973),(660,11275280485),(662,13422764133),(692,240189082819574328067079929862),(694,13503521126143666995246),(695,139103120875674),(702,138005420974249),(711,1139543212849471689),(721,1878068121400131634),(783,17114710238),(784,8412399873894994190360),(787,14352044320389790793794),(788,14499438098204019703812),(790,139102986403898),(794,3121273),(795,2892119),(797,3547417),(799,3219725),(800,9335020890678189547701),(801,14351918195407746891782),(802,14462598659850004201478),(803,14610172612439680614406),(805,3481969),(806,15089787958356128956422),(807,3514697),(808,13154230372),(809,12986944728737324965905),(813,100617462030489),(814,3209981195944173182996),(819,3514649),(821,3219739),(823,14499618272979467206722),(824,3547421),(827,95668115996806),(829,3547433),(830,3219755),(835,3547437),(839,66524010659876),(840,4686035995256739479588),(843,3547445),(844,2547993),(846,3547447),(852,79),(858,3547457),(859,3219805),(862,3252551),(864,3219821),(865,3252585),(867,277332120255001184419984195630),(868,14610298737421724516418),(869,1085497266528592041),(870,1867876),(875,3383639),(878,869292046204256390),(884,1753174),(889,3514721),(890,1441187617906696224),(893,3416421),(894,140204444491960),(900,139100771778741),(906,12214247475),(909,1860053722890649650),(910,135802304028826),(927,3383679),(930,12655038458795020525655),(936,1277980),(960,17114734694),(962,102266795630643),(978,1245208),(992,139104999710877),(1007,1376296),(1023,1409068),(1033,1697908742404325398),(1038,1474612),(1048,972895729294319769),(1051,1490998),(1063,1523770),(1066,869298094457749657),(1075,1572928),(1083,1638472),(1089,1835104),(1093,1139543211641413805),(1095,1966192),(1097,2031736),(1099,188022797295623),(1100,2080894),(1105,117651435364375),(1109,1144024264971444265),(1129,131956697792633),(1133,110512261243014),(1147,2271823009066154195719340926566406),(1148,3416373),(1149,3088693),(1150,208915598770235),(1151,3449141),(1155,16980517093),(1156,169328482099220),(1159,137455463710854),(1162,3383607),(1166,3416445),(1168,169328750534676),(1170,1387164214258737193),(1173,136905708019881),(1175,1387164214124494893),(1180,1085473624411070617),(1187,12987079838376689066016),(1189,1860125193092489266),(1190,1085473625619144864),(1192,106390158108042179981795401),(1193,209460656513044),(1194,1139513522344337577),(1205,139104999669917),(1214,9076640358562769789097),(1216,2150158270771006118235229424582662),(1217,16711868600),(1220,38387896273767753061204048),(1221,6789226075724600008856),(1223,1085498366040219817),(1226,833265447134036008),(1227,1085498367919268009),(1228,103366442524825),(1231,106115422945461),(1233,833258850064269364),(1234,1876169),(1239,7121258459103539544200),(1241,106114751733872),(1245,120960977666196),(1247,1876102),(1250,869295345141883030),(1254,1387138925356941332),(1258,16711606441),(1259,208915598639163),(1266,8892235968219786322073),(1269,139104396026057),(1272,210565000568940),(1273,139104396026044),(1278,1139516266358014016),(1282,208915598639155),(1285,563016480049242132),(1286,208915733127276),(1287,109961968525449),(1288,169328750534692),(1289,120960977666244),(1293,1720444884026638419),(1297,1126003273486491802),(1299,66524010659860),(1303,10330505466592283009044),(1305,84628386370159656615223316),(1306,968375087236792473),(1309,12987016787981905764384),(1310,869298094323679401),(1316,846777897163571357),(1317,846777897163571353),(1319,16712122521),(1322,11363649243207575085076),(1323,72845935074565467380719792),(1324,169328482099236),(1328,4686036000204541804589),(1329,1396146124611698710),(1330,136903694753961),(1332,1955580069388444925960),(1335,102816485318804),(1337,1711437685778554909),(1338,1711436584387567645),(1346,1139548160853246157),(1347,1540284404982276166),(1348,1008892082800304153),(1350,69827377963100),(1351,905324691513983129),(1352,68727597793372),(1357,1387138925357015081),(1359,1026913077574344741),(1362,1265580220942295060),(1363,121504558719097),(1370,208915733127260),(1375,65289410679062857581273236),(1379,3137657),(1381,7084310916763327463488),(1382,572025880273846364),(1384,66524413337620),(1386,131956697145385),(1387,7121289989798959063200),(1388,16711688375),(1389,16711688246),(1391,106115154485421),(1393,16175112236),(1396,98964167155732),(1400,1139541005369638956),(1401,14462819353825609121798),(1402,139104126631980),(1403,139104126632036),(1406,1139531664621174884),(1411,170436516528135),(1413,1441187617638129681),(1418,8892199939423304261792),(1419,14093884496544365551703),(1420,2892057),(1422,7121294495048188510236),(1428,1387141124380139545),(1429,10330361346456203501573),(1438,16980074653),(1440,10330613546385800347668),(1441,1148557009912217778),(1444,2040023),(1447,16980336828),(1449,1540340480276619286),(1450,1135017065582485605),(1451,2576170576490284032236265043787782),(1453,74356907868128918665347224),(1458,103375185313607347478388808),(1461,119989097704049228950732823),(1462,1540348728828502083),(1465,136905708085432),(1467,17114816570),(1468,2576128490155799620174094574682118),(1474,118761349873757),(1478,1139514622123278364),(1484,4612231007312170688537),(1489,9187446938089251324056),(1490,1121514518004285592),(1495,1441205211434975257),(1496,208915598762029),(1500,1585320401456734217),(1509,14020912673430744506413),(1510,14429905049),(1512,12483289143),(1513,208915598762085),(1515,619044377214654560521313239220),(1517,139104395681965),(1519,10330505473189352775685),(1520,84628386370172851560062996),(1523,120960776290438),(1525,139100771754138),(1527,16711614590),(1529,1720444885033402462),(1530,8412706204991989809300),(1532,16577388646),(1534,12148170810),(1535,13577312605488510410769),(1538,16712130686),(1541,84628386433217747979804692),(1543,1139543212245393589),(1544,16711876807),(1545,12148170806),(1551,10330505466592283009046),(1553,93546062451159088094922321490890741448934485527674884),(1555,6936818041613878403212),(1556,626473225859542488353142571036),(1559,1720444884831944751),(1560,140201826934967),(1561,29319144589002841736323097),(1562,14765162630),(1563,824256599686324326),(1564,1878069770264682516),(1567,131956697792553),(1571,132507057365116),(1573,16711950462),(1576,544971292261195801),(1579,106115422920873),(1580,869298094323605657),(1582,973052003153381909922811265028),(1583,572025880273756189),(1584,11806353092075116109849),(1585,16980353120),(1587,10268876828),(1592,7121289990348714778777),(1593,869298094323679385),(1600,76473782453557429707505708),(1601,16980353052),(1602,1585320401457225760),(1605,120960776331398),(1607,93546062451159088094922321490890741462446933677228036),(1609,1121505171081592934),(1619,13422764135),(1621,1135032458745028649),(1622,102816686710941),(1624,12147925020),(1626,208922041360443),(1628,128658230165701),(1629,15705350362),(1631,125357748330537),(1633,1387210943368503321),(1638,1540282755714834454),(1645,139105000063072),(1646,869290396399902854),(1654,63473212966840620113051787593081520194)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3bc43b802d11ed 0x29402f841500d2 0x304063888303de 0x4d41028c510892) (w 0x30d403f80990ea2 0x2834221838517ce 0x1aa41e38323151a 0x1cb431d86b50662)) (q (w 0x41c40e8723123a 0x2a9c61a40698006 0x220c10287510132 0x1c03486e90022) (w 0x10bc44140118006 0x2a34221820b186a 0x1a43748011103a 0x1aa41e38323065a))) (q (q (w 0x1c396863b0d2e 0x2cac01d40118006 0x1f7c31f80fb0dea 0x20dc4aa864501c2) (w 0xbd417c805f17d6 0xc3c063884f03de 0x2643a8813505de 0xf1c2218c3500fe)) (q (w 0x19c431d86b50d52 0xee001830d01be 0x3f442780e117d5 0x2643a8813505de) (w 0x20da034c67100fe 0xbd4374884f0c82 0x318c0a1894705de 0xcc401d8069186a)))) (q (q (q (w 0x37c39586f30e5a 0x46001830d0022 0x220c3a88c0b0dd1 0x28c04c85bd106e) (w 0xaac26e8c3100fe 0x2ec19880f3186a 0x38a01dc0031132 0x10cc07480698206)) (q (w 0x19c407e80c100f2 0x19c322866b1906 0xf1c18781ef094a 0x128435a88990236) (w 0x50c221872b0de6 0xc3406f803b18c6 0x1aa4396863b0022 0x37c03481188077))) (q (q (w 0xec2e54067861a 0xee44c806700fe 0x6543ef8a6f0045 0x1ba40538a0504d6) (w 0x2ff448785bd0092 0x30d42218b77000e 0x213c1988c31106e 0x140c64740238006)) (q (w 0x149c26486cd0a72 0x181404585db0bba 0x30e452c82390c06 0x1a5c48e8023103a) (w 0x1c843968723122a 0x30c422188370b96 0xf1c191832d186a 0x1c44c83310d52))))) (q (q (q (q (w 0x8e001884f0076 0xa242ee817f1845 0x28143018605049a 0x19e5e982391796) (w 0x248408b80a31105 0x1aa41e3832300fe 0x1a5c31d8c350176 0x110c2e580110e5a)) (q (w 0x30c442740698006 0x20dc5ad88a280f3 0x213c3318c310182 0x220c0a181911872) (w 0x1fc04d844308ca 0xde419783e706ae 0xcc41b8832d06ee 0x224c60282490176))) (q (q (w 0x22e00180291132 0x15a2052caa517c1 0x81c053839d015a 0x2cc06284a11476) (w 0x1bbc5858baf18c2 0xb40a186ad0cc6 0x1812052c0a50112 0x23e448e80670ca2)) (q (w 0xf1c191832d014a 0xa444c80f90d52 0x1ba420d88770bf6 0x22c20b88830812) (w 0x1e2033c0031126 0x19745348837046a 0x19c2218c3500fe 0x21dc3748143005a)))) (q (q (q (w 0x105c20d84091106 0xa444c80f90116 0xc2fd83311126 0x8a034c06900cf) (w 0x1c8c03f891d13ae 0x19c2e580111416 0x442e5406780d2 0x30d465a80228023)) (q (w 0x792011c0030022 0x9c43ff81cb04b2 0x20dc293812b04ee 0xaac2ef82e90c02) (w 0x11405181030c9a 0x7bc1a9805f013a 0x31c06088830406 0x4d41028449061e))) (q (q (w 0x8c03f80990ea2 0x1c8c35a863b123a 0xf1c19183790e5a 0x19c40e80bb0d52) (w 0x172c00180111132 0x18ec5f088768047 0x30d439e841b00fe 0x220c23a8a7506ae)) (q (w 0x4b45bb86fd0ea2 0xddc1bc81b904fe 0x19c40e85fb06e2 0xa444c8893180a) (w 0x2d6a022c0030046 0xba4051405f8812 0x2f9c1f3809908ea 0x17ec1b8832d06ee)))))) (q (q (q (q (q (w 0x8c0148067103a 0xc41b83310176 0x1a627c8c9280cf 0x6a4033841b10ee) (w 0xa42fd889901f2 0x11419780231126 0x17ec014889901f2 0x4245fe40238046)) (q (w 0xcc401180071686 0xc2e480291132 0x1ba4544865c808b 0xa8402f8b3d0dfa) (w 0xde4197826517ae 0xc34198837106ee 0x6a42f48c050176 0x172401488990012))) (q (q (w 0x1c022881d01aa 0x2bd202fc0030046 0x60436684c90a16 0x21dc01680a10496) (w 0x50c04d83e70836 0x3cc6318c8308e2 0x17c41b8c31109e 0x24022881d01aa)) (q (w 0xcb42e480291132 0x8c00380bb0662 0x4401d40098006 0x8c00380091126) (w 0xddc1bc810a8013 0x1e9430a800106e2 0x6001830d0012 0xfe2008c0891681)))) (q (q (q (w 0x540024023880e 0xb6c2388afc800b 0xb60018676802b 0xdda01dc003045d) (w 0xc0d240458006 0x19e001837080bf 0xde203cc0030661 0xc196408b8006)) (q (w 0x28e00182268143 0x15203ec00300f9 0xc5f340558006 0x2b6001811c814b) (w 0x3372059c0030db9 0xc46d40c58006 0x37e0018c3481ab 0x322a070c003137d))) (q (q (w 0xc10f40e38006 0x3be00181e881d3 0x882079c00307a5 0x11f416e40038006) (w 0xc640a680a281f3 0x1c401640fb8636 0x1c618d81f7023e 0x222a07ec29b0035)) (q (w 0x66c06641038886 0x33614c80c5138a 0x2d605a811f0639 0x366116854301b1) (w 0x288c18d821d0159 0xa042f782c30746 0x1740208b5a815b 0x101c03b4107879e))))) (q (q (q (q (w 0xc640a6803a80ef 0x42e602892a8213 0x30da06bc28101ad 0x57c03e4117817a) (w 0x4661698a4880fb 0x2841f4411b851a 0x1540518c26823b 0x37a08fc2bf0292)) (q (w 0x3d404d41298886 0x3ee15f80fa8257 0x4b63d2800910cd 0x11f45dc8c2f060d) (w 0x8dc0068353000a 0x31c12989090b3a 0x2ca40448137144e 0x18ec390873f0022))) (q (q (w 0x1a5c11c872b0de6 0x32e2002c5cb0e5a 0x3b4433400d808a 0x29603c80a48023) (w 0x2e92097c4211105 0x312c441413180ba 0xb0c11683ba826b 0x4fe20a8882827b)) (q (w 0x220a0a0c15d1105 0x10944414143881a 0x53620c8882828b 0x220a0a7c4a71105) (w 0xefc441415588ca 0x56e1e0888282af 0x220a0aec4231105 0x115c441415f82c2)))) (q (q (q (w 0x5460a8888282c3 0x220a0b1c1631105 0x12a44414165895e 0x5be255888282d3) (w 0xe820b9c4990749 0x126421341778932 0x59e24c816682f7 0x4220bec2810635)) (q (w 0x57c0b241098506 0x1442ca418382ba 0x21a028c02d0076 0xb5451e85a90116) (w 0x126c03a4087981e 0x61e0ad8596830b 0x17520c5c0a107d5 0x1740114145828a))) (q (q (w 0x17609785d48047 0x32ea084c10910a9 0x219a0c6c5eb0bda 0xa443341918002) (w 0x65e35486468327 0x190a0ccc6a90d91 0x1aa4023419d8d52 0x686354864c808f)) (q (w 0x189a0d2c6a90cdd 0x1aa44c041ab8d52 0x6ce3548af28363 0x2d5a0a3c6a9028d) (w 0x1aa45bc41b58d52 0x54e3548152836f 0x12005c6a90015 0xf3c01140058d52))))))) (q (q (q (q (q (q (w 0x2fe42d840238082 0x54402841b98482 0xd1a028c15b02c6 0xc620dfc12f0286) (w 0x6fc64941c5857e 0x50e0a185cc837f 0x56c1b3806d0069 0x1b60ad8366806b)) (q (w 0x71e0a881630059 0x47a0e7c15b06d1 0xeda074c0e90202 0x2cc18c411f8502) (w 0x2ce140817d02a2 0x39a031c47d00c5 0x127a073cb17031e 0x16c251417d80ca))) (q (q (w 0x38441341d180b2 0x21e04386cc83ab 0xb5404389990f31 0x4f4415408790ce) (w 0x207c1fe882683cb 0x21ca0f3c79d0faa 0x79c4278709133e 0x212a0f3c4f509d2)) (q (w 0x1fa20f4c2c905aa 0x26543d141eb81c2 0x7a462c41ef851a 0x205c3ec87a11096) (w 0x1f540f2881883d3 0x4f444741e58f3a 0x7b449787fa83e3 0x219c0f887a483e7)))) (q (q (q (w 0xbd4277884f0fbe 0x8b41d841f185fa 0x1e84425885f0f76 0x135458b41f58fb2) (w 0x27cc3d541f78b32 0x99c1f941fb827a 0x13dc0f841fd8b42 0x166c26b8b1683e3)) (q (w 0x7f41f983f704d6 0x1c8448a86d70e7e 0x11f40f880a70b96 0x166c19e80e683e3) (w 0x7f41f983f704d6 0x1c8448a86d70e7e 0x7c423e80a70b96 0x51c22a84a081cf))) (q (q (w 0x128c09d84548407 0x144c2b64205893e 0x127c2268146840f 0xeb41cc8209990a) (w 0xf14404420b8aca 0x2b543d5886d0f96 0x1640ed8af10986 0x140c17a84a30276)) (q (w 0x83623e80630a12 0x2b54436888b1011 0x140c57884c30a06 0x76e0ed820f8a12) (w 0x63c1348b530071 0x128422181da842b 0x144c106806500b6 0x2db417a8ced0a36))))) (q (q (q (q (w 0x7c430b850907da 0x70202dc47d00c6 0x5e610781db02f2 0x1c2c22183850cfa) (w 0xebc2b68059093e 0xbd402d836d190a 0x6bc284830305fa 0x18c0f88563042a)) (q (w 0x1aea02dc47d1772 0xd0c0b88519096e 0x5c636b83f10e36 0x6bc0b883cb00b5) (w 0x7c42b18617042a 0x19ec343873f01ce 0x1c8436b81fd0e5a 0x2ee4031850d0a06))) (q (q (w 0x172c39586f308fa 0x110c1c2817880b7 0x32141d78059093e 0x6bc35d867d034a) (w 0xfcc1f882690686 0x2c5c2cd85e30bc2 0x11f40318bb900b6 0x7c418182fd05ea)) (q (w 0x1cb433d86870e7e 0x1b5c5b6872b0de6 0x14341f685cb0e42 0x16e0d681da80b3) (w 0x3dc02d81dd041d 0xee424f84a30886 0x81c1b6851b0406 0x2a1c2cd8b170ada)))) (q (q (q (w 0x2a435b86d10e22 0x6cc0ce80470032 0x225c284850d00b2 0x1b5c39f86870de6) (w 0x172c390872d0e56 0xc0c18282f508fa 0x16607381f10bf6 0x16e0f4849503c9)) (q (w 0x18c0ce86890431 0x2bd4126805a8153 0x39c17e844303ae 0x1cb428986870d2e) (w 0x159405481fd0a36 0x11f439086d7112e 0x1642e5872b0de6 0x16e17a83050606))) (q (q (w 0xd1c0f581ef010d 0x7a40f2834d0a02 0x674368824d0772 0x16c250849f00ca) (w 0xfb430a836d0aca 0xc0c18282fd05ea 0x1a5c02c80e703e2 0x225c39586f30e5a)) (q (w 0x172c39086d703fa 0x5f4250405b88fa 0xe7c1d98b6480cb 0x1c4c0d0870d0d7a) (w 0xe141c184be810f 0xfc454382050b3e 0x1c8436b850f0686 0x1bcc03287230df6)))))) (q (q (q (q (q (w 0xe0c10240f78e56 0x1c8436b8a8706b2 0x1bcc0328bb90c9e 0x2e3464041718e56) (w 0xe1429e41798bde 0x12dc0ba817903b2 0x14040b883ef0e36 0x128c09d81f501ee)) (q (w 0x7440328443010e 0x1b0c36086b70342 0x1c3438587130d7a 0x1a1c2fd80a90ada) (w 0x2db439586f30e5a 0x1c8436b889707da 0x70c3ff408788fa 0x17bc15980f30153))) (q (q (w 0x3de197802481e7 0x2e3461480f30b52 0x7c4396868703b2 0x9340ea40f38bde) (w 0x17bc5c682b30486 0x1a5c07981df037a 0x161c27d872d0d0e 0x15c24f84430b06)) (q (w 0x1614251813b03a2 0x854135805b010e 0x7f430b89150ac6 0x39c02c87210dae) (w 0xbf4182830303e2 0x1cac379847d05ea 0x3ce17e884f0b96 0x3cc00c8a870415)))) (q (q (q (w 0x9ac02d80870a0e 0xbd42b18617042a 0x7c4181830505fa 0x1bcc48a805901ce) (w 0x225c1f68b6d0e56 0x172c39086d703fa 0xd3c104405b88fa 0x5e2043c019036a)) (q (w 0x110c1c280f383be 0x1c1429e80f28277 0x141c0fa813b0356 0x7442fd86530a02) (w 0x7d2079c0650886 0x11345ff84bf0276 0x6946428383070a 0x19407983430d76))) (q (q (w 0xfc4043806303a2 0x16642cd85e30bc2 0x2db444b805b162e 0x1a1c37d86f30c96) (w 0x1cac39486d70e7e 0x172c390872d0e46 0xbf417a847d07da 0x39c0f88303060a)) (q (w 0xa343cc405b80b2 0x213c38489950f46 0x1e6c08184a080c7 0x8b418e8189024e) (w 0x1eaa043c2c303f6 0x141c27d87a7134a 0x1e743cc80870f5a 0x269443640878f46))))) (q (q (q (q (w 0x3ce28384fb10d2 0x268c07981f313f9 0x151400641038532 0x372006c4c70986) (w 0x298c062809d083a 0xcc547818f00c2 0x13ec00688271142 0x1f7c08189150a0e)) (q (w 0x1bcc17e8063010e 0x7f407380590e56 0x1c8436b872d0d2e 0xbd40f8805b0b96) (w 0x1f7c09e888f08fa 0x1bcc17e8063010e 0x172c07380590e56 0x3623e82f500b6))) (q (q (w 0x27f42808acb0375 0x40c006881901e6 0x1cb434b80870fbe 0x1b5c0fe872b0de6) (w 0x18c23e85cb0e42 0x39c02c82f500b6 0x3617e884f05fa 0x6c202cc21d0189)) (q (w 0x51c1d580a7199a 0x1284032849f0a26 0xc1417a847d159a 0x2c74425405b8606) (w 0x18c15e82e080c7 0x315c28687ec80c7 0x217c28382f510de 0x31c2043c2fd0a0e)))) (q (q (q (w 0x204c2e540c5851e 0xec06287b1014e 0x1f4412182b501d6 0x175c2cd887310c2) (w 0x3423e8b1717e6 0x31617e82f500c6 0x1c6a06ec2f510cd 0xf941e484f50d8e)) (q (w 0x16c22184450896 0x1cac37986170606 0x7f444b83ed16da 0x11f42e587210dae) (w 0x3417e80990296 0x21c56380c50b02 0xfb406e828f02f6 0x21e3a885c9069a))) (q (q (w 0xbf417a80630195 0x96a043c751010e 0x317c43940c585fa 0x21c00682f5057a) (w 0x307a065c2fd109e 0x1ec43f880a7026e 0x317c439828f051a 0xbd42e5872d0c76)) (q (w 0x312043c087001a 0x62043c0870196 0x3161818305099e 0x21cc3d8828f03cd) (w 0xe7c566801d09ee 0x82c1dc836d0702 0xbf417a80c5150e 0xfb45b68087001a)))))))) (q (q (q (q (q (q (q (w 0x1b442508137093e 0x1cac3798065033a 0x1c8436b88970606 0xc1423e881d0b96) (w 0x90c15e8c728197 0x2fcc43988610f62 0x11f425081370196 0x1cfc00682fd05ea)) (q (w 0x172c39586f30e42 0x302c3d840cb903a 0xdaa04bc07f012e 0x1fc405384f7007a) (w 0x974147828d0f62 0x218412182bd012e 0x1bcc065844f10e6 0x1cb439586d70c76))) (q (q (w 0xbd423e85cb0e42 0x34181830505fa 0x5a04bc81d010e 0x1bcc01e83f703fa) (w 0x29c48a86d70c76 0x1ec4390872d0e56 0x46c14787f10b96 0x21843e88243195a)) (q (w 0x3141fb401790e6 0x1b5c23e80a7007a 0x69428986008197 0x9ac26b83430d76) (w 0xd0c35e819881bb 0xfbc2d181f70a32 0x194225844501ba 0x176440e8087018a)))) (q (q (q (w 0x1bcc391891d122a 0x7f41f68b6d0e56 0x1c8439f8bf30dae 0x1e82062c47d0b96) (w 0x32c433828f04be 0x1cfc31d86f317e6 0x172c390872d0e56 0x20740438097002e)) (q (w 0xbd417e8305001a 0x32b43cb40dd88fa 0x2ff452440e78f42 0x1eec1218a4a81e7) (w 0xa52031c06301e6 0x172c06287210dae 0x37403180e7014e 0xbf417a847d002e))) (q (q (w 0x2074043800d060a 0x340034017812e 0x6cc013862880c7 0xf3401e80cb0186) (w 0x9e36b847d07e6 0x29c013816d14c5 0x252c03f89cd0f4a 0x1cb431d8697001a)) (q (w 0x2454583872b0de6 0x11f45f982650466 0x18c2e587210e7e 0x5ec5c24027802e) (w 0xfcc1a6805b0792 0xfb42e480a70196 0x18ec006894b0dae 0x2c1c39586f30e5a))))) (q (q (q (q (w 0x317c1328233122a 0x1cfc23e806317e6 0x9c00b85cb0e42 0x51c250400d8f4a) (w 0x2454583812900ca 0xc0c39586f304ca 0x18c62f82f5060a 0x8cc2e587210176)) (q (w 0x3404a847d002e 0x360318c5f0ea2 0x592013c15d157d 0x1b3201ec13f02b6) (w 0x164066405b89ce 0x45c277889280b3 0x26cc18f406393aa 0x1660318059050e))) (q (q (w 0x1ba40588ca70155 0x18c20886e880c7 0x18c209883080c7 0x57403640638dd2) (w 0x262c38e406d8066 0x2560978074810f 0x50a04bc45b1425 0x65453140ab8b6e)) (q (w 0x20620d80808163 0x318c09f815b02d1 0x292061c47708fa 0x54401d40a5827e) (w 0x1c60388318818b 0x31618d80c50631 0x318c01ec0510079 0x32e23880de80a3)))) (q (q (q (w 0x2cf442740cd8132 0x37603f889315a2 0x1b3449585050fbd 0x37407087c10b4a) (w 0x2072065c0cb10ce 0x219a065c0cb019a 0x5c41140cd85b6 0x21443b4017902a)) (q (w 0x39e27688a081bb 0x106c23d40f38fc2 0x17ac2f680dd01e6 0xa6c3e080e10b56) (w 0x3ca081c47110ce 0x16942e8841b0afa 0x219c06e87c101c2 0x32e44980cb0206))) (q (q (w 0x2ba206ec5ab0239 0x374427807f0132 0x32c2388b3d12d6 0x543e54099819a) (w 0x174200ac86d11ae 0xb643ff40cd8936 0x40e15f87fe81e7 0x1ffa08bc46d1509)) (q (w 0x126c2ea411b8452 0x1bc02681a6823b 0x1654157806f82ee 0x4ee20d85d48253) (w 0xbc086413d8536 0x125c0258123021e 0x5941f589bb0712 0x126c0a0815502de)))))) (q (q (q (q (q (w 0x21427688d6805f 0x22a405d87f10422 0x4360ad81828097 0x1ba203ac1bf00e9) (w 0x101c08341238082 0x50e07086cc820f 0x51e09f8c6317e9 0x59a0a5c54d0ffd)) (q (w 0x1ffa026c04d00a6 0x13b445e4053962a 0x18c5e687e482a3 0x5560f187fe80c7) (w 0x298a071c40b01c5 0x1ffa0b2c68d122a 0xb443ff416795be 0x5be11287fe82db))) (q (q (w 0x1ffa0b8c1cd0391 0x7342b041758446 0x5e60f087fe82ef 0x1ffa0bdc9af0ffd) (w 0x222c3ff405f80be 0x28e05187fe82fb 0x1ffa0c1c26d0ffd 0x24c3ff4189988e)) (q (w 0x63e0f687fe8127 0x1ffa0b5c1cd02d5 0x3ec3ff40ef81de 0x6665ed87fe81f7) (w 0x1ffa0cec1c50ffd 0x25343ff41a193ca 0x3a607487fe834b 0x4d2076c5c901d9)))) (q (q (q (w 0x1e41c641358052 0x6ae27c88a8834f 0xa5c0d6c0090f49 0x6be2e48029180a) (w 0xbf460941b190ce 0x213c0d8800f1132 0x90c0078866836b 0x28ba007c1af036a)) (q (w 0x6c20d7ca3b1632 0x1d4a007c00f01e2 0x1d2c3af876700b2 0x6c649587de81e3) (w 0x1f7a0dac5050b66 0x6d40a141bb8536 0x34609680d110ee 0x293a0a1c4f91141))) (q (q (w 0x1b32068c0d10b66 0x34400841b5817e 0x2fc3f440118b92 0x3b606880ec817f) (w 0x20da0dec1390021 0x13b400d41bf85fa 0x70e0de87a48383 0x7043f8813d16a9)) (q (w 0x4f607688670036 0x1bc18f804d019d 0x275420d87c1022e 0x344532822d0afa) (w 0x3b4433801b037a 0x70409e87df009b 0x1fa40c680ae80df 0x33e2608142815f))))) (q (q (q (q (w 0x33a08bc1811865 0x160400d83db15ee 0x106c037804d015e 0x5408b88a0819f) (w 0xb5407087a5103a 0x5f457b88670c26 0x219c0de841b019e 0x134057858101da)) (q (w 0x317200ac5d500de 0x298c0d98bdf0106 0x1a7409383410182 0x1b7c40e831f0c76) (w 0x1fc414a83df045a 0x29c45481ab067e 0x2b642ea88490836 0x235c3c88895118a))) (q (q (w 0x6f44c180150f62 0x219c037801b17de 0x219a00ac11d01da 0x21da026c0ed15b2) (w 0x20e27c806f8276 0x1540ac803703f1 0x6f41168129063e 0x3b4433806f069a)) (q (w 0xdc17e87d6806f 0x4745f78003109e 0x1d12001c0ed10ce 0x8b409482950ac6) (w 0x1ee43d9833f014e 0x20f201bc34d0f8e 0x3e4539808912a6 0x219c40e8003006e)))) (q (q (q (w 0x4742ec806f01da 0x20c4c18bef002a 0x251c31b82948007 0x1f5c3f2833f014e) (w 0xf7c07c88bc80ab 0xdc09b844f00aa 0x173c2d480030232 0x3b443380831306)) (q (w 0x5408e806f0bb2 0xe00d804d17de 0x6c00184eb00dd 0x4bc01a40038386) (w 0x59200ac1bd01a2 0x20e40538a9b032a 0xc14284f9113a 0x740d480150386))) (q (q (w 0x172409a401b8156 0x19740998480806b 0x2ec455a84510112 0xfdc18183cb02a6) (w 0x23fc36b873907ea 0x1eca01bc0a70d1a 0x242403f8089005e 0x1fcc3f2833f006e)) (q (w 0x1f743a980150fc2 0x34400e801b0fae 0xa6c14280ab0386 0x6e001803510ce) (w 0x2072017c1ab0fe1 0x241c148802f0036 0xa6c03a801d002a 0x2ac01a8867050a))))))) (q (q (q (q (q (q (w 0x4d4433401b8006 0xbe00185c90536 0x2fa01ac8ab0fe5 0xde0c2802f0036) (w 0x39c01b84f90309 0x6e0c2801b006e 0x6c00a840f0039 0x61200dc02f030a)) (q (w 0x2b8a00ec02f036a 0x5200dc01d0036 0x6c097802f1822 0x5404a801a802b) (w 0x6e0dd8002802b 0x213c0e980e90639 0xbe0cc884e803b 0x69200ec11b0039))) (q (q (w 0xde08d82c101de 0x13600d84ed0109 0x1f2c02685050f85 0x28cc44e404d8036) (w 0x295434a8667064e 0x540de87a50112 0xc148881d0036 0xbf401788d680ab)) (q (w 0x22f445080f9022e 0x34402a87ab11b2 0x6c148881d002a 0x6f4001828501b6) (w 0xbe0018285106e 0x29c19386990161 0xa1406d801502a2 0xc148881d037a)))) (q (q (q (w 0x6c017808515b6 0x3840de804d0f4a 0x2c0a58036805f 0x1dc434d88f9123a) (w 0x324c27c80b110ea 0xa1400a82fd109e 0xbc00d8291103a 0xa6c0de8211068e)) (q (w 0x2e0538b490006 0xa1400581ab1925 0xd1c01780e50036 0xc14d81bd0422) (w 0x1a444e400b9692 0xd1c00d82850016 0xc14d81bd0422 0xd4649400b9692))) (q (q (w 0xd1c14280d10016 0xc14d81bd0422 0x1a43d3400b9692 0xd1c142801b0016) (w 0xc14d81bd0422 0xc14288371692 0x1ec4655804a8017 0xc005801b0536)) (q (w 0x172418680cb037a 0x5ac6764035805e 0x245439f87390162 0x29c23e844b088a) (w 0x22f4348868d11fe 0x298412687ab110a 0x6c0c080350bb2 0x2c41b80db0e2a))))) (q (q (q (q (w 0x541428291103a 0x2e2c081bd0006 0xa1441b82fd0039 0x2264017800b0006) (w 0x1f2001c01101a2 0x1f82005c05f048a 0xc449401189fa 0x6e0ba819c802b)) (q (w 0x186200ec3cf00ed 0x11c21587110ada 0xbdc55a82f9036e 0x2474390873f0bb2) (w 0x12f447e402f8e46 0x5043a840359422 0x11e14280cc806f 0x6a025c28100e5))) (q (q (w 0x74c3a8401b8536 0x156001888e809b 0x9202fc0a1012d 0x1be2b1806997f2) (w 0x21c203ac0550fdd 0x13ec36640778052 0x1b32041c88f00fb 0xcbc03640958a96)) (q (w 0x1e04274809480db 0x2562f48cdb002a 0x2ae43b80030225 0x2be631814d06ad) (w 0x2bda058c22d030d 0x51a05fc5810a5a 0xb541ab80af0136 0x336c30981570b56)))) (q (q (q (w 0x36402880bf0b2e 0x3841868099045a 0x2c4450405198c6 0x14427a84e915ee) (w 0x1b34294858101c2 0x644001889301c2 0x11602280951132 0x552028c1710401)) (q (w 0x2560bd81750396 0x1d4204cc2bd0189 0x141446a409b88ba 0x2be61f8003114e) (w 0xab2049c0930ea1 0x9c205fc5d90e36 0x9e4120811500e2 0x32e022888e80e3))) (q (q (w 0x2ba066c29f0289 0x3c44940af997e 0x160048004819f 0x2262024c0491131) (w 0x187c44c401f803e 0x36630a817281a3 0x1d4206dc1010ea1 0xb4c3a840e581d6)) (q (w 0x3a60ac875081cf 0x1d42075c1490ea1 0x4443a840ed821e 0x10e07a804281df) (w 0x1c8c34b891d0069 0x49406c40358e5a 0x198207ac3ff01b3 0x854531407b80f6)))))) (q (q (q (q (q (w 0x1b5c48a80a708fa 0xfcc2b18a1a81f3 0x1b5c053847d01f2 0x5e415840f98e7e) (w 0xf5c43340ef81de 0xc28088928203 0x43e43b80e10d9a 0x101c374800d0041)) (q (w 0x2bdc2d583e3065e 0x1604309860f0142 0x2072010c045002a 0x1e940388111800a) (w 0x1c600a80450212 0x1ba400e80d50169 0x20dc0d1800d045a 0xf1c19181ff00e2))) (q (q (w 0x16941978031004a 0x846418015008a 0x3640114025821e 0x4443d24031803a) (w 0x3441b81090372 0xf1c19180310dd2 0x84641802500f2 0x43c0228015169e)) (q (w 0x213c17e88468043 0x20dc0378988804b 0xcbc2f280c3001a 0xc42788930dd2) (w 0xc401084430586 0xea4022810f08b6 0x1b34294889280df 0x1bc05ac6cb00e3)))) (q (q (q (w 0x43c001860913d6 0xc05a406f8042 0x5c00a40b581c2 0x23ec05c4017808a) (w 0x22431040b98b96 0x543c28a270172 0x41407982c3002e 0x35c070802105aa)) (q (w 0x30e08780d7020e 0x43c20e805f06ad 0x2d42a7804f00de 0x17c09580de80bf) (w 0x1bc01082d5020a 0xd5c20e812a80bf 0x163430585ed01ba 0x1bc027805f077a))) (q (q (w 0x43c010810505aa 0x17e248808e809f 0x207434b8a9f04a5 0x8416a80f30e5a) (w 0x2a7c05c408f81c2 0xb0c0348017802e 0x38401082d501e6 0x43c02f8015009e)) (q (w 0x1a649c80c280bf 0x25e1ad835f012d 0x1fc00a808f0b95 0x43c034805f06ba) (w 0x15ba02fc3d100de 0x17e02f81250242 0x5a028c06b00a1 0xe40308025011a))))) (q (q (q (q (w 0x16540168051012e 0xdec02f803b056e 0x3cc161810f0006 0x13c070802105aa) (w 0x2f5c0068122802f 0x181c2a18015106e 0xc0384025808a 0xee5fc80f68073)) (q (w 0xec01289970071 0x384027858f002e 0x43c01082c305aa 0x8602480f6802f) (w 0x9600b801f803e 0xcc01383e1039d 0x56c4c7402782ba 0xdc07383208067))) (q (q (w 0xee07081768073 0x149c0c484431521 0x11401d80031126 0x8201dc3930a3e) (w 0x342010c03b0156 0xcbc0508363029e 0x8601d802102b6 0x8429384431599)) (q (w 0x40034021802a 0xee0c880068003 0x25f2022c245186d 0x126122819b010e) (w 0x223c46a84fd114d 0x58c115404f91a6 0x17e074802c80a3 0xc6c07580a30631)))) (q (q (q (w 0x1a607280ee80c3 0x552035c17515ad 0xb405482b101b6 0xb607480eb0146) (w 0x1be026828500c1 0x295a010c02102d1 0xa6c02e407182c2 0x9e013810c80bb)) (q (w 0x40c0358049038d 0x223a043c28100b2 0x4636680af0022 0x1b32046c4ff0d99) (w 0x13fc447408f8a06 0x140c00ac6cd002a 0x32c00340978d9a 0x24e14980928153))) (q (q (w 0x860ad8021030d 0x182055c0551125 0x7c47040618506 0xdc026831c816b) (w 0x2e6274801e806f 0x223a061c4e701f9 0x5d401b40b98172 0x211c00188448197)) (q (w 0x35604b87de81a3 0x224a06bc9830f51 0x1b3427380d50122 0x1b3427d8867035a) (w 0x24405c80aa8123 0x13a436640918d9a 0x2aa06ac0ab0173 0x42c449405b80b6))))))))) (q (q (q (q (q (q (q (w 0x139c03a40918122 0x13a407f86cd0122 0x315c42740758d9a 0xa6414e87ee81b3) (w 0x7e03a801e81b7 0x1fbc00180850021 0x2d2048c0750122 0x21405740b589fe)) (q (w 0x1b3403a8091016a 0x13ec00f888e80eb 0x17a00fc6cd00ea 0x74411405f81d6) (w 0x231203ac09d014e 0x7604e80a7003a 0x246473800311c5 0x182012c0250105))) (q (q (w 0x142c4544061809a 0x1e6414d87ae813b 0x1340c140b581b6 0x224a05bc7df016e) (w 0xa1444940db8272 0x26c21e80ec81bb 0x3865e8801e8137 0x21a2072c2fd003d)) (q (w 0xec00f40e78a02 0xc404d80228077 0x126024805e8063 0x21943b380050f49) (w 0x225400287b080bf 0x5c00340058f22 0x5e00f803b01aa 0x1b3405584f3003d)))) (q (q (q (w 0xe200bc88f002e 0x283201cc28d045a 0x23400b403b8c6a 0x106c53287de8137) (w 0x7c01488671126 0x30c3f0409b8136 0x26c00b86cd09fa 0x7c01488671126)) (q (w 0x30e07280d88137 0x5c36684ff0135 0xfe200bc01700fa 0x207204dc43701ea) (w 0x4c06540d58426 0x330c02640cb802e 0x32c41b811f010e 0x5c2e5872d0d2e))) (q (q (w 0x252043c88f0f4a 0x19c507808b0086 0x26401c805300a2 0x20740b68213051a) (w 0xe64478087002e 0x158c23b89f10c31 0x2c401980210a4e 0x2a42ec8039027e)) (q (w 0x223c00b816f003e 0x1b32010c0551126 0x16417e80338972 0x5c14c80fb109e) (w 0x57c0134039803e 0xe444940278532 0x223c02a8021004e 0x69a013c12d0043))))) (q (q (q (q (w 0x67c05e82730192 0x5bc6538bf901a6 0x7c0108077111e 0xa1c00b814d00aa) (w 0x223c14381a1004e 0x1b3201cc027002e 0x7c010807701ce 0xbd4019404380aa)) (q (w 0x8403b8043003e 0x1b401c8055003e 0x863ef888f004e 0x82013c02b0365) (w 0x16e4023402b80fa 0xda01cc8930067 0x93c17e879f0112 0x7c00b8785109e))) (q (q (w 0x6c4494037903a 0xf5439e8697006e 0x5d4010801f0d9a 0x219c0678039002e) (w 0x18b200dc0170056 0x3cc0598c63037e 0xde00f8017000e 0x219a01cc191003d)) (q (w 0x6e0d6801b006e 0x6c2c080cd009d 0xac449401b8042 0x64a00dc01b00ba) (w 0x1f7c00f801b0056 0x1c2010c08f0037 0x6a015c0a502b6 0x3144704037811a)))) (q (q (q (w 0x2bc00d4043854e 0x10e02a8042808f 0x10a027c017019d 0x8401b81a90492) (w 0x10e00b81030036 0x3c470811b0055 0x4fc00b8043103a 0x3840108037008e)) (q (w 0x3e010803701a2 0x56c03884ed0079 0x6c366813f0236 0x238200dc017008e) (w 0x3c01b801b0066 0x84449400f8042 0x64a007c00f0272 0x3e00f800f0042))) (q (q (w 0x6e02680690145 0x1e92010c0ad0fbd 0x3441b402b81b6 0x26a019c00f003e) (w 0x1ba420583cf0082 0xde00f800f065e 0xdc0c5840b0dd1 0x1e94015803318ce)) (q (w 0x1e9400b80608057 0xae06d84f70056 0x1e940158017016d 0x260c14d87e08057) (w 0x134007801f0062 0xa6c5b94031802e 0x3e401887e5113a 0x110c2ff873309fa)))))) (q (q (q (q (q (w 0x3c00f85d901be 0xfc36685310056 0xf740dd85d28063 0x6ec18b4033807e) (w 0xcc00b804d0036 0x5c026802d0062 0x207400f889317a2 0x2ac00b8015019e)) (q (w 0x56003883700b6 0x1a3a00dc03b003d 0x8cc366801b097a 0x2a3400f402d906e) (w 0xce06a87de8063 0x32c40608075103d 0x33b424e803300fe 0x112c280801b0a56))) (q (q (w 0x176400b8031088a 0x1cb431d87210e7e 0x7c00786cd0b96 0xac047802d00fa) (w 0x1c41b86cd09d2 0x1240354015802a 0x207200dc281009a 0x54016c01702ce)) (q (w 0x11f401187e48067 0x8e007801f08ee 0x14ac2808ced0fc2 0x7c2ec86cd0a62) (w 0xde007844b088a 0x2ec00b801b109d 0x1b3400a80350fbe 0x140c01580330b96)))) (q (q (q (w 0x4200dc0070d9a 0x2042dc800300e6 0x6c00a889301ba 0x12a001c01b00b6) (w 0x320c0be40118b72 0xc27d8017111e 0x40442740158d9a 0xc0728c83061a)) (q (w 0x1bc4494003906e 0xc8c00b80150006 0x21ca00ac12d0007 0x7a00dc01f0002) (w 0xc433883705ea 0xce00188668057 0x543ef865b1039 0xd636685030056))) (q (q (w 0x15c118838b006d 0x2474017824d156a 0x1cb4391873f0d2e 0x14ac298801f0e42) (w 0x2fe436685030a6e 0x1d4c0228762805f 0x12f42e582ef005e 0x13a43668503003e)) (q (w 0xd401980090f4a 0xc00d802b0d9a 0xc00f801b0076 0x26001801f0322) (w 0x5c049808f0fb9 0x5400f81930012 0x1b5c5b6401b8006 0x172c1438721146a))))) (q (q (q (q (w 0x1f741188233106a 0x6c40d8503017e 0xcac4328001002a 0xc0c980090652) (w 0xe007801f0d9a 0xc007844f0061 0x30c3ef4007800e 0x1b34281881d106e)) (q (w 0x2401c80068013 0x22a2003c867005a 0x13a43c8801d004e 0x9440bf8629018e) (w 0x8cc1448b990f22 0x30404f86cd0d2e 0x7c2e5872d0c76 0xc044800f026e))) (q (q (w 0x3c0018b991092 0x2462f87b08013 0x26007801f0006 0x1a5c66181990105) (w 0x5c00185cb0e5a 0x263d280070012 0x7c0078c5f0009 0x8466140058006)) (q (w 0x172c39686970006 0x17c04780050f4a 0xc007801f0012 0x26c0714005800e) (w 0xf3c2058041065e 0x1ba2003c00f003e 0x7c0078007001a 0x20dc36684e9000a)))) (q (q (q (w 0xa545b583f0800f 0x3c23e8019032e 0xc040318065003e 0x1b5c379802305fe) (w 0x1404399873b0fc2 0x99405d844f14e6 0x7c007850300b2 0xc00b800b109e)) (q (w 0x943f840098d9a 0x1b3428180f10012 0x1c02c82650176 0x1643380b9000a) (w 0x7c0018c5f0001 0xc8c0024001801e 0x1602780018002 0x35a003c0011125))) (q (q (w 0x15404087a712a2 0x64c05a800f0272 0x4c0038001003e 0x1cec34b86f3124a) (w 0x3c2278a730e7a 0x26366801f0006 0x7c00081b10325 0x2312005c007007e)) (q (w 0x295434680f90262 0x2443d88089013a 0x4e4001800f0d9a 0x3600f80010326) (w 0x21dc09b8089035d 0x4043d2818f0886 0x4e40148003001e 0x5c00f80010326))))))) (q (q (w 0x1c006808517a2 0x1440e80090016 0x24ac3eb4009803e 0x211c01f801f0326) (w 0x2406884ff0002 0x1ea004c0010d9a 0xc23e8327014e 0x1ba2001c01f001e)) (q (w 0xcbc00180791746 0x64c09c80550f4a 0x2074003801f0002 0xe41b8009000a) (w 0x64c44980110fbd 0x154273801f0002 0x25c00086cd1126 0x5084c70006)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h31 h44 h52 h58 h59 h64 h66 h73 h81 h82 h106 h113 h116 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4005,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1177 u95 95),Z2221,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z441,Z4089,Z441,Z441⟩,Z1425,Z2394,Z3524⟩,⟨Z680,(R u31 Z1569 31),(R u52 Z2661 52),Z3795⟩,⟨Z875,(R u37 Z1908 37),Z2859,Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4023,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1217,Z2266,(R (R Z3262 u95 95) u128 128)⟩,⟨⟨Z497,Z4108,Z497,Z497⟩,Z1441,(R (R Z2458 u44 44) u64 64),Z3608⟩,⟨(R u71 Z742 71),(R Z1658 u128 128),(R u101 Z2736 101),Z3858⟩,⟨Z961,(R u101 (R u71 Z1988 71) 101),(R u57 Z2928 57),Z3944⟩⟩,⟨⟨⟨Z293,Z4044,Z293,Z293⟩,(R u121 Z1265 121),Z2325,Z3375⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4143,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1529,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3654⟩,⟨Z776,Z1787,Z2780,Z3881⟩,⟨(R Z1049 u5 5),Z2054,(R u121 Z3039 121),Z3967⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4063,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1339 u82 82) u122 122),(R u106 Z2366 106),Z3432⟩,⟨⟨Z599,Z4162,Z599,Z599⟩,Z1545,(R (R Z2644 u113 113) u116 116),Z3743⟩,⟨Z803,Z1857,Z2804,Z3906⟩,⟨Z1105,(R u106 Z2161 106),(R u57 Z3116 57),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4011,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1191,(R u106 Z2252 106),Z3204⟩,⟨⟨Z452,Z4093,Z452,Z452⟩,Z1429,Z2411,Z3545⟩,⟨Z694,(R u31 Z1577 31),(R u52 Z2665 52),Z3816⟩,⟨Z882,(R u101 Z1932 101),Z2869,Z3931⟩⟩,⟨⟨⟨Z158,Z4029,Z158,Z158⟩,Z1223,Z2276,Z3319⟩,⟨⟨Z512,Z4112,Z512,Z512⟩,Z1446,(R Z2482 u128 128),Z3613⟩,⟨Z759,(R u37 (R u1 Z1677 1) 37),Z2755,Z3862⟩,⟨Z970,Z2011,(R u121 Z2938 121),Z3952⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4048,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1288,Z2339,Z3386⟩,⟨⟨Z574,Z4148,Z574,Z574⟩,Z1533,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3665⟩,⟨Z787,Z1814,Z2788,Z3886⟩,⟨(R (R Z1074 u69 69) u81 81),Z2064,Z3052,Z3973⟩⟩,⟨⟨⟨Z360,Z4067,Z360,Z360⟩,(R u31 Z1358 31),Z2370,Z3439⟩,⟨⟨(R Z625 u5 5),Z4166,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u31 Z1554 31),(R u52 Z2649 52),Z3756⟩,⟨Z808,(R Z1870 u116 116),Z2815,Z3910⟩,⟨Z1126,(R (R u106 Z2168 106) u122 122),(R u121 Z3132 121),Z3993⟩⟩⟩,⟨⟨⟨⟨Z88,Z4015,Z88,Z88⟩,Z1199,Z2258,(R Z3209 u122 122)⟩,⟨⟨(R Z465 u42 42),Z4097,(R Z465 u42 42),(R Z465 u42 42)⟩,Z1433,Z2421,Z3566⟩,⟨Z702,Z1644,Z2700,Z3824⟩,⟨Z919,(R u101 Z1938 101),(R (R Z2907 u116 116) u128 128),Z3935⟩⟩,⟨⟨⟨Z184,Z4033,Z184,Z184⟩,Z1235,(R u37 Z2290 37),Z3327⟩,⟨⟨Z529,Z4120,Z529,Z529⟩,(R Z1494 u95 95),(R u57 Z2490 57),Z3617⟩,⟨Z768,(R u101 (R u65 Z1703 65) 101),Z2764,Z3868⟩,⟨(R Z1017 u82 82),Z2028,(R (R u121 (R Z2945 u113 113) 121) u122 122),Z3958⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4053,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1312 u28 28) u58 58),Z2349,Z3401⟩,⟨⟨Z583,Z4153,Z583,Z583⟩,Z1537,(R u52 Z2601 52),Z3689⟩,⟨Z794,Z1825,Z2794,Z3898⟩,⟨Z1083,(R u121 (R u106 Z2096 106) 121),(R (R Z3101 u122 122) u128 128),Z3978⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4076,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1390 u95 95),(R u106 Z2374 106),Z3458⟩,⟨(R (R Z647 u69 69) u73 73),(R u31 Z1558 31),(R u52 Z2653 52),Z3760⟩,⟨(R u1 Z821 1),(R u101 Z1890 101),Z2833,Z3915⟩,⟨(R u31 (R u7 Z1143 7) 31),(R (R Z2191 u44 44) u59 59),(R u121 Z3142 121),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4019,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1207,(R u106 Z2262 106),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u106 Z485 106),Z4102,(R u106 Z485 106),(R u106 Z485 106)⟩,Z1437,Z2435,Z3572⟩,⟨(R u7 Z723 7),(R (R Z1654 u95 95) u128 128),(R u37 Z2712 37),Z3830⟩,⟨Z940,(R u37 (R u7 Z1962 7) 37),(R u57 Z2923 57),Z3940⟩⟩,⟨⟨⟨Z247,Z4038,Z247,Z247⟩,(R u57 Z1245 57),(R u101 Z2310 101),Z3337⟩,⟨⟨(R Z545 u73 73),Z4128,(R Z545 u73 73),(R Z545 u73 73)⟩,Z1498,Z2541,Z3635⟩,⟨Z772,(R u106 Z1755 106),Z2771,Z3876⟩,⟨(R Z1021 u116 116),Z2034,(R u121 Z3029 121),Z3963⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4058,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1326,Z2359,Z3424⟩,⟨⟨Z594,Z4157,Z594,Z594⟩,Z1541,(R Z2620 u59 59),Z3718⟩,⟨Z798,(R Z1840 u44 44),Z2798,Z3902⟩,⟨Z1099,(R u106 Z2148 106),(R u57 Z3106 57),Z3983⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4083,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1421,Z2383,Z3501⟩,⟨Z670,(R u31 Z1563 31),(R u52 Z2657 52),Z3767⟩,⟨Z865,(R u101 Z1899 101),Z2841,Z3923⟩,⟨(R u71 Z1165 71),Z2217,(R u121 Z3150 121),Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4006,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1182,Z2222,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z443,Z4090,Z443,Z443⟩,Z1426,Z2401,Z3528⟩,⟨Z682,(R u31 Z1571 31),(R u52 Z2662 52),Z3805⟩,⟨Z878,(R u37 Z1910 37),(R u52 Z2860 52),Z3928⟩⟩,⟨⟨⟨Z141,Z4026,Z141,Z141⟩,Z1219,Z2267,(R Z3263 u95 95)⟩,⟨⟨Z499,Z4109,Z499,Z499⟩,Z1442,(R (R Z2460 u44 44) u64 64),Z3609⟩,⟨(R u71 Z746 71),Z1659,(R u101 Z2742 101),Z3859⟩,⟨(R Z964 u81 81),(R u101 (R u71 Z1997 71) 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3945⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4045,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u121 Z1268 121),Z2329,Z3382⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4144,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1530,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3658⟩,⟨Z777,Z1788,Z2781,Z3882⟩,⟨Z1051,Z2055,(R u121 Z3040 121),Z3968⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4064,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1340 u82 82) u122 122),(R u106 Z2367 106),Z3433⟩,⟨⟨Z602,Z4163,Z602,Z602⟩,Z1546,(R Z2645 u116 116),Z3746⟩,⟨Z804,(R Z1865 u116 116),Z2806,Z3907⟩,⟨(R Z1123 u82 82),(R (R u106 Z2164 106) u122 122),(R u57 Z3117 57),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4012,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1193,(R u106 Z2253 106),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z454,Z4094,Z454,Z454⟩,Z1430,Z2414,Z3550⟩,⟨Z699,(R u31 Z1579 31),(R u52 Z2666 52),Z3820⟩,⟨Z884,(R u101 Z1934 101),(R Z2883 u64 64),Z3932⟩⟩,⟨⟨⟨Z159,Z4030,Z159,Z159⟩,Z1225,(R u37 Z2278 37),Z3321⟩,⟨⟨Z514,Z4113,Z514,Z514⟩,Z1447,(R Z2484 u128 128),Z3614⟩,⟨Z761,(R u37 (R u1 Z1678 1) 37),Z2758,Z3863⟩,⟨Z971,Z2022,(R u121 Z2940 121),Z3954⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4050,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1309 u28 28) u30 30),Z2343,Z3388⟩,⟨⟨Z576,Z4149,Z576,Z576⟩,Z1534,(R (R (R Z2593 u82 82) u116 116) u122 122),Z3666⟩,⟨Z788,Z1817,Z2790,Z3895⟩,⟨(R (R Z1075 u69 69) u81 81),(R u57 Z2076 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3974⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4071,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1365 u28 28) u59 59),Z2371,Z3443⟩,⟨Z628,(R u31 Z1555 31),(R u52 Z2650 52),Z3757⟩,⟨Z809,(R u37 Z1875 37),Z2817,Z3912⟩,⟨(R Z1127 u82 82),(R (R u106 Z2169 106) u122 122),(R u121 Z3136 121),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4016,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1200,Z2259,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z478,Z4098,Z478,Z478⟩,Z1434,Z2430,Z3568⟩,⟨Z704,Z1646,(R u37 Z2703 37),Z3825⟩,⟨Z922,(R u101 Z1939 101),(R Z2909 u128 128),Z3936⟩⟩,⟨⟨⟨Z187,Z4034,Z187,Z187⟩,(R u57 Z1239 57),(R u37 Z2291 37),Z3328⟩,⟨⟨Z538,Z4122,Z538,Z538⟩,(R Z1495 u95 95),(R u57 Z2493 57),Z3618⟩,⟨Z769,(R Z1737 u42 42),Z2767,Z3873⟩,⟨(R (R Z1018 u82 82) u116 116),Z2029,(R u121 Z3026 121),Z3960⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4054,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2351 u42 42),Z3412⟩,⟨⟨Z588,Z4154,Z588,Z588⟩,Z1538,(R u52 Z2604 52),Z3690⟩,⟨Z795,(R u52 Z1828 52),Z2795,Z3899⟩,⟨Z1089,(R u121 Z2102 121),(R (R Z3102 u116 116) u122 122),Z3980⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4077,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1391,Z2375,Z3469⟩,⟨(R (R Z651 u69 69) u73 73),(R u31 Z1559 31),(R u52 Z2654 52),Z3762⟩,⟨(R u1 Z827 1),(R u101 Z1891 101),Z2834,Z3916⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R Z2193 u44 44) u59 59),(R u121 Z3143 121),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4020,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1210,(R u106 Z2263 106),(R (R Z3259 u95 95) u128 128)⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4103,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1438,Z2437,Z3574⟩,⟨(R u31 (R u7 Z725 7) 31),(R (R Z1655 u95 95) u128 128),(R u37 Z2716 37),Z3833⟩,⟨Z948,(R u37 (R u7 Z1971 7) 37),(R u57 Z2924 57),Z3941⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4039,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u57 Z1248 57),(R u101 Z2311 101),Z3339⟩,⟨⟨Z546,Z4140,Z546,Z546⟩,(R Z1499 u95 95),Z2548,Z3644⟩,⟨Z773,(R Z1761 u66 66),Z2773,Z3878⟩,⟨(R (R Z1022 u82 82) u116 116),Z2048,(R u121 Z3036 121),Z3964⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4059,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1336 u82 82) u122 122),(R u106 Z2361 106),Z3425⟩,⟨⟨Z596,Z4158,Z596,Z596⟩,Z1542,(R (R Z2641 u113 113) u116 116),Z3719⟩,⟨Z799,Z1845,Z2799,Z3903⟩,⟨(R Z1100 u30 30),(R u106 Z2154 106),(R u57 Z3110 57),Z3984⟩⟩,⟨⟨⟨(R u1 Z401 1),Z4084,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1422,Z2385,Z3515⟩,⟨(R Z673 u30 30),(R u31 Z1565 31),(R u52 Z2658 52),Z3776⟩,⟨Z866,(R u101 Z1901 101),Z2843,Z3924⟩,⟨(R u71 Z1167 71),Z2218,Z3158,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4009,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1184,(R u106 Z2250 106),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z446,Z4091,Z446,Z446⟩,Z1427,Z2406,Z3530⟩,⟨Z685,(R u31 Z1572 31),(R u52 Z2663 52),Z3810⟩,⟨Z879,(R u37 Z1913 37),(R u52 Z2865 52),Z3929⟩⟩,⟨⟨⟨Z155,Z4027,Z155,Z155⟩,Z1221,Z2268,Z3317⟩,⟨⟨Z500,Z4110,Z500,Z500⟩,Z1443,(R (R Z2461 u44 44) u64 64),Z3610⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1666 1) 37),(R u101 Z2746 101),Z3860⟩,⟨(R Z966 u81 81),(R u101 (R u71 Z1999 71) 101),(R u121 Z2935 121),Z3947⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4046,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u121 Z1274 121),Z2332,Z3384⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4145,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1531,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3661⟩,⟨Z778,Z1799,Z2784,Z3883⟩,⟨Z1058,Z2056,(R u121 Z3041 121),Z3969⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4065,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1341,(R u106 Z2368 106),Z3434⟩,⟨⟨(R Z621 u5 5),Z4164,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1547,(R Z2646 u113 113),Z3752⟩,⟨Z805,(R Z1868 u116 116),Z2808,Z3908⟩,⟨(R Z1124 u82 82),(R (R u106 Z2166 106) u122 122),(R u57 Z3118 57),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4013,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1196,Z2255,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z457,Z4095,Z457,Z457⟩,Z1431,Z2418,Z3563⟩,⟨Z700,Z1606,(R u52 Z2667 52),Z3821⟩,⟨Z887,(R u101 Z1936 101),Z2888,Z3933⟩⟩,⟨⟨⟨Z161,Z4031,Z161,Z161⟩,Z1226,(R u37 Z2281 37),Z3322⟩,⟨⟨Z519,Z4116,Z519,Z519⟩,(R u31 Z1461 31),(R Z2486 u128 128),Z3615⟩,⟨Z764,(R u101 (R u65 Z1692 65) 101),Z2760,Z3864⟩,⟨(R u52 Z983 52),Z2025,(R u121 Z2941 121),Z3956⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4051,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2344,Z3390⟩,⟨⟨Z577,Z4150,Z577,Z577⟩,Z1535,Z2594,Z3668⟩,⟨Z790,Z1818,Z2792,Z3896⟩,⟨Z1076,(R u57 Z2080 57),(R (R (R Z3099 u116 116) u122 122) u128 128),Z3975⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4073,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1388 u95 95),(R u106 Z2372 106),Z3445⟩,⟨Z635,(R u31 Z1556 31),(R u52 Z2651 52),Z3758⟩,⟨(R u1 Z814 1),(R u37 Z1876 37),Z2829,Z3913⟩,⟨(R Z1128 u82 82),Z2170,(R u121 Z3137 121),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4017,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1202,(R u106 Z2260 106),Z3211⟩,⟨⟨(R u106 Z479 106),Z4099,(R u106 Z479 106),(R u106 Z479 106)⟩,Z1435,Z2432,Z3569⟩,⟨(R u31 (R u7 Z713 7) 31),Z1649,(R u37 Z2706 37),Z3828⟩,⟨Z926,(R u101 Z1940 101),(R (R Z2910 u116 116) u128 128),Z3938⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4036,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u57 Z1242 57),(R u101 Z2304 101),Z3331⟩,⟨⟨(R Z540 u73 73),Z4124,(R Z540 u73 73),(R Z540 u73 73)⟩,(R Z1496 u95 95),(R u57 Z2497 57),Z3619⟩,⟨Z770,(R u106 Z1749 106),Z2768,Z3874⟩,⟨(R (R Z1019 u82 82) u116 116),Z2031,(R u121 Z3027 121),Z3961⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4055,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1317,(R Z2354 u42 42),Z3413⟩,⟨⟨Z591,Z4155,Z591,Z591⟩,Z1539,Z2606,Z3691⟩,⟨Z796,Z1831,Z2796,Z3900⟩,⟨(R Z1097 u30 30),(R u106 Z2144 106),(R (R (R Z3104 u116 116) u122 122) u128 128),Z3981⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4079,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1392 u95 95),Z2379,Z3483⟩,⟨Z652,(R u31 Z1560 31),(R u52 Z2655 52),Z3763⟩,⟨(R u1 Z830 1),(R u101 Z1892 101),Z2837,Z3919⟩,⟨(R u31 (R u7 Z1149 7) 31),(R (R Z2194 u44 44) u59 59),(R u121 Z3144 121),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4021,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1213,(R u106 Z2264 106),(R (R Z3260 u95 95) u128 128)⟩,⟨⟨Z493,Z4106,Z493,Z493⟩,Z1439,Z2439,Z3579⟩,⟨(R u71 Z733 71),(R (R Z1656 u95 95) u128 128),Z2722,Z3835⟩,⟨Z950,(R u37 (R u7 Z1973 7) 37),(R u57 Z2925 57),Z3942⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4042,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u57 Z1250 57),(R u101 Z2317 101),Z3351⟩,⟨⟨Z547,Z4141,Z547,Z547⟩,Z1527,(R u52 Z2554 52),Z3645⟩,⟨Z774,Z1765,Z2774,Z3879⟩,⟨Z1023,Z2049,(R u121 Z3037 121),Z3965⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4060,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1337 u122 122),(R u106 Z2362 106),Z3427⟩,⟨⟨Z597,Z4159,Z597,Z597⟩,Z1543,(R (R Z2642 u113 113) u116 116),Z3722⟩,⟨Z800,Z1846,Z2802,Z3904⟩,⟨(R Z1101 u30 30),(R u106 Z2156 106),(R u57 Z3111 57),Z3985⟩⟩,⟨⟨⟨Z410,Z4087,Z410,Z410⟩,Z1423,Z2388,Z3519⟩,⟨(R Z675 u30 30),(R u31 Z1566 31),(R u52 Z2659 52),Z3780⟩,⟨Z869,(R u101 (R Z1904 u69 69) 101),Z2856,Z3925⟩,⟨(R u71 Z1171 71),Z2219,Z3166,Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z4010,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,Z1187,(R u106 Z2251 106),Z3193⟩,⟨⟨Z451,Z4092,Z451,Z451⟩,Z1428,Z2408,Z3534⟩,⟨Z690,(R u31 Z1574 31),(R u52 Z2664 52),Z3811⟩,⟨Z881,(R u37 Z1914 37),(R u52 Z2866 52),Z3930⟩⟩,⟨⟨⟨Z156,Z4028,Z156,Z156⟩,Z1222,Z2274,Z3318⟩,⟨⟨Z503,Z4111,Z503,Z503⟩,Z1444,Z2462,Z3612⟩,⟨Z758,(R u37 (R u1 Z1672 1) 37),Z2753,Z3861⟩,⟨(R Z969 u81 81),(R u101 (R u71 Z2000 71) 101),(R u121 Z2937 121),Z3948⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4047,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1282 u73 73) u81 81),Z2333,Z3385⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4147,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1532,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3663⟩,⟨Z779,Z1813,Z2786,Z3885⟩,⟨(R (R Z1072 u69 69) u81 81),Z2059,Z3050,Z3972⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4066,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u31 Z1353 31),Z2369,Z3437⟩,⟨⟨(R Z623 u5 5),Z4165,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1552,(R u52 Z2648 52),Z3754⟩,⟨Z806,(R Z1869 u116 116),Z2811,Z3909⟩,⟨(R Z1125 u82 82),(R (R u106 Z2167 106) u122 122),(R u57 Z3123 57),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4014,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1197,Z2257,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R Z462 u42 42),Z4096,(R Z462 u42 42),(R Z462 u42 42)⟩,Z1432,Z2420,Z3564⟩,⟨Z701,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u52 Z2670 52),Z3823⟩,⟨Z917,(R u101 Z1937 101),(R (R Z2906 u116 116) u128 128),Z3934⟩⟩,⟨⟨⟨Z164,Z4032,Z164,Z164⟩,Z1228,(R u37 Z2285 37),Z3324⟩,⟨⟨Z525,Z4118,Z525,Z525⟩,(R Z1472 u30 30),(R Z2487 u128 128),Z3616⟩,⟨Z765,(R u101 (R u65 Z1698 65) 101),Z2762,Z3866⟩,⟨(R Z991 u28 28),Z2026,(R u121 Z2944 121),Z3957⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4052,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2345,Z3395⟩,⟨⟨Z579,Z4151,Z579,Z579⟩,Z1536,(R u52 Z2600 52),Z3670⟩,⟨Z791,(R u52 Z1824 52),Z2793,Z3897⟩,⟨Z1080,(R u121 (R u106 Z2093 106) 121),(R (R (R Z3100 u116 116) u122 122) u128 128),Z3976⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4075,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1389 u95 95),(R u106 Z2373 106),Z3456⟩,⟨(R (R Z646 u69 69) u73 73),(R u31 Z1557 31),(R u52 Z2652 52),Z3759⟩,⟨(R u1 Z817 1),(R u37 (R Z1888 u5 5) 37),Z2832,Z3914⟩,⟨(R u31 (R u7 Z1137 7) 31),Z2185,(R u121 Z3138 121),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4018,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1205,(R u106 Z2261 106),(R u31 Z3226 31)⟩,⟨⟨(R u106 Z482 106),Z4100,(R u106 Z482 106),(R u106 Z482 106)⟩,Z1436,Z2434,Z3570⟩,⟨(R u31 (R u7 Z722 7) 31),(R Z1653 u95 95),(R u37 Z2710 37),Z3829⟩,⟨Z932,(R u101 Z1941 101),(R (R Z2911 u116 116) u128 128),Z3939⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4037,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u57 Z1244 57),(R u101 Z2307 101),Z3333⟩,⟨⟨(R Z541 u73 73),Z4126,(R Z541 u73 73),(R Z541 u73 73)⟩,(R Z1497 u95 95),Z2511,Z3620⟩,⟨Z771,(R u106 Z1752 106),Z2770,Z3875⟩,⟨(R (R Z1020 u82 82) u116 116),Z2033,(R u121 Z3028 121),Z3962⟩⟩,⟨⟨⟨Z334,Z4057,Z334,Z334⟩,Z1320,(R u106 Z2356 106),Z3415⟩,⟨⟨Z593,Z4156,Z593,Z593⟩,Z1540,Z2613,Z3716⟩,⟨Z797,(R u52 Z1837 52),Z2797,Z3901⟩,⟨(R Z1098 u30 30),(R u106 Z2145 106),Z3105,Z3982⟩⟩,⟨⟨⟨(R u1 Z396 1),Z4080,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1393 u95 95),Z2382,Z3488⟩,⟨Z667,(R u31 Z1562 31),(R u52 Z2656 52),Z3764⟩,⟨Z833,(R u101 Z1898 101),Z2839,Z3920⟩,⟨(R u71 Z1161 71),(R (R Z2195 u44 44) u59 59),(R u121 Z3149 121),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4022,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1215,(R u106 Z2265 106),(R (R Z3261 u95 95) u128 128)⟩,⟨⟨Z496,Z4107,Z496,Z496⟩,Z1440,(R (R Z2456 u44 44) u64 64),Z3589⟩,⟨(R u71 Z736 71),(R (R Z1657 u95 95) u128 128),(R u101 Z2729 101),Z3854⟩,⟨Z952,(R u37 (R u7 Z1974 7) 37),(R u57 Z2926 57),Z3943⟩⟩,⟨⟨⟨Z287,Z4043,Z287,Z287⟩,(R u57 Z1251 57),(R u101 Z2322 101),Z3373⟩,⟨⟨Z557,Z4142,Z557,Z557⟩,Z1528,(R Z2566 u58 58),Z3651⟩,⟨Z775,Z1773,Z2776,Z3880⟩,⟨Z1041,Z2051,(R u121 Z3038 121),Z3966⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4061,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1338 u82 82) u122 122),Z2365,Z3430⟩,⟨⟨Z598,Z4160,Z598,Z598⟩,Z1544,(R (R Z2643 u113 113) u116 116),Z3724⟩,⟨Z801,Z1849,Z2803,Z3905⟩,⟨(R Z1102 u30 30),(R u106 Z2158 106),(R u57 Z3112 57),Z3986⟩⟩,⟨⟨⟨Z440,Z4088,Z440,Z440⟩,Z1424,Z2389,Z3521⟩,⟨(R Z676 u30 30),(R u31 Z1568 31),(R u52 Z2660 52),Z3784⟩,⟨Z873,(R u37 Z1907 37),Z2858,Z3926⟩,⟨(R u71 Z1174 71),Z2220,(R (R Z3179 u58 58) u64 64),Z4004⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
