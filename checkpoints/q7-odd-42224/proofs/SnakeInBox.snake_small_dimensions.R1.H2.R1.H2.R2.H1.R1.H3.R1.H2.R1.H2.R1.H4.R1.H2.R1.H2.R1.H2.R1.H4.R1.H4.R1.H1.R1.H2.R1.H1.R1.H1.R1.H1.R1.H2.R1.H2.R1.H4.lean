import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2446897 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 139104127590573) (lf 141839281831940) (lf 141839281831940)) (node (lf 2080595991) (lf 140204511707358) (lf 2080595991) (lf 2080595991)) (node (lf 12282388627) (lf 125356405981236) (lf 12282388627) (lf 12282388627)) (lf 14832853147)) (node (node (lf 92368641532036) (lf 1007735) (lf 92368641532036) (lf 92368641532036)) (node (lf 55528894341157) (lf 3457321) (lf 55528894341157) (lf 55528894341157)) (lf 100617260679318) (lf 14899970256)) (node (node (lf 1812111379) (lf 8523800679) (lf 1812111379) (lf 1812111379)) (node (lf 127004935774371) (lf 3195211) (lf 127004935774371) (lf 127004935774371)) (lf 1532063) (lf 107598678076773038304034852)) (node (node (lf 1499287) (lf 16846250171) (lf 1499287) (lf 1499287)) (node (lf 1417385) (lf 3359091) (lf 1417385) (lf 1417385)) (lf 14027432133) (lf 7315742763))) (node (node (node (lf 10872832132) (lf 8523735147) (lf 10872832132) (lf 10872832132)) (node (lf 2885984291) (lf 3252619) (lf 2885984291) (lf 2885984291)) (node (lf 93091568025198314593337380) (lf 1867876) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 8389369933)) (node (node (lf 148437157003280) (lf 1007715) (lf 148437157003280) (lf 148437157003280)) (node (lf 125906229436579) (lf 3522861) (lf 125906229436579) (lf 125906229436579)) (lf 1126002723126591642) (lf 6913040483)) (node (node (lf 3556941843) (lf 8389615723) (lf 3556941843) (lf 3556941843)) (node (lf 10920940896786378440740) (lf 3424597) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 2089119) (lf 1062975421309026468)) (node (node (lf 1269787) (lf 114852675792889672121417788) (lf 1269787) (lf 1269787)) (node (lf 3691421747) (lf 3375485) (lf 3691421747) (lf 3691421747)) (lf 15906611405) (lf 1941613))) (node (node (node (lf 10000343173) (lf 17047609578) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 3547567) (lf 1351717) (lf 1351717)) (lf 93091568025198314593222676) (lf 16980353229)) (node (node (lf 1140957193) (lf 111830139851395718072385586) (lf 1140957193) (lf 1140957193)) (node (lf 99517413499013) (lf 3473717) (lf 99517413499013) (lf 99517413499013)) (lf 33539064438813) (lf 15504023779)) (node (node (lf 12147925139) (lf 8523833435) (lf 12147925139) (lf 12147925139)) (node (lf 32438613270563) (lf 3424613) (lf 32438613270563) (lf 32438613270563)) (lf 6778626117) (lf 860263)) (node (node (lf 10404368998033204142098) (lf 16980590828) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3959873587) (lf 3473789) (lf 3959873587) (lf 3959873587)) (lf 14027432081) (lf 7315693645))) (node (node (node (lf 13221798021) (lf 974965) (lf 13221798021) (lf 13221798021)) (node (lf 55528357437477) (lf 3211535) (lf 55528357437477) (lf 55528357437477)) (lf 1499191) (lf 1826911)) (node (node (lf 14026940553) (lf 8389566517) (lf 14026940553) (lf 14026940553)) (node (lf 30239321546787) (lf 3424567) (lf 30239321546787) (lf 30239321546787)) (lf 68723570810925) (lf 1876069)) (node (node (lf 12147925125) (lf 16980599003) (lf 12147925125) (lf 12147925125)) (node (lf 1417261) (lf 3375473) (lf 1417261) (lf 1417261)) (lf 1925339) (lf 7047258153)) (node (node (lf 121506572230805) (lf 14093889002893577470062) (lf 121506572230805) (lf 121506572230805)) (node (lf 12550840499) (lf 3441023) (lf 12550840499) (lf 12550840499)) (lf 14698569875) (lf 68726792429613)))) (node (node (node (node (lf 1204357) (lf 139104127393965) (lf 1204357) (lf 1204357)) (node (lf 6375596059) (lf 8658083965) (lf 6375596059) (lf 6375596059)) (node (lf 12550824099) (lf 1474612) (lf 12550824099) (lf 12550824099)) (lf 14967070875)) (node (node (lf 24740957921293) (lf 974947) (lf 24740957921293) (lf 24740957921293)) (node (lf 99517145063587) (lf 3309867) (lf 99517145063587) (lf 99517145063587)) (lf 31339772813353) (lf 1818844)) (node (node (lf 1812127763) (lf 8523800631) (lf 1812127763) (lf 1812127763)) (node (lf 127005875298467) (lf 3244363) (lf 127005875298467) (lf 127005875298467)) (lf 2089147) (lf 1062977070778040516)) (node (node (lf 1228948) (lf 114852675792889672658419804) (lf 1228948) (lf 1228948)) (node (lf 1417361) (lf 3449251) (lf 1417361) (lf 1417361)) (lf 14832771277) (lf 7449960491))) (node (node (node (lf 872488965) (lf 8523735143) (lf 872488965) (lf 872488965)) (node (lf 2886000675) (lf 3293443) (lf 2886000675) (lf 2886000675)) (node (lf 93091568025198314593337364) (lf 1884262) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 8389369885)) (node (node (lf 1302673) (lf 1007667) (lf 1302673) (lf 1302673)) (node (lf 99517145063557) (lf 3375413) (lf 99517145063557) (lf 99517145063557)) (lf 33539064504365) (lf 7181475939)) (node (node (lf 3557007381) (lf 8389615707) (lf 3557007381) (lf 3557007381)) (node (lf 10920940896786378424328) (lf 3318163) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 139650460467358) (lf 108203214782563847118798918)) (node (node (lf 32437673631771) (lf 114852565098911132447113276) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959857203) (lf 3391869) (lf 3959857203) (lf 3959857203)) (lf 1712209) (lf 7315742821))) (node (node (node (lf 11074084997) (lf 1657395038999380072) (lf 11074084997) (lf 11074084997)) (node (lf 29139809902627) (lf 3178765) (lf 29139809902627) (lf 29139809902627)) (lf 12148162724) (lf 14832738461)) (node (node (lf 5435957261) (lf 137454121795762) (lf 5435957261) (lf 5435957261)) (node (lf 125906229436549) (lf 3522869) (lf 125906229436549) (lf 125906229436549)) (lf 68723570860077) (lf 15772459235)) (node (node (lf 99516339626131) (lf 8523833403) (lf 99516339626131) (lf 99516339626131)) (node (lf 10994736874783114616866) (lf 3457381) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13691822212) (lf 7047274537)) (node (node (lf 981871590655615122) (lf 16980590812) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3691405331) (lf 3539325) (lf 3691405331) (lf 3691405331)) (lf 14027423888) (lf 7315693613))) (node (node (node (lf 2751537157) (lf 1007733) (lf 2751537157) (lf 2751537157)) (node (lf 29139809902597) (lf 3244315) (lf 29139809902597) (lf 29139809902597)) (lf 11437512781245968695334) (lf 17114587355)) (node (node (lf 1712273) (lf 958565) (lf 1712273) (lf 1712273)) (node (lf 30239724216359) (lf 3359035) (lf 30239724216359) (lf 30239724216359)) (lf 68723570810909) (lf 107598678076773038304280644)) (node (node (lf 99516339626117) (lf 16980598971) (lf 99516339626117) (lf 99516339626117)) (node (lf 11068532865973856010252) (lf 3408241) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 15705260236) (lf 860201)) (node (node (lf 120956816408724) (lf 14093889002893577470046) (lf 120956816408724) (lf 120956816408724)) (node (lf 12148170915) (lf 1277980) (lf 12148170915) (lf 12148170915)) (lf 12544308438262308438036) (lf 59930162339885)))) (node (node (node (node (lf 1335429) (lf 1067481769849749676) (lf 1335429) (lf 1335429)) (node (lf 14966579355) (lf 3195139) (lf 14966579355) (lf 14966579355)) (node (lf 1482805) (lf 1490998) (lf 1482805) (lf 1482805)) (lf 1810525)) (node (node (lf 24740957888517) (lf 974931) (lf 24740957888517) (lf 24740957888517)) (node (lf 125905424130211) (lf 3440941) (lf 125905424130211) (lf 125905424130211)) (lf 11585104750433446281258) (lf 14899970256)) (node (node (lf 10403094675) (lf 7986798647) (lf 10403094675) (lf 10403094675)) (node (lf 126456052375714) (lf 3293515) (lf 126456052375714) (lf 126456052375714)) (lf 1499295) (lf 1062977070778040484)) (node (node (lf 1228936) (lf 114852675792889672658419772) (lf 1228936) (lf 1228936)) (node (lf 1384593) (lf 3187075) (lf 1384593) (lf 1384593)) (lf 15906513101) (lf 16040960235))) (node (node (node (lf 4630618117) (lf 8523735087) (lf 4630618117) (lf 4630618117)) (node (lf 11476967587) (lf 3449251) (lf 11476967587) (lf 11476967587)) (node (lf 93091568007182266614972436) (lf 2064508) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 16980353243)) (node (node (lf 1294480) (lf 811091) (lf 1294480) (lf 1294480)) (node (lf 125906229469349) (lf 3391797) (lf 125906229469349) (lf 125906229469349)) (lf 33539064504349) (lf 6778806307)) (node (node (lf 3556941829) (lf 8389615675) (lf 3556941829) (lf 3556941829)) (node (lf 1044928033423917192) (lf 3342691) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 630853) (lf 1071984270166999206)) (node (node (lf 32437539397651) (lf 114852675792886373586534460) (lf 32437539397651) (lf 32437539397651)) (node (lf 3557187619) (lf 3416479) (lf 3557187619) (lf 3557187619)) (lf 663629) (lf 8389501035))) (node (node (node (lf 11074183301) (lf 1657385143260479568) (lf 11074183301) (lf 11074183301)) (node (lf 55528088969251) (lf 3244301) (lf 55528088969251) (lf 55528088969251)) (lf 12148162708) (lf 16980353181)) (node (node (lf 1187981) (lf 8389566565) (lf 1187981) (lf 1187981)) (node (lf 6641602578041397330052) (lf 3359031) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723570860061) (lf 15504007331)) (node (node (lf 10537312389) (lf 17114833147) (lf 10537312389) (lf 10537312389)) (node (lf 129205167022243) (lf 3539301) (lf 129205167022243) (lf 129205167022243)) (lf 663623) (lf 860261)) (node (node (lf 981886983952621714) (lf 16980476124) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3959840803) (lf 3359103) (lf 3959840803) (lf 3959840803)) (lf 679955) (lf 8389501005))) (node (node (node (lf 2751602697) (lf 958563) (lf 2751602697) (lf 2751602697)) (node (lf 55528894308389) (lf 3326235) (lf 55528894308389) (lf 55528894308389)) (lf 11437512781245968695318) (lf 2089183)) (node (node (lf 1204243) (lf 7852564533) (lf 1204243) (lf 1204243)) (node (lf 56628540153895) (lf 3350935) (lf 56628540153895) (lf 56628540153895)) (lf 68723570745373) (lf 107598678076773038304280612)) (node (node (lf 30238650327059) (lf 17114816747) (lf 30238650327059) (lf 30238650327059)) (node (lf 3154468903) (lf 3441009) (lf 3154468903) (lf 3154468903)) (lf 1679437) (lf 128108608659625)) (node (node (lf 120956816408716) (lf 14093889002893577404510) (lf 120956816408716) (lf 120956816408716)) (node (lf 12148170899) (lf 1376296) (lf 12148170899) (lf 12148170899)) (lf 14899888278) (lf 139104127639781)))) (node (node (node (node (lf 1335443) (lf 1135037413930401964) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 3227907) (lf 2617548835) (lf 2617548835)) (node (lf 93089501971846011145191444) (lf 1523770) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 8389369947)) (node (node (lf 9887797112474236461060) (lf 974899) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 99517413499043) (lf 3457325) (lf 99517413499043) (lf 99517413499043)) (lf 11585104750433446281242) (lf 1818832)) (node (node (lf 1220629) (lf 8523849851) (lf 1220629) (lf 1220629)) (node (lf 1384489) (lf 3342667) (lf 1384489) (lf 1384489)) (lf 2089143) (lf 1044961022799544484)) (node (node (lf 1212552) (lf 114852675792889672658288700) (lf 1212552) (lf 1212552)) (node (lf 11544101008) (lf 3219847) (lf 11544101008) (lf 11544101008)) (lf 15906480325) (lf 15906726059))) (node (node (node (lf 2483200005) (lf 140203773485287) (lf 2483200005) (lf 2483200005)) (node (lf 8338730055520019054755) (lf 3482023) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 93091568025196665124454420) (lf 2080894) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 14832853149)) (node (node (lf 1187857) (lf 811059) (lf 1187857) (lf 1187857)) (node (lf 125905424130181) (lf 3424565) (lf 125905424130181) (lf 125905424130181)) (lf 68723570860085) (lf 13060772241828668530722)) (node (node (lf 10537312403) (lf 8523833451) (lf 10537312403) (lf 10537312403)) (node (lf 32438747504683) (lf 3375461) (lf 32438747504683) (lf 32438747504683)) (lf 827461) (lf 7047274597)) (node (node (lf 50031738724379) (lf 139105000063196) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557187603) (lf 3441021) (lf 3557187603) (lf 3557187603)) (lf 663569) (lf 8389501029))) (node (node (node (lf 13221666949) (lf 1657395038865129552) (lf 13221666949) (lf 13221666949)) (node (lf 29140078370853) (lf 3162383) (lf 29140078370853) (lf 29140078370853)) (lf 12148048020) (lf 1135028616763637916)) (node (node (lf 1187977) (lf 1024117) (lf 1187977) (lf 1187977)) (node (lf 8412490009117514285188) (lf 3408183) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 33538661785629) (lf 15772442787)) (node (node (lf 12147990677) (lf 16980599019) (lf 12147990677) (lf 12147990677)) (node (lf 128654404575394) (lf 3359079) (lf 128654404575394) (lf 128654404575394)) (lf 181426532859980) (lf 7047258153)) (node (node (lf 1286173) (lf 2089087) (lf 1286173) (lf 1286173)) (node (lf 12282405043) (lf 3383707) (lf 12282405043) (lf 12282405043)) (lf 1728659) (lf 8389500973))) (node (node (node (lf 11342585993) (lf 958515) (lf 11342585993) (lf 11342585993)) (node (lf 29140078338053) (lf 3326247) (lf 29140078338053) (lf 29140078338053)) (lf 11437512780695877238806) (lf 1826975)) (node (node (lf 1543675923) (lf 958517) (lf 1543675923) (lf 1543675923)) (node (lf 10847144907794660253730) (lf 3547567) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 1532087) (lf 107598382910851810972958756)) (node (node (lf 1302679) (lf 17114816731) (lf 1302679) (lf 1302679)) (node (lf 7449468971) (lf 3482023) (lf 7449468971) (lf 7449468971)) (lf 5167947789) (lf 15638233256)) (node (node (lf 120956816359564) (lf 14093889002893308969054) (lf 120956816359564) (lf 120956816359564)) (node (lf 12282388643) (lf 1409068) (lf 12282388643) (lf 12282388643)) (lf 6376087579) (lf 139104127590605)))))
set_option maxRecDepth 524288 in
private def p2446897 : Prog := (q (q (ReplayFast.packedGroup 6 0x5bc05441bf864a0bac16b417d81420cf207ac23701e904a60c4821281eb092c0be40d181ea0344199412184c2048200cc0190389021612380848243079c09440af841607440e5403185fa0484181400b8062002a002c0af0009047600b811c820f04bc08340ef847e03ba085c017057903be02480ef021502fe04580be836f075411b814f03de0a5c0db41b380a204520bec18704cd018e03182fc80a7014c17d400b801600a20bbc25b04e505d60ba823081db03b4084414d836607f2090c0fb00a2031608b811501fa018a061c239044502ce0df821d038102c611e82c6815708e418640a98532094413c405980b202c2051c0a901660022040c04b062501c605080c480cb08f4115822904d1008611d83088027004c010405180a201640044063814602ac004403d810201c200bc01706160904122801f861e051c182401784aa0c3400b830f02860c1c097832902920b7c1a3803705fe0bf4033809703ee011c08381850695005e12a830d04860c1409f8307025e01841128221044e0864032801100c60d2400f8017008e0bf409080c3001200f40bb804f02fa0bec0cc818b050604d417482f305de0aec15c82910592049c13e832d02f601bc104809b029a0b0a12ac255061e090c182827f80c2019401b834884ab067412a820f01fe0d2a052c0af014a002202fc06300ce017c00f802c84db05c40ad41bb83aa06ea0fec1fd039103fe0c8818d02b5005e07f801684ab0954140426986320422111c27f0211087e12b825902b5086e111821903e6075c162421383ea086a0e7c1f704c9035606a81ce83c3011c08b411b81e2046a0e7c12305410436091831c817b02f408641cd82460c120e3c25b04e106de0f781c082d309c40b48272823f03e408a4111846a07e404c82f8820f093411c832d05d609aa04dc09b01260a22047c1b7011d040e11a81e082030a0c10940d7839e09a2066c243023d023e081808e811b04a404680d6818b041c10f8110802f04040044005800a033400b81c7036203120dac1b501820732134c23b0641086e136821b04d103ee07d82f4826b08dc09a411f81e2047a178c0ff01860482008c06300220192165c0e506910b1e04e81c0856f0b2c13c42b5868609b2159c283066d09260f6824904c90a66106820905310a4e08883390215033600880150199006600c81c2805300a4149802684a3093c1288298803300640a9411381f602a408940d585660ada047c0d5011d084e19b82b5042507860f081f9052f0c54178826483c307e41624071824e010c092812703c201c414b82c685c307dc1a2423381fa03ec004417982f203f41194135849a04d4170433581e20cea172c1b5018607320d6c20904f102060408126812b06b404a81bc85b303dc08a42cd84a6083413c40b18162045a165c2d9042505160a282de83ff07fc0fe815a858b02640de42bf81ee044a15bc241041609e20b3c25904e5016e0b382fe8047008c06d405380b6014c004428583e60cf2101c1e30003000415180d282cf09cc13a825704b2080c0ad40cf819e0a12073c1c7038a059c0a9402b8056039a08dc24302350476074811d02160ab615682b681db03b40778288823b03a408e42bd81d2046a154c24d06690a7e00b8152853b0af414f4297857a0a720abc2cb02ad0006165800080530b94014428b857e0aa20d7c2cd035d055e162815680530a5c014400185160002146c23505190cd611c8334867b08ec19e432d84720cfa192c23906490b5e11c82d6814f03c4196407981f6029a039c07900e50d2e0ce81a2855f062c157433981de03b404d828885ef0bbc13242bb85ee0aea118c2f704610a6e026828780e20004143829a855f08e409d804b055d0a860748338832f091c13d407780ee065a086c10d0542032213fc24704fd0d260a2802c863b03a418e434781ca00b2157c10b04ff0abc13f8266867f03ac097810e858f0b1c0ab4325825e0c92169c235045608bc13582d303790b5e09782d68643053c19f42a186420a821a2c26506870ad410b42df81c600b2169c2df05a5021611a81ef04c901d60428074851f0a3c15040ad815a044a1a0c255061d0b0e1618156867f06a40dd433d829e07540e0433b8176046a146c2af05620a3414782ef05a609ac11481bc8673091405e811a865709341418243065609920c0c23902720422039c045030201ca18fc31f05750cde1238264866b03ac097810f05c70bac132427f85c60bba13ec27f044209f2199c25302490cc618b8108865f0c0c04e830885930b8c164432d84860472195c27b05720ba2194c14900590c9e11f8302860308fc11d8300814f029c0894325849a099a17cc0db05f2099216fc2df05e10c8e0a0802c86430a3c15842f985e20a9e16f82a685eb028c08942a5855e0b8c15242e781fa014408a4201840209c216dc0f902250b4617182d0858303f408a42998052055c14c82e705810ad615a82da85b30b6415cc2f705e90ace17c82e305710a4614882b2863f0bdc17442e18316099a118c2e104610c7604b81088637028408442ed81d609ac08582eb86220bba16bc0eb02150ad617682ea816f0bdc16b400785ee0ad2001c003000e02da142c00100520a14173829885130004143c289050d0c660de831785620c5616f82d2862703a40854311851a0aba156c2ed0559) (q (ReplayFast.packedGroup 6 0x192018c0b901260322010c153016a00c2004c053004203ec06280fd000a0022001c113000501ee092800280eb06b4001407183ba000a034c0a50005019606c800280b7064400140538242000a023c11f0005006600c8002806f028c001403581ce000a018c14d000500ae0ff8002800b0014001400d801a06ba010c0ad000500560e180028027000c17381d8801b06e4001c00d00060144181814501c2046a006c00301be000c0098051060e00ac197830306120054186812f001a033a00ac0030042000c028830700560c0c18480ef05560ac400382bb062a00540a28304802b00ac0018051060603ac184823b002a0192015c00300fd00860bd805a802b0c240f881eb01d604b40098253000602040cf80dd0116034a006c2eb0109000e0c98013061207cc0108003048e0a0c00a81e3001a0b3c168830705720bbc16e8263011a06140b5802b006204fc18240318486065a015c1990341005618480030026091c1418015060600840f9802b027a062c19b81b705de024416482d103c201d2015c0030612004c1238283002a014c1814015814204e40db4003861a027401880c703be00d4181802b060a0afc16c8003002a023c0c180088057004c0638119006e00aa01ac3090062078c16a829101320c340108035009601c404a81cd008b04fc1834035808e0c1409f8349007600d402240478612048c07480ec80630c34018801302be0bf40108309060602840be80e9059e0b5415d829101f20c1c0958253021e049c023804b00d205ec03d409d8612064c00981f3041606a406b82cf05a202dc16e80af02aa0852018c1050061023e00980b304ae05ba015c02b0295018e047816e80a70bf407d80530582018a03fc0e105f90196096809d002e048c085833503b602e405881bd00ca05440d580d280ab0154027800880fb0394016401380260d0401680e301660632022c17b00fe011403e40b384e205a40f281e6802700b40728012803f03c4069401380260bf4010830d003e062c1848051013207e409e81cf02860c1c126826b05de0b44059401f85fa0c0c06183088027007c0a48057022e004c033414980e60c24181830101d20bf41868123027207e418481cf029e02c2039c14903f500de12d8072802700dc009419383aa0c220a3c141028e0632016c1490059063e0ab814702b50436086830c82570c1c09583028163027419880b0831b01640b3407d80fa0bea0bdc19505f505de0c982fa82eb063c17d405580aa0bea027c04f05f5015e02b82fa829709dc0a5416f84ee08420b3c281061d05060a0830e82930524187414382860c3a0abc25f061d051e12e830e8267012c0e44075846e01d2040c23f010104461418110825304bc0e040ef847a03ba05fc0dd017d01e60e9830506060c9c0258078822b066c187406380c6045a05ec147061d01e607481cd012e02f2000c2b9057603ac097801700020b5a02cc19d061d014603c805100b208cc08a407f80fe0bea08dc1cd05f9044e08981b28103046c1568080824b071416d407b80f60bea088c2470472025c0bd410d82660c1a07ac1390219034e092812701a601bc07a4109831a059a038c04b00e103d60ab82a281db078c0b782d5060e0a44076817505f5026e11f82ab05d2026a022c0450349030e0eb809d03de04ec11c818b0096030a077c307013a042204dc0ef01ea04a4124809b058502ce0a780b280e705dc03981c681b30364088402b81b200aa02cc05905fd01ce06c807281bf037c17f400381b2000a0fdc2df05fd079e06c820481c3038417f40b581b202d2071c0e305fd0726024829a82c7069c0d1816302e506b60e482fe8303093c0d6416f82fa0c5c0b7407980f20bfa0bdc1f702f606020eec11305ce01440ecc0a3022d073e0ec830883930644100419f81e20cca0a2c14505fd05d60ca817682bf040c1824111823e081c0e440f381e605d2006c133046a021417482f305de0a2c168800c82070b2c17e409581d6073a019c19f034d003e0d18163034d003615c82bb0266091c14181f30132075c17081030222086c04a815f016608bc01982cd001a06fc0078028838309341764191843e07040c841c585ce028a0e0c25903fd06460c88274826304c40ee4087849a021a0dfc253038105f60f9817c815f090405740cf8472033a0b7c23d02dd0216141808482f704e417140ed826e071204dc2930136013407640c385a6079a03ac14f00ea05ea01fc0eb025e093400b8325037e030c174800705760ae401f41e7851a043a0f1c09905090776068800e821303ac096810880e304dc03841cf825a043a007c131001d06ee0918312836b06d418541b185e20c2a0c1c2e506150306060830a8283083c185412183ba0c2a08fc1b106150206096808080db08e41814045808a01b207cc0e506450226126808880eb08b403a40018212094c00040df81c60c8a067c0eb025e0422046c1f7042d022609981ce80e703e408f82db028201cc090808c810f049c18f826480eb08d40f781ba80db060c03a4041812e043c15280da801f094c093833300d601b4067400181be003c199812704f2078c0448041000100fe06f800f014e046c1998279007e021c101415f83f6036c0af80b28397025c06441c5847a0c6a0e0c127010609ea0b7c0eb014204ac08440df824a037c13c40a982da) (ReplayFast.packedGroup 4 0x7dc0f681f5000e0aec14783350062007a005c0010032002c0bb814702b5002e00c83050606000411b801305fa048c0ed800d03ee04e404b80f505620a3c15381cb0062032c06d80bb003600740a3815b02ba002c01382950512012402e811c802700040298059034a004c00ac00102ce00540d24019800204540ba81a28027063c0b28012802b0504136802c8027011c00c81610029003603980018002001602d8109005609c2000c30504860c3411b8001000a0bf403d8051060e0434078800903160a0c0ed81f70112021c08082b505d201ac037820d057202a2004c057002500160048001861a091c11b8305060603a400282fd024600d4183812f0506044404d82af007e001c15d8001030e003201ac303060a0bf409180e90222037a006c189014e0c4401e82f6800b0c0c1868305050600d4183812f001a04d41758004801b04bc14180c701d2091c11b824301c207dc044832b010e0ba4179817f0106001c15d82b90522067c06881810266043c04f8287008603cc066800d053a02fa01ac2830606091c11b80e103ee04e413282f30522013c002c053060a03a411b80470096043c048805f000a00d2027c05300be013c02a80690182018c0da406780b605a2032c05b02f609ca01cc05902c6003c0d381a3007201dc0338159053e))) (q (ReplayFast.packedGroup 3 0xaac15882bb054e001413781e90082008c0128130800b0004004800700ce001407f400980ea001e1868303000e000408180970012012c0c581f7020e0112004c303061a001c09c80010206025c00b8327027e0d2405e8307005e091c07581f703b60a0c15982e1056e0aa417c82e902da083402682bb057206fc0144007828a0002002c2cb00c206c40088020800300140038009001a0004005800e8003000402c400f800200540d2818f02e200b2006c00700120004028804702ae05e401b80388017003c03b4007861a0c0c005813b0096062c00b8001046e0c140a18307049a01f417e812303b606ec09482ab0562) (q (ReplayFast.packedGroup 2 0x5cc07c8033029500160008303026e0744105806d0009001e000830500ea0c34123828301aa01fa001c00100ca0c34055820b03a2000c09c800583ee0402001c065061a01fc0008283048e035418240018002001407b8002800b0024003800102060c9c0328303009604dc04b805b027e0c1c05e80eb012a) (ReplayFast.packedGroup 1 0xe2000402c81a70076058a000c27f00020c0c001800700f20c0c0018007000a0c3403382fd01ca))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446897 : (runProg 5 (evenMask 217) (s2446897,get4 s2446897 0) p2446897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h36 h42 h44 h56 h60 h92 h94 h100 h122 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u108 := (R u44 Z2223 44)
  have u43 := (R u44 (R u42 (R u36 Z2225 36) 42) 44)
  have u48 := (R u44 (R u42 (R u36 Z2234 36) 42) 44)
  have u12 := (R u44 (R u42 (R u36 Z2238 36) 42) 44)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R (R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u76 := (R (R (R Z3957 u12 12) u60 60) u124 124)
  have u96 := (R (R (R Z4076 u32 32) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u107 := (R (R (R Z4144 u43 43) u60 60) u124 124)
  have u112 := (R (R (R Z4150 u48 48) u60 60) u124 124)
  have u80 := (R u112 (R u96 (R u76 Z803 76) 96) 112)
  have u95 := (R (R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96) u128 128)
  have u87 := (R u95 (R u88 (R u71 Z1163 71) 88) 95)
  have u24 := (R u88 Z1182 88)
  have u31 := (R u95 Z1553 95)
  have good : Claims4 f s2446897 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z2797,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u7 Z716 7),(R (R Z3258 u123 123) u128 128),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u121 Z1277 121),Z4028,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u101 Z2311 101)⟩,⟨⟨(R (R Z190 u67 67) u100 100),(R u57 Z2919 57),(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨Z882,Z3512,Z882,Z882⟩,(R (R Z1391 u92 92) u123 123),(R u112 (R (R Z2483 u80 80) u108 108) 112)⟩,⟨⟨(R u1 Z392 1),(R u57 Z3010 57),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z947,Z3663,Z947,Z947⟩,(R u96 (R u95 Z1582 95) 96),Z2567⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R u121 Z3149 121),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u96 (R u88 Z1219 88) 96),Z3833,(R u96 (R u88 Z1219 88) 96),(R u96 (R u88 Z1219 88) 96)⟩,(R u101 Z1932 101),(R u37 Z2710 37)⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u56 Z2808 56),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u1 Z817 1),Z3322,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1310,(R (R Z4155 u60 60) u124 124),Z1310,Z1310⟩,(R u42 Z2346 42)⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u57 Z2923 57),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z899,Z3534,Z899,Z899⟩,(R Z1498 u94 94),(R u57 Z2490 57)⟩,⟨⟨(R u42 Z450 42),(R u57 Z3110 57),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R Z992 u24 24),Z3710,(R Z992 u24 24),(R Z992 u24 24)⟩,(R u96 (R u95 Z1589 95) 96),(R Z2592 u122 122)⟩,⟨⟨Z599,Z3182,Z599,Z599⟩,⟨(R u57 Z1239 57),Z3873,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u101 Z1939 101),Z2753⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z2856 u87 87) u103 103) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z864,Z3339,Z864,Z864⟩,Z1314,(R u112 Z2369 112)⟩,⟨⟨(R u7 Z335 7),(R u57 Z2929 57),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z907,Z3568,Z907,Z907⟩,Z1508,(R u121 Z2516 121)⟩,⟨⟨(R u76 Z469 76),(R u57 Z3117 57),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1028,Z3778,Z1028,Z1028⟩,(R u42 Z1729 42),(R u56 (R u36 Z2653 36) 56)⟩,⟨⟨(R Z621 u5 5),(R (R (R Z3206 u94 94) u122 122) u128 128),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u57 Z1248 57),Z3877,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u112 Z2052 112),(R u56 Z2765 56)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u57 Z2914 57),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z877,Z3384,Z877,Z877⟩,Z1341,Z2382⟩,⟨⟨(R u71 Z367 71),(R u57 Z2953 57),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z919,Z3575,Z919,Z919⟩,Z1518,Z2541⟩,⟨⟨(R u76 Z480 76),(R u121 Z3137 121),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1076,Z3826,Z1076,Z1076⟩,(R u101 Z1901 101),(R u36 Z2663 36)⟩,⟨⟨Z685,(R Z3233 u31 31),Z685,Z685⟩,⟨(R u121 Z1268 121),Z3883,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u121 Z2109 121),Z2771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z720 7),(R u56 Z3266 56),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u121 Z1279 121),(R (R Z4031 u60 60) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u101 Z2317 101)⟩,⟨⟨Z261,(R u57 Z2920 57),Z261,Z261⟩,⟨Z892,Z3524,Z892,Z892⟩,Z1396,(R (R u112 (R (R Z2484 u80 80) u108 108) 112) u128 128)⟩,⟨⟨(R u1 Z398 1),(R u57 Z3012 57),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z958,Z3665,Z958,Z958⟩,(R u96 (R u95 Z1583 95) 96),(R Z2588 u122 122)⟩,⟨⟨(R (R (R (R u76 Z595 76) u80 80) u92 92) u108 108),Z3179,(R (R (R (R u76 Z595 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z595 76) u80 80) u92 92) u108 108)⟩,⟨(R u96 (R u88 Z1222 88) 96),Z3861,(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,(R u101 Z1933 101),(R u37 Z2716 37)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u56 Z2811 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),Z3325,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1311,(R (R Z4159 u60 60) u124 124),Z1311,Z1311⟩,(R u42 Z2348 42)⟩,⟨⟨(R u71 Z320 71),(R u57 Z2925 57),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z904,Z3563,Z904,Z904⟩,Z1505,(R u57 Z2493 57)⟩,⟨⟨(R u42 Z459 42),(R u57 Z3111 57),(R u42 Z459 42),(R u42 Z459 42)⟩,⟨(R Z996 u24 24),Z3756,(R Z996 u24 24),(R Z996 u24 24)⟩,(R u95 (R Z1605 u87 87) 95),Z2615⟩,⟨⟨Z602,Z3183,Z602,Z602⟩,⟨(R u57 Z1242 57),Z3874,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2011,(R u56 Z2754 56)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u56 (R Z2881 u24 24) 56),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z866,Z3372,Z866,Z866⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u112 Z2370 112)⟩,⟨⟨(R u7 Z338 7),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z910,Z3570,Z910,Z910⟩,Z1509,(R u121 Z2519 121)⟩,⟨⟨Z472,(R u57 Z3118 57),Z472,Z472⟩,⟨(R Z1046 u5 5),Z3780,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R (R (R Z1760 u97 97) u100 100) u106 106),(R u56 Z2654 56)⟩,⟨⟨(R Z647 u69 69),(R (R (R Z3207 u94 94) u122 122) u128 128),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u57 Z1251 57),Z3879,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R (R (R Z2060 u100 100) u103 103) u120 120),(R u56 Z2766 56)⟩⟩,⟨⟨⟨(R u36 Z157 36),(R u57 Z2915 57),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z878,Z3445,Z878,Z878⟩,(R Z1363 u31 31),(R u112 Z2411 112)⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R u57 (R u42 Z2954 42) 57),(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨Z922,Z3589,Z922,Z922⟩,Z1519,Z2562⟩,⟨⟨Z483,(R u121 Z3138 121),Z483,Z483⟩,⟨(R Z1102 u24 24),Z3827,(R Z1102 u24 24),(R Z1102 u24 24)⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u56 (R u36 Z2666 36) 56)⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z3234 u31 31),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u121 Z1270 121),(R (R Z3977 u60 60) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u42 Z2142 42),Z2772⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2802 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z746 71),Z3319,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1288,(R (R Z4047 u60 60) u124 124),Z1288,Z1288⟩,Z2329⟩,⟨⟨Z264,(R u57 Z2921 57),Z264,Z264⟩,⟨Z894,Z3530,Z894,Z894⟩,(R Z1469 u31 31),(R (R u112 (R Z2485 u80 80) 112) u128 128)⟩,⟨⟨(R u65 Z418 65),(R u57 Z3014 57),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z969 u67 67) u87 87),Z3668,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,(R u96 (R u95 Z1585 95) 96),(R Z2589 u122 122)⟩,⟨⟨(R (R (R (R u76 Z597 76) u80 80) u92 92) u108 108),Z3180,(R (R (R (R u76 Z597 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z597 76) u80 80) u92 92) u108 108)⟩,⟨(R u96 (R u88 Z1225 88) 96),Z3866,(R u96 (R u88 Z1225 88) 96),(R u96 (R u88 Z1225 88) 96)⟩,(R u101 Z1934 101),(R u101 Z2729 101)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u56 Z2815 56),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z843 65),Z3333,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1312,(R (R Z4165 u60 60) u124 124),Z1312,Z1312⟩,(R u112 Z2358 112)⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87) u103 103),(R u57 Z2926 57),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87) u103 103),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87) u103 103)⟩,⟨Z905,Z3564,Z905,Z905⟩,Z1506,(R u57 Z2497 57)⟩,⟨⟨(R u42 Z460 42),(R u57 Z3112 57),(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R Z1020 u92 92),Z3774,(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R u42 (R u36 Z1723 36) 42),(R Z2642 u123 123)⟩,⟨⟨Z605,Z3184,Z605,Z605⟩,⟨(R u57 Z1244 57),Z3875,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u56 (R u36 Z2023 36) 56),(R u56 Z2755 56)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u56 (R Z2882 u24 24) 56),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z868,Z3375,Z868,Z868⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u112 Z2371 112)⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R u57 Z2951 57),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨Z911,Z3572,Z911,Z911⟩,Z1510,(R u121 Z2529 121)⟩,⟨⟨(R u76 Z477 76),(R u121 Z3132 121),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1067,Z3783,Z1067,Z1067⟩,(R u44 (R u36 Z1823 36) 44),(R u56 (R u36 Z2659 36) 56)⟩,⟨⟨(R Z651 u69 69),(R (R (R Z3210 u94 94) u122 122) u128 128),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u57 Z1253 57),Z3880,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u57 (R u42 Z2074 42) 57),(R u56 Z2767 56)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R u57 Z2916 57),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z879,Z3449,Z879,Z879⟩,(R Z1364 u31 31),(R u112 (R u107 Z2414 107) 112)⟩,⟨⟨Z387,(R u57 Z2955 57),Z387,Z387⟩,⟨Z926,Z3613,Z926,Z926⟩,Z1520,Z2563⟩,⟨⟨Z505,(R u121 Z3142 121),Z505,Z505⟩,⟨(R u7 Z1141 7),Z3828,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z1905,Z2677⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z3235 u31 31),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u121 Z1271 121),(R (R Z3996 u60 60) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R (R u107 Z2219 107) u108 108) u123 123),Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2803 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),Z3321,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1309,(R (R Z4062 u60 60) u124 124),Z1309,Z1309⟩,(R u42 Z2335 42)⟩,⟨⟨(R Z269 u5 5),(R u57 Z2922 57),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z895,Z3531,Z895,Z895⟩,(R Z1470 u31 31),(R (R u112 (R (R Z2486 u80 80) u108 108) 112) u128 128)⟩,⟨⟨Z440,(R u57 Z3106 57),Z440,Z440⟩,⟨Z970,Z3670,Z970,Z970⟩,(R u96 (R u95 Z1586 95) 96),(R Z2591 u122 122)⟩,⟨⟨(R (R (R (R u76 Z598 76) u80 80) u92 92) u108 108),Z3181,(R (R (R (R u76 Z598 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z598 76) u80 80) u92 92) u108 108)⟩,⟨(R (R u88 (R Z1231 u87 87) 88) u120 120),Z3868,(R (R u88 (R Z1231 u87 87) 88) u120 120),(R (R u88 (R Z1231 u87 87) 88) u120 120)⟩,(R u101 Z1937 101),(R u101 Z2736 101)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2843,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z859,Z3335,Z859,Z859⟩,⟨Z1313,(R (R Z4166 u60 60) u124 124),Z1313,Z1313⟩,(R u112 Z2359 112)⟩,⟨⟨Z334,(R u57 Z2927 57),Z334,Z334⟩,⟨Z906,Z3566,Z906,Z906⟩,Z1507,(R Z2511 u33 33)⟩,⟨⟨(R u76 Z467 76),(R u57 Z3116 57),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1025,Z3775,Z1025,Z1025⟩,(R u42 (R u36 Z1726 36) 42),(R u36 Z2650 36)⟩,⟨⟨Z609,(R (R Z3205 u122 122) u128 128),Z609,Z609⟩,⟨(R u57 Z1245 57),Z3876,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u56 (R u36 Z2030 36) 56),(R u56 Z2764 56)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u56 (R Z2885 u24 24) 56),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z875,Z3382,Z875,Z875⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z2380 u106 106)⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R u57 (R u42 Z2952 42) 57),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨Z913,Z3574,Z913,Z913⟩,Z1517,(R u121 Z2532 121)⟩,⟨⟨(R u76 Z478 76),(R u121 Z3136 121),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R Z1072 u69 69) u87 87),Z3784,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u56 Z2660 56)⟩,⟨⟨Z652,Z3211,Z652,Z652⟩,⟨(R u121 Z1265 121),Z3881,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u121 (R u107 Z2106 107) 121),(R u56 Z2768 56)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R u57 Z2918 57),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z881,Z3506,Z881,Z881⟩,(R Z1367 u31 31),(R u112 (R u107 Z2415 107) 112)⟩,⟨⟨(R u1 Z389 1),(R u57 (R u42 Z2956 42) 57),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z940 u3 3),Z3620,(R Z940 u3 3),(R Z940 u3 3)⟩,(R u96 (R u95 Z1580 95) 96),Z2564⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R u121 Z3143 121),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u7 Z1145 7),Z3830,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u37 Z1912 37),(R (R (R Z2699 u100 100) u120 120) u124 124)⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z3236 u31 31),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u121 Z1276 121),(R (R Z4014 u60 60) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u37 Z2291 37),Z2796⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2446897 ok2446897)
