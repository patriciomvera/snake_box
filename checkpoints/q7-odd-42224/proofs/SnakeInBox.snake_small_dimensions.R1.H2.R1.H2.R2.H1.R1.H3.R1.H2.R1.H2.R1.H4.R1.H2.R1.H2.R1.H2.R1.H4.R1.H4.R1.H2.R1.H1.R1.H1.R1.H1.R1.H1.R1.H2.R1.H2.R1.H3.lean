import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1568646 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 3440987) (lf 141839281831940) (lf 141839281831940)) (lf 56628540153895) (lf 1925339) (lf 7449960547)) (node (node (lf 14027071633) (lf 125354526933016) (lf 14027071633) (lf 14027071633)) (lf 1062944631225090188) (lf 1761367) (lf 679987)) (node (lf 10330573015638421438472) (lf 7010591510958326464662) (lf 123709890978005) (lf 141304358985967)) (node (lf 53330676293663) (lf 105015911309487) (lf 7181475939) (lf 3211559))) (node (node (node (lf 13221568645) (lf 3539301) (lf 13221568645) (lf 13221568645)) (lf 1035927981531660455) (lf 15906611405) (lf 8389501005)) (node (node (lf 46730922074131) (lf 1409068) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 972895731106496662) (lf 17248755897)) (node (lf 50031738707987) (lf 864792845495894168) (lf 9298167940976811344076) (lf 17248821441)) (node (lf 123708011454623) (lf 141300197744825) (lf 13134568226422340206628) (lf 3424567))) (node (node (node (lf 92918464454789) (lf 3441009) (lf 92918464454789) (lf 92918464454789)) (lf 128104447385737) (lf 5839167571) (lf 7449927727)) (node (node (lf 1237015) (lf 123157516910646) (lf 1237015) (lf 1237015)) (lf 97318390276241) (lf 119311441764505) (lf 8255266875)) (node (lf 88521223397517) (lf 8389091373) (lf 140202699579551) (lf 3383707)) (node (lf 2886000675) (lf 55531042086981) (lf 61029808136231) (lf 3506497))) (node (node (node (lf 1302673) (lf 3416479) (lf 1302673) (lf 1302673)) (lf 129205167038635) (lf 51133264076821) (lf 7449747505)) (node (node (lf 118209782145171) (lf 139652204838996) (lf 118209782145171) (lf 118209782145171)) (lf 12550824099) (lf 14967070875) (lf 1153060609606910172)) (node (lf 4228112407) (lf 34638576148527) (lf 12986944727638820388896) (lf 3277079)) (node (lf 10773348923200854310916) (lf 5436399685) (lf 7047274597) (lf 3260747)))) (node (node (node (node (lf 10872832132) (lf 3375457) (lf 10872832132) (lf 10872832132)) (lf 10847144912193109418018) (lf 6241787981) (lf 15906726059)) (node (node (lf 1543675923) (lf 117658213859356) (lf 1543675923) (lf 1543675923)) (lf 4228259887) (lf 103367511432038939215151126) (lf 2056371)) (node (lf 88520954929289) (lf 855785096552431766) (lf 121510733455517) (lf 1153061709118554334)) (node (lf 53330676293661) (lf 140200551866527) (lf 15504023779) (lf 3375401))) (node (node (node (lf 13221798021) (lf 3457383) (lf 13221798021) (lf 13221798021)) (lf 22542605918217) (lf 1712209) (lf 130307900350637)) (node (node (lf 10182728842672787832836) (lf 1490998) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3288719401) (lf 53332287348821) (lf 17181638840)) (node (lf 102814874558611) (lf 105015911211163) (lf 69825498701911) (lf 3227907)) (node (lf 106113677893777) (lf 869299194036617376) (lf 130307766132933) (lf 3359035))) (node (node (node (lf 92368641532036) (lf 3539313) (lf 92368641532036) (lf 92368641532036)) (lf 8560118009301034123428) (lf 5839151123) (lf 13503584176538450182190)) (node (node (lf 30238650343447) (lf 105565599039546) (lf 30238650343447) (lf 30238650343447)) (lf 864788446912544912) (lf 15101272277) (lf 16980598971)) (node (lf 720662262378037388) (lf 8389140509) (lf 1144036915530088606) (lf 3244303)) (node (lf 15235063971) (lf 117111747289221) (lf 108203214782563847118569510) (lf 3211591))) (node (node (node (lf 1187857) (lf 3539325) (lf 1187857) (lf 1187857)) (lf 1053944579064430763) (lf 12544182333624451366932) (lf 1657385143260282928)) (node (node (lf 963870386419859607) (lf 138552827412566) (lf 963870386419859607) (lf 963870386419859607)) (lf 34638307581975) (lf 53332555817045) (lf 140754468831452)) (node (lf 10805829783) (lf 69823216672815) (lf 123710025179297) (lf 3424537)) (node (lf 125905692565667) (lf 5973352517) (lf 7047274537) (lf 3375445)))) (node (node (node (node (lf 1409392645) (lf 3490145) (lf 1409392645) (lf 1409392645)) (lf 100617059377319) (lf 7315628109) (lf 1941613)) (node (node (lf 10403094675) (lf 100066832859176) (lf 10403094675) (lf 10403094675)) (lf 11879702699) (lf 119311441748167) (lf 137454121795762)) (node (lf 101715094446217) (lf 12953526455) (lf 123709890928797) (lf 1148555359906676926)) (node (lf 53330676293649) (lf 9371810785588751483038) (lf 15504007331) (lf 3506473))) (node (node (node (lf 22541666164741) (lf 3391851) (lf 22541666164741) (lf 22541666164741)) (lf 10920940892388331929608) (lf 794705) (lf 130307497500845)) (node (node (lf 117108525670547) (lf 1753174) (lf 117108525670547) (lf 117108525670547)) (lf 4362477613) (lf 53332287348761) (lf 2056315)) (node (lf 981886983952621714) (lf 1126004372998078634) (lf 69825364418591) (lf 3293443)) (node (lf 123705863905425) (lf 9445602264933327044768) (lf 1044961022799544484) (lf 3277117))) (node (node (node (lf 9887797121271134789636) (lf 3506547) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8560118009301034107016) (lf 14698602707) (lf 140203773452463)) (node (node (lf 47832447049751) (lf 125357211287616) (lf 47832447049751) (lf 47832447049751)) (lf 3691405347) (lf 1794139) (lf 16846250171)) (node (lf 990878240020267148) (lf 1564735) (lf 53332690051105) (lf 3457297)) (node (lf 15235113123) (lf 116561924366468) (lf 131407143526567) (lf 3408201))) (node (node (node (lf 5436088337) (lf 3441023) (lf 5436088337) (lf 5436088337)) (lf 130304007577771) (lf 119311307530437) (lf 974947)) (node (node (lf 13745439023113) (lf 138553498501216) (lf 13745439023113) (lf 13745439023113)) (lf 11437512780695877238806) (lf 53332555767885) (lf 69826975096895)) (node (lf 12819095707) (lf 106115691405487) (lf 9445746397716005191888) (lf 3195163)) (node (lf 125905692565637) (lf 12101460473105837752328) (lf 860201) (lf 3490133)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3391845) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 127005875298467) (lf 15906513101) (lf 68726792478821)) (node (node (lf 14161240211) (lf 125355600674856) (lf 14161240211) (lf 14161240211)) (lf 11745452199) (lf 122609976631495) (lf 7986798679)) (node (lf 7969822186296669536392) (lf 106115288604825) (lf 139103053717709) (lf 17249067201)) (node (lf 106113677910173) (lf 4362592289) (lf 55531981545509) (lf 3309867))) (node (node (node (lf 1677860873) (lf 3285391) (lf 1677860873) (lf 1677860873)) (lf 128104984289447) (lf 123709085556881) (lf 1957999)) (node (node (lf 117108525670533) (lf 2064508) (lf 117108525670533) (lf 117108525670533)) (lf 97318524526761) (lf 5973385241) (lf 8389615675)) (node (lf 6241394717) (lf 9224227823600260169882) (lf 140202833862871) (lf 3457285)) (node (lf 8265006124671624741008) (lf 6778626117) (lf 61029942616103) (lf 3375425))) (node (node (node (lf 95118293049477) (lf 3187075) (lf 95118293049477) (lf 95118293049477)) (lf 10994520702001000833058) (lf 1744981) (lf 139654017630382)) (node (node (lf 118207768879251) (lf 117661971955796) (lf 118207768879251) (lf 118207768879251)) (lf 11289668611578869858322) (lf 14832853203) (lf 8389615709)) (node (lf 4228128799) (lf 35738356211743) (lf 106389051217826615441096736) (lf 3195157)) (node (lf 55528357404707) (lf 6912925767) (lf 1071984270166769830) (lf 3539273))) (node (node (node (lf 10805715081) (lf 92369177608216) (lf 10805715081) (lf 10805715081)) (lf 130303739076749) (lf 990910679573217428) (lf 1007699)) (node (node (lf 10330320810210796666888) (lf 139653412798566) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 105015777091735) (lf 53332555702301) (lf 14093884496544902398014)) (node (lf 14966841503) (lf 106115691372703) (lf 9445746397715736690848) (lf 3178785)) (node (lf 30239321546787) (lf 12101532535098593280008) (lf 15638241449) (lf 3424599))))) (node (node (node (node (node (lf 1204357) (lf 3211615) (lf 1204357) (lf 1204357)) (lf 56628540137507) (lf 15705260236) (lf 109412288176133265261609002)) (node (node (lf 14027202705) (lf 138548666662936) (lf 14027202705) (lf 14027202705)) (lf 1062946280693858444) (lf 52232641470535) (lf 13651140118577370775602)) (node (lf 88520954929301) (lf 855785096552530086) (lf 139103322218715) (lf 141304358985951)) (node (lf 18143888220177) (lf 105015911309471) (lf 6778806307) (lf 3227943))) (node (node (node (lf 13221601413) (lf 3359079) (lf 13221601413) (lf 13221601413)) (lf 1035927981531652258) (lf 14832738445) (lf 8389500973)) (node (node (lf 15944596496389) (lf 102266124582956) (lf 15944596496389) (lf 15944596496389)) (lf 16040583343) (lf 999917878962077846) (lf 15638143161)) (node (lf 10404368998033204142098) (lf 1531963) (lf 1826911) (lf 1157564759124213952)) (node (lf 88521223381137) (lf 141300197744817) (lf 13134550210374361710628) (lf 3473719))) (node (node (node (lf 92919001325701) (lf 3457393) (lf 92919001325701) (lf 92919001325701)) (lf 128105521225897) (lf 6107603027) (lf 8523735087)) (node (node (lf 17044108140563) (lf 125356540198966) (lf 17044108140563) (lf 17044108140563)) (lf 106114751766673) (lf 15101272279) (lf 17114833147)) (node (lf 121506840682651) (lf 8389091357) (lf 1008928926708973726) (lf 3178765)) (node (lf 6644097059) (lf 55531042021381) (lf 108203214782563847118798918) (lf 3522881))) (node (node (node (lf 1433745) (lf 3441021) (lf 1433745) (lf 1433745)) (lf 102816082649251) (lf 51132995510293) (lf 1657385143260479568)) (node (node (lf 118209782210711) (lf 123159664394326) (lf 118209782210711) (lf 118209782210711)) (lf 12550824083) (lf 14698569883) (lf 140754468946156)) (node (lf 6375596055) (lf 69823216705591) (lf 123710025212121) (lf 3326231)) (node (lf 10773348923201055662084) (lf 7047012421) (lf 57731273498665) (lf 3293515)))) (node (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (lf 96218610196643) (lf 7315529805) (lf 16846282987)) (node (node (lf 3422740499) (lf 123155772080156) (lf 3422740499) (lf 3422740499)) (lf 7449485359) (lf 103367511405016791359471638) (lf 1859795)) (node (lf 119307817394327) (lf 855784546461073558) (lf 139103053766813) (lf 1153061709118554302)) (node (lf 35736342700049) (lf 140200551833775) (lf 15772459235) (lf 3408169))) (node (node (node (lf 7231862348606289805445) (lf 3506535) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26940786647049) (lf 6510223437) (lf 139104127639725)) (node (node (lf 10182981046450943836164) (lf 1523770) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 4362477615) (lf 5973401685) (lf 15571026104)) (node (lf 120409073885339) (lf 138001528610971) (lf 53332690001951) (lf 3252619)) (node (lf 123705863938193) (lf 1153027620231119024) (lf 130307766132901) (lf 3391803))) (node (node (node (lf 92369178402948) (lf 3359091) (lf 92369178402948) (lf 92369178402948)) (lf 8560081976655523119240) (lf 14430150867) (lf 140203773485287)) (node (node (lf 47830836387863) (lf 116561118134336) (lf 47830836387863) (lf 47830836387863)) (lf 864788446912512144) (lf 14564368537) (lf 17114816747)) (node (lf 8117288054694580748428) (lf 8388976669) (lf 1843297) (lf 3260687)) (node (lf 11476983971) (lf 125907840311429) (lf 131407277777095) (lf 3227975))) (node (node (node (lf 2214731785) (lf 3359103) (lf 2214731785) (lf 2214731785)) (lf 1053944579064422562) (lf 12544200348022960848916) (lf 1657385142991847472)) (node (node (lf 963870386419851410) (lf 139652339056726) (lf 963870386419851410) (lf 963870386419851410)) (lf 11437260579116744491030) (lf 68725987057755) (lf 2089087)) (node (lf 12819112095) (lf 69823216672799) (lf 141302345490593) (lf 3473689)) (node (lf 95119098552453) (lf 7046995977) (lf 860261) (lf 3391829)))) (node (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (lf 127005338443943) (lf 100344827939109294114897932) (lf 7315742821)) (node (node (lf 10403111059) (lf 105564391079976) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 122610110881991) (lf 8523800679)) (node (lf 6789122479188201341064) (lf 101717107875993) (lf 139103322218701) (lf 17249067261)) (node (lf 87046200935750735069642768) (lf 9371810785588483047582) (lf 15772442787) (lf 3522857))) (node (node (node (lf 1677795333) (lf 3441003) (lf 1677795333) (lf 1677795333)) (lf 10920940892388331913224) (lf 6510223377) (lf 139104127393965)) (node (node (lf 86321931657349) (lf 1835104) (lf 86321931657349) (lf 86321931657349)) (lf 4362477609) (lf 5973401625) (lf 8523849851)) (node (lf 1286173) (lf 1126004372998078618) (lf 12913288357382577635358) (lf 3326211)) (node (lf 123708011454617) (lf 1153027619828400288) (lf 1062975421309026468) (lf 3326269))) (node (node (node (lf 86321394720901) (lf 3539315) (lf 86321394720901) (lf 86321394720901)) (lf 1400875) (lf 14430134419) (lf 139654017663206)) (node (node (lf 10256777031044749778962) (lf 126456722931776) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3691405331) (lf 6376104027) (lf 16846119099)) (node (lf 990879889489035404) (lf 35738356244535) (lf 53332690018337) (lf 3490065)) (node (lf 8338730055520019054755) (lf 125358017388676) (lf 1071984270166999238) (lf 3424585))) (node (node (node (lf 5436219409) (lf 3473791) (lf 5436219409) (lf 5436219409)) (lf 130303739125925) (lf 121510599237829) (lf 974931)) (node (node (lf 18143619768329) (lf 126459138850916) (lf 18143619768329) (lf 18143619768329)) (lf 11437512784544503480342) (lf 68725987057749) (lf 69826438225983)) (node (lf 14966579355) (lf 106115691405471) (lf 8302034753247350751392) (lf 3244315)) (node (lf 1026915284316102818) (lf 12101532530699875680264) (lf 15638257893) (lf 3539285)))) (node (node (node (node (lf 9463472261) (lf 3424613) (lf 9463472261) (lf 9463472261)) (lf 127005875364007) (lf 14832738501) (lf 8389501029)) (node (node (lf 7748434236364146507923) (lf 126455112319016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226795) (lf 122609976631447) (lf 7986798647)) (node (lf 7969822190145161576584) (lf 12953526441) (lf 121510330736797) (lf 17249050849)) (node (lf 123705863954589) (lf 4362477601) (lf 59930430971941) (lf 3277107))) (node (node (node (lf 2751602697) (lf 3309935) (lf 2751602697) (lf 2751602697)) (lf 128105521160359) (lf 15034097868) (lf 7449960551)) (node (node (lf 702645114753925252) (lf 2080894) (lf 702645114753925252) (lf 702645114753925252)) (lf 106114751783085) (lf 6510288921) (lf 8523833451)) (node (lf 6241361941) (lf 4362559533) (lf 123710025162911) (lf 3482023)) (node (lf 1335331) (lf 6778691653) (lf 57731273252903) (lf 3408193))) (node (node (node (lf 112711552966797) (lf 3219847) (lf 112711552966797) (lf 112711552966797)) (lf 10994736874783114616866) (lf 51132995624981) (lf 7449976913)) (node (node (lf 100615985504407) (lf 123159530176596) (lf 100615985504407) (lf 100615985504407)) (lf 12550856883) (lf 16846135515) (lf 8389501021)) (node (lf 6375612447) (lf 69823350956087) (lf 12986944728738600517664) (lf 3227925)) (node (lf 55528357437477) (lf 179227241136199) (lf 1071983720075411622) (lf 3162443))) (node (node (node (lf 11879456905) (lf 1245208) (lf 11879456905) (lf 11879456905)) (lf 792728653582860428) (lf 972894631594852500) (lf 1007667)) (node (node (lf 10330573015638421454868) (lf 139654889193596) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 105015642841255) (lf 68725987057693) (lf 14093884496544365527102)) (node (lf 1318945) (lf 140200686117047) (lf 9445746396616225063072) (lf 3195173)) (node (lf 56627600613411) (lf 181426532859980) (lf 128108541542568) (lf 3473751))))) (node (node (node (node (node (lf 1335429) (lf 3277151) (lf 1335429) (lf 1335429)) (lf 56628540203047) (lf 1679437) (lf 16040960235)) (node (node (lf 7674638256168252833928) (lf 139648178307096) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1433647) (lf 52232641372183) (lf 2056419)) (node (lf 101715094462613) (lf 855785096552530070) (lf 123709890977949) (lf 141304358887615)) (node (lf 35736342732825) (lf 140200551866551) (lf 7181492323) (lf 3309863))) (node (node (node (lf 11074183301) (lf 3408231) (lf 11074183301) (lf 11074183301)) (lf 1384489) (lf 15906480269) (lf 68726792429645)) (node (node (lf 46731190542357) (lf 116559775957036) (lf 46731190542357) (lf 46731190542357)) (lf 8781505959783715651750) (lf 999917328870719638) (lf 17181769944)) (node (lf 10404369013426366930962) (lf 94905178124557991190806554) (lf 53332690034775) (lf 3187075)) (node (lf 106113677893785) (lf 141300197744801) (lf 13134568226422339960868) (lf 3506487))) (node (node (node (lf 92919001391241) (lf 3482023) (lf 92919001391241) (lf 92919001391241)) (lf 128105521160329) (lf 5704933395) (lf 69826438324327)) (node (node (lf 30238247673875) (lf 126456051843126) (lf 30238247673875) (lf 30238247673875)) (lf 106114751733905) (lf 123709622509721) (lf 16980599019)) (node (lf 121506572230805) (lf 4362444829) (lf 1144037465621479582) (lf 3162383)) (node (lf 11208532131) (lf 11953940565911115702276) (lf 108203214782563847118798886) (lf 3547567))) (node (node (node (lf 1433759) (lf 3473789) (lf 1433759) (lf 1433759)) (lf 129205167022243) (lf 12544200349672429731908) (lf 1657385143260479536)) (node (node (lf 819742003801809042) (lf 125358687682646) (lf 819742003801809042) (lf 819742003801809042)) (lf 1499191) (lf 9224371956933029675162) (lf 140754468946140)) (node (lf 86441664369572614550798358) (lf 69823216705583) (lf 123710025212113) (lf 3375385)) (node (lf 95119098552483) (lf 4765294601) (lf 860263) (lf 3342667)))) (node (node (node (node (lf 1409359877) (lf 3440993) (lf 1409359877) (lf 1409359877)) (lf 100616656707747) (lf 6241755205) (lf 16040943787)) (node (node (lf 82814444134824463330082835) (lf 139648446742556) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449468967) (lf 103367511432038939215052822) (lf 1859763)) (node (lf 119307280507017) (lf 106115288719529) (lf 123709890928845) (lf 1153061709118423230)) (node (lf 53328528744465) (lf 140200551833759) (lf 15369789603) (lf 3424553))) (node (node (node (lf 1122313) (lf 3539303) (lf 1122313) (lf 1122313)) (lf 10920940892388331929636) (lf 663629) (lf 139104127590605)) (node (node (lf 86321931657363) (lf 1572928) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605737) (lf 48934106603545) (lf 140753059381432)) (node (lf 120409073868947) (lf 102816351084699) (lf 69825498701855) (lf 3260675)) (node (lf 123708011454621) (lf 1153027620231119008) (lf 1062977070778040516) (lf 3506491))) (node (node (node (lf 1155085) (lf 3391859) (lf 1155085) (lf 1155085)) (lf 8560118005452542083208) (lf 14698586323) (lf 131407411994799)) (node (node (lf 47832447000599) (lf 117660629778496) (lf 47832447000599) (lf 47832447000599)) (lf 1466419) (lf 15101272217) (lf 17114816731)) (node (lf 990879889489084564) (lf 1423172670513840156) (lf 53332690051161) (lf 3293455)) (node (lf 12013854883) (lf 125908377182341) (lf 131407277777063) (lf 3342663))) (node (node (node (lf 5435957257) (lf 3383707) (lf 5435957257) (lf 5435957257)) (lf 1417261) (lf 12544200349672429617172) (lf 1657384043480219696)) (node (node (lf 1253401) (lf 125359358771296) (lf 1253401) (lf 1253401)) (lf 11437512784544503578662) (lf 68725718605909) (lf 69827243663455)) (node (lf 14966595743) (lf 96114251522628260181950494) (lf 141302345474265) (lf 3490073)) (node (lf 125905692598437) (lf 5973352457) (lf 7047258153) (lf 3424597)))) (node (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (lf 127005875314855) (lf 14027432133) (lf 8389501035)) (node (node (lf 12013723795) (lf 117659019165736) (lf 12013723795) (lf 12013723795)) (lf 12819243183) (lf 122610110881943) (lf 8523800663)) (node (lf 7969714099905612644488) (lf 12416639145) (lf 123709890863261) (lf 141304359002305)) (node (lf 87046201075363972919820304) (lf 1581121) (lf 1876069) (lf 3195179))) (node (node (node (lf 2751537157) (lf 3457387) (lf 2751537157) (lf 2751537157)) (lf 92919941079177) (lf 663569) (lf 1135037413930598604)) (node (node (lf 117108525703317) (lf 1867876) (lf 117108525703317) (lf 117108525703317)) (lf 3288670225) (lf 6510288981) (lf 8389615723)) (node (lf 18143888236565) (lf 1126004372998013082) (lf 123710025195735) (lf 3350935)) (node (lf 123708011454609) (lf 1613893) (lf 1062977070777794724) (lf 3277119))) (node (node (node (lf 95118293082253) (lf 3252619) (lf 95118293082253) (lf 95118293082253)) (lf 58827831877675) (lf 14698569875) (lf 131407344877742)) (node (node (lf 10256777044239291965458) (lf 138551351017536) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 3959840803) (lf 104576584825608357357961242) (lf 2072701)) (node (lf 1302559) (lf 69823350956091) (lf 53332689952801) (lf 3522833)) (node (lf 1351717) (lf 125358554259588) (lf 1071984270166999206) (lf 3457353))) (node (node (node (lf 82209907429036952849055752) (lf 3506559) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 130303739125901) (lf 119311307415701) (lf 974899)) (node (node (lf 18143619751945) (lf 139653278580836) (lf 18143619751945) (lf 18143619751945)) (lf 93696104730988573316399126) (lf 53332555767837) (lf 14093884496544902529118)) (node (lf 12819095703) (lf 140200686117051) (lf 9445746397716005191840) (lf 3440927)) (node (lf 1026915284316102788) (lf 12101532535097922191368) (lf 128108608659625) (lf 3359063)))) (node (node (node (node (lf 10000343173) (lf 3457381) (lf 10000343173) (lf 10000343173)) (lf 819750800968704162) (lf 15906480325) (lf 7315693645)) (node (node (lf 1220629) (lf 138549740404776) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 999917878962176198) (lf 7986667575)) (node (lf 7969822190145161560200) (lf 12953526425) (lf 139103053717661) (lf 17249050817)) (node (lf 106113677910169) (lf 1441187619047604256) (lf 59930162274341) (lf 3359031))) (node (node (node (lf 2751668233) (lf 3375473) (lf 2751668233) (lf 2751668233)) (lf 128104984289445) (lf 14027423888) (lf 8523735147)) (node (node (lf 954846693886673028) (lf 105565330604086) (lf 954846693886673028) (lf 954846693886673028)) (lf 106114751783081) (lf 123709622509781) (lf 8523833435)) (node (lf 6241361933) (lf 4362559517) (lf 140202833862815) (lf 3514795)) (node (lf 2617548835) (lf 5704818693) (lf 61029808365639) (lf 3440961))) (node (node (node (lf 918828891648401540) (lf 3375485) (lf 918828891648401540) (lf 918828891648401540)) (lf 102816082665643) (lf 46734814781461) (lf 7449976881)) (node (node (lf 118208171548823) (lf 125358553464916) (lf 118208171548823) (lf 118208171548823)) (lf 12282388643) (lf 14832853147) (lf 1711436586065690716)) (node (lf 2080595991) (lf 69823350956079) (lf 12986944728738600452128) (lf 3277077)) (node (lf 55528088969221) (lf 1753287) (lf 1908841) (lf 3195211))) (node (node (node (lf 14026940553) (lf 105563317338136) (lf 14026940553) (lf 14026940553)) (lf 1062946280693907620) (lf 990909030104334484) (lf 811091)) (node (lf 10330573011789929414664) (lf 100617327796375) (lf 68725718556749) (lf 14093884494345342271550)) (node (lf 35736342749209) (lf 140200686117039) (lf 1859683) (lf 3227941)) (node (lf 30239724216359) (lf 1794253) (lf 1925227) (lf 3490135))))) (node (node (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (lf 10847144907794660253730) (lf 5436448837) (lf 15906726115)) (node (node (lf 1204243) (lf 1277980) (lf 1204243) (lf 1204243)) (lf 3288719399) (lf 103367511432038939215151174) (lf 2056403)) (node (lf 119307280507029) (lf 828762948696850582) (lf 139103053766869) (lf 141304358756543)) (node (lf 53328528777241) (lf 140200551866543) (lf 6913024035) (lf 3326247))) (node (node (node (lf 13221666949) (lf 3424615) (lf 13221666949) (lf 13221666949)) (lf 26940786663461) (lf 8707854109071898083468) (lf 139104127639781)) (node (node (lf 46730922074117) (lf 123156845821996) (lf 46730922074117) (lf 46730922074117)) (lf 1450033) (lf 1777753) (lf 17181769912)) (node (lf 102815008792731) (lf 105015911276699) (lf 69825498701915) (lf 3195139)) (node (lf 123705863938201) (lf 141300197695649) (lf 128108474425541) (lf 3522871))) (node (node (node (lf 83572548509828) (lf 3506545) (lf 83572548509828) (lf 83572548509828)) (lf 6789194545579406164104) (lf 6107619411) (lf 69826438291503)) (node (node (lf 47830433718291) (lf 139650191573046) (lf 47830433718291) (lf 47830433718291)) (lf 797232803100295312) (lf 14564384921) (lf 16980599003)) (node (lf 121506572230797) (lf 8389140525) (lf 1144037465621446814) (lf 3211535)) (node (lf 11476967587) (lf 125908377247941) (lf 108203214755541699262988326) (lf 3227973))) (node (node (node (lf 11678236816) (lf 3506557) (lf 11678236816) (lf 11678236816)) (lf 1053937981860438178) (lf 12544200349672429731860) (lf 13577299093589848621104)) (node (node (lf 963857191877664914) (lf 126458199326806) (lf 963857191877664914) (lf 963857191877664914)) (lf 34638307680295) (lf 1810525) (lf 139105000063196)) (node (lf 10805829787) (lf 69823216705567) (lf 141302345490653) (lf 3408153)) (node (lf 125905424130211) (lf 5973270537) (lf 7047274537) (lf 3391821)))) (node (node (node (node (lf 2483101701) (lf 3473761) (lf 2483101701) (lf 2483101701)) (lf 127004935774371) (lf 7315497029) (lf 9224444023324234498218)) (node (node (lf 10134659219) (lf 1376296) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 122610110882003) (lf 1728691)) (node (lf 88520954912905) (lf 106115288719513) (lf 139103322218709) (lf 1153061708313116862)) (node (lf 53330676293657) (lf 7084410014100092207262) (lf 15772475619) (lf 3457321))) (node (node (node (lf 22541129293829) (lf 3359083) (lf 22541129293829) (lf 22541129293829)) (lf 10920940888539839889416) (lf 6510223437) (lf 139104127590573)) (node (node (lf 117108257235091) (lf 1736788) (lf 117108257235091) (lf 117108257235091)) (lf 3288703017) (lf 6510288983) (lf 140753059381432)) (node (lf 981871590655615122) (lf 855786745484361882) (lf 69825364451415) (lf 3285391)) (node (lf 106113677861009) (lf 1153027620231053472) (lf 1062977070778040484) (lf 3195197))) (node (node (node (lf 15944059559941) (lf 3424627) (lf 15944059559941) (lf 15944059559941)) (lf 8560118009301034123400) (lf 14295916691) (lf 140203773485231)) (node (node (lf 47832446984211) (lf 123158187999296) (lf 47832446984211) (lf 47832446984211)) (lf 3959873587) (lf 1008925627905638552) (lf 17114816699)) (node (lf 990879889489084556) (lf 1423205655862673436) (lf 53332690051153) (lf 3326223)) (node (lf 15235080355) (lf 125358554316997) (lf 128108608413863) (lf 3375433))) (node (node (node (lf 3288604689) (lf 3408255) (lf 3288604689) (lf 3288604689)) (lf 3288703013) (lf 121510599237843) (lf 1007735)) (node (node (lf 18143619768341) (lf 126458870415456) (lf 18143619768341) (lf 18143619768341)) (lf 11437512784544503578646) (lf 68725718605853) (lf 69826975227967)) (node (lf 10671579287) (lf 106115691405495) (lf 141302345441441) (lf 3522841)) (node (lf 125905424130181) (lf 12101532535098593296452) (lf 7047258153) (lf 3473749)))) (node (node (node (node (lf 4630814725) (lf 3375461) (lf 4630814725) (lf 4630814725)) (lf 127005338427555) (lf 14832771277) (lf 7315742765)) (node (node (lf 14161207443) (lf 123156577386536) (lf 14161207443) (lf 14161207443)) (lf 16040468655) (lf 119311441649815) (lf 8523800631)) (node (lf 7969822190145161576596) (lf 12416639129) (lf 139103322218653) (lf 17249067233)) (node (lf 88521357631641) (lf 4362592305) (lf 59930162520101) (lf 3260715))) (node (node (node (lf 22541666230281) (lf 3211631) (lf 22541666230281) (lf 22541666230281)) (lf 128104447402149) (lf 6510223377) (lf 1067481769849749676)) (node (node (lf 117108257235077) (lf 1884262) (lf 117108257235077) (lf 117108257235077)) (lf 4362477585) (lf 53332287332377) (lf 8389615707)) (node (lf 2214830101) (lf 1126002723126591642) (lf 140202833862875) (lf 3449251)) (node (lf 8265006124671624773776) (lf 5704884293) (lf 1892455) (lf 3350935))) (node (node (node (lf 112711552868493) (lf 3449251) (lf 112711552868493) (lf 112711552868493)) (lf 58827831861283) (lf 981902380739747986) (lf 139654017663150)) (node (node (lf 100615582834835) (lf 139650862661696) (lf 100615582834835) (lf 100615582834835)) (lf 3959840787) (lf 14967087323) (lf 8389615725)) (node (lf 2214846487) (lf 35738356211759) (lf 12986944728738600517712) (lf 3522835)) (node (lf 55528088969251) (lf 1630279) (lf 1044962122311188646) (lf 3490121))) (node (node (node (lf 10805715085) (lf 3539327) (lf 10805715085) (lf 10805715085)) (lf 130304007577765) (lf 990910679573217476) (lf 1007715)) (node (node (lf 48930482233353) (lf 138553901154406) (lf 48930482233353) (lf 48930482233353)) (lf 105015777091751) (lf 68725987057741) (lf 14093884496544902529086)) (node (lf 14966579351) (lf 106115691372719) (lf 9445746397716005126304) (lf 3522847)) (node (lf 1368103) (lf 12101532535098593296392) (lf 15638257833) (lf 3408215)))) (node (node (node (node (lf 11074084997) (lf 3506533) (lf 11074084997) (lf 11074084997)) (lf 1035923583082487970) (lf 13758931085) (lf 7315693613)) (node (node (lf 15944596496403) (lf 139649252048936) (lf 15944596496403) (lf 15944596496403)) (lf 12819226791) (lf 999917878962176150) (lf 17248887001)) (node (lf 50029725442067) (lf 12416524441) (lf 139103053652125) (lf 141304224555201)) (node (lf 123705863954585) (lf 106115691389089) (lf 13134568226422340206660) (lf 3408183))) (node (node (node (lf 84122371432581) (lf 3408241) (lf 84122371432581) (lf 84122371432581)) (lf 128105521160357) (lf 1728595) (lf 8523735143)) (node (node (lf 954848892909928580) (lf 117659958689846) (lf 954848892909928580) (lf 954848892909928580)) (lf 106114751766697) (lf 14564384981) (lf 8523833403)) (node (lf 88521223397525) (lf 8389140539) (lf 140202699612375) (lf 3547567)) (node (lf 2885984291) (lf 6778560517) (lf 65428391780423) (lf 3473729))) (node (node (node (lf 148437157003280) (lf 3391869) (lf 148437157003280) (lf 148437157003280)) (lf 102815948431523) (lf 51133264076869) (lf 7449944113)) (node (node (lf 118209782161559) (lf 126458065109076) (lf 118209782161559) (lf 118209782161559)) (lf 12282388627) (lf 16846151899) (lf 141304224653533)) (node (lf 6375596059) (lf 69823350956063) (lf 12986944728738332016672) (lf 3211543)) (node (lf 10773096719422698307588) (lf 1884359) (lf 7047274597) (lf 3244363))) (node (node (node (lf 11879587985) (lf 116558433779736) (lf 11879587985) (lf 11879587985)) (lf 1062946280693907596) (lf 990910679573102740) (lf 811059)) (node (lf 10330573015638421454856) (lf 105015642742935) (lf 68725718556701) (lf 115457101795695841518534718)) (node (lf 53328528793625) (lf 140200686117023) (lf 6913040483) (lf 3309861)) (node (lf 56628003282983) (lf 1925325) (lf 7449976939) (lf 3539287))))))
set_option maxRecDepth 524288 in
private def p1568646 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1192553c44109152a96218866c9547030424f4aa18182148c24f4a9f83de16ba54ec1e504be09ea54dc25f03a52a662238525090d2a5e35986f8952b01540d181528f8f21543e34a93819a03f23f5c861076a1fac2324a918b221a42547c5e507b20fbc24387f50f9d1fe62ad87378e6e1fe2503c6870dca1b8c26c8a0693330c344cc4a8d8942128c2288544951723ac34e88c6951329b43ce80fe8fcb1f941fd4a878e461aa2506c57f0bc6283452685a0930b0c6c4c24a858a3a11e2541c43307ed26561838305053e2652540c6d103e929fe406856094fb110425583bb08d2266c2cf4a7b8b0a161c4874a7989e6119a53bc67908cd1ca602f87490e8a215442c87290ef2000404f819494eb0324062891894970eec5254a7388620fe2538c72114df130c3544a6d819a1a741774a6b87b2171a534c2c30576019a125c24b0b3d299e0c38560903b1b74125c24b10391dbe25d8a548ed3215c3b4473f8e7e1dba3a3c74700bd29961ec8a638afe170a530c31d12451e3e18f89228e831d0434e80cd12151cee02d828085231cec3c74269852209a252fc2150605297620c84170dd11e3642b878c945b02945164a5b81820d44182476d92ba158239ec1f70eda08c439e8790923708cc1ce891b0f192966218818f07f20e7452bc91b0fa52956218856094a7038418347df8fbe0fea4c4c989146d2946159803d04660404527c78f108a1daa49bc9370fd5293640c878a949715fc2cf4a498d8a1b0c3428a24948f037c2504a45877617ac2d24a43896e063c07d4a41877628fe2d1867d08d128f627a8a37896a28da51dc6c3117528e61dd898c946f0eec2364a3581be0c12519c31d1463131c3544a2d830e28b2517c4b9145b00f40804a2b862e13343544a298e3a1ba2513c313060928962eb85d30542195a511c351054e0ea2084c109048d288631986e88fc30834181472f87f61cbc3f04a1f80b60a0a50ec1fd06c20bb250dc8130ed9286648d8768942f131c4bf4a1593fa07bc12685af0b62107401083d0942717c421883f69423037c1834a0f8d36080417647f187560ecc1bf87f0941b178c100822c941717cc2ea4a09840217a411747f590da1fd20fac2db06de0cca0f9c1f3000a07d2503c4210c12100a502c0910f6b1374097436d80be0db43a588390f69280e2fc81ef049928060b689ff80fe019a4fec1ef079a16c24fdc53508a212724fcc0db00cd27de30586908fb702dc23d47258e4a1f6c1fd49f58c7e14a437d49f3856e10dc33649f18c0a195c151829d0661180634b835b0c7e179c48145ff8bfe18042cf49ef82e613842a246fd8882122237dc6fd0cde1bea4f6c6750cf61be24f5c2a1052e093a4f4c8630fdb215c3f649e78d2e0d8c17749e58c2209fa4f1c9d900ce278609383830665276612e89d8933f0c744cf49df8c7e198a4b1c71512c52776094898293b7263c33647dd8fba0fea4ecc3810661275e29e870c93ab1c4c37249d3870e0e2403349d18a721c324e7c687093d273612f8336939702d44e4c51d089611e24e3c76307f61cd639a87e486e70dc41b949c58a521be24d7c333066e05ac4d749c38572019a4e0c385060926fe3458478937b1b14363840293771c541d689b986fa0dfc03349b7849e071412849b589e615824bac71d0d4d208e4ba882293670dbc18249b18422019a4d7c29b00cd26b60f3824c935716242d649a9871a0c124d3c41d08361b82357c4cd0d5d269636186e093471b4c19c424b908a2192105c1e50572082c12549a1841a0b74183499f8e3a1aa24cec37b0e150dce1b980669337207442287ee933308441bb83088603083416e8300932f0a544cac16b00cd264e15e8066932319b42d2898f907e206643088188e6f1cdc406498d888211a24c5c1ed04951dc642d8770931315844acc9590fd5261e31786e28f2b216c3ca46af8e361aba4c2c71d0d5d260e227809a9037215c40d479790721e5a4c0c8ad0e3a22e24bfc5f30d4925f637a897b90d620224bcc91d0f1125de25f86a892eb21b441e497386c61be23cec79d10da1d924b8c6410c7625be02f83fb0e8e216c3ee496d86060c1c0ba80e692d70ed423d49698d1611c42d849678a2211e24b2c51d0dc9258e36186e292c3143c23c495f8be61a9a4aec7c11023204c408495b89961aaa42fc85f12b321844054957889612824aac927107d254e435883c904f215c41347a78e7e1e9a4a8c5f90b5d253e27a81890ab521ae436886a929b209c42b887092971b243484949904617124a3c16f012603924a2c8710f43215c3d0494390e2250642b87f8927f1134348493d8c221b8a49dc2010b8924e6225849c926f21843b34935815e113c23c484b90961a0a499c69b0b8a19fc178493180aa0a0a497c7cd0e9f017c39a874e925b0154033492b89f6156a494c1cb04451fc60d4806684d71cf43f841c7850609fc0e3826a924f218442f4925862e248e26586a888ab1154348492190da208a48fc7b9123b21b43ce491b90ae1ef248cc00100be1c9c42d8746922f0004395c72b0e512456422881c8f871cfc3e1491390c21faa488c06100c60e3a487c00107f61ca442a87de921b143c370490b8f3a0bba484c32904fd241e0d5819b00cd24160d683ae920708042e2867f05d9240610286410b8923fe068852b06b223f6244868105dd) (q (ReplayFast.packedGroup 6 0x2ed61b183249767110c2324bb182fe032407f4baf86f60c125d6c4fd0c421b725c8c58317212eae2288690975300e40804ba785da2c0c1774ba58062077411941bd846606f41184ba3814211a25d0c6650c72183a5cfc5230df12e76214857297370a9c1d74b998c662e5e3158402972b0d44385474d972629d43a3852d02fe1d325c9c36b06d21d1a5c8c1d70b412e3e01b818b02012cde3368b37086e1d1a5c6c22d001e08c25c5c4e90ab51026204840708d92e2621784f10aad1036233840d08d12e1e0ac815b0df106563a2819496e71afc2968b72966f19b4332842f166d2e1635f83650c861bda5c1c6390ba92e0643987d50b851de60fb877896ff0d545a14b7d8c7e1a4c37a4b7b8abe198437d4b798c2616042d04b77888613a42334b758c7a184c3324b7386ce1be25b8c8110f212dbe032806105952db64a9866496d70c441d983ad06f229a25b4c3110d4d2d9e25c8a40969f2d3c2504ab386a207dc5594b6586ba0d7c3984b6390321f4258bcb1711552d863168b5f8c4e100a5aec61d0cd92d6e35f835513892d66302865496af0c0c183817516ab023c073488b831e06144454b17961a2c5a58ac2b3031e2c525a9c7f50ec928be218866b10922104423873f145d2d464c78664969f038c2a2849c969b20444234b4b896e029427a846696930a7c10f4b478d7e27125a2c5890be616ba5a1c6bf16652d0637a8b3f9286121a4c8c2af0c3e10c44c84b3d852e195259dc3bb0b452ce627484f10fc92cde31e87c4966b16243cd87e30cda19ac30886390b5a174c1da83d707dd271634a89c496671a4c31f86f696630f742eb4b2f8fa62102520c5ef14812cb6293852d12dd2ca601e8b28965700c41174b298be208ca593c44508cd2c963c987d8961328a458486e496471a5c0fe864305da251437b4b218c3e291252cc03d056617c452c4b1f8f361daa58ec3bd07f12c6e217896e95cb17bc572425b80021e6412d4b1991562c5e19d88a0962b0e743de87c10ed228be3e98811096e00f42f88431145e0fe42318560962721ac37b4a7f830e13d425b8a7f14592c464558b0f867a221a586c6e516171ba4584c6c50d8e18cc2014b0787ae2c1601e84bb14252c0e0fe81f914e92c061de846c95ff00f407e4a7f88621da453f4afd855e19b257dc78d108124be49783da95f30ac43364af78be616242d885af083a0f42163c061058d2bd60ed823295e71a5c1764af18c96174a573c16f012603aa4e1c05504f5260e343847890db0aac30a896e90c3192c2c7860e90b715ec383857290af0b044e1485585b6079410683070606036c1c08067008a0b041234853879a00a431a828290a3097c56e8402909f1b4c272484d8b161a423fec2e30ff9211609586d303e9210e41c842304fe107c23e48398842107423e4835824e0e0c197483385b60e14418c6cf066120be020808485770aec161881290530b8c4c1481386e6019c093832e825b1374369812d100f0b8419b48018d0e11ea096c6d3001204b41718336825b04b400447fd85c200223eec69d15cd1ede1518af08e671edc39947b38f6e1eca3b1c7b70ec50fee40383fa80bf201c02f4001900e0002396c8390e591e0e42a87828efb21543be475b90aa1d6a3e5c8550f951f1642d87dc8e4f216c39347af90b61eba3acc85b0eb105963e28164811b1f1404640758f8a01d23c9c7c50f251dd642b87748fa7215c3e9475790c21d5a3a8c8610ea1104e43084128f5721843d5473990261ce23f3c8130ff91f5e40987d68ea721143a94749908a1d2200cc84500311f8e42288428fab2114414479b908a1f523aac86d0ea91a0e42886828eef214c3414775909e1a0a3abc84d0d05180e41986028eab20bc3014753906a180a3a8c8310c05135640084d488271f9c20943fb8fc60fea16cc79b05b105963bb81648e9b1dd40b2408d8eae023203ac75500e91d263a880748e731d4c03a405f8e9a017a398c74900bd006639c801880031cc4000472d8e5a0002399c73300012bc638286050cad0f8625783e095770c4c55d4a8f8d322a3a528c5f114a1278e16d89e291ff1a7447f4a2d896a28b2573c4ad15cd2bbe16d830492031a6c48049d985b627624f3c2cf13cd24a614c8928940b05145024aed8c7e2bae2bf85c495d314e42ba4ae7888203342444335866a017a393c72700012b961dd83f495c7080411747878cc619b431e82b512dd1cd61fd87350f0d1ea643687a8932f01fc4cb4ae188320212425c86d10952b7e12f833095bb1b44198472b82460004395877295b70ca413d4ad98a46127256bc0e306092b56344870c89b7136c26b870c88471084211827e955b2ab438682110d120c0a569c0df09452b4616d86d104c20cc2567c5310a5e25ba22ec45d08c9216629185568e8b1d1402f43e18aae0f8424347798c72176a3a2c74510b21de2566c1ed0b692b2e325870a921721b44854ac98c7219aa3bdc2010c7e17223a5c85b0ef50cd641c874a865f0cd4344832e958f136c26e8332958b01540a44ac386ea0eba4a4c86d1291117633e845d0b452b0606c849e957f18442da4abd8882119a55dc3050606036c4d84ab984220c0a55bc6390ded2ad626c84d709392ace060830895630de41bb8066955f0b144c94aad8e1e1c34344860b0606085432a4aab87160e340334aa98cf2) (ReplayFast.packedGroup 6 0x25ec2ad4d0b889612fc6108957193a05dc23c8d0989ae151230cc61903ae243a683c94505e5341634d80cd07b22a9a5b6cb6d0ded340e118897905e5340605080a70e4d2cbe3368b2f07f12ef639f8793177a03fa67fcbff05e133f6599863f16d933ee05a847e99f3249c3c54cf790d62cca67ac4cb19e52d8e2cf8b6307dd33ce2fc86aa99e317dc3554cef834a02d408b4ced89e6155a675c31f19a133a625a8a7899cf244c232422d856608b2672c61b0b4908ae1f9822b0b49338e0bd83a899c31acc36e895513bd337e2f986aa996f18fc65b4cdd8e32248a66dc6dd124e1fda657ccaf0aad3366295852512dd335e3ea87ee97db148c5f64cd58cee167a4d4c68902ee26a256ac16902da2b52652c1a903322ac46524cd3862a33462fc86a6999f0c546314ccd8c721bfa665c4470a5e1a5431f83d9168133261ae835f12dd331e2f386410cd53316321863d12dd330e4358a96998310c42f289de9257061c4954cbf8bee176265ec70505460e425eecbdd07f1315e62b880a978f17e415f81ed04a22f1c2da8021008d32ee30d8431149626d4408881e997300ec21a8cb3165e19aa65bcb33129a172265ac5e507b219046304cb38bca0f641fb43e190220f842324cb181be291c251868f0e0e0c1242fc6dd10be155a657c737090d298e2ef86930c7e298a576c5df15d9299634a863f14c92f061a88bc1046132b654b8943091932ae38c86a895ab2b541824ca985ba08641854ca786222f441bd87190332329653483aa99470f44316841b19431b9c34285ae993f16342d885af0c5a0f4264ec4a1093a05dc04780e499371bec4a98c5899332ccc33b85c2992f198458d86bb0ded10463de880d108221c41ce86fb138a06040c886430c7a1af44b78b37163610442ab4c6d8f4a1e843f3887118d92a3625184a1151a1a3c0bc8ad6992b16241ff862718cf2d1463385ac99271ee41ce4c919012205443587c30df6197c1ce4c858c5e3212647c39d177619a2646c4970bad2f7e1ae864305562f7c37d4b8989e20edc5c4895992b2119263ec6bb18f9322e220848699130fbc2e18c8792421f3a642c1ed1689320e1ae82ab073932065c8825898ff112c23b4c7d8d7a25ba63dc529165a24bc1dc83ee8f5f1d1c3d7834e94270f6c5094c79805a0a9c1234c77890e31d633e85c298e7163c3484c71816e11ec0108118963710dc58d4c6f819a12c45368681091131b62448679138931ae3408673174d31a62eb81c517d1319e01483d098cb06242ae4c638bee1a9a630cc530cd5317e384870b0a460d442af895d07393176291870898b718e462cc4310be219aa586c61f0cc924de49b8a4291472c344514c579226119a62ac18f07393106218866d18822122629c8230b8531461be8654989f170c41588270fce21c4243867917d52f3e25d8431131302940c384f51311264e18d8c4d179e2ac40cc8993075531360d482c50765312e32e85a098931104233848712261fda57fc0cd15fd311e26486a4988b1c6c61f4c438b4a2084620c793165130fe26486a8987b063c159803d086217c4080876b0ed21f8c3de880d0cd60e74379855e96a712245a980fa98771c6c5f34c3988961a420e7c1cf186f0924126807b008d2f861ec8be0923f283c48f839c986b1f9c4154c338e261c2a618c50f0e361b92527c233149e03fa617c7130d51296625d8a58985b1e6c4074c2b85662ca25f6cbed0e1130a60f481f10011309e2c485d6984b1a3c23c4c23867e22aa5ddc7e30f7d23265dd88c8984312fc49c499b877617bc51b899b0b49305e14c8c1695bf0b8456f4c1f85c604a41994c1d873a1f0460dc811183310c42af4c178396099a60ac3110d51304e2618539093a128c343845314de274418a817501c926361dd857f09721a641ec8a7d131a1fa43f789210f36170c32d83ee93670b6c4d94c118b6e17ea607c16901c930363ea87a29817009c1e94c099002106c4c140318062028c0804c078cf61bda187c30f15620c0c182821b13f1301613281d298070b7416f80089803032c063891897ff0b44169872697c31a6c2f48bff0cfe19f45078be1090d2ffe34d82010b8e20b441587a70fce283c340848697fb1b7435a86b70fc92fee25b87f90fb92fe6386868709392f5e21884b9007a186c5eb83bb0cee167c5b183f897ef1bd45fac9530cc5193e327870a97e71a6c10085c50c722e541764bf18ed220325f7c7e30cd92fb631c85c297d71a5429486f497d3175c2e982a104392f9e26186a497cb11a449b80fc97c70eec2f7859f0cfa1192574c71709862ba25f0c7e70f492f7e4a9866a92fb25f42ab40ef895a13cc36e885d10c6219c3fa87ed102203bc45d498d895a26325eec79b0fdd2af62568abc97b712dc21b818d136925c63368665086e10bc4b84bd7896e186c2f6803d07762f5a077c4f308821a542948a79091203bc2ad4b4786c60b3c5a3894514d92f6638c86a697af13cc2188bd58dba0fe43e9886297a70b0c1d94bd186220dec38c83ac979f0c4455883ac979b12dc53c4bcb859e0d8c507894516852f2607882f0978f0b0c4984bc585aa160c3ab42d785ae11143ab45998b32212a50ec2cf14392f0e33e85c6978307dc1814bbf8fbe160c48b4bbd85d208c251fc81912260f0c0ee8a3e97770cfc4564bb9859e283a5dbc3630ded))) (q (ReplayFast.packedGroup 6 0x1b3c4554dcb93da283a54dc2e10b22079454d4af58bde2bd26e1c44b127232740bb82c9000603925c1c1f71705213e095884e9a4700dc6914cb9856a32e20e7c005039d26460ed899090a70f244294d878072361a6aac4b51aa931463668c50987b12ec61e4bd78bd62f5a682c5f71a0925862258960980b164c60244118a521042691c4371a4528be2f88a2e941317a45044bc786362f1a65dc5e5197532e62f88cb8839f07240e749918be22642429c02310a536fe34c8dc29b0f12ec6df4b9f8ce62e7a6aac5eb1b0d328e65183d498a3100462848fd8d3a23f2637c69d18dd240e34d8902996b1a6465a4b89896a2e225a0c695168131d634c8c74858b0c3416249898972262264fc005193d332e35e8cca931b17944c6485586262152428c2e110a1341618a8d54998f0aa46634a658bbe299256ac4ab1a090e361c68ad4949717845254dc9862a33c26b1c6971ac5006e18a801a9193308c4644c0585c230126e3c33f1171337618e8cdc90c31b2c4304af18b1e2bc26e2c1cb043d08b62f3822c8eef29b43d387769413282459283f699af335c2344dc389560f64220857f0bc20eec2d18817103e1fd43eb826b09160fd423480c1005a027408c42238086280c12882930445370667387d09b7f10cc0c683f7163f2c7c07f496b813a25aa6dec261066d26162fc89849b7718ac3714db9886217941f74db7805a2cba50cca1901f536d610085e9181936ce6c688b09b631ef41ce4daf8c561ba26d6c07100de19a263ac7f5124231d42454c27842a309a6d5c3bb08d136a61b782db0605369e273855697eb2fd437d4da58172368e0588008984f17d46134da18d8a189c3714c7b8bd610c425d86b30c361b7442f886310ca219c29687d30fc6204433185610c7a190c0c68c7a9b3f1acc30d84f709d633145fb41f586de1b240fa4c678b12174c51283ff0c0a319a56bcab115ae019a6cec2db04220e041814d9b8172002260dcc1b103d2f765ee84649b3314a460c4bef8c222fba0fac2db03ea32f41824d978a3e1ba24c9c71d132536566108b4f1b270ff426b8d919a62302c23b4d8f87560eb415e81989b1b179431f8c4e947b029451e4b3b8bc215fc59d4d559aaa1aaa6c5c4330322158239bc737091929ae2f0857f14d5180e1dc83bf121d095631d82550c0536261d983ab06fa06626c3c3bb08622f7451b4d858fce207a62ec63918b9039e16f80e698a7314c3314829825220a2164c47b08f2106c1e9424d849209341644d8384220e2c1814d81986a122a6bfc249003e093a3f0c2dd0fc135f6345847c9047208c332497592ea22e26bdc8b71ad222d26b8c8b91abb0d044504cbd81263572540c2150baa0c0c183817519790b1616d836f060a0c0c108820d1ae20afc1628067102605bc54082669af31a4c31f861b0bbe34ac3328351107a0c0c49081f71ac1255630d84f30cca255436e4d778c5e099a6bac1ef04a1315e0c484f518ad34ae359861b1a5535ce35c88aa9197139c37248a591960ac44524d7183320ea26b7c3a9054a06626b6c9270db935ae40487f50df935a630d8d678afe177c2d04c5798ae156a6b2c61b0d661b74349863f10ba24846b04d63859e0d8c17a4d618afe177c2e24d5f831e35426aec16f01cd258625e89609ab70b7410c83068093012408d4d598ad6355e08b801d0235294e2e783de93d713fc55e424d849201ec126401b842a17dc00d89eb06061a3459849eb8bee27ac10a82a3166227de63182151aad27ae10a83dd197d025e16f830305461c1418380971aae27dc32b401b842a006c24bc2df14a5006e2fb86ab1aaa318c10a801b049a093c4f582151aae175c24b830706120b7416d83a3001232f40f580610591355e346858f06061c1432b4d55842a17dc65f85d5092e1a3418347b783de079c004401b8bee1aac63182151aaa125c18383090d1a0b742ea80090f6e1c14151801f0082006c1248ab10cae0b2430682809aab08542fb8cbf0bae1a342c88307060600240ba82a30082019a6a9c6e90dce1a7c524495992b2155a19cc2db0b1217cc2eb8a250ba6086436886050c1a1a445a285ad067202640148008989f0f6434a84af0a52313c33b867d1681059e0b389fe9aa300f425d8100973f10fc33c8b9f09c9353e14d829f03a53536317896297571b345d54d4b94ee1b726a4c4690cfa167a6a3c4310aad2efe2c08bbe9a8b0c6416282bd1562019c6a1c0db0611350606f84c112ad34fe09b813b0ac134f6328837d0e1534ee08e8169023134e614582870b8906660d4819900cd314626b84db18a21c2269bc06d00d6157a5e1cbc3090d34d625f86aa9a670a9c1274d31889612fc23c4c1389861c5c6098d2d1a5f17dc1ef4d2d8e2e1a92500c2c5057a0c6c38c89b9075a2804386870f0d96318c32a4d2b8bbe33f2694c249049e007c0234d278e4206b41d946458c8a25ba692c3df1a1521b615b862110d91ca639480a30329348e0c682b501fe19b43f1876a9a4307f40fc89189a3f2fc407f4d1d8e42311a68dc17701c9303634d80cd09660f6468d848b0d0219f41788c0d0b8d346e34d87ff0ff61e9c3ea82f10cfe171a68cc539093a128c343845301ca05d43864d15831e345268bc57d0b3d345625b84f30ab5341e1008d071665344e0c789c501fe344639f88769a1f1a042454d0d8df2) (q (ReplayFast.packedGroup 6 0x273412f82e1008e13240a286870662082c42a868b0a22270c44b88390a9211ba42ac1e90b560a0241cc51109921c5c1c383850d52241c0a980b506ea0c822a4c2e104be0cc419b81710a9220e44cb82950ae6020c033483984be0b8413f827b038a09e2237c4c90bf634b468e88ad111e0d4445b82b3117622d469588b8874b1acc59940479386225c170825f000a273402380b509960514345868706620cdc105817108de01ec13f827b0c2216ac0ea81c510722b9c42a89d306ea2a540d1851b022a100c01683a510fa233c46688bd1126234c257843107b2282243ec843116a22a44478a0d116d215626582790bf61a94355831d0e4520e6492883306de1c8a03dc171132e0a54033807b022a047417c8ae688df082c12f8a9d10aa0b044e98c08808f00144e6804710a22b7c17089c304be0cbc65e8687024e0514237805b0d9e1ac444b88ad10fa20e445988bb112222761ad88a8912306a43dc886b138a27d44744839860a32a41858315038a0a0430885ab1072027445988f3116e2a94424873f1b6623ea43ec04715be097c1978687028a00144e68851024e11bc456805b054e2a74421c2b3111d11be5348843027e0ebc35083a8808f225c12f820b008e0a9c4cb8295057623c40b88067058211bc14081d503d22244467887d11aa2344449861b0bd63102448c20b04be11bc14081d5008e265c4788171052a019c16082a706a222440d488b291231ef43c6888390f62ca4447446f808e082c4cb88f102e20a5403382c10656097c15d82a706a2270c44b82e1000a273413b85ab08de20cc391889d0bf622c4353889105ee220c0e98c05013a1a2c57fc839080522761708591043209e2441c8b303521ee43de886b0ed223ec4fa889d1abe220a4fac8f7116123ee44f8d5f110923de35989c488df00144e685ab0c22011c105899711e205c414a80670582097c15d82a706a2270c237809d11f623dc45948fb919e23ec46649c3889612fc0a248f783521efc3f1843111ee19b247dc4af086223dc33688490f861cfc44781a910fa2bfc45e41a983520e7247bc5f10bd62262478c25f000a27340a78807112b146c20145ab8c5237d2237c61104be011c15d8295132e0a9c10582e1000a27340a9814909ce146c19581710806019c2c982c10d220c84225846f0d56177445888b3095e10c433688471022158445681a9831e21ea023c20b06a20b8412f8005139a011c2ee81a9009609fc13d86110b5607140e485fb074a100c28d841d11e210640318061010a05ec0cc88f7066e1a4413c813f08960e1423f83dd0bb618e44e188e3112a233421888fa9387129c0bd888f116610c433188490e7e23ec43e88bd019a373a47dc2b3191d23de17086870d9e051423e8393097e1a8c5aa830691e30dcc4e982790656053c0b581b884f31a444f8827891af0f742ed43a58da2181434882798bb6112c1ee420b84be00144e682e100b60154201837313a6164c40386d102e2278c1c98d4f054609e430741a984be00144e682e103ca2a744e1805b0806164c4038d4f0749011e12f8005139a06a40f28a9d1386016c02384030416201c1d2c17100cd06a61a8889704be001402583a5106620d41b7838100ce01544e1827f03aa07140f481c90e461a9425f83dd0bae379c0d48419010a05ec45888d711e223ec6c688f68353097c4e181e903aa015400289cd080610ec403808502f6050c09f81a91162235e44888b711660acc1ce87b90f7621ac40c89f51ad223d2448c8cf11ae363446943a5800a012c44b825f074a0c841cf8890912f00144e686c90a3a2e6437343a58d4e34d41ee80050096097c1d2872313a601544e1827f03aa07140f481c90c22175c4478897117e23944738cad1199225e44b88b6995b0acc5064897915236d443d43a5874a22461b98055010a09fc20c843a90f3225c44a889d1122226c43c852907b203346564df58c62100a6f3c897112a379c44d4df38da21a42621cb33116d302614a8c0891e7310c2f685e711e5310e44c85df1135302615d8392828b097c00289cd05c230240a281e90b1a353c62183c7080618a4403828102e224b2621c58d03d211dc2d9851b0c52100a0a2cc0904be00144e682c9188611dc28d8145100e100a621c25f05c200141e9841d0836107c39d827f0392265c0a7832b0d21302612f8005139a2b7c428832f0d92302428d805b024e02d423b83b5083a0f1c39d827f03aa07941538a69188622e444785f110f637cc3c58c2a9be7206467288b4988721f446a88d1112617bc30d8c42842f07140e582171386204a6f8c4c707b937be38986c31bdb1b8c21086e49bd722ec69688b29bd300ec5414de79b1a227a02ec14d02a201dc02e4af386c62bca4e6c12b0da61ff44e64a3f814e28fa593c0a1164d379615a82a91659196e32d86430ac2155c0c68b2c90630dd44184de386e20cba5a8c63f16a137861dd89909bbf0c7405e4ddd89e611b26edc0590505376637c828f0de9375e0c6803701fd352e48989271a95201e36888069bab097413d4dd38da604ac1994add8c122b72560c4531581374619a876101a9330e66187b89b9f00f407f47458bb2174c3428591133a34f410e41938e8a064a0d4c1a9152a06ac46a888311e20acc62a87bd0f1a30aa57ac1db15ea187c526ca4d148937361a883530e1a) (ReplayFast.packedGroup 6 0x22dc170870510b622d44548201008e22bc0ab81d505021064210822504f62dbc3678331066e0d444cb8153078622cc2798562852b00144e6825f0416215438288ad0566224a0abc705000a273412f820b10aa100c42885930da2055c140827f0c1e07541538295065621f432c8833112722d445b88a90c36283243ec15704be00144e68403100e049c10b8a628657097c00289cd0806201c093820b044320e444741578416097c00289cd0806201c093883910a20d44382885505c2055c110889911260aec41881c904f6227c44d81d506550886105825f000a27342018807024e20e40ab887d10b6088243ec005139a097c105885511e617b40e488d090b7075413d82bb115908860ab88ad000a2734308820b04be21441a88705008e21541708831039208821d2c8c5118e0cae6b486b319ee205a110c8b50442359c2d283bb11bd088640b886b116e0e9445d4157800a2734201820b04be201c0938839111e1c1400289cd0806082c12f8807024e20e442883510b26215417082b302ae0cac0e98d4f044220cc33ac8b7116a34ac45d4145828a22da195c20b04be00144e68403100e049c41c885502ae23cc38283950c2221441a881d5116e0514419887c82af00144e6885106a201ae0ab82e104be1b3c19889d304160f5400289cd0e0a1644195806b04f6074c19b8389008e07dc041807f115e19d42b1c8af0c360acc2f68563116612d4218866d107e244c40c8be28ac71c5c1e181530842100c30287090ac614e4458807b0d3a21ec01e80cd1a050f0e0028007140a0f0a33ac005000e139c279815311660f0e05e84cd10b50bce2f681dd07863392175c2f30cea0baa195c2171151055e1ea81c911221644105825f05c2055c035827784f6074c14982ca82af00144e6825f0416011c38283d5042e0724170806300c20e4c56f88510d62101419580690b2209dc0e981f702ae22a2442c03d09720eec118878b122620646a444d38f8631520abc61b056617b40ab879f0f4624743d089270fc61ee443886dd0cca0e7445d8b750d2e190c37c8b8709a625ba0abc8af02ae1a5c45d41578c3617b417682f311760acc5b6864302ae33143a3874f09da2ffc5fe8cf91719055e0ab816319860e721eac005139a097c105885511690dc6105825f050207141ea432b84f601ae0e281c900d5085e12f82e10b2208640e981c9112200144e6820b10aa22d4035888e8393224444782e104be082c00289cd10aa011c44882bb0392085c2c880070e42349c482831d06e602f40a9814909ce0cac2f8804b010a1a44214843f116a22bc43d803d09720eec5ee41c984be0b84418870503921acc45d41c9842e011c002825f04160aec4e687050daa0dc40a9809d029e0b8413f86110b2207241958691087e22bc45984f30dba218c3f68ce8910310ec042487f8862198a40ec4f3115d0dc62118520842f00144e6825f057622441058855008e085c17088310e0a06b40d2819906e20a9456f88510c721ac420288b3111e09ec0ea827f0c222074440888510fe17b427989550dba2174431886b10362de42a48de50ce21bd240ec8b517ae22ba0e4c005000e054c6ef83a880d7082c023870503aa07240f28005139a097c1ea8277103a184436a82e1000e01ac367833106a20e1c4e989c3133602f40a98907119a22b24cdc1d50346054c04e8a0915d222cc45784f3133528260038a089387108c29084030e2e18144e1406b8bda22b44578843115222ec359869706b629145b688171042206c321863d10d61f0c3c98863152e0e7411986dd175a056c269806b12dd207630882e113ea17b445688af10862914410881b0f262104615866510f618e445e88d687ab011c00289cd04be082c42a81e503920754382827f054e0aec40e88330c3617b445788bb0d662a6c14a82cb01060f5256cc69511610f56457861b000a0f54522840310361b444208ba095370a9c0f281d505c20c0c18b8a4d1105298e12f820b04fe00144e6840310a221846044a0988ae2a4240ec5ed0e0a186c12f820b04fe0a9c2db8047000a273442a81d505c222a450486eb0d9e2184198840306a2274c202808307aa19ec33786770d6e1ad42d087c5102e206c41b891d10820bb433281fd0c910f56457861b07aa109c52284e71039282612f820b04fe0aec0f28b6f054e011c00289cd039207543828c0911762b7c42886b30da2233c2ea861b080a177445688af117622a41ad8697148a2db440b8821103621ac3e1879310c62a5c1ce82330dba056c269806b198927d61888da893871c242ed853907b91c1600289cd0e0a2e6445c48fb8842053a478c67f0ce20bb2382c705117123b6490886b14c62df41eb8ad891ab1b44367865691a72a8437c48cf852e195a382c25f041609fc15d88ad0d921b9c12f820b04fe0aec364828103ca0b841988295066e05c41a881c9038a011c00289cd10aa001c28b851f0806183c371870507261a4422b88bd119e220446e88ed162a2262467c88f119b21ec45788b30776296245ec3171421225e05a8a94841700144e6805b04162142448c20f153520e642b8a9c8a9309fc13d861103aa16820a2c145117511be3648964828b1acc5998cfd10de0acc40c8d6911a1011e12f82e1008e13240a2868b0d0e0cc419b820b02e211bc0f28a9d0582353c033446f800a)))) (q (q (ReplayFast.packedGroup 6 0x175a61bcaab157526b610689ac981707bc029802a9813131c18b8cb10d5106de03181b6980b12d425788d8953711943088a9a97fb0acc62c4bd9863e33c25ebc5eb04952eee349869711892a2e54586970d2a22fa50ac5f514292e860218d570232265c012824696df131c6e44b6b81be2a34697849093ef175c2ec868d06060a8c4fb48f981be23e469a4b558b9e2a3247cc44b1a8231c42e78c031179239e47c86930d2a239a466c44b11992d4628f86529663192c2c785da962708546bf8c0295f7327423d4af3878e2bbe365884c95d30e1416d830a958f114c3484a9d897a0f1c63f4a9b876a26aa1e3c3c708052a4628c862d13491c5638a896494c7163434843c98a360f224e0c2db138102ee04780ba945f08644b64a0d8e7e030407f4a098d9e0b6c3484a0783aa16ca502cca516d527c651d896493d3142c201499b89ce266a4e6c16101fd23e64e688f893b716240f685b0939b1a6447549c3997a0cca10ec37d038a08724cdc6111349263e01e8230920b143c42d48fb89ce11fa479cafb0461237e2258dc3094116a62d486e091ab03d41f848d19a361272466c51d0dce21f423b863307a5231e36782e11521229e0a4815309ba04c2452c631113d0f2605c83c908fd227e0f883cb0b69226e563840291332b442014893876a11fa440c5230df521462fa885090fb11dc013847890b711dc23c89a71815215648a859e903b085418a8d050bee0b6c6ce89f7103921462c487b7142a30da41cc0270046054241ac62d0dcd20c6228884e903b32341834813897e201e39186a48eff17cc63346a19b4a34c233ac72312fd19663778a2e8ca71b24373464d8e7e1f0c183830301820d4407f839d005a34ca2fdc2db060d158e2fb831f12b513662948c6c89230c54355448f9496263c33144238e3629ba126c24d0739108638d86a887ab0f646dc43c3886217942798ce083bf131c679400180021dfc0ef43a587b2121a1b9c72319a50dc61008aec86570b3c17642778776186c232826593d21b72131c66d169a306212fc1cb043909365dd866a848b34043a3424381ae0c1a11fc1910e9d08ee10082ea844307ac6ed4217859e2bca105c8191495073e04482f082af0c54124414785a60314178412d80720fe202ec8b900ba22b418d871d0289017645c812d028e1bac1ca86c905c2055c373851f00ba164c132860f039e0cc20abc6c902ae079e38d85170dc9073e151865882af0e540ab805d0c4e0b8436485930d22184403581e682af01ac36482e11bda147c38d86e70c2218b420e81e70d22055c23b86a10d3e132c0e741e7817a112c0abc8b5072a22dc2ef863f03ce0ac44528a4b103621040ab88a683cf177c332883f1032292c45741d18bd610c44ed40bd916e36cc459405d80d61b241708005000e100c095850b066e1b9c02e81cb04c6074431b820b127e0c7c05e414791721b24170806b042e051c47a858d03ce17e42d7862d0c4e100c49f8c9e828f1b2417080070e2637bc23786e30dca145c28584030b26099456e8605100e1a444e987090286051c22b848f0d4a1aa412182451101085e2ca88b90d920b8400388bb0e2637bc23786e30dca18dc285859315ba181434882170e12115c24786a504761aa210bc8b90b2a1b241708691000e22ec3898def042e11bc37186e5140e18dc28581d30c0a115c11f8709091e1a9210bc6c905c21a443898def13a61b9450386a70a2e0cdc0e98241047a050c0a388808417079c2fc824c82af10c44ef4145989a0dcc6c7412d8b22083c2fb85d502ae082c18a88b90b220b8400286c90d2205143898def0c961b94503812d0805051636482e10289082e0ab8591041e17dc2eb85d505c2001c45c86c90d561a446318df109221c4c4b6814593e205120e4c4c307b9055e18d8591041e17dc2eb85d505c22f643558df102ae124434886d111aa233c0318d2882af16441078b30828b164417086870dce136428f840304ca201c307864d0662049c1c9406b820a22444478105042e07241ea8371115222b4035835106b62b7c36788ba8223058407d41058e0a097c1108833041620d40828005139a215441c832b04be00144e6820b10aa088441988351072055c082804707fe194c088814506a22b7c34282e1000e07541408277084201fc0a980bd062e2bbc08385fb0d550cae47982a7052b22d445b88bb0c362d446b3410584be082c0ab8221028a0d4456f86b107fe20cc3298705008e00144e6885505c209ec21181c506060c2c152810502a6241c12f827b03aa09fc3088295103a22ca14ac6dd10c6206c6bd4105800a001c08280bc828b082c12f8221106a20e4419815707fe1c1400289cd10aa194c0888295028a0aee30d88b4852b075413d82a70ce905164798145111d04461b781108443055c1ff8705000a273412f820b10aa0b8411082bb106209fc13d861103aa194c0888351052a0e944614295916a22dc45d863f1ace1a6c3598b13102d044612f820b057609ec0e2815704fe10642118047000a001c6b782a5102606640428153022202f2110c15704be082c14a82210656265c1e181e510720a0409388fa87870a54447432b953a223a110c29504be082c197812704410a563828005139a097c1058855052a216c45b82b3116a22a419588bb06b634aa195c005139a097c1058855052a) (q (ReplayFast.packedGroup 6 0x1f443e180a90aa20e722a9c8ab17960acc291835b0c021e8c48e87b9073a154c2aa8bee8c0322ac19d88ab13ce030424f8451094626bc1ef85cb192a100c467865716c2228402d829d04fd050e20885290a5a148c6b5835b130603b44218b51116a17b40a1879f123a1ee41ce84b50aa202a20a1c8b50bda22c404d884306b62a8c30084b51bc20eec450806b0012002c02c814301820bac17782d317fe34843e4819100760f6c1ce8a5707e9050e05983bb086212d42f680ed094604541eb814307de054c3e884e701512d4629488b11086148c1ad8b510f4624743dc839d0aa615543768bef916e17cc64d46ed8f4221c43d187d50402179c3768b3296a31b241ad8aa30c0222dc2c485f30d223254228840316c22d42300c35b0b6e283c300867b104e282e4388c42935f279c10b80c103ee128c24f83df0d16282a0a1c6c902f626bc1ce81430f7e2fbc3734c9b8be22cd2208cd6b06b6007c4218dcb116e370c45884a9088237e445a85ed08221e844a088ff06b62dac21883bb19362e240c8895909d233126fcc3dd00e5370e24082b3096a370a6e5c35b0c7e1bec43b88730f4e1f543004dc386b617c45b58431193606040c88bdf0c7e18f4497874f08622ce46a38809101a21ac3e986f907de0edc63e4dbd85c604a46de84029ad7007c4544d3784ba019a575c20115d5349e10082169a3b301c17640798a5201e23a4c02f0e912a8e166868f15460bba68dc28d05d930760368560813702b404d4c05840229aa5b5c2b318392d6e61a85c6952b16142e24a858312210c1ce423f830208fa4c1c4cb130528be01183d2930722cc447801f115a131c25388a9130622c4457835b07c222e2039c5f300e5260e4548df1098e22bc36a835b116214a422084a717c2347445b409b85c6036404d494f8d662eb4662475d85c6026a054c3bb1226117451b846503ae0774222872d0eba02a242ac4e717c517ee0958d6a87c314a427983e111ed07163f7867710a901ce2c48be90bae00140e28af680df01bc03945218eb602a2271c63903ee176226ec05902a6052401584dd0a410e4648e886b1b95026e229809a87030b24014847a803f22ec693801f1b9222cc00f8d271bfe0c4c5b5421f9a5e1aaa08cc0b51509007e00f88b280f312a44a7401f915a007c4928723111e349c00f8119062e256c2ee8dff1162210c29484af086201e45ad887510e620443f18c190cda062430881b7110d01e618b895b0862046445884af19be22d42ee86c900f2221c0c48c19101e1f8c5fe866d0c72184430f88a10ca6141c28c84030b1e087a03cc31705b61b2405a851d18ce278423c89bf0ca601e4226841d04f20bfc56e8402836f02d44c14119862e23e46fc401f9a4e007c18b8a86803f223c69383171bfa337c35585dd003e301408c88ab06aa22bc42188b511622d6c22083bb082210c4294887710ea0f843e9881b17be2e2464d87c3102213a41fc85ff073a34dc68d4119862e301466f88af116a22c422083bb1bc210c42948959114213d454a8886803f0c5c69380df145e138c6e18a531aae0c242fd81b702d602cc1c88119003e0e026fecdfd1bff36cc45b4dfd87be138e18b80df1519115e27184569b87037c6ad800896b722ac5ad88b080f30b6c08c81171b8601e40334dfb81be046408b80791329260e28e89830dcd37e606f83df12ad01ce039855e83970b6c0e54b8b8a4e2e2a1c0c99705360e0458c805904f537de1da8db8990f321c1fa4df58582019a66bc4410776335c5324de7916222bc44385291bcd06de0b581b70721327e02281a30225065e0cb8c9e936326c418446ed8cee1bb42e24de787b2062427a87f91915349e4598d27117622dc2638db296930b6c2fd8b490609377e6c688889b9f1ba4371850b0a3e1b142014dc58532371210fc2610c1d072e0e5821e9b870e04184829906612b160948ac500cd072e18581cb066135ee4508d6f868a221a6b5c50b0299229e45381710291087e18583310532087a46bc529042a271437a83510c720c0c34688d6991714a46454d6791720d1c450445d87762064489845d146d354e0c0855a9a67308c45c4d2d8d921b8a693c9f71a4d34a62eb85d90b1e233a4fbc313042a37c42fb89f69a4f131c45d88b3099637c418b84a7115a22c44578529088234742798c2307c20b6c47b835107320c142ad80c11ad53476457888f094e22e4421877f086217c445a83bb1bc2256445084e71aa61844319862b0cda26f441f86e510321a7c2cf857d1449339e1dd8ce687c31104437887512261f9c1f04d1b830225ba54ac6c905b601ac4f18c4d00aa068c54a81490a16147c09484571882100a626c0ad189933ee226884e99f3086c1c0830a912b142444a4c418d8a31ca5aac591188128be0708b55092d19660c7888f1086196458a4007800e28ba56ccad91175026e094809a942b1a3410a8a15180533de3198282822b02cc01f81a3022933a6189821506111f6e1e687da99c308546a24acb8d962b2a127c2151a8a093a290c41b0a41330e0f885b2996306bc0ce8066995b0c743544ca98d9a14fc3844ca58982272a5ebc61b17ad077e18f81de993f068c0334a9b8ce619bc43287ef15361b72646c26110c131c628483c698db18e45fe4c338d8630ca633c51d19f51cd639a8208989b02cc0044c418432) (ReplayFast.packedGroup 6 0x19dc64886fb189622d2096c8b3119e094c44781bb09d213c4273818f096e10c460c85230a5a14a44588749116a17ac1dd81d1114220c445586bf142a1ee43de886b0fa604b42474a15873a320c26e82b712de21bc40c8b7890631b24329883107922e5a3a4c8b30a5222c4291888f008e2c6402ec1ed0e91011e2fc86d500ba20c402341bb831e12dc4c1881510161f0c1ce82a70562228450a81bb0c5e07b46ed4a15916a17ac22e4983831e12dc52a47af831e0e7464182b10f5d011e3648b610dce147c201858b008e00241718ac689bb0e7415b84dc9063142c4184253919e0894459818f001e094c44384f511f5242658a88b284a7233c11288b3096e210c48484e709e213a458a835106b60d541af835d115222ac36485b50ca60b6c3088add06660cc40958253182e2d8418588b5018217b46918b3707c220fa484c00f1166233c0c7822511f7210c4418b710c01233e007887a9133162450a8a808e9317e43178ca08e0b1b24372448f8dee123c37c45fb86aa22aa0dcc12b0bf6054402a81b88c1318ac130827c8c0f0edc66245b58d920f2416d833302562262217c4f1085e15822c8c5f7042a055a27cccc512aa233c155854f191d1376641839d12aa14b45bd448f8a5a3312208c52d18310f8663e896f198a16043a843cf8f721eec4358913173e36aa1e4c51f0c661b9a13ac12b0bf6054402a8275037205ac197428b85161bda1c9c10118f20e72007c00f11750b5e3918cd084f3075455f420f8bee16441074223840208b2007c00f1165026e002809a843f18fc490886b193106ee2fc862f03da0e4a04dc5f9063e088a023c58b0c4e2a7a007c047001e1e3c04d872281671c8c4bb409b801e011c265831f0ac637fc00fc21f089630844ab8cf302ee15141fe85071b21003e45788ad096a003c45c8349001e22e46b5835b0376007c023800f04f2221c6b388b918460c7c67988b9013601ac45a8009008602cc0f584dd02f633c465d88b6853f0d2445c4279898e129c454835b117206ee1f088b0801f22bc00788ac80f317ac30f843115f1003e25a8d6b06b6011c18f800f031213d403c8cf119e622d452a83bb1012202c43589131552310a03cc4f50266131c6f88de7116222dc22080790efe202c67388b4801f35ac023831f079233c445b88871bfe0c7c31f829f0d5633cc2ee88b50862123c1dd857f0c3e184c30e88a1079e09e445580090d7e0b3c5bf81bb10de21d440c82d70eae1f5c2d1844307f21f940078732879f0a7c36a8705001209e60f5827887930d6c2638df111620f2435889c510ea1f9c64583d9116e17dc52443c9916211042948dff086217dc3bf88b517120eec2f5895917be139c27486e70c222fd431c863d0ba61f942be823f1836167a1c9cca30b690e462f5859e867714b46a9428b873a15841458c96859b0c7c67941d18c3e0ac40e88b20853f0c7c22980d90d5634bc250420f841e175a13cc31f19e6010c05980591a76047401581a300ce0ae467b83ce836f0ae46ea4047808e22ca0b8c35b0822372a08cc87510e61f9c3ea80a881a334c41ef8c21094205dc6844047808e22b2054c4af0bd20f645e1404f8a5212bc6a34047809e011c45c807b8692221a023c983009e007c05488a906b6034445c834718461acc45888a111ee21bc4938047016a01ec23c847b09ce146c28488950dba1b4413086111b7a002402c8029050101ee02380b50d1e1a1c226844f015e00241e480590806098419b807b121209ec308802911f61b72068c01f130602a402788a9117202d469885090a36100c273834711421acc05a844b08f60d6c611809b008e1b44130800900b200a414086110c0e1b74348885d059a2d72057c0470d1e1a1c226844f00120cc41e482610805013e44780af0152260c00f804f11562c3c4558119089a0cec4508b99036d013e45888a90a520d6c0b88a85110e1ee43df87c103122474435881113da271437d82ed05de1aec35e8643056607e406780d11636157427c8cc50fbe245c027874882e322a4364811918ce14741c8868b0d1e11343738b61083a372c31b88b715ba182419b817107260a7c13c49cb883a18da1c8c119036e11345cc40af8152260c4e5844b003e22a4443835b03122a143dc87c1123a21ac1c88811116e10c45508d3110fa02bc0048c9b1156234e35f88d313cd2a8622584e70a0e14642ae84030a462a8c6204391923a0e44550823a950b2a144434c9b8b223256170894a96bb247443582ef15422a5a5a8c7d50b9102a605488ac935f17ac1dd8dc107dd25566628c7d0ded02a6054888e919f1bec37c86bd198902a60548d6b115e062427a835b10860e74376c7c10caf2044300c4b514a9155615984b518b22d3452a44118dda155433d8a0e8153221c45780a91ad610444c1852d0a4e0d6c159872311721acc2798555028622d42f6861b12aa1b7432188650fc62cda2aac63f0bce2ccc376894d1205104605484111ad5154e35f8217128a1be2208c35b1306372c39188b9116e1acc2798a9710de249c4bf82bb0db9050e4bf88b6815322bc6b589830822050c29488b111560b3c1ad86bf16460acc29685270aa602a43d1891d0f421f8c3dc8871073a1bdc0c885550c7a22d44b785ed16b902a61ad80ed13ce030429184a307ae17c415988b5096a10c41dd83ef0fb2))) (q (ReplayFast.packedGroup 6 0x11c2a582b30bce18fc6e388ab05b6099c43d84cd1bf60d2445888870882048c25583d91972069c0fb81ff1682045c181853101820d440c98c751925099e6e388ab1ace0d2443d888700d63132091c3d90bca048c52d8cb6842f358c45541e3837e187c105883e83b3011408e41bf85622c320ddc4cd19bd06e62668cf282df110425583a482ab333c04bc2150bee372426181c9197e34a404b8b1312d904be30d8a4a824722dc31f80ef89560f645538c350b91011e02388b281271074015408b83161d1a02ec91d10d6085c5c186f6808f0e54375800f10f612dc0c7808b1172011c0ea809301de223c02e826f0f721ef43e0886b0ed220445c5842f0c02139c0aa812f020200e409141558c22187c37388b50d0a2542097c3950dd6003c43d80a70142063c25b808b008e22e404980ef00ba09bc3e088110c02139c3df87e3056205bc443812f086e19a42af863d0e922ce445a81d90e6504be1ca86eb001e21ec0c784b70116011c45c809300ba09bc3dc87c1102218042178b8b10d6048e20884f880bb1bac1ca800f011622e443d80ef111e011c04984b7031e2284091812f11561afc0aa84e709d213c402e88b503721ee43de886b0ed22ea424741b98d7e063c1ce8c83056e123c43a887310221f8c208896f198a17ac309887e82ab12dc0c7862f05ad04be09186eb072a2284023800f10f6022c45c809301de223c0b78887096e0c8c36483c902aa139c27484f10ca60174308862b116a100c09583cf031e0e74641834f025e0adc3d8848f0f2e1cbc437863d0b021d440df825882ab12dc0c7862f05b21af43d741238dd60e544508047001e21ec04588b9012603bc447816f096e063c04e80a1014e055445586bf0246139c27484f108b6017445a8001178a1eec405886f09b9048e25b818f0d7a048c3dc87c110d6204435d41238d7e12dc0c78d0d0a4e14b435e80a119061d1c3b88d0102460b540df83250f5a1eac408886f051505563758395008e003c43d808b1172024c0b788870d920f240aa84e70ca618ac13a840282ab022c37583951172011c007887b012605bc44386c9079212dc0c781d50d7a1bb4191888710f6063c45c8395073a1ebc15381550c12100c28581b882df12dc0c780a509ea06ec317880b08ba0b5a077c6eb072a022c45c800f10f6011c0498b1481870284061876c812721ec077835b1152223c18a835511560b6c1a88303042a22dc31f83050fc23674364835f06ba21ec0c78333066205bc033806916ca1d3c21885e50efa024c13682b104ce19ac2fe88471672195a049c88f062a10c43f082db060a1b2419980930012002c45081e30b6a262444340ef86b622a41aa88ab05b61b241a884b7031e0ccc20482ad03b622d41a2888702562d8432984e701dd10261a8835511560d6c45488a10b6a221c0528c3c85b312dc0c7840884df063c137839c85af12dc0c786bd1a1a149c4c18809101621ac48986f70c0e11b2045c6eb072a13cc359800f10f6063c25b808b1a1a149c29686d51145022e375839506b622a416b800f10f6011c18a888f072e022c45a84b7031e13cc077c60108621554407863f17dd022e1ad8355096e063c27986b30dd607740eb808b0e5a0b642cd80ef088214a42cb855b10221a0a2cdc1d703ba1acc045891716ca1cb43b0835f06b612dc2cd881501aa1cfc6eb408b896e13cc0508445164e23ec3f487ed0116218c42585970db9166e27984b703ae077448b8d8b16c90b5e375839509e61acc007887b031e12dc16b8d0d0a4e14b436a83950dd6003c43d818f119e295216bc6eb072a0d54455835b11520b6c1a88303008e003c43d859b111e085445b81f709e60b5c6b288b485af1b54375839505ad166e1aa88ab06b622a416d8351060a030418181f706be0d740c784f30d661b541cb859b13de22d22cdc4b709e6075c47d8d010e8e375c01b87670ed6249c14886dd0b3608c247dc4b709e623ea4f7c6eb072a1c8c4af88b70c7e155247dca430ece244c6a5859d08d9011e375839508b2011c47d49cf928627b247dc8b909e6003c4e7835106b60d5445488ab05b61c8c47d831519a60c0c45a81f7042a359445b48fb917213cc43d818f11f5273e45c84f30d66003c43d818f096e3434293852d1147228c467c8b90d66205440587c3124e06a443686dc914722e443d84f3130520d622980e1093d0cee16d89e101c6273a145c33b051520c628f88348edb28641ce44098eda1f04408818f08111ed63b48db08edb1ef43e087691022307408046bd856e10dc3b6839c84af095c3a846bb8d7e3434293842f091d18be296833b1a1a202c22ec91314ed102625b856117161ee43dd886b122612dc53b8409091d0f065ff8ba684a71b9436488a2825f1afc35d86bd069e1ecc3f2412d8bde1172023c253111e22cc467800f025a0d441ad8355115222ac18a82db0d920cc41828d9d0fc20ccc0b7809313de32f42188047110e04bc3da89890802194c6bb88b4808f16d402388a103a222d2096c8b3119e094c447818f096e04b444380a509ea06ec4048815101621ac3e18913073a35ec23682b7076a18bc45a8b4b16ee0f0433c848e8c5f17e43178acc837713d44c1412d9166233c129888f031e06ec27384f109d204b44048815101621ac3e18819073a320c15882b712aa2284247852d00ba) (q (ReplayFast.packedGroup 6 0x84c15b865f0cc2253c567816307b612e41dd8b6307de19fc48587ce84270d6c45b8029008e0e743dd87bf10321f8c2f585f70cda0d3c2148573120e084c15c825d0baa15f4345858f0a92213c02d8402811705f4045433b8c8622a41ad8029044a21a443187c30fa61fb440d833b073a197c330800189720eec52283f90b3e35240198583014200021a7c1c90ba60eec68b433b90c6206c3f6817d03161d1c25c83bb0bd6167c6a485831a01082e30d86b311520d6c599820b10dd025e30d810501da00a402386eb06760d246b388b7110e318c6788097094e130c2b7856d11520eec2f588b103760d6c220809d08d229f43f4867f0e810cee30d86b3005216dc2ef857f064a34ac621839b10ee21bc43987c30e7e206449387d51ad2167c36e8aed03aa118c22f81f707250c961ad839711520b6c6bc41058052041416bc31f10f5041645c8029008e041443d82d7116d0b662558a38820b16dc1a48d6710f6221c2668105034e313408e81bb00860a2c00442d7899a33c20f1c5e503c50b56599894d14c90b2e2898a208577099c6b78244855b22c453283d9190d03d607a897e805300a402382958e360a54450824511562c3c28b8b0b03cd091645083230d9234b41298ded0c56091214ac26d068a2c6444382678a2e1c12122c503080501c638d8070845b04a40a74209859e279c3bb87a10afa21c455b85d281870bac1688206810f25144f34071945621ea026c3170d5100a645c888f00e203b402685b7008e1bac22c83950052021c06183210325030e15986b3116a186c2f680c316da0e74321817d031608244a784ed0db9030e3dd881905e6030a104c5ed056621a443187c30f26206c1ce8b9102fa062c01e823100be1e14104885d10d224743e18793073a2e940be818b03c30f043a34087809a01c4014833f11561acc1a482b301da011c3758459010e17cc2c481931ace221c04885d50c721bdc43b879303c218445a281d51105078635985f116d9024603582db04360bdc4838dd315a2100c28a805b0c62227c0dd814f01220022043c2bb0b6e22d404381dd01871acc15985ed16da190c31e84b9007a0eec0438b2f03ae10b421a81e10dba13b43ef896f122e05f406141e190ba21a4431886b0f861f4c54b839d07ea2b3c0be892e810f2934615402980e201341ad88a906aa22ac1a88349008e0b6c04386110c3622d42f98b45135600a46b3888700d62b446e9800908060a2c094805b03c20cba043c35511560b6c1cc835f06ba0d6c1a8834905661bac11688b50be6359c443833900d62b446e984030c622d144d5889f03aa0ed41ee80090972120404385f1007a2cbc21a8dd1149d08b61aa88ab05b60e641a3835f06ba0d6c1a886b306920acc2db80470bda359c4438229175a1b7427384ed01ee00dc116809d0142029c231846103762efc483859f19f22834410422d806e17b415985b7110a07dc18580c101f21d9c3b588190fc62e445ba8734845317b4434886304521cfc40d81f717220c2c10480c10f021e14680805f006e03e2114c5ed10d21e4c4c741e184ba06f6483814e8327337c07ac1c90efd01c6447804d008e152c07a887b068e0cfc1a488ab0326221c0d388a100d631340dd84e70be201c20ddc06b02a6053402c81290011064e308861b116a17cc5a289ab1142221c014806b034e0024626812905160532038c6b30dba0acc5b6864310ba21a4432886b0f861f8c1ce866d170e01c40c940f586b60134023834711520d54455835105661acc16d887b062e0c1418181bb01b607dc10d806700d222d430d85ed01ea13f427680f786ba0d7c3a3879506aa0acc6648cc516ea160441e883f0eaa206464040f58c361b74434886310ca1e4c3f6881b0fc608c433683ed17c5013645c888f116e0914133831705661acc2f3863f1b8e0d1c6b3887b009a2ccc6958cfd10ee21bc43986150c421b6c3e1879312261f541ce817d031608b407a81bd046207fc3a3896f0e96340422181e1002e11aa07ac0f701ea08a4233867d0b8908b62f382b3007a08ca026c8ab0692221c082887b0d660acc2f3863f05b6011c375839506a20e645688295045a184430a86210db60b540ea82d70cd620f4423886b16fa0ab403480370e720134141828104ba0b2a156c52306a22b441ae8cc9055a2b3c26888b10806130c19d873b087234da16bc43508521acc66482ad09a2110c5be840310de145402d842709721faa16ac87b0c7e179c15982d50cd621243c9888285ab179c1598429007a08cc3c4886b16fa10d4156c52306ba332456784d11162100c26188350a2a016c21383cb001108b61a886b30566179c31f83470cca20f4424883f12421cfc3c98927175a1b74276822d055a08c40fb830b018203fc23080f8855b00dc1148a95199108b61af835d0c7e179c159822d046607ec01b8cc90e8e16143a8879504b10a562f388b5052a186c2bf8665107a212441f89210e7e20644938d610b3e1b74114845f08c60402145c5050a2a09be6de86d108050916447824504cf22dc0b888a8848b223c45b82671b8e22ac45c807b0bce0d1c35982db056622840828b49018212e401e826f04ea310c43b87c30f260e7411881bd02fa062c0ff824484eb0d441cc83030e7a03fa137c4b9007a03f43b2876b10d60a445e08c4284cf223c45c88b70d66) (ReplayFast.packedGroup 6 0x201a208c321150d102625f88de87c312fc2258d94879f12ec25988e287830d6c06682668327033448e819309c60baa05bc3cd016e11fa1cdc63f0bca170a1c9c4770b4e1a421b8c6870da21b4c1a7c3c708ed0c8e31f86b31242209c41e88710cca19ac5be86150c4210d4567400f90f6003c165414b812e052a0d3c09d1125003e37583950646003c0d388b906771c6c28782bb162d0c8e37586930d2e2b6445b81b91151069e1a388a118460d2444381a7016a14440dd42cb812222ba15cc4c7099a2b6400742758896258461d8d2f1939095628d820b8a1209ba0abc043059103de312859e81230ae407b820b01da1bac1ca80290d261a5c56c88b7115202440458ccf062a08542fb8d051166095424b84310c72063c45a85eb049a0a9c15881571afe22840f28008812300a41058275052a024215cc5fb01ef1bac01486930d2e2b6445488b701ee0c5440e8cf081ef082c01480910d9203dc44381e704eb196445940f781ee00a434986971152091600d88b681ef0244014888f01ee0d14114c8b30e360912000c5eb0001064e34b891d10d6301c53640f7841612dc33982b3014a2d2c62b87f30de2134a04cc09908ad024610580ed0dd60e5401486930d2e22a445b8091111e333c04587228187186c25c827709fa030a048cd330052082c45c8349110e0acc11286eb15b21a4c45b8697115203b422c819301ee0d1c45082290be616243bf83d7097219642f8803d1166130c04885d50c7209d43328611168a26ac0ea83b511062c941fa4275907a212442087e310d61f0c3e98a9b0df60e741fb84e70a4605ec5ce4229805222e407b88b50c3617b410582b30d2a1a4c33884b9007a0ae207bc19300521a5c45482db041622e41a48887044a1bac56c8693116e0d4407b88b50be619644598347114201ac56880911ba60c2c20180e1114a002207bc35d06be00a4377835104160acc34b88a911721a4c338866f0c3617b41a386650732212441f82290e7e20645d686dd0b3e13b4231845f171e03da0c9c0290d2e22a416d827504160acc11280290d2622dc45c86950ce21bac22c84b90cb217c401e88b3032622d430d82b98776167c5978821103e206c21a87c30fae21041ce83f50cca05f4321892e84eb00a434b88a906a20c14060820b056612e42f8803d04e9082e37580290ce219cc349869710f60ae445488b715b2082c18b80df098e108c66f86ab151a22cc2f888b507ae173c25a8431077626bc5b188bd09ce184434486e6857321ec01486970d261bac1ca88b9115222dc56c831701be131c6ad82b90d1e300c54386a91ab2127a15ccdfb189a01ea15bc9f71b91082e454888f116e2dbc56c415f90d6247432181fd1a390576435891d02be05744f682ee8323064435e41ef8d2e082a04dc1ef0135082630b820882e31a4c0b841c98d3607220dcc31703710ab63618714854b18f432d4299977621e2133c4b11a25097e3498d0684b31a4c65b40a98d3202a212ac5f51131093e186824e843f0da459140ef8d3203ba109c693043d082e1b1855282331a6408c401f897e007a104c6c104a9078e25a8cba8393178c57541c18d3a3012003c2dd000d06fe0208c0a8373131c47c41858d260dc20b7c69902dd058e16d89e082ab1a6453541058d920cca07ac5f513b5025e20f8a2e80e30a6412f405f97fe0bba023c25d054900a6038805f008e1bac22c80290e3603d445b402980e200a402f85f9008e22dc45c85890692221c6118d67112207b44ed8b45083a18a42018505025620e4043c6d300121ff422a40718052017c2fc804700e21c6c61d8cd31162025c25688a906b6033408288ab010e2dfa04bc5f905ae1abc43d40718b6e00a402f85f9008e0f7c03880ed012e130c5f389fb092222e41a48347110e22840f68c2302461a2c24e8c9d0ad6159c0dd41238b5616ba04bc071012e22c444e85b7117222a43598ad51286310a04bc02900be01c4458804719a617e4248856d0ade0c5407685b71b8e22ac16d88b91ace1acc1a48123110e07dc5ab81ba80e300a416b805f008e06e443d405f916a017c03880470052025c076871b0dd612e445b85f701161a9461d88a9039222c41ad80cd0882041445586bf041104161338245110e0ac40c280a50ed901c602f8071008e1c6c0148105098630ec69789fb0c7e078c450824511560cf444385171b5e0b2c2014105808e041445884410afe16dc38d88a90c7e177c0aa86bf057622aa0aac35b0e36310c3bb8873059e1f8c45581bf048904160148315008e1c6c35484a70d4e177445883d908820eec1568a6519ae03c46c04071808e017c38d802905ae29bc02f88b1008e01c438d85e107b222a41ad82d5043e1ac440b86e30c22292a061c4b9077617ac6a4859f0142029c5df405f80be34ca04bc87b116e13345ec405f916a017c45c408b862a055202fc105064600a411286b30c36025c18a820b068e359c454835b011621dc43788730f861e9c49387e3175a1b742768163056e0aac061805f01920bbc175867f05a2081c3c087950f8a09643a9405f80be0f843cc825905a2070417640c38c7a33143e280c90f02030c1774163862a22a41ad861b073a05f40c5894f0bd61992045c8a906b6082c1a48887068e186c35986f7152e18e431e86430a460cec5d686dd09ce13b43e287c90116))))) (q (q (q (ReplayFast.packedGroup 6 0x107c19e87cf110e0fbc28e845481a308a4445844b0d92099c45988a9110e1a5c1a288a101a2139c28c85070dbe295420188090b1e09843078c41123a21ac31c8881154503462258c7f0ca621f420e83d2817b12fc38d8a6f062a09d200dc0910052003c00d80d1023217e41e783dd116222cc45480bd031e064c404810482330f7461380bc81a3024400d85f90596005438d8c4680370244014800f01a20f3c1ee80bd003617dc45888b3031e14a460c8809032622a2068c2cb012200a400a800f0e3613242108315052a034408c88aa852b17dc35241198d7e046414a82cf14da22c214ac6bf0f42282a08cc8bf11860b544624091911e024419d8029002a003c07686eb072a0b2c25f8295061604641eb838311650c2e25f832106150a5625f871b1876143c63f834f0b51093666f83de8123223c007833b0052005414a8091097e09344e4809d187a22ca126c88b05660e743e08811116612ec1c18c1907ae1172048c5f1007a024415988dd11b631540c784bb086229643df891b16d609341dc859d0fc614b429389f319890a5614a8014869f1a1c36286c7069d0cee0148015001e0d5419d835c86b7141c2014355879e11aa082c8b11b3222ca068c6c9186100a600a800f01da1bac1a8835506b622ac08280290bf20d7c1658c3b0896034468583df0b12326c4fe833992960b8e17180088053003c00a83551156041407686eb072a00a416584bf01a20c84211830b99be3492068c44b097e1b2416d894b0b120f7c068850f06e100a6007801506aa22ac082835b06a21bac56c80290d9222a416d830b11660f7437583391bfd0c2e38d84c90a1e24343528b61089a0e4a082c6c906b61bac0828373059612fc225830b003e0c544544373820a0d6c1a8835f86ba22a418a82db14be37fc62288b286bb1bac56c8029805222ba082c1050d920d6c16584bf08960c2c114844b097e1bac454888f1166099c44383e10be210c461e83d71a7e10dc406422988961b2428e88cd04510c2e38d8904845310bc3738c7f192a164c4e5410586b60d441cb83990dd62b6401480ed06ba1b24454888f116a22c445782db020a00f42f784b30666221c65e830b03ee08c43c88a1b1022040409d8a5504510d761a288a9115e221c082c5b505b61b2428e81050dce0cc465e8add182e0c2a192c4a5128e139214cc6d1109905c602d81bc802b005445c408b8eca03f200ac08b001e1bac1ca82cb02e200542fc881305320f3c45986eb15161acc45488b106b60334294832513890a66375839506e500560b882cb0116003c14c80151845099e25d88b28233112c4ab8c21169e038426b84df10fa00246018a62802b03b4375839508221bac1ca80150cea034622582db07be03444ab8c21169e023c26b86d310fa1a442c68008802b1bac1ca8675111e1acc459818f079e0d744588529138a22dc43b8875007a0f642f481190e7e1f5c13383f51bd207fc0fd8d51002a30021aec35d06be22cc0c786eb11ce22c445b803d08550a660b882cb0116003c61184bf07ba118422d84a701da2274247829888b717cc2c485d318d22fa42d785b112d20b8422d448f88c2227425f86b3091e134c29489c510ee21d43d387e718de22a2269c4bf1161123e47188c11b6a23ba22dc6050d2210ce36983c6885714a41ec85e908b6115c627842b08661912234c5850b85118625f83dd094e11842f9858916aa174c31c846908d722cc0c7888f116214a45b5446985b612fc25384590d6611a4459818f110e223c458803d0a522fac43b88750e7e20446af80ff0abe027404480c108662d943ad80ab001627740044469916622c4359852917d625ec4954461897e02f21b8c44b13f6213454e4171859605c4611834906e2359a059c0cd01650dc617c888680bb1a5c02e417198460b2c264808b001e03b41ca8371111e22a41908cdf02e222da059c91d0fea02ca1b8c2cb0992022c1a48d6706e2221c4ec8511120e01ac6d281ba86e31b4436983710a1a100a22fcc21116111762918c20885f10bc23c40b98172054a22ac3b518fd022e04588b8886f12ec01e87690fa6357c4b583f4883f21ac48e88d28783054c04b847e84c71ed407f408b811622d2059cd0f14d9022e165800f01da1bac1ca833f069222ac131808b097e223c6b3888705f202cc18a841f0811022e1a486eb11622b644478d67110e12cc04588a906b6033417c88b30a5223dc192c4d9128631ba17cc06b0992144421b844f015e002405c81eb00b206ec0a8899715b5022e07688b10966223c3758ad90d660b6c18a808b1166063c6d988b7042a17dc46b864d10ed022e447831511621acc375808b116e0c9416a4263867e22ac1a482cb001e03b43758395044a098c17c84bf08960c846b38887150e01ac21b438385662c1452b8c5485f308941a486b30dd60f7454588b11152359c443803d0bde0d6c0668db500d60f0445b88b3099210dc421868b0c362db43bc8d0284c70cfc455834905961bac1ca8263097e112c6b3888700d610dc543845507060be424f8d930a89115603586a115a22252131c33f1156003c16588b108aa22cc0c78529096217bc30d82b30862098a22dca9909d61fe222bc55f185a0fda22ac3490992359c443806b0a2210dc343844f0012276405c8907037510de2888967085f21f46d1441f9a5e) (q (ReplayFast.packedGroup 6 0x1c1c24f80e5011e34c423d841b041601ea093c127184504fe27d8a54824f02f403a86cf00f600a60358c1f027e049c0148009037607ac02c81b702a20cb40b3827a82c71b3c25f844b06922b7c443842f024f01ac60f8895001209840f58059065e09ec0db81271be904fe0358c1f1b35044625f82950d4a0f7c2fc840881e31b3c16d83851386270205ec001115d02461df8033020901de21884bb1592317a03acd7b0002359c38986eb13e222ba02dc717187d000600780011175015e49681c6805300a4447405189e213a423180908083054403b814c800300040208b110e26003c51d82bb1166221c1a288a1130e2f3c45a40418002003c51d87130dca142c3718def172e00040078a3b09721c4c372850b03ce22cc08888a1031e10c41588c5e805301ac60f83311ba60ccc004825d04c2100c093805900ce0b041108419083a20bc09f8040800322e469986cf053e359c028888700d6000416d838513c6058c05e8ad1183e374c19988b30806002402b8b15111d000614f88871ace34cc028800112120e54076822506420acc454806b00a2116438b81930be200a435488b100ea129c22080cd0d3a00f46da800904c6340c45b800b02fa062c6fc8d21116a028416540019152223c00088b10d3a0334256829f110e359c699805101da016c459818f09e618040c88bfb052e202440a852b014e24743e1805f04ea06a202dc06b0d9e1c5c014805b00ea00240f58059036e03c4160806713a6275a078c1eb00b206dc483827b0506098431a84190a2a20bc2bb853d00cd01d636781290516307c137838702e1016e03585f903da048c2c584030a2a016c45281b70012241c11640298a6e1414014884e800322a469980ed00ea0004459401b88a214fc24f4001896e01442798191031e223c14f88871ace09b469980ed0862180440488151016203448e87c30e7e244c40c87d303520a9c155801b05d603fc0fb802d01e222d430d800081e317e44c5401b924e10c427984b7090201ac06080c90e621d3c3a387cb00360f6c0f18009044218446a586dd01e21ad435b83f1076e1f920f1c91309e61d7416a809d03da28dc45a401b89e612dc035869b03c622d40f682d50012002c5ff801a85ab1b3c60f875d13a6027449886111a950b2e1dd8be4808301040f5802a853b18e40e44297926e2af2147c7cf07e90a0648e823a84eb0aac3a34271814a27aa114c0671556194438541cb923a248448141c388a214fc192412f825e22d20dec52302dd064e38b8a6f18260c82082cb1f07e901d6367871717ce14e408280750e11046600788ba80a3003c02888ba812718cc4d2405780ae04fc049405186a2003c0288a3b0e260462088c7131bde044208cc70b0dca136c6f681118dc6181420140e78c1a0a7432a40998886119a028c8b9001e22ec36a805100db1b3c6994051867e0464073848100a20d4422c80ed11560b6c1a48333110e04ac65e8099024e0c145748543062a1c4403681ca80af015c42b8221083220ba073c33f023222cc279818f00a218041a4888711560d4416d8333024e1b546b389d900ce01a40958ad1080610140948adf001212dc0c782e5001e2054405880f0e7e1f8c073836d051e044404e809317fa223a049c0550082024a088c4b709e6244c5938a4316ee352c06a8615138d039e6b388ab06a20b6c199812713b2019c02a812915be00240958ad10806058408880ff013a00b4049803d111d024e42b81eb0126287a031c063062a360c07389b082230564088411980a20d4405ec6d50692308c6b38833110e1b3c16d89d913c62b440358055183e374c48384030012145421c81bb004e00742138271010901d62e583de80db1744504405180a20d4c45440518daa0d4400788ab0d9e01b4454835706b20e5c1cc8349068e359c56f88871166307c25b84f30012002c05e867b0cde19e435a86b70dae2c6c2b08809102a202c407891d1a961f8c334866d0c721c442918b8912de1c941fd87431076014432480750b722f2205ec6d51ace0d2444386cf15be307c0048059116613cc45480ed023202f436e86110c3622d40f88281168a098412e88b707be180432a88090e221fd456a88b10a7e150420180e5114a0f2c34f85b30d16128205ec4f30179046627986cf0e1a1c2c2918d151016249c36e86110c3622d40f8828305022d1414b82610ca902f632b886680db22ac367835100da19e41cb83990dae1b6445480bd0e2e22c4386870b095a033429186390fba1ffc3fb87fb0e7e244c3f180ff08ca0fac332406d91561b3c36a8351072e0e641a48d67110e22a456f80bd0e2e307c1ab8359001222c4386870b0016016422084ad019a1a74291853d0c721bf45a987ff0fee1fec39f87a70fc603fc068874700d201b40338669053a0a5c4f240d19a022ffc0688756820b130c68c40d18ce2070c17840bd8e2e2742048cbbf0b45021e00f8bbf0b4618642cf40298da604ac035868b0d1e021c6e9833700b20a6c0de401f89da2eca00dc2ed05de08141018a74802b0334258852909b229b44e78c6e801f005400780ed0dd60244165801b089602f400f83151a160f7c69780290b1232144fe8b1919360ce2014c00f01da005404882cb003602f425f86eb003e0c5468583df052a0f5c01480d11156112c45a8267116622a42f584310d2e) (ReplayFast.packedGroup 6 0x10ea2a2c54b0a89150e2a585428a8f152c2a345798af222ca2bbc577116515d62ba88b28ae315c4459457b8af622ca0d8c1b1116506d60da88b28337066c459419f833e22ca0d0c1a1116514d629a88b28a07140c45945018a0222ca0d9c1b3116515a62b488b2897b12f445944c5898a22ca21cc439116515962b288b28a7714ec459453d8a7a22ca29bc537116514e629c88b28a1b143445945158a2a22ca289c5131165144628888b2835706ac45945178a2e22ca287c50f1165133626688b28b131c8445944c3898622ca264c4c9116506b60d688b28b031c6c45945738e2e22ca2b7c71f11650e5e1cb8302891f18ac247414f868e107c3028410824f01ac057842e80ff049c033807f029d01761b1805c8adb0cec1bc8b69096d15ae2598cb28acf1c641bd83b0821332c41088109133105363f78677122a0a2a094c1290299064616d83850321090e16f824283b306bc0ec424d862e131c1268c088ac72eac1e343df87c237c4256426589fe099413841bb86760de41a384b7079e0d3c1ef87010b6207340dd4029844a00a22b0c1db16410dde022811a83071a3c65881af06ee2aea0bac10101fa060c53a416981ca05d40b483ae8ab7189c4d2455986320e8c6a18aae8aab10d4497455386360fea2a7c31b19a102ce05780b28a9322b453888b28a371dbc6168b048a0b0f6434c8aa71b0a292a13dc6bf06ca191c13d44f980722a0a278c3ad052605a44ff44e986760de42d844e58d3e107a271c4bf038b234425041a989e617ac1dd861b038a19e433e81a886a70b3c1a9891e89bb16dc59e40e78b6e039a0c8c5b7032103a607488b689b316dc5ac4229845222da02dc05b116d0a5614a88b680bb017445b42b7856e22da26accf1116d134e61388b68983164445b420f841e22da04dc5b7013512de63488b6896337e445b44ad8efe22da039c073116d124e67088b6800f001c45b448f991a22da235cb13116d11a62db88e688cf33a445b4463959622da230cb31116d03d607a88b6849f093c45b41b9837222da22ec563116d116e2db8dc488ab231c45b44379b9222da219c851116d10ae3a288b6884f34f445b442395ee22da210c5b718a1107e51288b6882326ac45b43fb98c622da1f5cccf116d0f8666f88b687bf2fa445b430f861e22da1edcb45116d0f4e43088b6879f2bc445b43cb966a22da1ccca17116d086e10d88b68433086445b43978b9a22da1c9c651116d0e4632588b6842b085445b43838b9622da1bcc5f3116d0dce2fb88b686e316dc494436d8b6e19521afc5db116d0d762ec88b686ab175445b434f8bae22da1a3c5d3116d0d162c788b68677162445b43398b6e0f7a19bc95f116d07161dd84b509e609dc0e28464865b0dd4196409989da026219ac03d15c50cce0298ace865b1b3c38543298bf21ab20d3c1a707f10c966628bea862b06340bf8cc480c70194031413f831204fa185ccb102162662098ccc50262199217cc311140909fe4978b0484bb1c7453042558d921c74372414d84aa05320b8c0431ae905060cc817104ba050413f42d58896130423c42cb8d6e13ac36e42c98c462bf20afc36902bd0b0635f8972857713d453340b987660eb41bc8aae80b3016405c42b18e321c3214bc31f19e90a2e30d839085130aa415a8334850f114c06c84a084f709ec37f867d167d01266ab804885071dd426a40a98f461e943ea87e7015109ee5c086fe80230044044891682c31b0c4ea40d385e20bb40b080d2811f040c0478c0e84eb1b2c327426f91720d0c443426792ca1ba434386c70d8a2bfa131c64103fe1722130c03b04970ad4118422d86c6107a110c6bf176d082e27f86dd10ce0294135846c840f061c2ac41eb86a2017a0f3c039031a03fa096c49307b901462f78a3f1032244c0968a41014201420f1c0a71601071e2f4898e81a313cc34b86b30a52110400a80cd17f61f741b58369031a1ffc3fb87470f4e244c5e680a701a106ee49f83c6836f1b4421941a984961b720c9c2b5055225ba0c8c6cf0662039c385418b908201de0c7807682fb14a4246411182220c544bb40538c7611a2001c00306ea26e402988a682e3066412e8de282cf132c61741638d0a1b1436383c708061464316834f0b5a1a7c3744159897e31fa0a8c921123a18fc2f38201126504c637a86fb051231f2093c6c90d8e04c2078c4cb059103a63658c72817b05644e64075885a10d44aa4029805201d405e86eb0e2627c458887130d8634b46f786e50c560d6a070c7ff105a31da059c2db00d62b44217851b113500a6014888e80b70c542fb821514be1a342eb402b80b200ac429826104f5010623d8c7108f100a605e8075008200a4699831501da03c2014c31500b612fc22589771a6a33cc6978c2112ae148c381870701c21f8445c88b304ce22d400484310c3621f41a484e7110e217c0148d72808334cc059809d017a01d407688b9024e01ec367806b00520e244e980e905820154020827b03d620a4004404184c20ca444a8040824f22e4076815102c502ce05e88b9024e308c1a8807501da0e1c1c488a900ce01a40a888b1016622cc17c807a8167033434e818f09621db407d87650ece1dac48e87f50166249c3f18a6d11fa23fc175867b05a21494143873110da1e0c36e82070a9e16ec2e0866282a30e2425f844b0222))) (q (ReplayFast.packedGroup 6 0x1f54243867d0735010e2f283d904260a3a012c87d017611e2002c00f117602fc002802506261174265829712b6003c34c88b50bba22ec2bf84af07b210c40b382ab1172186c5b1834918a60ed41dc88870c7602d423f847b09ce1a3c21f8caf186e01a466c4005800a0304457800f1176010c45a8045155601a405c40458086003c45d8245116a009445784a901bd010e0228043001e22ec00283131406334c67982ff0e26041c45c805b00f5011600788bb000a035c189800905ba30dc02280db0bf226b206dc00501ae0024457800f11760b7461b8069018222d405cc431004a12a422083bb056e14142bf8a8f0c2618741558cd880b7001445780d706261f84004804300b6042c0cb8211001e280c35488bb116a1c4c0d488b880b722bc1898043023a036c0218025095202e41898a031be20ae445a805b01bf0eec2f081a908621a642bf83d91172322431c8c3281b722bc00280db018207dc108821500ce009434c84a907b22a9c3fd879b0faa055445a8df7037d0016189800506020c2410880df110e065c62683130602044c021800905be0c12002c005041a084405c831301be221c0818197189a2aac15c811681bf04cc06f4005800a0c4c08482430011042618989a081bf0c4c58788ab13820462002c313000a037c4e08aab11560cf408140df86262e8405c82b8804b22c426383131162037c4d0802502120a1c004410991620c4c0c18a1106720852012c8b10626060c0bc8dfb021e04244cb802504a204346978ad2821b04240bc88b102d604340d88a4708a230242a241b1821205e44cb83131162060c6fd810f004a34bc1284183821222c406f831305f62e846014179821222c406f83130236355c0228c03142208440bc8214821b042445880df062613140868c031422084410a818302f3019c0bc833915a5060e02281b10235043645884c50212037c1898d57174206c417d8994821322c426380df062628d4233868f0672291a081c887189a327a05fc4cd0ae6013205cc3130172037c4cc81d91962042205cc10d01ae02e43db810d01b602fc185824f155e0c3423484cd0996129c06080b903aa22c411a823907b22a9c6c28b3a817f043405c81d5049e0c4c0f280bf0366060c0818cf3182a0e0438c871d046e236447281a911d108de11a8dbf047108d66c688f483cb02e41208490817f02e4189811d004a043406d8aaf01ae08d411b89f5115602fc4c98c4d03ca35c205fc8ab0172009408680d7017e249438e826e846b0c4c4db895b189a02fa086c313133232c40ec811b094e0764265810d0999076605c8313046a01145588308821b26646588313022602e44cc8cb103b2093c08688d90473363447041d98e320c3411e8b68821b0c4c4d088bb049e313408684f508d2027445883d90a523122086cddf11190426263811a8173043405c82bd0211043638c88bb0b12043412381f7041a08440ec823919620afc17e8d8d049d0bf61278313189a1c6438e858919e6222447588e911ca13ec6b242bf8626037c1bb85b683b332c418981d913f2045a123c3130ab2091c0228ab104722aea086c313021a2ac41d1804505f9043618982bf01b6043455782fd8d3e094215fca2704730c4c2058239048e094408482fd05f60ec434f811a804f009c60142399a8a08e415f82db062622ac450834112e9102e16f82dd00860022127c4930982124c189824f008a0904235830e849f0dcc12743ad881e102c1f7419f8362067c03340ad8d9e02b460f89d3070e0e240d18ac4819f11240678488857b0af465843718e5e2012176c719063a32c40ce8393084e0df4366870f1462150a161c3b3075a26e41ba82c31aba22aa155c2ab196909f622083d9135d035625d803d056610c42f588491082211c3e1873f0f261f4c4088c551abe03fc5d28b050abe02f45de8d3f090a02ae04480d50ebe1d64055405f97fe017c17680c503f21c9a124c2bf0bf20c6c0f6827d04920dc41ed45b9810a019a1aac1dd1655092e1bc833b06a900de01b824a8b6f2ac455c8ad68b6b143c37041c38d9a2ad40e145af89d625ba119c53909861272109c63f124231d41098ab30b9100be15a802f046516b631f8b7d0cc616a629184290ae106ae0d580668a77068429d85788b4f277c4a98b4286a706241a945a3834206d4033459f84020b3c18c897905d9167636789e28b37130c1ee407d80fa15e2270c4e10a89165e5928b048b271f1c3ef459187221c222b6c511115d134e36e83b519a9106e548850f0ab615c429b840280670f6421887d70fce32cc245848d00661124295891887330e6425841638daa28ec00782c702c622bc51d800f115a15b4514871d14761a144de888f1b2e106c28988870b5a0de46d98a3314fe21ea24bc4d3042a125c1ee456d8d8e1b142b642c79302153c456406580ca0b1a2b6c62d0805158e22580e90676158a2b3c44b1b2102062ba80810ae113e628786e484f71a6413d44e58e32139219ac7190ad90c662f4833482bf1a5c0af40e18d32038200ac69d0029057634b815c82130c6408443a5897613e21c5c6990749098e2f3826284c317c4130417d8d2a05f20f3c4bb03cd018e1c5806287371a4c1cd430d8622159a0ecc31903b1088634b822085831a5c16040b9861a02e22c7c50919f5152e2a58722899f152c267443b8a96) (q (ReplayFast.packedGroup 6 0xac03cc5890ae60462015c8b5019e03a436a8093011e1c6445680dd0a461c0c08581151a6622d426a857f035222bc218861b0bd61b54093880b107e2a9403c82a7114204ac44380b5015e03c40ab8381005504ae27d8c64824f06a4457881905160ed436a83491ace2b7c44380af189a11ea08ac8ad035222bc218861b0bd61b54421866d053e308c6b38847110e2b7c0568127015e204405a800909ce157423d80210311042e0d488af0862186c2f586d501da0b5c421866d053e308c6b3883f110e049c0578819124e02d427384d308f50376067808f0e3222b421888b501d2186c2f586d5012622a407680dd05ae223c421866d184620f4367810b12421c4414e821081bb033c0478719115a22d407481a9115e10c430d85eb012622a435580dd09aa34bc2bf869b184222c41ec84af18a60d245b18639110e0ed438880b51001037645688b50daa304461186cf0422042a047c8b5019e03a40d488af0862186c36a80931176152c35980eb063a1354447812b011e22c4257852910be139c27d8887034a33bc05a8ae7029611fa047c31d0d6622a434b81a9115e10c430d85eb022a112c24f80dd011e139c36e886510ce1f8c4088663154a1bcc1538ce30ab9023e225847918fe023c1da8991114229a41d4412b80c2151c2a283fd09ae159a030c061033a05dc0244119823222b2067c0cf001e32b445640cf916a024c45480ed11761a94354831d05ae22b44478c111086118c06788b90c360cfc45586cf03921c34085819f0a7a14dc0338403087215ec28a807a821722e40d4829f115e221c6b38895024d033e45d846301da1aa416b888f063a22b46198a3b0c720e4c3868523019e10c45fe88471022058427384db0aae100c25a8148819f067c29e853700ce100c21c85130af5024e07688b5019e22e4074812b11761a9451d8c2f0bba0c7416b88ad111e304442180930216058413685171af5042e0ed826d03a20584457851d1af5024e45688a1012605842738197115637bc13e848f154a100c42381030a162044457810b110d065e45081970dc618ac201850b161d065e1e48b0e8293146445740939142052448881970456144c049422b887a100c29b85030ae1065e315839107a61c2414d853d071d0526450848f1bde1b9428184028257003c4cf88ac81d322e438981191301033e1a888a9116a03a4456831d195a1c642c488bb0d2e1acc2f5861b035210c445780eb09aa223c08a88b1138a12bc294886f10ea217c5fb88190fce13dc275863d1722033c301890f03ba169208ac1a9115e186c359811510de249c36e84e709f60b5405a8886822b10c430d85eb0d661bdc54b86430a46149c2968c2107ae04543368787077213dc36e88630fa6206c1154115952e14b429386b30dee190c41f8841124e1f4c36e84f70a9a37a44aa40eb998236cc41e844b11d903a600788bb0daa0d4407688b518460d246b386cf070e274c1c4888700d602b402a8197189a00240a48153007e0454193812b023a03ac16b888f01d237ac2b985150a7230442c8840281d317bc06088a9035210c4159861b115e19b444a8237107a0a0407440b3800222bc45c8349110e02cc6b3428f915a003c14788ba85271c34147c385119109f63088d2c831305ec0c4811d189a221a0e4c5ed070e1c2c31c839310460722134cbff1725099e6dd8def0dca108420142518daa1a1c36786cb08ee22ac44a826e849f22ec38c86a4801b1a6c10082cf10ba247417880cd1162030443388110672129c0068687094a148c6a3400d8bce0804167869b10ba21a4431891d12421e4c3f68a1d05e22fcc01b80cd0cfa161c4588a75097e00345e688ae848b06a445741f386361c645008d8881af0f642ef857f0776035c13e41e589921aa20e9c593078906ae1ec838b091a111c065896e8337111c1c54163897a24e20acc45315dd02c60cd81aa80cb0194457407f82c6079441886e30a162d7a032c245115a147438e81e50dd225944f8807f0d8a02c46d28637083a05641ee8db300c901fe28e826680cb147438e89650d0e1ba436286c70806107423b84250d121a140f28255055a154c20f81f30d46093c134806503a60a4c03f424f87660eac6a78198848b09142c08964848f10d433642458a3a058c2c084c901ed090e384870b06fe150a120cd2105e108f61bf870c82bb05fc1b5815c847313ec5334237889e112c07542358a1a11da109c3571a350596490891d120208141ab88f082bb03240ae852d02c908461c8871082e705cc2704113897a044a106c58d05c21a4207bc4f90dd21a1c36289cb08ed004e33e844501ee021a006c00d002608ba0e7c2d3039d07960b186e483b313c41d541bf85ba298a0d8c56f09f1061625e8c7e83070d146f941798bce1dea0b5c33b068e107c25b860507b5059e4bb84bf08960c4457d413381aa2a9208bc4f5014a3552089c1ad0a2231fc2b384150af5043e11284811b6a050c26484b0821b358c53c8d3f0699042e0c486008213080430d85ed0d6606146b28921104e139c41e88710b59041e1bd82b10e1e1a24365836d05420c0a081c5070d8e113442d40df8c7e1acc1ec85c904b20d441b483b1054e0c8a06dc50f10b5035e4cd8b62800f12046c6800681770dec4ce870f01731b342a1405b88020db2022c3d90c7e1bfc43a88730fce) (ReplayFast.packedGroup 6 0x1aa419088b500f20a3c23188af052602bc385853d08060e4c114850d087215ec058807a818712fc26388af000221ea05fc311115221ec19c8db5116208cc29c845302d2128a057c5370a020204555870c8147223c2f78001031e210c06a807680f303a42ca88b900f222b400788bb1476027c43d8001005222bc44784c90206143c0f280db0b6a37ac190844b182222c41ee84b30146100c4d384190c6611fc2bd88a1013a05ec0ed8a508147118c17b8460813f1334015407981d217ac45c8079094e133426184c910f622c445784410776027c27385170a06144c2328887137a100c3f780a5127a36ec48a898d0b4a22842a981db111d027e03c84c9115e130c4588441099a21ec25380e91172027c6d5898d0fde154c48a888f0ac22c24450409f813a029444381ad02a61b943748425137901e607488b900f2027c2878a290c6626f40d8409f8a1e165407b40798b2a00ac43d80e9117222bc04f81610dca1ba445d89bd00f218cc44788a1007a0abc57a409f8b2a00ac43d84b9077603a445c84e70a2e140c2898887137a100c052893d1b7611b445087ef122a292c2b08295111d01d62b8808114ba10f2023c8a11156094c36485030a2636ec2014019805621ec03c888f007a009c00788ad182a22d42f588a90d2e042430d80190c8618f4023809f015e2a5c29180a3116212cc298852f005e01d41fc8b2f0f9e0ad448e81e0815f186c2f5887710de21cc3d388190fc60a2c2d2867f11e207745d38227048d028e359800f115a21ec05188af0972082c44381ad0aea15e4273842917a9028e3598697001e22b42258113093e009427385010a1a1b74201885d123a08b455181831155027e45a861b02121acc34b887b076a0eec457809f1162112c0c284e70a02143436e840310ba2474435822d152e22ac2918aa30305027e1dc83b50c3600f42f58697019a027c298852f159e064c21a866d1a0621243d381f914da0b4c301409f8d661a5c54b8d110145011e00c8643116a186c45481090d6617ac34b800f115a21ec1b1836b0de622ac017809f0eca1d9c3b587f51032249c1488b910dba033c2738047076a0eec457818508ee22c421f80ae808f22d443d88a90212190c1b5802f0de61a5c023828b116219f4057c4b3091100be01e85eb03ba0efc6728821103e1e4c3eb8ba5005e19841f983f9096624ba04fc6f306a2190c45a861b0d6621ec01e85eb11521a5c456809f076a0eec45780a31162112c089818508f6221c273809d0dba21a443188650f26206c3f18b91019e05d407c83e902f62e6c33640a38966033407e809d08f611fc21f84e719b6122204fc6f311520dac1a8863d0c8622d430d86b310f600f42f58697115a011c45884b3019a03fc07e817b17362cbc2148435085a15ec5c9896f032a1ca42738bff088e04d42c18282808f0d443218639116a186c35985eb11521a5c43d809f0f9e1f643e887d3123a1e4c40c892710822e4414585a50dba033c33f81db09ce0bc445081f7044e19b4214853b0af629a402385a2813f1204454836b0c7a190c45a861b02121acc43d803d0bd6028c45788df02260f5c44383f3086a10b43308b9312de2ffc27786dd10d2218c3c9881b04620a2c5818d210cfa027c08f808c814700f42f584b915ca15541fc4019916a186c35985eb11521a5c00788ad10f602bc3b4878d0f421f4c3f6881b017e22c400c88af077612e400f82f30026030a00cc8b510f622a42f586970c3602bc3c6881b172200641b480cf06a21f4c3b4803d11be112c08983d7110e037407c809d013e028c23d8727076a2e4c21a83f281bb1acc0bd8b9b0cca20fc09c8d6c819f0ba401b835514e9006630d85eb0d2e02bc40d8b910ed21acc01e8b6d0dee0ad4154886f10e6249c3f186dd0cc6139c214857b02f606b4443813b027a03e40808a7507d2077400c40bf8bd62e4401e86970966033407e80ff017e29b45b682eb0cfe089c2d040bf896600f42f5869706d20dac3948435006e0ad46d683f717ee0fe41738b29107a120c2cc40af8d66218c42088710dba198c37a84e70b5101e6013800f115a00fe18d86a8804f01e445a80e90c3617ac015887b035222bc01688ad0e3222ec35980eb18f613dc275802711521a5c01f888f0636135201fc4e7086200f401f80af062a2fda013c8b501d200ac43d802d115a1c6445d861b0d6606a445780eb18f613ac27d888709ee139c21885eb062210dc447803d007e02bc0bf818d1b3e331456c8bf5089634c463f8351085e009c10c8302815f00f425d843118322054406873f0fa6069c6a8403f89ce12ec2918529116215442258c21093e31fc1eb80c1076a0412016c0e90352186c2f586d5072a063c2a58029111e210c099402b916a00ac18b804d0d5603a42ee861b015e06a421888af007e1c644568005111e304442181b9154a22c442384af10220d2444380b5017e148c06783b513222cbc450802d023a068c2ce8c22819f200423f889504220e1461140bf8862155c2af84e702f611fc08e83b51b6d00fe02680e9015e06a445784310c361b5418b86ab0bba22ec2a586b301d606e445883dd15b212bc294885f17ee139c27d8639126a221c0d280b5137e309408e835f061e00fc10c8008815f162405f81188127228417c8886811f12ac22083bb08ca053413b402b819e)))) (q (q (ReplayFast.packedGroup 6 0x744478073006722d4016c3bb0bd61a740668441007a2f9405380a1014a221c0d680290fd21fcc3f787f50e7e1e6c48a848901fe0fe4145815b086a19fc12040298776110423284e709fa021c40b881f0fea1f5c24483f90a4610a42bb401d8e32154a006c71902c237bc26d84028007000438c8029054e00b445a854f111e0abc15a82a91142353445c8059110e0be46c488a90d46000c00e8db500f622c432e84bf065a22bc45584f30d72003436e401d8006000438c8059110e00a4153802d116a153c44782af1b121a8c45082f9067610ac1258033025a32a4091821d0e1d000e000871900b2221c01482a7005a22d42a7888f055e362435188a105f222a46a688b905520ad4076863900f60e4c1c88199075e2b0c4dc837f00ae0154318843b010a012c00e800280f7223c01e85f10862129c6da869b040222c425f88af09e601ec1fc8bdd0f9e19f44a4407b8be20ed41de805b0f1220f418c82790cc5016e100869b123a248449d89330b0e29d202cc02d116a000401487190a9e223c15788a11a9a22e401e85f10862129c0c3823909f62054406851b0e7e1f4c1eb83f9076a01641ec88b1097e28b445740598e32153c03d402d80520a9c0008431094e1c6407685950bd600b42a9888f007a0abc450805b0c720e4c1c88063115e0164443809111721b0c3728def06b5024630d8239169a198a02cc2ad112a06641d78059158626e41bf804b00ae0154570863480c722840d481171172221c36183c913d21b9202dc02900021c640168553111e0abc450803d006612fc65488af0352045c45c88870d8636ec1e48402806700a400087190aa6223c01e82a7094e22c41ee842b0d46016c03188a9019a00cc1a8837d06ea1fc44558887059e061c54440338e1e02e4385402d8bd6165401482a70002129c38c857f005a22bc25f88b107b21a6401987a51056170c69c86390122223c60881c116d222a2048c8b100021c6418d805b11520334048817b076202be1a8837505de0b3c45540918bd603346c3809100ee148c295870f03d61d1a03bc7371831018e1bf870f02da0ec202dc719061a0e3405d403391620f64000871901da1f5c582888f063600cc4548063020e0c341c680bb00b6150a019c3d90fae0e9434c8c0d019a080c1028032805b000438c81a900ee22e440f86c304ce09ac4508a3d055e221c0f9888e8053000421884a70e3203b4014888f0a9e154c45a85df0afe02cc05888b90d8602bc49e88af099e199c1dd8a4b0c722d8c40b802d0e160cb42e085bf123a22a41a8832b115502ce00087190a9e22d42a9857f0bbe10c4076883d107e21043fa892110321f4c03b88af022222c465983d90d32055401c8db900a6170c14683b919b206aa03bc1a9149622e4361893c805310c425385f1007a00a445a80b3108201dc3e98cb307f222c41dd84bf115d02ce01488b5007a17c40008431094e1c6405888b90d8624f405788af07760fe43e886e51226206442a40af897e02ba058c61b154902be38c86c3127a199c31c82430a0e058203bc029116a00f42f880010862129c38c8849107e210439f89270fa60fe41da83bb115e12fc4588077015e22e40b085070a32090c1c88402815f000438c84a7007a00a4424873f107e249c2f8843110821f4c1fc83b5116a0eec45784bf116201dc2138b0507ae211c40887930472221c0cc84bf1162129c000871905862f4435188a904620f3c06681f7112a03f41a7809d1af901de45a80010d0e1ac436786c3115622e430d86dd04de35742738ca708fa22a404e8a92805300f42f882250862129c000802910821f4c58283f907ae0ed403b807b866a13a203bc02910821f4c5828847102220f448e80010862129c38c83d9116212fc457807700f622e427989b50aae05ec29180a30e1a1b2c26e83ae81470d441bd837511522ee4455407b90821f4c58283d911621b0c4b18b6109b214fc1be870c805300a462d8077807a17c403b824b002e07dc1eb8597046101de00080ed099e1c6419688ab115e10c4253802d11520b3c10081c70f121e4448e8811141e0d44619870f1172148c676402d8e320c444ce81070d1212545d7402980021c6425f88b107ba316431c80171b6a22a4188899d017626a4083401786760de41a34001915a000401488af111e210c00b84a70186132445883dd0be200f4218802d014622d403d8077196622e43e986c3031501ee2f8833b06f201ea016c8ad0052223c00088af002e00f42f884c901860f7445888430d3e1c4c01688b9116a01dc19d807b868e0d3c31c81f711e62ff200bc8ad0052210c44780ed0be2005c01387130ae622e425d843100f60f841bc83cb0f7e3154699832106a202ca03dc18f097600a4447803d10860004457833900ee22c461089570a46030468f8c1880ef063c21884bb007a17c41ec8cb308ae146c3e9852b0a4a210436d8970802f22b40148843111e000445780ed0d4a1aa419082e500f60de400b80770d0e1b2c3668403078e08d203bc2e5002e000403b88ae81572d842da407789f206446994017807a17c400084bb0862063c05780771092210442387c30e7e1e4c3e9881118aa357c05e80ff185632cc1fc8d3f002e02aa03dc8ad005222d403d80a3814602be36786c31a6501ee45688b500f21b5403688ad005200043528c1101da) (q (ReplayFast.packedGroup 6 0x22c44578431003a11041ec86990d8600fc675888f108600b43fa8921004205bc54c848b04c6014c2c385230a561c3438482a30c720db45fe8cb90ab620fc420896f0e62139c48987d3075a0edc2098011081900fe45780d7116900b6361883d005a266c552401d9172000c456800110f6179419c801d115e132c492878f005622a444788430b2a0cfc10088ab0d9e00bc45884af07b2008c3c487cf107a00b45c68db9154a13dc275861503a500be143844b0fb60834004401d8672179421888b9000622b4000887b096a13cc0d488b519d6223c421801d11623024454833f040222ac367802d123a2484011802f0c722ff448188471b9a204442c402f840212d4385870906a2148c50785570d0220544ac879307ca08c2016c431101220f42ab8c5d17f9008e34d891d124217242e38639172a23c200ec8b909e612d42f2843108820f6434c8caf0a4601b43868709054618e41b68bfd197231842fe883d107e19dc490892704c62eb466c400d8f8a098c6f487468007000443d8719063a000c36786c3115622e413781a50585000e38c800110f60c740018337146622c434c83d919ba22bc22086a9099a10c4253800d117213cc65785230e1a26e40d782c2801b1c64000887b063a000c19b8a3311621aa426684a70a9e17944478cdd115e353446588a1003a0edc1de8da1004600b41b6837d001900b633f88b10d320f644ce870b0e12090c45483510a46134410080a9189229ec04482f480470abc34c83d900421f3c41e8de90046267438488a90a4608045ad816e80471a641ec84310c720db433385c3050a185c4158cd90fce05ba010c69907b21fd44908bed02dd00761ec84411b8236e2001c00110f63374457831d0e3222d4015809f094e131c45881a9077610c422088b90d86035c1768553111e232c23287ef122a15844508bd31375000637580ed00021c64001801d116200b425d8431049e1aa42ee831b111e00f4017803f115e008445a81a9077622e41fc86c30fa22064025402181da0004001801d116200b4017803f115e1c6460a81c30d520c6c44786eb049e177445481430042100c02a87890f22247405180230a462fe202ac201007a0c6411881d5054e0abc45085ab14fe287c443402381da0004001801d116200b4017803f115e10c425d8811001a33b445c402191521a6c10088af01da00f421884bb07fe1b2c2c5843b0042008c0e2868f00aa128c291854100ae1c2c13a863901ce136403383310b6601a445581d50632167c3c4879106c21f5c58e805a80af028c6d087a5117220446764055893608f4072402388a6056404a84a080431b2c1ff88af007a12ec1da83d107f2008401187cf0fb2247439f8793014628b4118870d04ea221c1538541033216e201fc719182a070c225895709c610240b3809515e500be00180010e3200b4354831b111e00f4375824f0bba305445484310976007445883d706722c140a183830fb21f443e988b519521cfc40c892710822ec401786c30d9622e420181a90c3602c420288af0596198c15a82a904a225bc1da85fe805f12ec01e83d7160a1f6439f8bb1065a22ac3e98841101a1f4440c88b5067210c438587091372148c24c8069009622bc02a88b90d72186c0588b9110be08e433182a909ce221c0178a75007d0156156885b110e139c103404b807a06a42b088b9114236ec031402d8002007445885390e3200b438689b9000606d42bc80830102105c1bd870901da1bac12786a90636223c05f83830722070c201402d803a22c429c800300021c6437586870d961b3412786a90466100c19c83830e1e26e41cf84390af1007600180010e321bac24084b3003a22bc60a824f0d5222a42ee831b019a1a74447803d1b6a050c016804b00ae14440d6857b0aea14dc02c8055015e1e7401f40598d96094420a840280af00f406684b3110e015c07e813701fd015621384630e1a015429e853700ce10e420140579b6a00f434e80cd09661d943b5891d0fea1e6c057805707f20ed4128870d00aa148c2b28489087e11da02bc6d508520154367826f1155015623184270e1a168c29b857b0a1a100a025c03d0862012c44381871a3e08e2025c8b50c36012c01f8509112a1b2c1c88242809710c43b2876b123a1e6c3f183f90cc60ed431c8251015e1c2a01fc0fd01fe02740bd83c0805b000c0008719003a305445486a90636223c6da8143116a22bc24088b900f21b0c0818243072237bc201401d800612cc000871908820074454803f028622d42f583bb00960c6c447803d005a22e403c843102c2139c5ee402d896606a400f802c8097000c6558000805b1e7c016403f803a22a400180010e3236d401f888e803b000c00087191829000e000871900060074454831100960cdc083856917a1012e000801d11520dec1888003098622c426488af094e1c6445a8079003e1fdc3e8804b111e00f457283d900aa1c3c38686a70d120e5a02ac001003a22a41888003116a01e438c85690585012e1f581bd1559007600184c31162132445784a700021c6402588b500f2007c3cf801c803f0eec220891310320b64232801f0516029c05084fd177d012e172854f021e223a00ec003098622c426488af00021c6400e8db515aa223c3fb854f103204ba00ec0010006130c45882e5099222bc2cd84a70e32) (ReplayFast.packedGroup 6 0x11041ee800d0b12004456a855300e6223c45a803d07762f940528887003622e400ec51704a9006e00088bb001e22b422c848107ba16242a982e500e6223c25c80328023000445d800f115a00342c484b90d2e0b943ff87f70e7e244c00888b904e2221c0d68017111e00f408780fd116a029c05085ef0051005e18d81448023000445d800f115a162469682550a06145c5b08887116a029416c400d800222ec00788ad0a5203443ee88b90fea095440484e7009d00161dd86b30c3609dc36e867d17ad000e01e85ef09720eec27384fd09fe221c0d6857b08520fe43e88913103228fc0098ba3010d000600887130ae6000443d8003115a001425384b5095e00ac45788b108961f6c006833b1a66112c367845505c630e2006c00110f60014253802b002215cc25788b1096a22bc38988b9000622b419c8020800b000c456800110f6001445784cb0056005c166802d11620034421801a801b005c01688b1000221ec00288af099600ac166888f002215cc38988b9000622b461184e7016e24d400484fb110e13ac27b869907b2179421886cf005e14ac006806b0592228200dc699000221ec1ec88af099600ac166888f0bca1654008857308621c4c45c801b0f361f543f183d51966014c55280350c4200740e98447195d00be21884e709f624d405b8887001202d4106847f087e0ed4547402d800221ec00288af099600ac00b833900221c4c45c8003115a00866108703067e00bc455401d800221ec265802b059a223c19c80110ae6000c45685230042117a00dc00110f6132c01582cd111e0ce42f280110ae610c438988b9000622b4407813f0aae2954443852302f6308445883d90042000443d80b5099600ac008857308621c4c45c8003115a10143108aa51082359c69987d30252163c1f784030b560ed42c58c290b65005e000887b000a22bc265802b002215cc21887131172000c456837908ba0f844478843062e17c40dd83cb07ba203c225813f0fb6221c05a8d3108f6010427385630722155c1258523039a2b04004400580221c4c00188ad002e00146b3401780221c4c45c8573000221ec0d488b509e610c400188ad0dd61a0433986790882111422188b1049a077c454888f108617c401680170fc62ff455286150c421f943e28763100620dc29985571012247410980d30402192200bc4f310ca203c5d686dd0aae18541b88532800b004438988b90ae6000443d81a9116a000c45686eb002e0ed400288b1098e09340ef88a9111e210c00e837909d210440f481f10b56002406c801a803b10c401685f111620ef41db83b509e621ec19c869b067e080414388ab003a0f9411887890f161e4448e81651226204453c813f1b16073c2908730803b1a6c19c85f1116206a445a84f30862007426885ab007604fc2ab88870a4601ac24e80090d16330a01dc2010d36202440a89210f26171c111857d140d00b61ac8181073a25744da401d8be210c40068bfd198e18ec3f287c512de08fc401803b0a66115a002c00110f6005c1db83b500221c4c45c8573035222d42798431000622b4240801d07b21a646578021111e00142fc81ed013616c42c683490012221c0568c2280431494295869907b21794218800d17fa331c31d8cd91b1630b46f4400d8bca20f442089210fa6014c006401d80221c4c45c8573035222d422c8003115a0de407a84b109d2104413988331a65005e0088713117215cc000887b035222d42798459086211943f7879b0fc60074447831f03be17e40f688b107ba0f5400b83db084618e43088171054e19a200ec0110ae6000c456800110f61c4c45c84f308ca1fb44068a550302362c3f787e30f361fa40d488b508620acc2f88bfd154a2f741f786390c2a188401a83d7002e331c2de85bf07b225bc3a388b10d6e30244258bff11510046000887b000622b4008801d094e030c26584cd116222bc2208021116a06a41dd88b90046223c3618431119611944ac87ef0a461f8c636870880470c7c1fd402199d60cdc18b8398803b050c0154011800221ec00188ad0bca00440158ceb009a223c42188a90402007401088b9067e22ac367804b0a4614e445883d900461e2441e823104c200b4457803f07da19ac164863911421c2c4e9829f110e15b444b403f87b21a6c10085e517c20d441ac83570e161d1c31c85c90cd61994415842d0c2a1f9c0cd87c4805b00b401f404b8e1a1c246e682a30c72067c2bc84290cd6072c41e403f8d360804291853911620f645f0816f06a21fec025870a80430074008800110f600ac02688a90d3633ac4478201000622b442185e50d860084457802d007e148c29c88b107b22f840b783510ff630cc025c7d50c72172201fc6c30e1a1c241518da106d900b634d8201067212ac458853909461c246e680c10c720bac68187a307ce2d42010c6c31522143c20d80ab087a14dc040401d8022000443d802b009a22a400188ad19d6210c4478339003a1b0c01084b5095e22bc4588ca5005e221c1a988aa8043000443d801d0d8600440158ceb111e01344548201000622b442185e5005a008c1ec88b1004218e46548b610dc5008600188ad000221ec2f2801d002200ac6758843111e00b4490891d086201344548bfd1206211c6e688110a46369c0b04011800221ec2f28003115a129c06184cb099a))) (q (ReplayFast.packedGroup 6 0x3c456831b097610c4454801b0d2e007436e885f01922174431886510ce149c43587d30fc620446608bdb136a12b40bd80f307ae00841f8400d800e22bc00088bb097610c400788ad09ea029453f82bb1312004c447880b116a030418d82c70686352c1a588ab0c2222844d98248800f000445d84bb0862003c4568459002222c456c8db30a5200344548311000e0cdc3538553116a1774447803d004a22ac35f8027117200a444381870abe202440a886b0e7e1e4c6ec86f901fe00c41a880c1061207dc01b822f03ae3002014c2f900c9009e01288ab000222ec00788ad002236cc00688a9000e0c4419b88b518f60d0427d8092804b000445d800f115a0034454800706220dbc4d981d91b51003600888b1000222ec0668b47001a22aa003c0011176003c4c086b3002222c42948db315b20f740768431115a0c4400380150d3e00bc23a8473004a22d404b85eb18f6186c27d8bf7110e18e41ae821b0332054a012c4710d3e0cec1e684e5068e300c305884c802b0f840134011897603b400088bb0862003c45684bf089600a400888ab0d7e0054013802d11520c441f083390d2618fc61089570a4605dc4be854509ce137c01281bf085d00b600088bb0d7e120400788ad0d2e279c1b1822d0f421d943e7887103ce2ccc5b98b8507c224bc18d8b05111d005600088bb0052004445586bf089612fc24084bb001e22b44bb8c15063622a44478697059e00f45e58015045a087c0f38bb10f9e09fa014c44b097e000445d84bb0862003c45680c1093e255c291817307ae0ce40148c150d4a154c0a188a90bba223c45a8697019200f458284570f9e1f4c0c3818d045a203444388ab1a8e11bc6cf88b88053000445d800f115a260401386b307c20e8418d8311111e22a458286970f9e08b443588ab0dea0cbc31c80710495004625f80011176003c4568011005a009c454831106de26cc6d482db1a6a0f8467980e314a6116c610817313461512008c4bf000222ec25d800f115a25dc60a831b1152223c01e801501fe03f40bd8187013a221c69889c909ce22e401487cf123a05440088c7b1169005625f80ed0eca1dac0a8879b02862c141eb88de801b00b400088bb086212ec34b82e5001e22b445883dd1b660054294855306d6223c006803d0be222d401987650ed61da43fa886b0f36203424483f9183219e422383b9031a0c92019c0011176003c4568553111e17c401e84310976079c07f8187110e11bc45c8d9f18f500b600088bb001e260435980290f9e1f643e9886b02ba1cfc40681e7005a22c400a8beb009e0da431e84f70b5d00b625d80011176003c4c0843100521f4c4068239110e21043ec873f0f9e12fc013802d07c233cc0a8888e805b12fc013844b000222ec00788ad130210c425d83a70636223c01e85f101fa0b2404e88a108f601ac09483cd001100a600088bb0d6612ec076869705ca003c456802d160a223c18d802909aa12fc45880150a5205f41b580770fea25040c6880910e2013c5f584f709d63312014c001117636cc19c8db9076a00a2016c0ed05ca000445d800f115a0f5c016888f063600cc6d984bf19e61022019c0011176003c456831b07ae1a5c26a820f06e612fc45880150a520dac01a802f08e200cc45a833b13fa06dc3fe8690806710c425d85eb18f60fe401c8d9e805f000401988b50bd600ba01ac3d700020ed41f1802f116a00ce19d814e805f000445d86b30862186c63d8bf709ce13ec31c8887068e36946be402d800222ec21884bb01da1a5c1728225007a17c41fc83b5005222c46d980150a5200341b588b50c3631ec6918d9e805312fc2258afa801b0de40b5400385ca000445d800f115a1164001800d130206a445a801d111e00143b2876b02a21e6c5838072803b10c427986b30972116434b82e50636006c36e885f10ba21a4431886510ce14b4293886b0e7e1f4c3f687e31022079c660876f095a05ec1eb801d00430edc66286f7144619a200ec4b911aa377200dc6110c4609244504013830e029415d8bf101f5003600188ab000222ec00788ad001a223c2a78017116a2f3c443400d800612e400088bb007a00143b5879b001a0eec2f78a72801b000445d8003000a1da4406876b0f360a443b289210972116445a800d0be2089417283a507ae01cc11d82011266071c379806e801b22d400088bb000600143b389130eca21ac45584b9003600341de81e31bba139c38288b8801b000445d88ab001a000c002876510d622d400d876b0f361d9c4898769007a12e434b801d06d20dac009874f028e1f341008a12803b1a5c17782eb18d6017c16982d103fa1d345a58b77122e1dcc092401b8d2e029c050801305de0bac11d867b03ee3484125852d1999004e34b836b1726348467f4005807a12e434b81e701fa2ec405380a11a420bac13482f0800722ac00688b10972000445d800f115a162426185490d4a0c6c2ee888f007a000c44380a501fa1d943b38005116a05441bc40059032244c00088bb001e22b42c484b9077628fc5b38dab03b6004c02388b88007000445d800f115a003445885490636223c01e84c30b1206b400e88b9002222d4001800480231a942ee80011176003c4568379047608041a8815117361e2411840058972000400288ba801b12e422c800111760b9400788ad0902) (q (ReplayFast.packedGroup 6 0x16240018553000e0cdc0a183110b3613240394007800222ec00788ad000a16240018553111e17c445a809f00f221ec359861b007a006425384c3099222c456c88af011e09941dd801f09ce13f427688870fee1f4441f886f035a0fe421484350aee148c37e80cb0261000e00280011176001c43d8003116a01e400c84a70986132445888af14ca007c4124003800e21ec19c80011176003c45680050b12000c45784c9182a22a4004888f1b6a0804458816302ce112c4ab85230a6a138c1e38095053207bc455400986360ca2001c00710f6000445d863f001e22b40028589002a22c4004888f19a622a456a80cd0ffe25043d388710442000a004c0011176004400a88b10a62001c43d84b9001a22e466583d90d66179431f8693001e22b401e8db5002632e445480c10622010c4d9800b076a0edc1de88ab04b217244128827001100560088523000222ec00688b90d66001c43d8339001e22b400285890986128c24e854f182a0304229888f1152054412f80e504021e241a881a11736071a008c00d1172000445d86b3000e21ec25c85e50c7e1a4c00788ad000a16245be887710de21d443987a70f26244c49387e70faa2eb40b788b10986153c60a888f1152080449d890304c2161c2c2836906d62e4c4b78d0101310036003887b0972179400088bb0c7e1a4c002800f115a003426188b107b21104008888f007a36d4454831103ea22ac35f801507160384022827b0ff60d9c3cd87d50ad60fd42e4839b00a6101c21a83bd03f6002c33f896f0e8e1c9c680812101190056003887b000a003426188b10022223c6da88a9000222ec00788ad062207d4455803d07b212e42f2863f0d2614bc298801300161724412882b0faa1f5c2b583f5080e10d41da83bd104e00244398b428013001c43d80c714f6030400088bb0d7e003c45683110c7e0d441b2830512de005434682df05ba082430880091986228200ac96f04ae3002005c0c103ee07ec0ff830706120b7c16e8ab1001201a40058c00802700f41ec84b90bca18fc3498c75154e03bc3e787fb03fe15ac1fa87d5080e10d41994011800a000445d800f115a16242a7400d800222ec00788ad130a000445d800f115a00142c48c151152001c43d863f0d26223c6da88b1001a148c29a8b611a5a22ac35f83631a4e251437f400d800a000445d800f000e21ec4568589182a22a44478db5116200f425c833900ea128c28b80c1110e0544052808a800f179400088bb0c7e1a4c00788ad000a162418e809f099a06cc51986ad182a22c42fc88a907b2223c100817901be20ac45c87e704ba22bc077816f0182148c08d807d0091001600088bb000a21ec0068db3098e00ac166800510f6000445d800d1b66131c0158339050e001c359800f115a0c744478011115e30842258d4112ae148c03087db115203045be85450012080443b84df0f4e083410b4011800a21ec00088bb001a36cc263863f0d260ce400386b30862003c25a84f312fa148c2938ad30946127445480c1087e08041e186230c4218546f287e518b21ecc41e883f108e247448988110219003600380011176003c456800510f60c740068015099622bc1ef81a91169003600380011176003c456800510f60c7419b8923048a22d2003c0011176003c456800510f60c7421888b9130228cc4588db3095e14a401183371246223c45a88af0776378422088a112b2139c58588ca800b000445d8431001e22b4006888700220014447831b000e22e44c085531b1e17941a885a70c22373a003c005111e000445d80110d7e00344438007115e03b400788ad09e606a445a80130dba249c00388af09e6000445d80110d7e003c45680ed001a221c002888f035222d400986dd10ba17e418d883f19820cec02e88a9092e085421940138c22188c5e388a0800b000445d80110d7e001c45784bb086200f42f8800509e606a445a801707ae12b4349863f12fa00741fc83b7077a004c405883f17b63304663801a802713cc21884bb0d2618fc4be85270a5a244c4938b270dba18540c9890f03f6004a00ec4f30d7e1f3c3e887d310d6249c4068b85175a1b745ed801a802f13cc25d8b050a361f443e9817f124e20344208bad0dba351c30a82a50a4e064c62c4005801a221c00088bb001e22e44c0800500fe22d2002c5f1007a000445d80110d7e00344438007115e12ec218800f115a0eec6f083f911421f3c3ec87d105f224743d4886b0e7e014451f88a9044200145d881d705820b3c0af863d018a096c293872b176900460068887000e22bc00088bb001e22b44558011111e005c45c89811a5a0954364851f0a16100c5b08dbb116a378445040179156001c45780011176005c4548011111e17c425d843109e606a445a801d002608041bc83cb0f46203c3f7800317b6078c581401d800e22bc45580011176005c4548011111e003425d800f055e0ad4154801d0006032414487b10699007627986b30f3e1e944938811175a1b746a3801b8c2a2cb200bc011111e000445d800f115a00344438007115e0c444d9836f1b5221140fb81d9130206a445a8013054e0abc1d488a10b560502009c4f30d6617c401e84bb04621e2c3c8878d124e20444208bad0dba0a9462c4011800222ec00788ad001a221c00b8981058a001c45781a9116a13cc00088bb0d66) (ReplayFast.packedGroup 0 0x222ec00788ad000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1568646 : (runProg 6 (evenMask 217) (s1568646,get4 s1568646 0) p1568646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h36 h56 h58 h64 h90 h100 h122 h123 h124
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s1568646 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3737,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z926,(R u101 Z1901 101),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z369 71),Z3954,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1127 u94 94),Z2170,(R u57 Z2928 57)⟩,⟨(R Z572 u28 28),Z1388,Z2356,Z3239⟩,⟨Z768,Z1590,(R u57 Z2493 57),Z3500⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3783,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z968 u67 67),(R u101 Z1939 101),(R u56 Z2767 56)⟩,⟨⟨Z444,(R (R Z3999 u26 26) u90 90),Z444,Z444⟩,(R u71 Z1174 71),(R Z2220 u123 123),(R u124 Z3097 124)⟩,⟨Z618,(R Z1441 u90 90),Z2376,(R u124 Z3309 124)⟩,⟨Z794,Z1639,(R Z2563 u58 58),Z3575⟩⟩,⟨⟨⟨Z179,Z3828,Z179,Z179⟩,Z1012,(R u57 Z2067 57),(R u56 Z2813 56)⟩,⟨⟨Z493,Z4043,Z493,Z493⟩,Z1220,Z2253,(R u57 Z3123 57)⟩,⟨Z680,(R u30 Z1509 30),Z2427,Z3341⟩,⟨(R u1 Z823 1),Z1729,Z2613,Z3618⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3875,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1058,Z2130,(R u56 Z2869 56)⟩,⟨⟨Z535,Z4139,Z535,Z535⟩,(R u121 Z1279 121),(R u101 Z2317 101),(R Z3205 u122 122)⟩,⟨(R u7 Z722 7),Z1564,(R Z2461 u64 64),Z3427⟩,⟨(R Z889 u26 26),(R u36 Z1819 36),(R u36 Z2650 36),Z3666⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3758,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R Z943 u3 3),(R u37 Z1907 37),(R u101 Z2736 101)⟩,⟨⟨(R u1 Z389 1),Z3972,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1137 7),Z2193,(R u121 Z2941 121)⟩,⟨Z577,(R Z1392 u123 123),Z2362,(R Z3258 u123 123)⟩,⟨Z774,Z1595,(R u121 Z2516 121),Z3508⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,(R u65 Z71 65),(R u65 Z71 65)⟩,Z973,Z2011,Z2786⟩,⟨⟨(R Z461 u26 26),(R (R Z4017 u26 26) u90 90),(R Z461 u26 26),(R Z461 u26 26)⟩,(R u56 Z1189 56),Z2224,(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨Z631,Z1487,Z2388,Z3321⟩,⟨Z798,(R Z1653 u94 94),Z2579,Z3589⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z3832,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,Z1018,(R u57 Z2080 57),(R Z2832 u39 39)⟩,⟨⟨Z499,Z4050,Z499,Z499⟩,(R Z1232 u120 120),(R u124 Z2261 124),(R u121 Z3138 121)⟩,⟨(R Z699 u94 94),(R u30 Z1516 30),(R Z2434 u103 103),Z3385⟩,⟨(R u65 Z847 65),Z1756,Z2619,Z3644⟩⟩,⟨⟨⟨Z334,Z3879,Z334,Z334⟩,(R Z1073 u69 69),(R Z2141 u58 58),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R Z544 u67 67),Z4145,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1358,Z2330,(R (R Z3210 u94 94) u122 122)⟩,⟨(R u71 Z736 71),Z1571,Z2468,Z3434⟩,⟨Z897,(R u36 Z1829 36),(R u36 Z2657 36),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3762,(R u1 Z40 1),(R u1 Z40 1)⟩,Z948,(R u37 Z1913 37),Z2753⟩,⟨⟨(R u65 Z418 65),Z3982,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1158 71),Z2198,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z586,(R u124 Z1427 124),Z2368,(R Z3263 u123 123)⟩,⟨Z778,Z1603,(R u121 Z2529 121),Z3514⟩⟩,⟨⟨⟨Z155,Z3803,Z155,Z155⟩,(R Z995 u28 28),(R u56 (R u36 Z2028 36) 56),Z2798⟩,⟨⟨Z473,(R (R Z4026 u26 26) u90 90),Z473,Z473⟩,(R u56 Z1197 56),Z2230,Z3105⟩,⟨(R Z651 u69 69),(R Z1495 u94 94),Z2401,Z3325⟩,⟨Z802,Z1657,(R Z2591 u122 122),Z3602⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3840,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1022,(R u121 Z2102 121),Z2850⟩,⟨⟨Z512,Z4073,Z512,Z512⟩,(R u57 Z1250 57),Z2276,(R u121 Z3149 121)⟩,⟨(R Z703 u94 94),Z1553,Z2439,Z3395⟩,⟨(R u65 Z856 65),(R (R Z1760 u97 97) u100 100),Z2633,Z3653⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3883,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1106,Z2145,(R u57 Z2920 57)⟩,⟨⟨Z548,Z4151,Z548,Z548⟩,(R Z1365 u28 28),Z2340,Z3230⟩,⟨(R u71 Z745 71),Z1581,Z2482,Z3443⟩,⟨Z909,(R u36 Z1840 36),(R u56 (R u36 Z2666 36) 56),Z3713⟩⟩⟩,⟨⟨⟨⟨Z61,Z3776,Z61,Z61⟩,Z958,(R u101 Z1934 101),Z2758⟩,⟨⟨(R u65 Z431 65),Z3993,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1167 71),Z2207,(R u57 Z3013 57)⟩,⟨Z596,Z1437,Z2372,(R u124 Z3297 124)⟩,⟨Z787,(R u30 Z1609 30),Z2551,Z3524⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3823,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1003,Z2052,Z2806⟩,⟨⟨Z484,(R (R Z4032 u26 26) u90 90),Z484,Z484⟩,Z1209,(R u36 Z2238 36),(R u57 Z3112 57)⟩,⟨(R u30 Z668 30),Z1499,Z2414,Z3334⟩,⟨Z809,(R u36 Z1724 36),Z2601,Z3614⟩⟩,⟨⟨⟨Z290,Z3866,Z290,Z290⟩,(R Z1044 u5 5),Z2117,(R (R Z2857 u103 103) u120 120)⟩,⟨⟨Z523,Z4132,Z523,Z523⟩,(R Z1256 u26 26),(R u101 Z2307 101),(R u30 Z3168 30)⟩,⟨(R u7 Z713 7),Z1559,Z2457,Z3413⟩,⟨Z871,(R u36 Z1773 36),(R Z2645 u123 123),Z3660⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3940,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1121,(R Z2166 u122 122),(R u57 Z2924 57)⟩,⟨⟨(R Z567 u28 28),Z4161,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1373,Z2344,(R Z3234 u64 64)⟩,⟨(R u71 Z751 71),Z1585,Z2486,Z3469⟩,⟨Z919,(R u36 Z1844 36),(R u124 Z2688 124),Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3752,(R u65 Z21 65),(R u65 Z21 65)⟩,Z932,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2722⟩,⟨⟨(R u71 Z370 71),Z3958,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1128 u94 94),Z2181,(R (R u57 Z2929 57) u58 58)⟩,⟨Z573,(R Z1389 u123 123),Z2358,Z3240⟩,⟨Z769,Z1591,(R u57 Z2497 57),Z3501⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z969 u67 67),(R u101 Z1940 101),(R u56 Z2768 56)⟩,⟨⟨Z451,Z4001,Z451,Z451⟩,(R u71 Z1175 71),(R Z2221 u123 123),(R u124 Z3098 124)⟩,⟨(R Z621 u5 5),Z1447,Z2382,(R Z3314 u120 120)⟩,⟨Z795,Z1641,(R Z2565 u58 58),Z3577⟩⟩,⟨⟨⟨Z181,Z3829,Z181,Z181⟩,Z1014,(R u57 Z2070 57),(R u56 Z2815 56)⟩,⟨⟨Z494,Z4044,Z494,Z494⟩,Z1222,(R u124 Z2255 124),(R u121 Z3132 121)⟩,⟨Z682,(R u30 Z1510 30),(R Z2430 u103 103),Z3372⟩,⟨(R u1 Z827 1),Z1732,Z2615,Z3619⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3876,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1060,Z2135,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z538,Z4140,Z538,Z538⟩,(R u121 Z1280 121),(R u101 Z2320 101),(R (R Z3206 u94 94) u122 122)⟩,⟨(R u7 Z723 7),Z1566,Z2462,Z3430⟩,⟨(R Z890 u26 26),(R u36 Z1821 36),Z2651,Z3668⟩⟩⟩,⟨⟨⟨⟨Z35,Z3759,Z35,Z35⟩,Z944,(R u37 Z1908 37),(R u101 Z2740 101)⟩,⟨⟨(R u1 Z401 1),Z3973,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u7 Z1139 7),Z2194,(R u121 Z2942 121)⟩,⟨Z579,(R Z1393 u123 123),Z2365,(R Z3259 u123 123)⟩,⟨Z775,Z1597,(R u121 Z2519 121),Z3509⟩⟩,⟨⟨⟨Z87,Z3791,Z87,Z87⟩,Z982,(R u36 Z2022 36),Z2788⟩,⟨⟨(R Z465 u26 26),(R (R Z4018 u26 26) u90 90),(R Z465 u26 26),(R Z465 u26 26)⟩,(R u56 Z1191 56),(R u36 Z2225 36),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨Z635,Z1489,Z2389,Z3322⟩,⟨Z799,(R Z1654 u94 94),Z2580,Z3591⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z3833,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,Z1019,(R u121 Z2093 121),Z2843⟩,⟨⟨Z500,Z4070,Z500,Z500⟩,(R Z1233 u120 120),(R u124 Z2265 124),(R u121 Z3142 121)⟩,⟨Z700,(R u30 Z1520 30),Z2435,Z3386⟩,⟨(R u65 Z849 65),Z1757,Z2626,Z3645⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3880,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1075 u69 69),(R Z2142 u58 58),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R Z545 u67 67),Z4146,(R Z545 u67 67),(R Z545 u67 67)⟩,(R Z1362 u28 28),Z2332,Z3211⟩,⟨(R u71 Z739 71),Z1572,Z2471,Z3436⟩,⟨Z902,(R u36 Z1834 36),(R u56 (R u36 Z2659 36) 56),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,Z950,Z1931,(R u56 Z2754 56)⟩,⟨⟨(R u65 Z424 65),Z3984,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1161 71),Z2201,(R u57 Z3010 57)⟩,⟨Z593,Z1428,Z2369,(R u124 Z3291 124)⟩,⟨Z780,Z1604,(R u121 Z2532 121),Z3515⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3805,(R u36 Z156 36),(R u36 Z156 36)⟩,(R Z996 u28 28),(R u36 Z2029 36),Z2799⟩,⟨⟨Z477,(R (R Z4027 u26 26) u90 90),Z477,Z477⟩,(R u56 Z1200 56),(R u36 Z2232 36),(R u57 Z3106 57)⟩,⟨Z652,(R Z1496 u94 94),(R Z2408 u39 39),Z3327⟩,⟨Z803,(R Z1658 u94 94),(R Z2592 u122 122),Z3604⟩⟩,⟨⟨⟨Z284,Z3841,Z284,Z284⟩,Z1023,(R u121 Z2106 121),(R (R Z2853 u103 103) u120 120)⟩,⟨⟨(R Z515 u3 3),Z4074,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u57 Z1251 57),(R u37 Z2278 37),(R u121 Z3150 121)⟩,⟨(R Z704 u94 94),Z1554,Z2442,Z3397⟩,⟨Z859,(R (R Z1761 u97 97) u100 100),(R Z2641 u123 123),Z3654⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3884,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1109,Z2154,(R u57 Z2921 57)⟩,⟨⟨Z551,Z4153,Z551,Z551⟩,(R Z1366 u28 28),Z2341,Z3231⟩,⟨(R u71 Z746 71),Z1582,Z2483,Z3445⟩,⟨(R Z912 u90 90),(R u36 Z1841 36),(R u124 Z2675 124),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3778,(R u65 Z62 65),(R u65 Z62 65)⟩,Z961,(R u101 Z1936 101),(R u56 Z2764 56)⟩,⟨⟨Z436,Z3994,Z436,Z436⟩,(R u71 Z1169 71),Z2209,(R u57 Z3014 57)⟩,⟨Z597,(R u124 Z1438 124),Z2373,(R u124 Z3302 124)⟩,⟨Z788,(R u30 Z1620 30),Z2554,Z3559⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3824,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1005,(R (R (R Z2058 u100 100) u103 103) u120 120),(R u56 Z2807 56)⟩,⟨⟨(R Z487 u90 90),(R (R Z4033 u26 26) u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,Z1210,(R u36 Z2241 36),(R u57 Z3116 57)⟩,⟨(R u30 Z671 30),(R u30 Z1502 30),Z2415,Z3335⟩,⟨Z811,(R u36 Z1726 36),Z2604,Z3615⟩⟩,⟨⟨⟨Z293,Z3868,Z293,Z293⟩,(R Z1046 u5 5),Z2124,(R u56 Z2862 56)⟩,⟨⟨Z525,Z4133,Z525,Z525⟩,(R u121 Z1274 121),(R u101 Z2310 101),(R u30 Z3178 30)⟩,⟨(R u7 Z714 7),Z1560,(R Z2458 u64 64),Z3415⟩,⟨Z877,(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z2646 u123 123),Z3661⟩⟩,⟨⟨⟨(R u71 Z366 71),(R (R Z3942 u26 26) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1123 u94 94),(R Z2167 u122 122),(R u57 Z2925 57)⟩,⟨⟨(R Z569 u28 28),Z4167,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1378,Z2345,(R Z3235 u64 64)⟩,⟨Z758,Z1586,Z2487,Z3489⟩,⟨Z921,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z2696 u100 100) u120 120),Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3754,(R u65 Z22 65),(R u65 Z22 65)⟩,Z935,Z1905,(R u101 Z2729 101)⟩,⟨⟨Z386,Z3959,Z386,Z386⟩,Z1129,Z2188,(R u121 Z2939 121)⟩,⟨Z575,(R Z1390 u123 123),Z2359,Z3246⟩,⟨Z770,Z1592,(R u57 Z2499 57),Z3505⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3786,(R u65 Z69 65),(R u65 Z69 65)⟩,Z970,(R u101 Z1941 101),Z2770⟩,⟨⟨Z453,Z4008,Z453,Z453⟩,Z1177,(R Z2222 u123 123),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨(R Z624 u5 5),Z1473,Z2383,Z3318⟩,⟨Z796,Z1642,(R Z2567 u58 58),Z3578⟩⟩,⟨⟨⟨Z184,Z3830,Z184,Z184⟩,Z1016,(R u57 Z2074 57),Z2817⟩,⟨⟨Z496,Z4045,Z496,Z496⟩,Z1225,Z2256,(R u121 Z3136 121)⟩,⟨Z685,(R u30 Z1514 30),(R Z2432 u103 103),Z3382⟩,⟨(R u65 Z840 65),(R Z1737 u33 33),Z2616,Z3620⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3877,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1067,(R Z2138 u58 58),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R Z540 u67 67),Z4141,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1341,Z2325,(R (R Z3207 u94 94) u122 122)⟩,⟨Z728,Z1568,Z2463,Z3432⟩,⟨Z891,(R u36 Z1822 36),(R u56 (R u36 Z2653 36) 56),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3760,(R u1 Z37 1),(R u1 Z37 1)⟩,Z945,(R u37 Z1910 37),(R u101 Z2742 101)⟩,⟨⟨Z410,Z3979,Z410,Z410⟩,(R u7 Z1148 7),Z2195,(R u121 Z2943 121)⟩,⟨Z581,Z1425,Z2366,(R Z3260 u123 123)⟩,⟨Z776,Z1598,(R u121 Z2523 121),Z3510⟩⟩,⟨⟨⟨Z141,Z3792,Z141,Z141⟩,(R Z992 u28 28),(R u56 (R u36 Z2023 36) 56),Z2796⟩,⟨⟨Z467,(R (R Z4019 u26 26) u90 90),Z467,Z467⟩,Z1193,Z2227,(R u124 (R Z3103 u123 123) 124)⟩,⟨Z644,Z1490,Z2392,Z3323⟩,⟨Z800,(R Z1655 u94 94),(R Z2588 u122 122),Z3595⟩⟩,⟨⟨⟨Z247,Z3835,Z247,Z247⟩,Z1020,(R u121 Z2096 121),Z2845⟩,⟨⟨Z503,Z4071,Z503,Z503⟩,Z1235,(R u124 Z2268 124),(R u121 Z3143 121)⟩,⟨(R Z701 u94 94),(R u30 (R Z1521 u26 26) 30),Z2436,Z3388⟩,⟨(R u65 Z851 65),Z1758,Z2627,Z3651⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3881,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1076,(R Z2143 u58 58),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z546,Z4147,Z546,Z546⟩,(R Z1363 u28 28),Z2335,Z3225⟩,⟨(R u71 Z740 71),Z1579,Z2473,Z3437⟩,⟨Z903,(R u36 Z1836 36),(R u56 Z2660 56),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,Z952,(R u101 Z1932 101),(R u56 Z2755 56)⟩,⟨⟨(R u65 Z427 65),Z3991,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1163 71),Z2203,(R u57 Z3011 57)⟩,⟨Z594,(R u124 Z1429 124),Z2370,Z3294⟩,⟨Z782,Z1606,Z2541,Z3519⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3806,(R u36 Z157 36),(R u36 Z157 36)⟩,Z999,(R u56 (R u36 Z2030 36) 56),(R Z2800 u120 120)⟩,⟨⟨Z479,(R (R Z4028 u26 26) u90 90),Z479,Z479⟩,(R u56 Z1201 56),(R u36 Z2234 36),(R u57 Z3110 57)⟩,⟨Z653,(R Z1497 u94 94),Z2409,Z3328⟩,⟨Z804,Z1712,(R Z2593 u122 122),Z3610⟩⟩,⟨⟨⟨Z287,Z3854,Z287,Z287⟩,Z1032,(R u121 Z2109 121),(R (R Z2855 u103 103) u120 120)⟩,⟨⟨(R Z519 u3 3),Z4077,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u57 Z1253 57),Z2299,Z3158⟩,⟨Z705,Z1557,Z2444,Z3399⟩,⟨Z864,(R (R Z1762 u97 97) u100 100),(R Z2642 u123 123),Z3656⟩⟩,⟨⟨⟨Z360,Z3885,Z360,Z360⟩,Z1112,Z2158,(R u57 Z2922 57)⟩,⟨⟨Z557,Z4157,Z557,Z557⟩,Z1367,Z2342,(R Z3232 u64 64)⟩,⟨(R u71 Z748 71),Z1583,Z2484,Z3463⟩,⟨(R Z916 u90 90),(R u36 Z1842 36),Z2677,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3780,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z964 u67 67),(R u101 Z1937 101),(R u56 Z2765 56)⟩,⟨⟨Z440,Z3997,Z440,Z440⟩,(R u71 Z1171 71),(R Z2217 u123 123),(R u57 Z3015 57)⟩,⟨Z598,(R u124 Z1439 124),Z2374,(R u124 Z3303 124)⟩,⟨Z790,(R (R Z1631 u28 28) u64 64),Z2560,Z3572⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3826,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1009,(R (R (R Z2060 u100 100) u103 103) u120 120),(R u56 Z2808 56)⟩,⟨⟨(R Z490 u90 90),Z4035,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1213,Z2250,(R u57 Z3117 57)⟩,⟨(R u30 Z672 30),(R u30 Z1503 30),Z2418,Z3337⟩,⟨(R u1 Z814 1),(R u36 Z1727 36),Z2606,Z3616⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3873,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1051,Z2126,(R u56 Z2863 56)⟩,⟨⟨Z526,Z4134,Z526,Z526⟩,(R u121 Z1276 121),(R u101 Z2311 101),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u7 Z716 7),Z1562,(R Z2459 u64 64),Z3417⟩,⟨Z880,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z2647,Z3663⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3945,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1124 u94 94),(R Z2168 u122 122),(R u57 Z2926 57)⟩,⟨(R Z570 u28 28),Z1381,Z2346,(R Z3236 u64 64)⟩,⟨Z764,Z1588,Z2488,Z3491⟩,⟨Z922,(R u101 Z1891 101),Z2700,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z940 u3 3),(R u37 Z1906 37),(R u101 Z2732 101)⟩,⟨⟨Z387,(R (R Z3962 u26 26) u90 90),Z387,Z387⟩,(R u7 Z1135 7),Z2191,(R u121 Z2940 121)⟩,⟨Z576,(R Z1391 u123 123),Z2361,Z3247⟩,⟨Z771,Z1594,(R u57 Z2503 57),Z3506⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3787,(R u65 Z70 65),(R u65 Z70 65)⟩,Z971,Z1957,Z2784⟩,⟨⟨Z455,Z4010,Z455,Z455⟩,Z1182,Z2223,(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨Z628,Z1485,Z2385,Z3319⟩,⟨Z797,Z1651,Z2570,Z3579⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3831,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,Z1017,(R u57 Z2076 57),Z2824⟩,⟨⟨Z497,Z4049,Z497,Z497⟩,(R Z1231 u120 120),(R u124 Z2259 124),(R u121 Z3137 121)⟩,⟨Z687,(R u30 Z1515 30),(R Z2433 u103 103),Z3384⟩,⟨(R u65 Z843 65),Z1755,Z2618,Z3635⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3878,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z1072 u69 69),(R Z2140 u58 58),(R u56 Z2882 56)⟩,⟨⟨(R Z541 u67 67),Z4142,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1352,Z2329,(R (R Z3209 u94 94) u122 122)⟩,⟨(R u71 Z733 71),Z1569,Z2464,Z3433⟩,⟨Z894,(R u36 Z1827 36),(R u56 Z2654 56),Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3761,(R u1 Z38 1),(R u1 Z38 1)⟩,Z947,(R u37 Z1911 37),Z2748⟩,⟨⟨(R u65 Z415 65),(R (R Z3981 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1149 7),Z2197,(R u121 Z2944 121)⟩,⟨Z583,Z1426,Z2367,(R Z3262 u123 123)⟩,⟨Z777,Z1600,(R u121 Z2525 121),Z3512⟩⟩,⟨⟨⟨Z153,Z3801,Z153,Z153⟩,(R Z994 u28 28),(R u56 Z2025 56),Z2797⟩,⟨⟨Z470,(R (R Z4025 u26 26) u90 90),Z470,Z470⟩,(R u56 Z1195 56),(R u36 Z2228 36),(R u124 (R Z3104 u122 122) 124)⟩,⟨(R Z647 u69 69),(R Z1494 u94 94),Z2394,Z3324⟩,⟨Z801,(R Z1656 u94 94),(R Z2589 u122 122),Z3599⟩⟩,⟨⟨⟨Z258,Z3837,Z258,Z258⟩,Z1021,(R u121 Z2100 121),Z2847⟩,⟨⟨Z509,Z4072,Z509,Z509⟩,(R u57 Z1248 57),(R Z2271 u100 100),(R u121 Z3144 121)⟩,⟨(R Z702 u94 94),(R u30 (R Z1525 u26 26) 30),Z2437,Z3390⟩,⟨(R u65 Z853 65),(R (R Z1759 u97 97) u100 100),Z2630,Z3652⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3882,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u30 Z1087 30),Z2144,(R u57 Z2919 57)⟩,⟨⟨Z547,Z4148,Z547,Z547⟩,(R Z1364 u28 28),Z2339,Z3229⟩,⟨(R u71 Z742 71),Z1580,Z2480,Z3439⟩,⟨Z906,(R u36 Z1839 36),(R u36 Z2663 36),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3775,(R u1 Z45 1),(R u1 Z45 1)⟩,Z956,(R u101 Z1933 101),(R u56 Z2757 56)⟩,⟨⟨(R u65 Z428 65),Z3992,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1165 71),Z2205,(R u57 Z3012 57)⟩,⟨Z595,(R u124 Z1430 124),Z2371,(R u124 Z3296 124)⟩,⟨Z785,(R u30 Z1608 30),Z2548,Z3522⟩⟩,⟨⟨⟨Z158,Z3820,Z158,Z158⟩,Z1000,(R u56 Z2031 56),(R Z2802 u120 120)⟩,⟨⟨Z481,(R (R Z4029 u26 26) u90 90),Z481,Z481⟩,(R u56 Z1202 56),Z2236,(R u57 Z3111 57)⟩,⟨(R u30 Z664 30),(R Z1498 u94 94),Z2411,Z3333⟩,⟨Z808,(R u36 Z1723 36),Z2594,Z3613⟩⟩,⟨⟨⟨Z289,Z3861,Z289,Z289⟩,Z1041,(R Z2112 u97 97),(R (R Z2856 u103 103) u120 120)⟩,⟨⟨Z522,Z4078,Z522,Z522⟩,(R u57 Z1254 57),(R u101 Z2304 101),(R u30 Z3167 30)⟩,⟨(R u7 Z710 7),Z1558,(R Z2456 u64 64),Z3410⟩,⟨Z868,Z1765,(R Z2644 u123 123),Z3658⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3886,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1115,(R Z2164 u122 122),(R u57 Z2923 57)⟩,⟨⟨Z564,Z4160,Z564,Z564⟩,Z1372,Z2343,(R Z3233 u64 64)⟩,⟨(R u71 Z749 71),Z1584,Z2485,Z3467⟩,⟨Z917,(R u36 Z1843 36),(R u124 Z2682 124),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3782,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z966 u67 67),(R u101 Z1938 101),(R u56 Z2766 56)⟩,⟨⟨Z441,Z3998,Z441,Z441⟩,(R u71 Z1172 71),(R Z2219 u123 123),(R u124 Z3095 124)⟩,⟨Z606,(R u124 Z1440 124),Z2375,Z3306⟩,⟨Z791,Z1638,(R Z2562 u58 58),Z3574⟩⟩,⟨⟨⟨Z178,Z3827,Z178,Z178⟩,Z1011,Z2064,(R u56 Z2811 56)⟩,⟨⟨(R Z491 u90 90),Z4042,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1219,(R u124 Z2252 124),(R u57 Z3118 57)⟩,⟨Z679,(R u30 Z1504 30),Z2420,Z3339⟩,⟨(R u1 Z817 1),(R u36 Z1728 36),Z2611,Z3617⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3874,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1054,Z2128,(R u56 Z2866 56)⟩,⟨⟨Z529,Z4135,Z529,Z529⟩,(R u121 Z1277 121),(R u101 Z2316 101),Z3198⟩,⟨(R u7 Z720 7),Z1563,(R Z2460 u64 64),Z3424⟩,⟨(R Z885 u26 26),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R u56 Z2648 56),Z3665⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3951,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1126 u94 94),(R Z2169 u122 122),(R u57 Z2927 57)⟩,⟨(R Z571 u28 28),Z1384,Z2348,Z3237⟩,⟨Z765,Z1589,(R u57 Z2490 57),Z3495⟩,⟨Z924,(R u101 Z1892 101),(R u37 Z2703 37),Z3724⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1568646 ok1568646)
