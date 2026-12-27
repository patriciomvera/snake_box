import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s830397 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 13893025846) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920688686960707141640) (lf 14295916691) (lf 3162371)) (node (lf 1433745) (lf 401453) (lf 123709890977949) (lf 3391803)) (node (lf 119307817394327) (lf 136901614182553) (lf 1044961022799544484) (lf 3482023)) (node (lf 123705863938201) (lf 12101532526851584983048) (lf 1007699) (lf 10201194520))) (node (node (node (lf 2483200005) (lf 13422362691) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034107016) (lf 120960776315090) (lf 3227913)) (node (lf 10805715081) (lf 12282405043) (lf 6510338139) (lf 3539273)) (node (lf 120409073885339) (lf 105015911309471) (lf 7047028777) (lf 3473789)) (node (lf 1351717) (lf 1925315) (lf 1126035161941164210) (lf 116558702215196))) (node (node (node (lf 1630343) (lf 116561655005256) (lf 1630343) (lf 1630343)) (lf 59926672416805) (lf 136903762026649) (lf 3195163)) (node (lf 46732801122323) (lf 101167217918116) (lf 141302345474257) (lf 3424599)) (node (lf 990879889489084556) (lf 1728707) (lf 9224444023324234498218) (lf 11543830572)) (node (lf 99517145063587) (lf 13758931085) (lf 2056315) (lf 125355600674856))) (node (node (node (lf 110512261177481) (lf 125358553464916) (lf 110512261177481) (lf 110512261177481)) (lf 3154468903) (lf 53332555816989) (lf 3309867)) (node (lf 3691192343) (lf 135801968320663) (lf 15369789603) (lf 3424613)) (node (lf 1318945) (lf 125908377247941) (lf 139104127590573) (lf 15033491552)) (node (lf 1368103) (lf 6510223433) (lf 208915598884956) (lf 102266661453876)))) (node (node (node (node (lf 1597573) (lf 16644489270) (lf 1597573) (lf 1597573)) (lf 10920940892388331913224) (lf 51132995624981) (lf 3252619)) (node (lf 1695903) (lf 97318524526761) (lf 123709890928845) (lf 3375425)) (node (lf 972865490711134344) (lf 1414197357163462698) (lf 6644359207) (lf 3391859)) (node (lf 1008894837821472912) (lf 8560262142083443769540) (lf 679987) (lf 125354526933016))) (node (node (node (lf 13221568645) (lf 14227767363) (lf 13221568645) (lf 13221568645)) (lf 58827831861283) (lf 5570617367) (lf 3244303)) (node (lf 14027071633) (lf 12550856883) (lf 778331) (lf 3260747)) (node (lf 1286173) (lf 2621488) (lf 7047028777) (lf 3383707)) (node (lf 55528894275619) (lf 6241787981) (lf 141303956299961) (lf 138548935098396))) (node (node (node (lf 40133852274697) (lf 138551887888456) (lf 40133852274697) (lf 40133852274697)) (lf 95119232770189) (lf 136903761928345) (lf 3391773)) (node (lf 46730922074117) (lf 12349513892) (lf 9445746397716005191888) (lf 3359067)) (node (lf 2214846487) (lf 55531042054213) (lf 68726792478821) (lf 12214919222)) (node (lf 125906229436579) (lf 8707854109071898083468) (lf 8389615675) (lf 100067101294636))) (node (node (node (lf 7379454313395251101828) (lf 16644833376) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11745452199) (lf 68725987057749) (lf 3391797)) (node (lf 87421443301523) (lf 9076626847213796245654) (lf 59930430971973) (lf 3359079)) (node (lf 2214830105) (lf 7822338331541218279556) (lf 1135037413930401964) (lf 2031751)) (node (lf 3154452519) (lf 101553310987325458780586000) (lf 140754468946156) (lf 12080242740)))) (node (node (node (node (lf 1597587) (lf 109963645616186) (lf 1597587) (lf 1597587)) (lf 128104447402121) (lf 1531270608053633044) (lf 3350935)) (node (lf 5435957261) (lf 3691421747) (lf 123709890863261) (lf 3506497)) (node (lf 972878685320454280) (lf 138001528610971) (lf 196819561267238) (lf 3252619)) (node (lf 6644097059) (lf 8560262142083443753096) (lf 2023635) (lf 94568469331996))) (node (node (node (lf 882795696314450053) (lf 15301640259) (lf 882795696314450053) (lf 882795696314450053)) (lf 102815948431523) (lf 188021991850006) (lf 3211543)) (node (lf 1543675923) (lf 12550824083) (lf 53332690051153) (lf 3375445)) (node (lf 51129505521685) (lf 21475229728) (lf 136904835670185) (lf 3506559)) (node (lf 29139809902597) (lf 7315497029) (lf 141303956185273) (lf 102265856147496))) (node (node (node (lf 79791760605864921497911300) (lf 15034081376) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 130303739076749) (lf 6241869851) (lf 3211559)) (node (lf 46732801187861) (lf 170427993702422) (lf 9445746396616225063072) (lf 3375457)) (node (lf 6375596055) (lf 55531042021381) (lf 8389501005) (lf 1597575)) (node (lf 99517145063557) (lf 778319) (lf 16980599019) (lf 109962706092076))) (node (node (node (lf 86321394720901) (lf 16913465468) (lf 86321394720901) (lf 86321394720901)) (lf 1450033) (lf 68725718556749) (lf 3522869)) (node (lf 819742003734659206) (lf 101717107974297) (lf 13134568226422340206628) (lf 3506535)) (node (lf 2214797329) (lf 1630279) (lf 7315529777) (lf 92369177608216)) (node (lf 88858040197222780681601030) (lf 1008921229322190992) (lf 25636585566) (lf 125356405981236)))) (node (node (node (node (lf 1409359877) (lf 123157785346106) (lf 1409359877) (lf 1409359877)) (lf 8560118009301034123428) (lf 119311307530437) (lf 3514795)) (node (lf 3288604689) (lf 3959873587) (lf 139103053717661) (lf 3375433)) (node (lf 10404368998033204142098) (lf 1126004372998013082) (lf 7047258185) (lf 3375485)) (node (lf 11476983971) (lf 1794253) (lf 2056371) (lf 10469531676))) (node (node (node (lf 581639) (lf 16912449603) (lf 581639) (lf 581639)) (lf 129205167055019) (lf 136904298930389) (lf 3408153)) (node (lf 945853788618670227) (lf 169328347856916) (lf 12986944728738600452128) (lf 3490133)) (node (lf 121506840682651) (lf 680003) (lf 13355992207901063921706) (lf 10469212167)) (node (lf 55528894275589) (lf 14832771277) (lf 1153058410315186360) (lf 11274936360))) (node (node (node (lf 110511187370117) (lf 2031823) (lf 110511187370117) (lf 110511187370117)) (lf 1062944631225090188) (lf 9224371956933029675162) (lf 3424553)) (node (lf 30238247673875) (lf 105015777091735) (lf 6778806307) (lf 3514795)) (node (lf 12819095707) (lf 112713432342661) (lf 139104127639781) (lf 1695879)) (node (lf 125906229502117) (lf 1958095) (lf 16846119099) (lf 125355869110316))) (node (node (lf 112711552966797) (lf 401455) (lf 105181121531399715726917660) (lf 3473719)) (node (lf 1261025489527685140) (lf 136901614297241) (lf 128108474425541) (lf 3375473)) (node (lf 88521357631641) (lf 44535120453701) (lf 202317387923504) (lf 102264782405656)) (node (lf 783718705347707014) (lf 5704933395) (lf 141304224751841) (lf 12214362166))))) (node (node (node (node (node (lf 1106053) (lf 116560447045686) (lf 1106053) (lf 1106053)) (lf 10920940892388331929636) (lf 14698569875) (lf 3187075)) (node (lf 1695889) (lf 3288670225) (lf 139103053766869) (lf 3440955)) (node (lf 119307817394313) (lf 833265998702641304) (lf 1062975421309026468) (lf 3506545)) (node (lf 123705863938193) (lf 12101532530700077023240) (lf 1007667) (lf 13892780056))) (node (node (node (lf 4630814725) (lf 13423370312) (lf 4630814725) (lf 4630814725)) (lf 1400875) (lf 118761551708356) (lf 3326221)) (node (lf 11879456905) (lf 12550840499) (lf 794719) (lf 3162443)) (node (lf 102815008776339) (lf 105015844126878) (lf 7047258185) (lf 3506557)) (node (lf 29139809902627) (lf 1925339) (lf 16712130743) (lf 123155772080156))) (node (node (node (lf 1122313) (lf 123158724870216) (lf 1122313) (lf 1122313)) (lf 11068532859376786292772) (lf 136904298930377) (lf 3244315)) (node (lf 29139004497941) (lf 12349513906) (lf 141302345474209) (lf 3473751)) (node (lf 120956816408716) (lf 1859779) (lf 1941613) (lf 12080021511)) (node (lf 125905424130211) (lf 15906611405) (lf 1024123) (lf 16644374568))) (node (node (node (lf 110512261243017) (lf 16644735060) (lf 110512261243017) (lf 110512261243017)) (lf 11879702695) (lf 68725718605909) (lf 3326251)) (node (lf 3691175955) (lf 7010591510958326464662) (lf 15772442787) (lf 3457381)) (node (lf 2214846493) (lf 117111747289221) (lf 130307497500845) (lf 15301640199)) (node (lf 30239321546787) (lf 53331750363153) (lf 208915598770268) (lf 12080144436)))) (node (node (node (node (lf 1204359) (lf 138550679928886) (lf 1204359) (lf 1204359)) (lf 92919941079177) (lf 51132995510293) (lf 3285391)) (node (lf 1695919) (lf 97318390276241) (lf 139103322218709) (lf 3408193)) (node (lf 972878685320454294) (lf 1414197357163462682) (lf 196819561496646) (lf 3424627)) (node (lf 2617548835) (lf 7969930299079227113608) (lf 1666398938913718322) (lf 16644243480))) (node (node (node (lf 11074117765) (lf 14228676692) (lf 11074117765) (lf 11074117765)) (lf 10994520702001000833058) (lf 6375923735) (lf 3260687)) (node (lf 14027202705) (lf 12282388643) (lf 778271) (lf 3342667)) (node (lf 18143888236565) (lf 2621472) (lf 136904835899593) (lf 3408255)) (node (lf 29140078370853) (lf 7315529805) (lf 136905775456473) (lf 94569274638376))) (node (node (node (lf 40134926016521) (lf 14227767375) (lf 40134926016521) (lf 40134926016521)) (lf 130303739125925) (lf 1117015867454554312) (lf 3178785)) (node (lf 46732801155093) (lf 1499191) (lf 8302034753247350751392) (lf 3244381)) (node (lf 6375612447) (lf 46734143692805) (lf 8389501029) (lf 12482723847)) (node (lf 99517413531813) (lf 1695823) (lf 1007723) (lf 102266124582956))) (node (node (node (lf 7379454317793297612932) (lf 138553498501216) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12819226795) (lf 53332555767837) (lf 3424565)) (node (lf 100615582834835) (lf 9076653869361651826838) (lf 57731139018789) (lf 3408231)) (node (lf 2214830097) (lf 8412634141899923931268) (lf 16040935630) (lf 16912449543)) (node (lf 3691323431) (lf 123709085524113) (lf 140754468946140) (lf 13893009460)))) (node (node (node (node (lf 1597603) (lf 12482895930) (lf 1597603) (lf 1597603)) (lf 101716168319113) (lf 12544200348022960848916) (lf 3416479)) (node (lf 2214731785) (lf 3959857203) (lf 139103322218653) (lf 3522881)) (node (lf 1269787) (lf 855786745484361882) (lf 196819158614054) (lf 3449251)) (node (lf 11208532131) (lf 876635) (lf 2023603) (lf 98966515908636))) (node (node (node (lf 73735) (lf 15302418532) (lf 73735) (lf 73735)) (lf 129204227498147) (lf 188022797156374) (lf 3277079)) (node (lf 1812111379) (lf 1482805) (lf 53332690051105) (lf 3391829)) (node (lf 10478164982626875818004) (lf 1597507) (lf 128108407095464) (lf 3539327)) (node (lf 55528894308389) (lf 7315628109) (lf 141303956054201) (lf 11274838056))) (node (node (node (lf 84122371432581) (lf 15301640271) (lf 84122371432581) (lf 84122371432581)) (lf 792728653582860428) (lf 6376087579) (lf 3227943)) (node (lf 46732801122309) (lf 1396146124410372118) (lf 1859683) (lf 3408225)) (node (lf 10805829783) (lf 97926090784102505085681668) (lf 8389500973) (lf 13422362631)) (node (lf 125906229469349) (lf 1712335) (lf 16980599003) (lf 13892943916))) (node (node (lf 95118293082253) (lf 3288719405) (lf 51132995575837) (lf 3359031)) (node (lf 1253401) (lf 136901614297269) (lf 13134550210374361710628) (lf 3539303)) (node (lf 6509830169) (lf 598087) (lf 7047094321) (lf 94568200896536)) (node (lf 96218610196643) (lf 1728595) (lf 3129466) (lf 16644472884)))) (node (node (node (node (lf 2483101701) (lf 125356808634426) (lf 2483101701) (lf 2483101701)) (lf 8560081976655523119240) (lf 121510330785989) (lf 3547567)) (node (lf 5436219409) (lf 3691405347) (lf 139103053652125) (lf 3408201)) (node (lf 87421711769747) (lf 1126002723126591642) (lf 7047258153) (lf 3391869)) (node (lf 15235080355) (lf 1794255) (lf 1859795) (lf 13087506460))) (node (node (node (lf 1122439) (lf 16913031292) (lf 1122439) (lf 1122439)) (lf 129205167022243) (lf 123709622493337) (lf 3424537)) (node (lf 29138736029715) (lf 1387137825643986964) (lf 1585320401457250336) (lf 3539285)) (node (lf 121506572230797) (lf 811075) (lf 15906726115) (lf 10470088732)) (node (lf 88253503491431971867082756) (lf 15906513101) (lf 1153058410315055288) (lf 13892911144))) (node (node (node (lf 110512261111941) (lf 16912449615) (lf 110512261111941) (lf 110512261111941)) (lf 1062946280693858444) (lf 1810525) (lf 3457321)) (node (lf 1677910035) (lf 105015642841255) (lf 876643) (lf 3539297)) (node (lf 14966579355) (lf 125908377215173) (lf 130307900350637) (lf 14227767303)) (node (lf 125905692565637) (lf 1712209) (lf 2072701) (lf 16644407340))) (node (node (lf 918828891648401540) (lf 3288703017) (lf 105181121517887267174711324) (lf 3506487)) (node (lf 1261021641035644936) (lf 101716973658265) (lf 130307766132901) (lf 3408241)) (node (lf 123705863954589) (lf 40136939708425) (lf 202317119488048) (lf 10201096216)) (node (lf 819750800901554310) (lf 745555) (lf 17249042680) (lf 13087719478))))) (node (node (node (node (node (lf 1204357) (lf 123157516910646) (lf 1204357) (lf 1204357)) (lf 10920940888539839889416) (lf 981901281160872082) (lf 3195139)) (node (lf 1302663) (lf 401449) (lf 121510733455517) (lf 3522875)) (node (lf 119309428072601) (lf 1116994424628641944) (lf 1062977070777794724) (lf 3539313)) (node (lf 123705863905425) (lf 12101532530700077006856) (lf 811091) (lf 116558433779736))) (node (node (node (lf 9463472261) (lf 1695811) (lf 9463472261) (lf 9463472261)) (lf 25841543503907) (lf 120960574963908) (lf 3162383)) (node (lf 14026940553) (lf 12148170915) (lf 6510338079) (lf 3195211)) (node (lf 120409073868947) (lf 105015575691422) (lf 7047258153) (lf 3539325)) (node (lf 29140078338083) (lf 1053962173398220994) (lf 141303956300009) (lf 125354795368476))) (node (node (node (lf 22541666164741) (lf 125357748158536) (lf 22541666164741) (lf 22541666164741)) (lf 90673421184014633310388236) (lf 123709622395033) (lf 3277083)) (node (lf 46731190542357) (lf 101167217918116) (lf 141302345441489) (lf 3490135)) (node (lf 120957017759884) (lf 1613893) (lf 7315742821) (lf 12080701492)) (node (lf 99517413499043) (lf 14832738445) (lf 8389615723) (lf 138549740404776))) (node (node (node (lf 6198790635083801870468) (lf 138552693194836) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819243183) (lf 68725718605853) (lf 3391789)) (node (lf 3691241495) (lf 9076653869361651925158) (lf 1053967672365564066) (lf 3506533)) (node (lf 2214846489) (lf 125908377182341) (lf 139104127393965) (lf 15301927012)) (node (lf 2751782947) (lf 5436416017) (lf 141304224653533) (lf 13087703092)))) (node (node (node (node (lf 1335431) (lf 12482797626) (lf 1335431) (lf 1335431)) (lf 101716705222823) (lf 1531274456545771588) (lf 3293443)) (node (lf 927837191354318982) (lf 97318457409680) (lf 123709890928797) (lf 3440961)) (node (lf 972878684850667656) (lf 11585104749883086422042) (lf 196819561496614) (lf 3473779)) (node (lf 2885984291) (lf 8560262138234951729288) (lf 2056439) (lf 138548666662936))) (node (node (node (lf 13221601413) (lf 15033172035) (lf 13221601413) (lf 13221601413)) (lf 10994736874783114616866) (lf 188022797254726) (lf 3293455)) (node (lf 7674638256168252833928) (lf 12282388627) (lf 122610177917086) (lf 3391821)) (node (lf 51129505521691) (lf 21475229728) (lf 136904835899561) (lf 3441023)) (node (lf 24741763391493) (lf 5436448781) (lf 136905775325369) (lf 98967321215016))) (node (node (node (lf 40134926082057) (lf 14228774996) (lf 40134926082057) (lf 40134926082057)) (lf 130303739125901) (lf 1794139) (lf 3178789)) (node (lf 29139004465157) (lf 30239992635415) (lf 9445746397716005191840) (lf 3277149)) (node (lf 2080595991) (lf 55531042086981) (lf 7315693645) (lf 12483354682)) (node (lf 95119098552453) (lf 663631) (lf 1007707) (lf 11543273516))) (node (node (node (lf 1155085) (lf 16644866148) (lf 1155085) (lf 1155085)) (lf 12819226791) (lf 53332555702301) (lf 3473717)) (node (lf 100615985504407) (lf 9076653868811560468630) (lf 59930162274341) (lf 3424615)) (node (lf 53328528777233) (lf 8412670170696942895236) (lf 16040706222) (lf 16912539772)) (node (lf 3691307043) (lf 1008921229322191048) (lf 139105000063196) (lf 116560312827956)))) (node (node (node (node (lf 873787397950718084) (lf 13893058618) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104447385737) (lf 1531274456545656852) (lf 3449251)) (node (lf 3288473609) (lf 3557187619) (lf 139103053717709) (lf 3547567)) (node (lf 32437673631771) (lf 1126004372998078634) (lf 1908841) (lf 3187075)) (node (lf 11476967587) (lf 12175328519692063703106) (lf 2056419) (lf 100066027552796))) (node (node (node (lf 188423) (lf 2031683) (lf 188423) (lf 188423)) (lf 129205167038635) (lf 1540282755110715414) (lf 3326231)) (node (lf 1812127763) (lf 1387137825643986964) (lf 1585320401457348688) (lf 3424597)) (node (lf 10478164982626875768844) (lf 565315) (lf 1925227) (lf 10200743943)) (node (lf 55528088969221) (lf 100344827939109294114897932) (lf 136904835801273) (lf 13087604776))) (node (node (node (lf 92918464454789) (lf 15302516836) (lf 92918464454789) (lf 92918464454789)) (lf 1062946280693907620) (lf 104576584825608357357961242) (lf 3375401)) (node (lf 83418980732527781374738436) (lf 170427993604118) (lf 827491) (lf 3440993)) (node (lf 12819112095) (lf 117111747322053) (lf 68726792429645) (lf 13422878792)) (node (lf 125905424130181) (lf 1695943) (lf 16980598971) (lf 116559775957036))) (node (node (lf 95118293049477) (lf 3288719401) (lf 68725718556701) (lf 3408183)) (node (lf 13745439023113) (lf 101717107875993) (lf 13134568224772871192612) (lf 3359083)) (node (lf 6509830161) (lf 113263053914246) (lf 202317388120144) (lf 98966247473176)) (node (lf 100616656707747) (lf 696403) (lf 25636585566) (lf 138550545711156)))) (node (node (node (node (lf 4630585349) (lf 16644522042) (lf 4630585349) (lf 4630585349)) (lf 8560118005452542083208) (lf 121510599237829) (lf 3383707)) (node (lf 9731940489) (lf 3691405331) (lf 9298167940976811344076) (lf 3424585)) (node (lf 102815008792731) (lf 9224227823600260169882) (lf 860233) (lf 3416479)) (node (lf 15235113123) (lf 1925327) (lf 1859763) (lf 109961632350236))) (node (node (node (lf 1237127) (lf 13422420040) (lf 1237127) (lf 1237127)) (lf 1053937981860438178) (lf 136903762026697) (lf 3490073)) (node (lf 46730922074131) (lf 1387137825643986964) (lf 1585320401323032608) (lf 3359063)) (node (lf 87971467575436) (lf 1614019) (lf 15906726059) (lf 11274616839)) (node (lf 88255274378863047984037892) (lf 14832738501) (lf 1121531562716496056) (lf 116559507521576))) (node (node (node (lf 92919001391241) (lf 16913129596) (lf 92919001391241) (lf 92919001391241)) (lf 3288719403) (lf 53332555817045) (lf 3522857)) (node (lf 30238650343447) (lf 135802505322663) (lf 811043) (lf 3375461)) (node (lf 12819095703) (lf 117111478853765) (lf 139104127639725) (lf 14228185172)) (node (lf 125906229436549) (lf 5436448841) (lf 1711436586065690716) (lf 138550008840236))) (node (node (lf 253969) (lf 3288703017) (lf 123709890978005) (lf 3522871)) (node (lf 1261025489527685128) (lf 136901614280873) (lf 1062977070778040516) (lf 3441009)) (node (lf 123705863954585) (lf 44535120453641) (lf 1657384043480219696) (lf 13087473688)) (node (lf 1384489) (lf 679955) (lf 17249042656) (lf 109963377180726))))) (node (node (node (node (node (lf 1335429) (lf 125356540198966) (lf 1335429) (lf 1335429)) (lf 10920940892388331929608) (lf 1744981) (lf 3227907)) (node (lf 1433735) (lf 401425) (lf 139103053766813) (lf 3350935)) (node (lf 828750302635278472) (lf 1531963) (lf 7047012391) (lf 3359091)) (node (lf 1008894837821505680) (lf 128107132035269) (lf 811059) (lf 123155503644696))) (node (node (node (lf 11074084997) (lf 1695939) (lf 11074084997) (lf 11074084997)) (lf 32438613270563) (lf 120960776315076) (lf 3211535)) (node (lf 11879587985) (lf 12148170899) (lf 6510338079) (lf 3244363)) (node (lf 981871590655615122) (lf 21475229728) (lf 57731139051561) (lf 3359103)) (node (lf 55528357404707) (lf 1679437) (lf 141303956299993) (lf 16644276252))) (node (node (node (lf 22541666230281) (lf 16644636744) (lf 22541666230281) (lf 22541666230281)) (lf 11068532859376786243596) (lf 136904298930329) (lf 3326235)) (node (lf 29138736029701) (lf 12148162724) (lf 141302345375905) (lf 3539287)) (node (lf 2214846491) (lf 46734412161093) (lf 8389501035) (lf 12214255623)) (node (lf 125905692565667) (lf 15906480269) (lf 8389615707) (lf 98967589650476))) (node (node (node (lf 7379382255801213173892) (lf 125359358771296) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040468655) (lf 53332555767885) (lf 3375413)) (node (lf 84022336846697872777953286) (lf 9076653869361651925142) (lf 1876069) (lf 3539301)) (node (lf 6509830175) (lf 8412670172896167502018) (lf 1067481769849749676) (lf 2031623)) (node (lf 30239724216359) (lf 6510223377) (lf 1153060609606910172) (lf 109963242962996)))) (node (node (node (node (lf 1335443) (lf 13087752250) (lf 1335443) (lf 1335443)) (lf 101716168335497) (lf 1531274456545771540) (lf 3326211)) (node (lf 1187857) (lf 1466419) (lf 139103322218701) (lf 3473729)) (node (lf 7969822190145161576584) (lf 105015911211163) (lf 1612345847780524070) (lf 3539315)) (node (lf 2886000675) (lf 8560262142083443769480) (lf 2023651) (lf 92369446043676))) (node (node (node (lf 13221798021) (lf 15033983072) (lf 13221798021) (lf 13221798021)) (lf 102816082665643) (lf 188022797254678) (lf 3178773)) (node (lf 1204243) (lf 12550824099) (lf 1843297) (lf 3211601)) (node (lf 51129237069845) (lf 21475229728) (lf 128108474212521) (lf 3473791)) (node (lf 55528357437477) (lf 6241755205) (lf 141303956185305) (lf 100066832859176))) (node (node (node (lf 79790579942186610048679940) (lf 15033172047) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 130304007577765) (lf 6376104027) (lf 3309861)) (node (lf 46731190509573) (lf 170427993702438) (lf 9445746397716005126304) (lf 3318163)) (node (lf 6375596059) (lf 55530505150469) (lf 7315693613) (lf 1105987)) (node (lf 125905692598437) (lf 647239) (lf 1007675) (lf 13087637548))) (node (node (node (lf 9887797112474236461060) (lf 138553766936676) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16040583343) (lf 68725987057693) (lf 3506485)) (node (lf 711652314142883974) (lf 101717107974313) (lf 13134568226422340206660) (lf 3457383)) (node (lf 6509830173) (lf 8412670172895966150788) (lf 7315726385) (lf 85772107743256)) (node (lf 3691372583) (lf 941365585509941392) (lf 140754468831452) (lf 123157382692916)))) (node (node (node (node (lf 1089541) (lf 116560715481146) (lf 1089541) (lf 1089541)) (lf 6789194545579406164104) (lf 121510599237843) (lf 3482023)) (node (lf 5435957257) (lf 3557187603) (lf 121510330736797) (lf 3178821)) (node (lf 10404224882845128286226) (lf 1126004372998078618) (lf 860261) (lf 3219847)) (node (lf 15235063971) (lf 1695949) (lf 2056403) (lf 102265050841116))) (node (node (node (lf 319495) (lf 2031811) (lf 319495) (lf 319495)) (lf 102816082649251) (lf 123709622493385) (lf 3375385)) (node (lf 10403111059) (lf 169328347856932) (lf 1585320401457348640) (lf 3473749)) (node (lf 88521223397517) (lf 581699) (lf 7315742763) (lf 10201653272)) (node (lf 55528894341157) (lf 14027432133) (lf 1153058410315186392) (lf 109962437656616))) (node (node (node (lf 92919001325701) (lf 2031695) (lf 92919001325701) (lf 92919001325701)) (lf 1062946280693907596) (lf 14832853147) (lf 3408169)) (node (lf 1237015) (lf 105015777091751) (lf 7181475939) (lf 3490145)) (node (lf 10671579287) (lf 125907840344261) (lf 68726792429613) (lf 1695751)) (node (lf 99517413499013) (lf 1827023) (lf 16846250171) (lf 123156845821996))) (node (node (lf 112710479093893) (lf 3288719401) (lf 105180088500219139439820828) (lf 3424567)) (node (lf 18143619768329) (lf 136901614297257) (lf 13134568226422339960868) (lf 3285391)) (node (lf 87046200935750735069642768) (lf 1646665) (lf 202317388120112) (lf 100065759117336)) (node (lf 100617059377319) (lf 6107603027) (lf 3129438) (lf 102266795671606)))) (node (node (node (node (lf 1409392645) (lf 138550948364346) (lf 1409392645) (lf 1409392645)) (lf 8560118009301034123400) (lf 990910679573217476) (lf 3178761)) (node (lf 10805715085) (lf 3959840803) (lf 1826911) (lf 3490121)) (node (lf 102814874558611) (lf 105015911309487) (lf 860201) (lf 3441021)) (node (lf 8338730055520019054755) (lf 1794243) (lf 1728691) (lf 13892812828))) (node (node (node (lf 1368199) (lf 13893173320) (lf 1368199) (lf 1368199)) (lf 1417261) (lf 119311307448473) (lf 3522841)) (node (lf 29139004465171) (lf 169328347742228) (lf 141302345490649) (lf 3408215)) (node (lf 120957017759898) (lf 1630403) (lf 16040943787) (lf 11275395112)) (node (lf 95119098552483) (lf 15906480325) (lf 1153058409375531192) (lf 123156577386536))) (node (node (node (lf 110511187435657) (lf 123159530176596) (lf 110511187435657) (lf 110511187435657)) (lf 3288719399) (lf 68725987057755) (lf 3195179)) (node (lf 2080579607) (lf 135802505322647) (lf 15772459235) (lf 3391845)) (node (lf 14966841503) (lf 125907571875973) (lf 139104127590605) (lf 15033171975)) (node (lf 8412490009117514285188) (lf 6510223437) (lf 208915598884972) (lf 100067638165556))) (node (node (lf 9961593105864873607174) (lf 3288702993) (lf 139103322218715) (lf 3359035)) (node (lf 1261025489527668744) (lf 136901614280857) (lf 1062977070778040484) (lf 3457393)) (node (lf 88521223381137) (lf 12101532530700077023300) (lf 1007715) (lf 109961363914776)) (node (lf 26940786663461) (lf 14698586323) (lf 17249009888) (lf 12214460470))))))
set_option maxRecDepth 524288 in
private def p830397 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28f626d84dd111128ee234840e94730a64193c327146f22745114a35888616fa519c581081d28c614882b6945f037406c8896945b078417449e586922792515c589081d253e4eb865b929e196a4d6c9ad081d28a62ef8a2791fa15f2512c1f51231288e07082d092cb0dcc28746e392ca1b8a31fc54b0bbd18ee389863a8c37186c31f46278c4e01fa466c8cd01fd28861b98a1f89aa142a50ec3011151220e2cb88829437165c212488389a20edc20f461d8c3a03844414a198d1a19dc4f446178c2e196a4fbc56513ed285e1dd83b90bdd196638986589133082419788990cb128561f084bc8d4f1a9c1ca4a138dbe195a508c4490b79283e1a4852309ed28360b980f894170d2449f4a0985020cc2503c58d140b110c501c52b0b6d280602680fe93ff0be44fec4470b7527ee065841093f30d8428146a98d9a182e1ca860b0d5127de03c825a93eb079c167463d8db218f2445c59509be222c2f349f381f227c619389ef913218ea4f6c23504b127ae4e781d5043a13fc28083bf00520da2462c17d118927a60f582ce93cf14544f2c4d509dd278e2ef88af915e0ca24f0c035006e0b4a4efc51b03d6080a4eec5831249276e148889e863b168418e83ff02ae049a102c1eb0a4208124e8c48313a127662458439084d275e06582be93ab128c2bd842d0df21af639486bc93a714b4317c1d50439035600080d50c021c5431749d187fe10924e7c1d506ca14024e6c1610655272e1ff841e8e4f1c9c39486669393137c27e46a386aa107a301c6030d460e524e3c4a30bed271614982b69387135427841ed85a20b3c07181ef03da225a4e0c7170c0926fe14383e70af926f6389871e9377147c43d49b987ea10ba4dbc0cb0572162420849b58b9e0c224d9c5830be926c62bf858309e6225644a82b6935f1fcc0d9886c935b1c7c35ac7130d6925ae0a9896a9357160c2f049a9933a02344d3c11d06420c5a4cec22f133926961ad84fc9347252c2be46a58d4a0e524d0c543133f170c2ef499d863e0c524cdc1d305891ace15082c28c27184c3598410933306fc10b49978bfe17aa4cac231063525a6154811d064225a231ac635072a184630886aa9327128c2fa497d862e0c6c0aa897c93230a24046498f83ee0c7c171498d860214c44bf4095812a024c198498b91ce1c624c4c4d509e5247610f819304411ba648e86e8930f07dc0464985888204324c1c8cb082126062d185bc92ff11242df497d84d602324bdc1c3043925e6020837492ef071416349758ac213fa324c71d0c9125ce1df83bd0bcd25c60e582c092df111c4984929857e19a6494866886af25341c6838f06ae0fc24b6c5c30aae177a459c8b309ed17262e485e09147228c279495d92ba250a4b5c4c7030d25a617389678b1a0c5a4b2c7010e41258e1ad850092c306fc14481f30435257e0fa82ab05d125761c7838d06aa0fc24adc2910575256600a8957867a0cfc1c649558dc61c0435b42eb8b260baa4a9c26512a30554046494f8c2e19b24a6c3d307aa0e3a4a5c6fb0dbf1c7436f494983820b024a3c2a5058125161ff842092870e3c1c683b706dd185630a86d49283166c211493f87ea1042320c7170c81199638e8664920b241435948b391661b7a49ec5610bd124ee440868a8cbf1c5c32f49398b36140249bc8b30c9120ae4158014926b0c0417d87f292671f9c0e98844926317e42df492f889210fc431492d86b613f42cd841e8dc31c4c370480f901e1d3400a492b887e0432494c6130d160c9a493c2ff05f61f0a492c8f30651248e2d185ba9243239c368491f9136195248ec7290df119ce07c86730e5218da48dc07f072a189c38b86a492330b94174815d01dd245e339861d122b1a241954913891a1082488c4391219243e24c85ea921b122c210490b915e0cc244fc89f0651242634886d78db21b5a483c4410b791c6e25b871b120b1c743694903850a0ca2480c169065523fe28a857691fb22b437d48fb8d1e23e630b86ff0aed23de47386f891eb0a9c16148f3919e17ca478c32f119f233c39346ed8e261bb233ec61b0cf923be0b7832a91db14b427f48eb88d605bc25b48e98dba239e394872691cb0a1419748e38dda1c4c39648e185420b9a46fc4a3096d23760b483308d271a4c2f8861b0e65236e39686778e2619da46cc42f11af1cb446ac7130d81234e1ff85a091a305cc19748cf8e521a22338c61b0ce12336334871d0c71232e30c866e9193100421048c788ea1782462c18501191c1e383858a9187068427f48c180fe014431287150c3d22fe039808c917b06ac15b48bb868a104245cc1b3056d1ae6442871e8c33186435c48b785260ae2458c173116122d6457832a91671c7434548b186561784457c68b115b1c7438d48ab85f222a622085ba914f0bcc2dc48a585fa16e2451c6dd11431ca4374489f859e2276344889b8e5219ca44cc7130d19225e000807f0c0a1c5c31346098002181e3048606912b19b4449c7010dc5224614882b8911f186c349488d8e3a1aca445c47f091e0e92444c001072a181c38886a6910f122c2f348858c2a19aa441c67305a1220638e866890ff0c3c12b417b830605ec046487d9022206c40b834908190e861d0801490f707ac2868587059d21e60f7850c894b03942528877885e1624168487586b6107a439c2810651) (q (ReplayFast.packedGroup 6 0x1f6c3b987c90f2203144bc890108861a343eb863b01c22832527ca9d13ea293c40487770f2a031413d816906621a34348863b0dae03fc02687fd08862aa2527ca9d1546293a556c46b02de237a551caa313e92a9e0f38aa6954709ec551881d0f4e28e60b48a38954709ec5518443152e1e5c3d1817314712a8e13d897915461e5a113c2990b9e26d418585f5044e114e22986069557004c008870a954f078c5174a9d93ea2a743e4880910161ebc3bb87f70f2a09ec0b483310d221b5c34488e7154e17e4554c80508d6237a553c5cf0bea127c25184cd10092a7654e87910f2e1dbc3c78aa584f62a8e14c8aa1946e0ca254eca9d0f622a7e54d8770953b29fc54b87cb15370a6454cca3712012a5e0b480c504f60cc4346863b01c203e254ac50109fe0efc1b44979818a05a419586890d1a226c31d80f901fe01140268047104220f44088979053228bc0f182ce94ff1dcc527c77904f60a6450cca19065127d640b88030faa1ef43d0878502d209ec51c4979853227d24b3c157016e03c24aec07304a5255e2cb84209077219c0d48837905a213c3af8896906709e42a3891a841f078416980d70212083c085482f855208c40df81f5033e163c17482e501da0c7c046805d0516085a074c0eb01d2041c4c7805d011920ae11886110025209e1588a7f00210fae1f580ac90470a443a782b90ff7220433a47e58bb211623e7c4df0b410e7e15882af073d1ed614a82970c110f163cd83c504ae0f04212479b87860efc21247378bb21cdc18b477d823a0c84189475d8b26259a091c54b0f8103a6158840101d2048c05c445788ae176439dc73b0eb30abc18d47558b2e108a3a8c78f03661e923a7c29105a11d0614882ce8e7717641cf873705620c6a39bc125073d1ca600887108e3b0cf4212464d8c02182432686a70aaa06f238bc35712ad1c4e1ea8978802b1d8400a470f8eda1c3a386c7370e191c2e3b4870a8e131d2438447018e8a1c02388c75d10551bfe39d86fe8deb1d9437a46d98e7e1b62367c7410d9d1a963aa86a4874b174c527433f8eb20e92020c041067d0cce3a7833286eb0f541ba46878eb21a1a1d2c7510749004e00983a4801300241d2401180220e9200ac82f00291c3e41d80148e1b1df400a470b906e0052384c7fb00291c063f280148dff1e6c00a46f59066005236cc7b500291b3e3e780148d4b208c00a4687904e00521cfc39f00290cfe19f801486670ccc00a43418682005219ec33d00290d0e1a180148c1f1a1c30746478d0e191a311c6870c4501fe367807e80031b3c00046538e22194a34ac7170d49181638b86048cbb1a5432e462d8e2618b234ec7130d3918a638e8628876b1c741da46818e3a1a02362c6d90d891a7e36c869e8ddf1c0437f46c98e021bba29cc7290a71115639484548b171c342c546ad8e1e162a316c70b0b1518a6384858a8a731bd429c44558d9211521dac6ad076901fe316807e8c1b18a403f40018c1a0002307c60f0001255e4ab895c930f0bd44c34a2f806a28ba4f5c00913d526a615489a8947b0cec51e494392ae250a460c0331181220e244888291170d0c4454979867e25e2527c3ff149d27b62ae89ec933b0aa44ce498f8552263a4b5c0a912d52a4e152897691c30a6416841f1806e07c2073c03501cd0d4e19a835280a300cc028404f8066013a1f4c3cd07d10c661e983188ad7168c4704369867a0da2034c03b00d1019601d806480cf00ec03343ef87a60fba1f8c3d307e10fb61e983ec81df00f407740f1807a03c20fcc03f03f107ee01f81fa880b0d042024367867a0d9a1b5c33d06d50db619e836c87b30f642b5456d87b215b2272c34309c912b61eb84ac86eb0cfc1ba406b807601aa544c3d707a62a22548c4d50a1927061fa80e1085d0ee61dc807e8c6300044e086308cd711d43354a8f852e0a540d886088c0b18140004a8d80aa085a545c6810e3a1caa544c4cb10a108ce11982548d0b1a543424a878616199c33fc7290cfd254e0538952950b161c2784a8385160232383c7290e0d198e06088968c8708c418a46118bae0c52303c1190002181c321430f861e094a1cac22d072a18443314a2b94560ae21e2c3c3078a095a4d6c9ad0bc12a061548a7f8bae08d418a47158ee206cc3c4464b895612a448d46258c4a01fa1bcc4b506f210b2312c6250e2a192a37bc1cf0a0919ae068866a8c57170c2f043b98dee18aa18cc3b907e10c4e18c8599062529f60d987d894f70a444f44a79894620621b7c33d06dd29de15d865b040529d603a81cd04b129ce1fa840e930f0b9c17280ed130d26f60db81ab0f8118be1fa843080b7016c317466b857219ac4de85e094e306fc118825294df047c09f4a6d8b8617d2535c07302fe0512300c7150c020002534c0d708611886388862094cf112429880630721299628e837306fe10b435e86988d8312dc30ac6150d81298e17e82c894c3228438c4a5f9142195252ec2b91197232c2074a5b911e0caa355c6ab0729296617e85bc94af0a8c1634a558bfa16ea529c1b30a4a0822470c2f311c127c64f880fc9427135428d89df142613c2528c4990841293e2418458949b1234525c437084d254617482e704da2542524c423148f167c1634a45858a167c2114a438dc613c2520c3f5069210444aa84ee947f112429880630719) (ReplayFast.packedGroup 6 0xfdc227840e9697032c45b445587ee117425084549693052c2fa4b4587a217c250bc33906761c1a0adc5cf094e17d2012c0250f621f143e18b450ee22cdc0b981690f7e1e3c2f785eb0ba2174c5988a17078e133c0a0815b09592cc63dd8b30968f032c0708822968b1dc42fc87bf168705cc59b4b418e5e1b242854b3f89aa2cf653f8b3b8c5a1cb259cc1d70591283607084a314192cde0d6832a966b032c53e4b3395d21eaa598c0090026004436c4b2d819622dc57acaf50ccd00960128b2c965f233c1954b2d95be207a58ec7030af500960128b1c9657151426b84f0965315142bb4b278a4a15da592c49f0be92b0e56185ec964723dc2bb4b1d95be2072581c5d10ab217b2012c02515be205a394c0090e512b9615a88bc8cb705cc1428ae4804b0094571865b16052c362f78ac38a8615da53ecb1d116d293e0048a4e918706ac53e465b961a0a14461865b1586206c0d982b513ad2c7e01a803301f5196e28a82850a562b0c408804d0cb5230e1428b0d0196230c58f817315861fdc40c881b0b4606cc12385b70f96110c4eb854f102219b44498a0e963f2c7c40d81b31251230e1428b0d0196230c0b98ac30fee20642d185b70886204402685290cb7091c3e581ab13ae196c1044b2181b61822461cb1f162215842f389290b2a230a58fc669116d2c7649d832a961b17e40658285161a206453c8b1b82e62c661428b17865e2c563448b1391ce17da588c7cb161f06ac4944b0d856a22da350c4d50a3613c21eec37307ea1a8436386f307060e0421684310a160f741a584a901b628f2567c7eb159d2c2e0d784f096130a8410481a105892c1e0b981690f452a863f585eb0ba617442f7806d0aca2a82582c80100260024008870888170a140b9840a9607009456f87f70fc22c0615082f3058528361fa8a0d085e1af431b440b88160cc2381c6d70e052bfe062846b081d23c64788a7e95fb09b40fc4afb8d12239c5664af98d260ca257bc2f30b792bd64738a7e95e7233c194440b8d221b5c346869d0c76102a578c285009a14a4577c20915db185c347832895d70bcc15082c095d307641604ae782e62b962e78ab195620cba571cadf0ef12b6e1428ada95c317c446b842c95bf0a144924add88ba119c3554adb856a2712492c5cf1249198e0ba81a30362198a56cc6df0df615da56bc69d0df92b5626a850e901f00244074aab80122aaa55cc85900da2ae2569c4a1094e246a568c04d0a5208221fcc3f9081d2b3e009801100121c02550c01300221c0203ec8db0be5009601288630f1620745618025103a0a643c5807d15421f6a03ec02510e21fcc40e829905960c143c5807d15321e9a03ec2c3059205142cc82510bd90096012807d10ca1e3440f8ac381962b2c45b407d852201f440b87791586091c3e58327153b09ec15ac8810d160ca2123c815153901f61488247159e2b2c193875b1052212c3ea8abf03561a2415a889b0cfe239c06180c700f92b3e3b98ac7957e1a2c44088bc864f032c15c4247958e0c9c2fc8acf035a091a567c29101960ae45628666958f0a443c28ac70ede034415c8acb91021a2c4814ac78522173c14283290d1219fc18589f5822604fa012c025158e207a03ec8e101b201f2113c54f141d01f6113807d13e92b2624f84cc958f2a943c64aa9895e17f2012c025155220543bc8ac3153b01b454e4ac38bf220640b98285158d2aa655287831552173c2fc8787158619dc396899295870a644f44aa980da2aa2560c8f500292a9614c8a97944619dc3968a7f8b9e17ca123c24710bd28de1ef891a864f17ac2f785c10ba2174c2a185650ac20c9c0368a36864f0a641eb83d3099e0a144288173064d28de00880130dea0a142928abd0cf2226c33b86ef0d121cb42be832f0bea0f6c0b9849f099e00524bcc901035b173c479406d8bd617bc2e885d30aca0022012c06d035a00943bc87e1028a00ac16385990bd617e4565402594fe2a943ea87c7028a01c403b802b004a00b416382c90b3217ac2fc85b30b621f5c1f88ac3072205cc56841ad835a1e5c3e58817152e1de20d6ca7f05322a9454c879080db25e40368397010601ec0a2406d80da1f2c3bc827b035a17e45648818835b17ac2f785d10ba6203c1e3814480db28dc3b9877b0e6a2afc34488e700da17e4567406d957e1a24473867f11360a6409485eb0bde17042a18ac111c201b405a814d035a089a51bcad30bf228da205c17308152b4e2f585ef0b8217442e98abd113619dc344872d157e17d424f8ad30776133c5614ad38022004c3674ad18fa21a34348863b0d3a1b5c2054acf8f0e2b362e7899295971f2c40c827b159305cc563c32f0d12226c4738a2314f226ca205c04d0a520f845008385081612f251bca3715852b1644d8abc95872afc3eb824782e62392036c27b15820ca4089868b028219940368246958309ec194830b0d021a2a55fc27b06512af614c8a229577239c2f94aa184f62a824bcc2cb12f12ae62f585ef0ba2174c2b28aaa93eb0a644fa88e0956f173c55ac28515670ca4558c689155f239c4c94aa98bd617bc2e885d30aca2a8e00980110e192a7e53c84b6953b17ac2f785d10ba61594407c0130022203a527c01300221bfa51bc299146d27d655382ce8e53004c394497992f21ec43d78a9f0f1d25e654e89f5149e))) (q (ReplayFast.packedGroup 6 0xa14268881907c215f4382861b0cba27543bc8173009a2f6410081ab0fc127561f085a305f222a440b83f513a92fc628586f10dda1b143968bef885a2fb62c0899297d320542f785e9090e126c5f4480f901e17ac2f785d31799203e40a848709362f3440785d10bd12f760d984f2961b205c53bc4410ef129064468bf09453121c40744d18bf22fb426888170872122c5fe44d18bf22fb42a184d1088620444f3881b0ac21f2c140851d11f5279e28c8a2889a313445f685f90b7e279c53b8a41103529de28b89e6948315843e5851f05021ec419489dd05fa0c0434587e10ef2220419349e789a217e42db858d17da17ac2a18815091e11fc407855d0f960a0447dc8fb065113465f685430bf2145426889e7102e2f7440d8a2917de2042514c4d507ea28a41a4845b09de25564aa840c94530dcc1fa84d50692290427786dd0dca1af434f8431085a0dfc1c0849f07b603d426484470ef1279e26889118bf210e42dd85b58b222442268c5f917ba279c2da851517da17e440a82470bd61f2c2e985d1101e0eec268828102c20cc434786ef1619279e5ff881710362fb42a18815091e124c23f8797101e15743e5828114ee20441a48a290dce279a514c67114521ec417e83010fc21de406581b7057d28a630d8671035e28a43bc82ff0fc2034415f4a778a2a14c43d881af09aa29dc5cb84f10ef21fdc37380c505e619c415f87e097ff17e42458bed0b6a2ff62f588150b2e174c2e8841f077e203a568c65d15a12fb62fc8bec97f71f2c5cb87f697f30a4415a82b694ef0bfc17c87e10fee03440f58a7697ef03145dc47fb836607ac14882cf0ff60ada5fac7070ccd2fce56582be97e30fd4203887c97df14c422187b10b760a142d187f71433277450c4bed902a17a42f785d30ba2123c40748238196208a5f5c29114330a1450c4be98ba2203a381c46b07c205bc3814be786e62b825e7cbe3048e15745e74be58d1a0ca25f1c5e90bde17445e74bd38b1e066c2de8219043a10f40518066979f20542418bce92ff0bfc453897f17a52ebe28f8285175d2f8636286f093ab0dcc4ea4bdf85fa074c29682c50b2616e24fec2ff13f92f7640a8bdd0ba617445e6880f091e17ba5eec5eb0bd211fc5e64bdb891617e42f54703897a1c0c2be4bd9850a2b425ebcbc706612f560e381db07412f3640a85590abe203a522c2c5148a0a9c1528bcc97a71fdc4088a7916ef0dcc5bb4bd18b3e10825e7c495101d2f361b2833c9797059c1954a598a6229625e4c32d0afa2f1e377868e978b0bf45db4bbb84d22eea5d6c0c7175a03fc31c8881111a0aec01189fa978706e415d4bad803600745d64643855e190a5e0c2b1023e0c5a5dfca23171627025dec0d110452eee0cc823c97730d2426a8373127e2e443584bb783962ed615182c097671a24346868f114218ec377850b01fe0df42bd4bb1910222344db4baf83d60cbc28686c90d1d18f631e869111b918f631e8a28975b260c15d4bab893e05842664a7783660a4453b4ba988d60314369888d14e52e9e44788dc974b07ac4f48ba38a222e8636486788eab1d541de8956973f160c2f94b9d85420bc41744b9b8476067a5ccc2ab055a0cf206dc0df01b6225a5cbc1af04fa153c509429d85360a743024b778a422ddc2c3858513d22e2c2164b7783d6143c37986f10cfa1b144f485890859242e1ad89410a0123de48585e2899f170c2f8840b91ee15d21eec515102e102c40c84cf0fc22ddc40d852b102201341428b6110261d2c1ee4b7783662bb656589d6899f2ddc28a88f9103614ac40885c3009a0a1426787f703d62bb410344cf899e2e565c787ca91f30a1447c4b77850a14542d785c316c21c14399857b0be20f6c5bb48f98a2a152c390c99f11f21c82205c81702e611a4142840b06622044345852b115a206c2a585e29727224c39085de8d73152c0d985df0d720ada267c3730aa6177c26787190b0a2e46450850a84030a8417980fd01ae0ba457581e1034208025c7c1d915d5229e2d188a68c8f0d2429384ef0b0a103229bc30b016a0c2418585370232191c3554a29818a05a450044cf8aa628a42ef83db0e32133c35e849f085928d62958a349453154c13e8a28971b14ac2218af697171b1433d4b8991ee15ea5c3c8f50d9d2bde2d18af696bb0f341e78b5d15ae0e0a46ec28511b92e1615382a50e152df614c8acd11b6288a458c46911612d365a68b7c970701cc0a24147828e0caa26cc29f09b218a20a3c14706152e0614c80dd05a109de13b857696ff1a9c26c860896fb09d45a8891a96f7152c40d4b798956246a5bbc49f09951aa6153870c88ef1aa423b414d829a0c2a5bac4710aa217725b9c2a70e112dc658185d30abe2cc25b7c2810f552db643987aa954f0b3c55382d0836b13842814045808a06d41044b6b90ba004c00480110e1d2da60b9832a8e5321343944aa38ba617443c1800915452d9e2b2855d159d2d963da86a696c7223c4814aa38f0617442e98aa296c3223c1944b5587ee103c5ab8b5496bf117425b4033806a00cc07e4305858e0b24150830496bb0f342bd434386820d0c2d04b5b879a0f4425d4b5987be119c25a4b57881e0ebc2084b558c161b3423c4b5386720cd42084b5182ca0caa13ac27506512d3e2b085ec808f011c0b880fe969b0a0c0b8832e87ef) (q (ReplayFast.packedGroup 6 0x2c4e28f8246961b17cc3cbc57f0a1518862e585f2848f204402784d114f2091c1b88621050a1ec418082fd05ee1de43f087f701c21d3c5c584328c432044123837109a229e4310881707ea10b4381c8d5161918862688a79048e0dc42688819161a235421683f30b0217d4399888f065e05bc3cb8702848f091c2688a79009e16cc2d885db0c420c0417c87b10fee26ee58686770dda26ea586c72d0bed188640c87790c420a143d882fd05ee1f843fb829101c2288c53bc67b0cee191e362872d0c8d188640c877902e60cc43bc868d0d2218ec32c86d7097612dc1ed845b071e0e24021802901fa03843fb82f705e61ec403287e10412028452981a1004a242c40d457985d2035c46c85f6809f134440c804f0c4229dc2bc84a702ce2bfc25d857313a92bfe58986d094ef134453c84d110320f7c57f8b0d16b212ec40b817314ed2c360278aff161a205c21e851d10212c36369888d0da21af457f84d110320fd41a38b57102211243bc89c101961fdc35987e095e716042fa462195fe134440c84a10c422c3457986d0961b12ec25a817308ba2c32579c5cd155d29962ce82e68c4312841f08bfb10221b44224843d0ef2205c0b98b5e8af3013c57f84d1103215e440884490ef229e40b986210b96264c3998731111e1b5c25d8573065918860b9874b101a204c34a862109761b6c4478bd70c4e241614383308c431d2c406881317f60dd43448bd68af3147402742cd865e2f1c2bc411795e617da027c24715fe16bc26882cd10321d2c4068813172e29940b3817302de05d43bc84490882204440b83e107ea0d1c22a860d0c4e1884320804f022e1a5222ac279171217da1a3c467068e2d64482840c822f173422e84b50da21af422a89b9016a045a027c3f507c2172c4c9872b0e621cbc446869f0dde15ec5f48285070a104400c804e94cb29941f083e707be2044224843d0ef2205c5fd86890da22f5c25b845d07ea1d2c4068813138e1cc4397872d0d8a1b244e089b90fee035c06f891b0b96136c316850d145b0a3c5164bfb91ce271a5e6c5cb17992fb61fa842c97d315ec14287b1068a0d2440d857b0aea0a042a186f70f950dfe1bf850b17c7228434c4bd784f20cba58ec3e716392ebe06b810e963b05d41438b1d09752bfe12384d1059a16f428a8baf0f6214c457f4ad38be617dc2e58ad2975f13445e48bae979f0cbc34886d7094612ea5e6c5cd12352f261428af2975f29e42fb4aff946e2042532c5f7124212ea51bc81914f2271c1b987310e5e1b14364842d145316142854a0f884600a4086474d89061082283c35d08450dd61f38a36859b20643a685a306ea16942d387f714f2271c399872f0cfa1b244dd87b11032271c399867d0e621b1421787790e5e1bbc3648877059a0b3c283842d0b0a0fd428588170a3a145c408881b06b628fa283c1e106e6141c4088063071e087c1ed82710af50b362c185870b120a441668ae10fc214341b985171022206c03181d3071e0d5c0558220885f03845118589085d1e5e24c87968d4306cc35048a596d21a2435e88e70c8f2fb4217424789a2206432387b115fe229440883e1145216e4296881b048e1de4454881706920fd45cb8a64848f191c3d88a29141e0a043e582470fc22ac60e582c8848f283c14087cb048e2ac25d4c4bb0da21b6c35e8671085a162415c4b9789a229e2123c4d1103205cc32387b115fe28a42dc852d1036229440883e1141e0a043e5834917621b4c25e845b048d28a650782810f96191c3d883010ef20bf43f082f70fee134440c8a2915632f3c40b48a595fe191c3d884d1103214c44c685b70b7222943bc843d05ee2ac43f04aff8c8e1ec426888190b461fdc53c89c70e661cc433e86c515fe20444c68b970ef20bf4070874f0fc12bfe268881907c2147457f4b978a6226342df8779087a270440b4aff89a220644e3872f0dde16342ba8a9f8a8617a2507c4d11032283c40883e10a3a2a7a44ec32f113a1d3a484c909065d283e32387b109a220644c68a0f0ef12ac640b87f71453032c5064a0f82e6275619788cf919e271a4bfc3e10a5215ea45cc93b05710ad615a880f852222e2381c1730ef21104210464793aa1fdc3238817179e2f8c381881b179a174c24185ea8c8f27543fb84d110322ac4407879702de191c2b0881b09aa2eba323c4d11032203c3cb816f08d6191c408828506621a2c4468b97103614ac1fa8aff081e1de4068897f0fc1203e558880f1036283c5d48815048e15945144ba990362e5e4ea8bfa941f27543fb855d0e072e5c3e546479562150c14284d110320f8429487030afa1e5c37d880f111a1b7c40d8647141e116c0d78b61848e1f2a558c28509a220642f48be90b821e5c0b78ab093ab147c4ea4b11911a103a4eac5a313aa1de417c85bb09a22064224881107c20a1454fc57b14832d8438249d589a220640b989d50a862f8c2f78be9102e116c3cb8ba9153d27562d1828509a220644ea88a70b6e16e43f082f90ef205cc5e48811087a205c1fa80cb1622091c22d840f0d6a1b5454f49d58b460a14268881913aa1f2c5eb877905f216ec4548449102e204438183e10f2e15f412386fb101e116c5204bd7850a134440c817317ae15da5e4c173050a2c2e1f08bc893ab2c2c4ea881096170a14295881b09aa2b6458549d58b46) (ReplayFast.packedGroup 6 0x2dea107c7e10602011c3fb804f103e170c194832b041e14b45f4881a841f058413882910b861b8c33382b70342086403e820e92471cb42f948fd8a5a16f213ec04f04fa207a2e3c5c70bc122e634486e391ce2e2a35bc2cf03fe0ada1c1c5c305221adc16781ff056e199c44288e70e3e0e0a35bc5c30cea19dc456872d070717842598a6c86f729042be43798dd62234206427d888e11041bc8816840b07ac102837b0a1d06f62e1854b050a278a06dc0470fee0dcc29081eb009e207c2e18c04808f06f402387e1114e14542d182f30b76013c40f838301b62044221843d0a56206440b881b08d2135437140db81b61ec413e87790d6e068457846b7808e22e21c1c0470fc2013c40f85530a961f2c5c7881a84fb168c02387e1037a0bcc2dd804f103e22a42248447102e204440c83f50d6e206c13e8553172909f6027881f0b46011c3f081bd05e616ec223881908922044454881707ea1adc40d83e108d2036c3d888a70a2a2bac0ec87cb04fa248a06dc047183e1f82023c0470f620bdc06d4047809e207c2e181bd008e205c45587790e9620344098383050a204429487210aa2151c02548f98d120ca2025c529050a0dcc5f3804b180e2d343258692919b030c0b488cd057d22ae2d188aa9197116c21040c7857e0adc06387b490fb189c30686050f6a02ec15c43dd8366294c32b88810dbe2a1415b4383808e205c0de85a30706206421c85b701b60bdc3d8804f103e280c47c881a8707036c17b87b1050a0be43bc804f103e011c40b81bd0b4605cc198868b0dbe09dc408843d140616dc40d85150a9606cc4e14277850a05cc1988c0d0d1d036e0238817037a168c2dd85b9115210f421c85150ef2204440c817306e6128c1c1404787ba279c2238779037a21f440d8aa90f62232c408804f103e1d2c4068813009a032c294866d08c611c44a78a27168203ec0d181b10d4e011c06d8547184e23f413b4aa98b460bdc51dc52d0b71289e065804d129e2d0407d81a303622c824f3c8cb1022013c1bc881e9247289c2f148cb87ba013c40f844908861de440c889388d219b243ec3dd009e207c2a5887d102211242218779103228ec23486b50e3e178a43ec04f103e152c0de83f50d6e279c40c46b78692148c1bb854b09ce101c234887d0d6e1ad4449871f09de15fc2ee466d819619b4392871f0ce21ad4515466d819626ac2f083270b02232a1eec1bd0b4616dc49182f90ef2032c027881f05ee1ec420381bd0b461d2c40688130cda206c50188111682280455481610d761ad41ee86710e3e116c6074b418c7218ec456868d18212aa6027881f080e28040b083dd07ea116c207466d8a2a013c40f81b309aa275c33688930a9613c2491c1bd124526c6370871f133d1c8e0d984f713622e4a1fbc525180506f60de881117fa30b45548819037a20442218723102e013c40f85c316821de42d1874b101a204c2de8af705ee1f843d880cb17fe15442a383f7172e30421fbc7190e4a1c7c473888f0d6a17c41fb8b4c985b2aa440c81bd1022110c2d185150b7a0bdc28f87b09857260c15f41bd8a3a013c40f8c090f6230ac391881707ea2d043bc874b101a30b43f08c2f133e1c9438f86710d6a275c19389fb052a0a5c1a4834b0002193c0de8c3185021c82617c04f103e150c2a9854b0f96206c0e7850509fe0d14269837317621bac2854c2d9812307c3d8492d83a62baa391c72305ee30b2391c92d10222aa440c84390b461c8c2de4c2d98121ec2615c515009e207c2968a61103524b655488190872168c4968bfd0b7924b655488190872013c40f82f70b621ec449688af850a22ba496c5c30bc2267c22d85430a9624b440d4be787f612a45f34c258a623092613c547184d30a613c88331236309e2e285de984b10f42de4a3b87ea032c51d471b8e3617825d4c671056d27be19589ef01f90e0e1f0824717521b4436a86bd0d3a10cc07a8382984714b40e782189843145c2784c1f809e207c57581cb03a61f2c40d8c1d8aae306e2e18c19933e305e55d8718982b07842884b1196221b4a609c5310b792a3e15c8a8f057d30462e1899f0bc22dd42a384631699253e4a78bd8981f26ac1934c0d8dde25fa5f4c5f30a962fa2605c8ad133d30261428b9706512fa64c5899e96830be45f485a3088e16f456bcbfd10221c8e28a804f103e170c3a5880d10260dcc530881b0a5a1ec414287210a8e301c2a8804b0c962b842f885851681012e02583e50e462b5c2bd4c0783d230162f988e30a2129862a58a2114c2267a53cc0b101cd1c8e28e837307050de61fa881908d229e42e185e10e321c7c39186bd0d6a1b5c1bc840c980706cc1014a1f8a2e287a548c517152130060ec8a4497ff0a143904bfd809e207c2958531103623e43d84aa9809e2aa25f4c04f0bf92f1e027881f0b8618fa508c2ff14211b8e57581a109e21b8c2f14b978d12239c027881f1717170c2f94a19850a28625c4c46f0c552c4e45a899e946f0d1427748b995d61f822b9c3690abe0ef4268c5ed0b2a13fa123c3e10975013e268804f0ae6091a339c6730e9d227645c8b688ae720641f08a790ae61ec42948a368ae70c0417e82f70ef21f843fb817301c212ec3a7867d0db5091e02784d11032091c58987b106020bf417b87790fc21fdc0b98a7901c22bfc25d85731139)))) (q (q (ReplayFast.packedGroup 6 0x5da0c1ca6b03061e34435828511a221c4346843d0cb22f644244c298ac6140a5fbc8f512922ff43874ba9838a075c38742d3936627a2102c1b309aa0a440f582d30cea19e436f86170d920814279421b8142086a5aac67d0dcd143e26a830105f21f1440581b30a360a440f5850f17521bca3f2c1210fc913f62cd84fc96a72d4c5aa48a5866e22921e6c007079903a600580e8905f0034417423d801608f25cdc4e317352f4e23485c30bc22abc38c4bb3850e30a25bcc51d176508062d1820096ab0f445aa48a587a22de2102c521040915ce25188a4879b065c5e9436d8ae60db21bac3cd06e92bc601b8af08c970f4432540e985ea03a25f3c51717ed0d4e19a8352977317345f349eb8a3a2ee2417c2f5105d20ae157882a92a330844a8405b80b627aa512c00d1449288628b8a208467156c119423d8bb208f2546c28b1519279628c89e497370abc5cd4c4f8876313a555c85915551a5e2eb86968467071c11943eb80e60faa633c19903f1319628f82850405318e511867d0d5925561a4858d0bd217ac2a1845b12aa2792630c06312851b9606b816102151a7e1b983f509aa14641a484f30dba1b9435e869f08620e0406b80430219317e2c78a9484c7015c13189d298bb250c62dc1d10589283e50780f701e131662c7852b12c5315e11a831a98ab164c17e82c492d7018c088838f12d6043238bc3010a62018c088871701520e3a629c55d0bd1245e48b874083bf077c1634a37946e107a628c1eb0a422902627c5911225313661a87e6989730d442247238a961c8a39bc4a3177d08f609282b1001e00141d18737047a0c6a624c51d06e628a635e88a1145210c2623c58f09fd31161a280cb127d310e156870a9883158412d440b881617da546c1cd1519016e297805a93930d6c29789c896e317bc5b885ea9177134c2c288bb0a01252e4a585749233308448c4c3f949e019c10e4c3d855207dc18f82e498771b5c1234c398946091a61bc1b70a9e2dea61ac51d0fed098e110826303f5262e4c58a7e95ab146456a4a25801e28921f1c3e3097530ce08f814292cb146426a896497df128c5f7415d85d205741724c2f880a1682585c173161530b62008c0d0b3e0b12606c1c103a20d024e7c9cf06ca303426f8497090a00221dec42308420ef41b54c21807a00fc1744c1f854e0b12608c219149e0a32607cbe1086128961558a2480ab0a2c02a81cd044130364e7859b08491ba6374857681df154c4cf40b7816e03ba604c3bb07e12c460b7846b162124c6221893095af170c2a58ad68d53298c16181c103a21aa24a4c2a51291300e1a2893e9037175440d4bfd83a2298a5f8c5cf159a0a6459d436f877e0dba5c9c3f509462e4c0f08578978f0a043ea4b9785021f625cac54b13622dfa5c9ca910dda2e3e39689c6847b09ac11e4b8b8a7a08f25bfc54b16f713546104b11962212da592c91d03f52c4e2a987c88c8f128c54886f10dda191a579c2810ee528060ba8309031a097444b415782e62802077c15701dd2a0e21f8426949f0864051821c928f0344061878490470994541481d88de1c6a40dc2a3062d205e3cf8a4e85d7170c2a5852304f90b8e17582e290271bb439686f10d8a2036579842c8fef0dcc2518bf10afe161457047cb90b215642af8aaa88b30fcc2c08b2508b11a5e2ea85d916d51806135826d033d17160e489468a9317142a485de8b8f0f8425a44d789ae2dfa232c4650b8d0d4e300869706a51d2e023881c8aaf0bd4076810e81ef04440a9810c81b706a40dc87b50c0a025e05f82b8812706cc27b404f812e024c25d404796f6013c40f85c318121ec4023852d1036305c5e3404781ee013c40f85c31046036c3a5880d1026011c344871906522da404a832b0bc2205c0b283b30f95011e02387f701ee208c0218c090f62226c589827106521a2c4408b8b03c208740d0855714621f822abcc090f62013c2ab881e9717011c3fb80db01c20b52589c0470fee208c0218c090f62013c40f8221043e07843a087e10aaf074c0e5855681ef011c3fb804f103e170c411804318121ec406d85df0e32226c5c58271043e078458980f705a92e2e027881f13c7170c4f14b2384e2087a411c04f103e208c45c832895af145c13e47cb88c630a22abc7cb0aae206a411cad701b6011c3fb80e118121ec414087cb10461f8417e8ab095af2c8c40bc81710322dec21c8ad70b7a164440b8819009e207c2e184391576013c40f871915092dee02387f718121ec406d804f103e0bf43f08b4d8522170c5a0c07d14452c8e06d8173008e1fdc590c0e113dd20ce143855110652bc60f381e3112d2a1646585e0948f0d14021838c948303841b98a41086216242c282d31742143a520c6c70d8619f436482d30b0e143a491c8d51245279e0f589e70be5289e2c48430942317d449084b693cf236c16a49c381c20dcc3174207840e247c16a494f817a0324302481188c6246a35bca47122509f659185f281b7011c3fb80db14321ec2107c291111e19c433e86b70651036e06d88110ef21124027881f04fa22e4107427d81b620443bc804f103e170c2988a110b1e279c60c40db8ef2036c3d88b97009e207c2e18c1904fa270c180804f103e253c2de858f13cf150c2a9854b0f96206c0e584fe929f013c4a7881e938709f4107494f8a5a) (q (ReplayFast.packedGroup 6 0x21c2051c13b014501ae0068007132a08c4056850f00ce254c035825704a6150c0d080a28277175448740a390e2321c6418bfe80cf0abc4bb8231001a001c4ca82050b5a019c21e813b0b36165c18a831b015a0564287820d117e068405182570a86320c1bd81610272109c1a281930b6e0e1c25684c918ee24746404193840a019c00682af12ee16b4118843d0276165c18a859b015a083445f831b02b2028c12b837b07d604e42138345000e26542878c830a8606842fe8181032626c21f5c5fd030205ec18f830286f700340038995055e25dc2d68067087a04ec2cb8231062a0c6c0ac80ad0a1e08142cd820d117e0684051825705d60dec26784ad14260fac3df87c10f8a25744748b7e87d7019c21e800d000e2654157813b0b2e08c418a80ad0a1e08142cd820d117e06841bd804307d5284e24684ca899f320c0528a1287d7320c1428aee86f7019c21e813b055e08c42cb8315015a0bac006831b02b2028c12b8543040a166c10689770b5a0e2c1ed8713071a145450983eb099e0a141bd4a6191ce257220bc285082d133e3df87c50946133a509c3db0a8630244d4848d15060dec4fc828516a9258656b87c0814710f44a9826501450e2e389838a917f019c21e813b0b360abc1188597062a02b418d8159001a094c30089530147023405180ab0e260e2c175c41b0289083611882af184a06fc538820d033d019e11882af001a019c21c88bf0b36165c18a831b015a056417581bf14e20a2c300808c85d70034003899504620abc0338439117e165c18a80ad0a1e25dc2d6820505d5143e0e3896104b10bae21c8533190616f417587b70f8229843e242eb850a0bac3f88ad70fe90bae14282d7109221bc1b981b31442143c3798ad10f190b5e45c890280cf16b410282af04620034003899500ce110445f8597062a0c6c056815905ae0b6412b896105d527e614287ac882f1f144058a1310dd0bae22085330bfa16da16cc15912a6099404680a30212044416c896685af02b4538882f1909019e0068007132a019c41586430b2a0f142e085ad05ae0baa1e2c1c70ac627e2175cab305d50b5e03386430462165c0068007132a20ac13883c484670a143df4067815a08c41198259032e071c033800d12a6275418882710b5a081415785a10bfa0bac19486890d1e239c3778145082e16dc28a857b07c22574424423380ce0034056895313aa0564132808d051608c42d68205055e001c4ca824f12c208cc2fe85330b720b5c0cf8b9b0b361e6c009495d8b86264a175c84310d60bac4334233801a001c4ca89610a86019c056895313aa0564132808d051609c4157897712ba0ca434786ef04660f842be89e798f2148c3e049d584620034003899502821d6424b801292c3156c4f3495d90ce1efc3f782b5100908ce11987b68efb0a445114067815a08c4033806b04ae094c27d853284671f9c0c1c8450ff61ff2056c231001a001c4ca82af00f201cc00984e30eb2175c0ac89a9064a180413782510a8101ae118800d000e265415781bf14e2257403c801309c61d6430080ac80cf08c40068007132a01ac0df8a7112ba01e4033801312c21d64056c159011901ae2d6820504620034003806b04661df418f808d00e6257412b81c70bfa16dc38f8c8303060eec056816113aa2fae4358c351091060e118895d038e0684039800d000e265400983ed0eb202b40b081390306275648e884314c2219a48ec28513a908ce2d682af12ee0c0c11945ad801a001c4ca85d5093217b42d5c5650aba004a0c9c231055e0034007877d12320c7c0c9895d011908ce10285fd0b71081615789770462003400389950b2216342d1813b062a0c6c21c8441087a16b42d585a702b2243c6428233123a081438f491d800e2474538809d00cd08ce0e38233188e279e2b18012840b31e42d189e71086219c3c387ef100a038410249e78b4630d4424877f0ffa170c4f3471f8f7e30d43db413b846200340038995055e22fc63a80131056138c3ac85d702b216842d18c7b190a04ec63e8257034207142ae8a710276095c2a18423068a168c641871f189e26c64d887ad16ab1f143d78b4d0ee126c65aa8beb136213da38fc8cb0e3d279e07089e69913264c4024c8199063202643c7c1172a1f125f5c7f117d6201a09dc13b0841321613283248e3f095c2a1871f1907147c28b87c08e3f1c7c640c7bf0f8231fe27b88e9138d1c7e5aa85c30bba1c6438f889b0dc213dc3f88a7b100d2d563fa886f101613dc1488b5513d131f61578601064931ee1ad8c7e917f08c40068007132a0abc63d8c7d038e13843008c7f06c2004c2ad875904b2056445f4c7f89c2071c20f8503092e156c0094c7d800e0ef263dc00d000e26543218755105531e62928529108931de43588670f7e1c8c3f74c7586aa125c20f4c73818605a44944c718bd20f0c2f54c6f827e050c04f807a9357220445689ab057131b615182c28f6b03343da406980d20422635c5610ba617b24cac1210bb20e7c4ca4c69887a21d25b9c0cb081d0fe605e83f894e704840a04a6f854a2dca3acc5d70eb118462ec8121062d155629e861089db060453744e987ea29cc4dc840d01ea13b427482088a93170c2a4899f0bc2155422f891a88df11bc0b784a314212f660ae82e5033e09ac19146258362068c30441778c4a) (ReplayFast.packedGroup 6 0x10162c982c2833b0e741cb85eb0b32163447a85ef058216e427d819d0acd0fb61c4894d06be01921f4c16100490eee14283cd0fa60b5c42e8397124a0ca43a5868b0d2e1b7c1dd43cd93ba2b921ddc5e90a861584350885480330a14194868f0dde1a3432c868b0dbe220434488e7104a1d5c1e581b314a62ca415b82bf0b0e26cc14a8297003213c4250860f0a9a1aaa1d1c2a107330bc4161436f892617ba059c5d5102a20943ab83cb0526056c4e288b70b9e0c2c0108329065602cc50042eb83b2295a137c271065108ee124831a83f70a64167419d838a075c343419b891613220afc3d501060f4c21e8389129a0d74032413780c62532045c08b05420a940fd40898ad2175410d81370b46057c044808b10a20c944e386430e661f4c0ccc88f10e5057e09b85a30b22163c15781990336070c13786010abe1564192801302be121c3f2419980d61754157875d062a04840ca8199047608dc0098c710b521694608419b80d604dc38985a30b22163c2ea821b06f60abc003819d0bda17ac2a185a50b4e0bac20f83bf0ace08ec3ac811d03350bae2a186fb06de0e244a180a5181106760cb806b026e168c2c785d504360dec157849b090e004c11d87590a8204742a1819b864a18040d0819b16f6145c36e86e111ce1bf42fb85770502128c3eb41378baa086c1bd82af026e17b424c849b090e09bc0ce882309c608ec2a0819706290676157839d0112022c3f58851109a21540ce8b05064a1abc32187d284df13842d6419d85ee2e4a09bc5d50436150c09b808901160e6c428826f09321794426819d064a0bdc55485b910aa1454298883f13ca0f844a5419d8baa0abc0078315033a30ba137c5d5043621441bd87eb0736022c0448083073a0e5c003826f160a0c9414886430fa6159c03d828107d20c040c4814484df0e5c1ce808b055e0bdc137856110aa30d45c9883f184a2132137c1f505ee18c42b3421b8bf2124c2f5419784de15b209bc2af0baa065c41184e30b420e8c00781370809066e5cb87f117f2201a09bc1971046156411d8759023a0abc2ea831509c616841d1806b000e003c487819b00f6027409b8081064a0bdc0fa8919088204420cdc7130a86066c60483ed00c202a4298843d05d60e320cdc71300d6001c3be836b05d61064298838f0e2e01840c4419780d617541bd82af073231c424d85f90bda150c2af83c7077e0eec3be85a10336065c0ce83150636047410d841f0b6616bc22083cc8437086c37dc6fb1055086e006853114ce05140c4895304351df61bd800f0efa247c61284048df7145c37d8281178e1f444f286e10dfa0e1c3eb46fb8a2e15dc37d86df12ee195c3ea89e50fa125de3f689e50fcd258629183e11345247e41588e991d21fbc28787d691d331344748657113d23a6140889e8efb0dec17b83010b6216cc389838910561df414088bf8fae227e61a87d08efb145c2bb86f911361df444acc4d0fdd1df632b87c90efa1dca415cc4b10cd208e0358007002604842438c6e8d5f0a4461b81b7112915a61bd885d00d61fd43ee82810cae21bc27081c30a5a13fc28083bf0ad22e6c0f081f513b6202a32bc54f0cad0fa61f486308caf30dc28b8ad88c63070c2968c108b5b070c476450f986e1b8437e84cf8a2e12b62a782810aed05760ae8c3d01190e1e1f0857486f70bf44a4425795b22dea106c86101961e22102c161065d01ae12b808f001a001c4ca823100d6143c256837b099e254c10681bf040a096408e8386841b00340358007132a08c4287808f095a0832269c93b1121133e538820c86f712b404785db001a001c4ca823100d6143c189811d040a133c1bd44ad85ae023a12bc00d000e2654118806b002620ac27185d7095a095c2a082650ad912b60068007132a004c03582310eb20474102850f011e12b4106c5db041a08c412984cf84e22582256c06b04620034003899500261d6408e82050a1e320c047854317fd0fae56582b687d3078444f43c591e6240a127c72b0be5023e0068007132a023c2d5823100d6093c12981c50fea29c43e2850f10de0f0e2a18285074f149456c86a084cf111c265424f800e00344ca823100d6143c04785ab0a860abc12782670f8a081408e83130636254c34b838787860502133c27110de099c52b87f484cf149411882af0366099c56c838684cf195c36f86a0811f08c4035825707d2099c118806b04ae09c447c806b046209640d0825704e2003400389950a1e21bc0e287f5037e1f141e2880b10721dac0cb88a111ce2a442f985f703d217042e589a90a82023c00983a70c95099e133856c87d317542f68231001a01ac12b85d504b20abc18a8265063605640cb8067000e265400784930bd20c942ff85a3185d0f164ef891f14f50e1e10184f103c2134c0cf40ad8c6229e2051c6af07d101ae0068007132a01e4056882a80cf019c118800d000e2654035882b062601e408e80a3040a1f0a1bdc253041b06846434205801a29c41458990814701ac03386430b2a0034003899510560f141578977135e16b44388b9510d901ae03585ad00ce17ea035c0ad001a04ec03589d502b2028c4118a7081470abc4bb80ad001a001c4ca82310a1e019c05189af0f85028e056813b001a001c4ca82310a1e019c0518067001a001c4ca8231015a143c0c9c86d0a96))) (q (ReplayFast.packedGroup 6 0x1e3c577c4a315dd2dce49d89c4929b25341134ab7956e011a5aacacd0e66223c338868506560ca445b89c50182034c4be4a0182022802594c4a3117b22f455f4b2394c21a2258dcafb11dd22f6344868b11ce22044d988bc961f1fcc4318aef87ea272a572c5ff02752b663b4806b0eae1c2c0bf807315a3047c09e4acb84f623e2559cab70e952a2613d83cc95071f6c53cc27b161d26b606885c30cd616244d64a77818225f2538c1450062126c1b34a678bfe24f2509c105140305fc3c144b38aba12ca29bc1c103a21c2a0a6c14d0a6d275616281d10779273e2428497159d272e0688b10937b0ca4195897d056d26a623f8b048027002400989a88e2f0cfc38b49b186ca108a1acc359155525d60e789749353004438649a384f20ca24ccc17f01192656546828b13321c2a4c8c499084d262e2448aaa8ac7140c2b1855b155611f44e5497b83ea25ea4c3c081030d2606029895280bf017c4a9497d82ce28024bbc05f0119254e0bf811092a30a144bf494d96c61b9a47bc6ef11ed252e456862a923f2afc3ed482f910220ba484ca6b0ead23de3478902918b121c24d8b049187121c24d8aaa915f1564281488b892a2172441c1f70119054e09f814302a6027c0c4485d80220024009801490b30d941b0833f0022004c19e4363892e0d8a42ac5eb18e2120c555485186ba109a426c2ab188520fe01e803f05c520be3f582b6904f17ac2ae84870e5120962ae8b3090470a04468438b868a0e2a40ac8831661200622d84268fd726f446187aa8973116c25c441b8b36106c28144fd8b36150c27f415d86b613f4634401980320572035c01900d516ae00c85aa85b3006416c408f8032023a033c01900cd1f4e00c89ce80130064004401180320042036c01900d903a600c80e88f77006441740138032004a3dac01912a51e7e00c89868f0700644a8477d8032222a3aec01911891d6600c897c8eaf00644d4408d803202320bdc01902f50d8e1b184268e2f0064540882700120d0a37dc483092a2aaa36ac545123519a61408669064d1ad605280ab043d1a1e2e885d31555197655c848f08fe2aac327c5d118a516ee185874a87af0d7c19e43d390c61e9c24c8870875312dc1d484ba833b21943d48497090a2daa0cdc4990906125440b41378c36223c17480d701fa0cbc0218b2281170aa4174401990b2022c42e83d307ae16ec42885f90032213421c819a803306742dd8851026e1e0c00c82f705fa20045a387ea833b16ec428819d026e1e0c045885d0bf216e449885a3107e20041b9851d06f3270c36386c30cfa1b2451185870a15067609b8783011621742fc80190a5a14c442a883f17ce27ac3cf80cb09261fac17e819c826f022c42e85f900320f4c1eb8301088e04dc4b784c9107e14b422d848b06e621544268a1f06920fd41bc4643894629da2ddcc35107e04dc3c185a982e62cbc4e345a785ee260209bc0190a62112409b44f192962792274c447099717e42dd401d803a2302259c5ff0bd110662e085f2837717fc487411780362302000c0010c9e06ea00cc0190f75022e08b841910aa216400c87bb03a614b417e82c50b3a0a94153808b00b61a1a20cc4b308322052259c117054600643dd84b310aa074c16282fd10b112ce08b80190f76216417e811700321eec5db8c1d0fa5117e14085a68833170c2a5898b0bbd0fb61b9842c879709e443e41178b86045c59785f2822f1fac2e18c1b022e099e60b862a822f116c0b088250eae0f2c13381670966117c419811684cf154c3e980190f76152c42a81cf0a86170c1e983d710a22a2442c82670a5a10e43c18505109a0d142f98bb10e550f562e18c168777062c44b439d80ea050a00cc01910b10e5e2a985de80971ed415f401989e2012c251801916361e0a0afc5d50bd902ce0b98083850a2424123404b810600643c183bb104a1d5c1e588510bf221742e182850166110c21c883f109a14a4238804b0a8e1c82059c5a90fd60eec42885f910ba0a1422d8397025220943ab83d507960f4c1eb84cb02c20cc4344868b11ce22344568c27133e0ecc2a588550be2012c254883f08ee14ac6228388810716a43f580190f060e5c1dd83d307ae020c05988510bf2217414288f70cda05844268439142502ce00c878309460a140b98909096d020e2d487eb00321e0c1cb83bb010621542a5885d0bf221441428173094612dc36886db0da619fc35e88e7111e19c432e888d016613a420c84991099020e00c81fd07aa020c1e9864302be214461a839d07da20fa0afc5a90fd600643c183bb03fa20943ab83cb0bf221742e185470aa2012c41f866d0a56057c42646438b521fac00c87830776190c42885f908722174336884c8c8700643c185a90fd630d4251883f087a21341fa8b730d6a1b540b984b6803300642248447107e30d442844198a86152c2f6885c80330be42d185a90fd60eec20c885d0bf216f44288515073a006442a44198bb60e5c1dd83d307ae17f40c0826708b622bc315439d8a5610621cbc39705ae21721cdc45b0c550e5e1dd839707360e7440b85f910a218c60b7891c8c0307240ee85e588020d022d6c3f509462c422d4cb0109e1169e2a9872087770eec27845a584960b1a1ddc3bb16021faa2b4c909097913c650c880089c72344344889b0d7a10ba20ccc35107d) (q (ReplayFast.packedGroup 6 0x88405387b514c9082e1fa852d0236219c37583490c2505b6224884306e6110442f80d70c5e1b0c46a86c90e5a1474586411b8a5a28844334039843e1104005885f07ea112442187610b46020c17a82dd007200141568a0105d20b9c08381e103ee0844105808d0642046c40c80b90b9e0a4c2cd8a9510ce13540b689648073020c17a821f0b46257c220800b10be0fd42248843002a25a402b88190072173c149852d051b219c132c4d5144205b6364858a8017087c041800b0882112457581d319360a8422485a305ea05b2005c00b043e110422482ab193505b65c9882a80730bd408382dd142605e455b88828017087c041803900161104224816d0fce1fb43c984a3073505b62208449013f2d5464d400b85ea168c15682e705d207dc00580050882112416e8633011a041c190811b0416084405c859b07e62a540238449013e0a4c626409f8b9e128c566872b0e6218a436284d5085a0dcc422403981060bd410f85a312be11041328ca100ae099404182f5043e168c4af84410596041c04f898705c60b9c0fb859d051e328402385cf02c2110422480f3131e029c16d84d509462b3439587310c521b1436b83f500722d6c3f6884102da1e82053ca3b0a5a088405385fd12ea0a324c3c155130e0c8a04fc08305ea041c132821f0b46257c22082a918420b9c3c187b5013e2e54650c7010e222bbc37f4b95888211244c78031044214b41b382db077e096c474498f888211240ea81cd11d20b6e3f88b9510c1099610f80830b4625a402382f512be1104224826500ae1c443528acd06e61cc43628bec84cb020c17a821f0b46257c4b4804705ba11240838161140205e4147888306460b6c1328217131e327e61a86a4931f173c01584a3159a2844399845b0d0a0c2c089814292d30bd416e82a9131e25a41908c21011932760e081d10029087e10f8868992329fc40c4c3b86560ca404c827302ed18ce16e8632901b239c40640d580420352615c1c103a21c4210fc21f01062fbe17a86b2965f239c35e8a6d18562122406c6bd101918ce0bc808c843f087c64e451385ea0b744c78969064202320b6c16f09460dcc2e78acd05261ccc398872f111e1a1436286d70d920cb41858433085a05b408a80b50b0a039c31983b904be144a52dc16f165e0dcc5f7816f14b61b1a4b4c2f505ba25a44414c2b86e62fba38ec3410e390b7602e817f020d087e10f82ab81ae128c4dc88d5171d087e0418c2b00c6101c17a82ab0fe6128c1fa8b0f0f4e041c3b4806305ea05fc0bc8883011a0b743da898f043e1d2c29785cf05262b344368be78e56135431446c188b63242155c0831856018c20382f510ae1d9c25183f5161e1e9c5f3828f055a0aac154884d0e96005c2e78acd14c21b04399872b08ce11743428629061602d451e4be785ea28040834883907e220c1714ab785520b6c1918265043d14362bf850c8fef30ec39846c18e161d2c02b85cf020e0584508439b86e605bc23586c117d9020e1d180830fde21a43df82f90b461124220884310be0dcc29087f710d60e6c55b4afd89b618a4127439b8f7e26b43d1820307361f5a4d6c47513590e6e154806b140224bc06b80eb0c5e005435f8075115a0e6c0a247f790d21fdc55bc74b046624923fbc7bf0892210c29083730882217c1fa82f90fee1e8c0688be710ce28a63fb87a301a217541fa87bf0b46080c3eb8b4f0466116c4ee8a5c8fef168c2ed87bf04061f5c047892f01ae240c51486888107020c3f984491899020e04187f6925f0aa40458afd05cd080e13d81ab04062afa3fbcab7125e327422087bd108214843fb4c9d925e2e6e61a8846956f3044487c449186a243a101c6890d1a1af432c862f0406035c0f0808a8107020c3e184490e3d020e55b8b9b125e311404184411935325e2ea85e8810705bc49788470946020a622c7a708821e825cdcb9b08922d525cdcaef0f4d28ae440888d14552d5661a8b9a956f2adc559892f193a311255bcab70892215c41a8767192e1d2c2e7829316a9325e2518449153e22f43ed4c6791ce2b2a54fc5d50bfe0a1449e8a9e956f101c2258ab71652325a134c2a9062a0b941348c66993b11044978c9b986a210254fc86d153e0e9a64cc2350a81325e20385d508960be42d1889f07ea128c154806b133a07e42bc4c9594d60232649c4ab06520cac141817698fb09d463e4c778b9e0a4c195827518ed00e601a8039086532462c68996991f0c7c1718269062925de01d8976836b15840da4c8d890e04fa40ec16f1039322e13d8330990b04ac1854c81816203521f1c583132505b60b683e298fb0cac0b1816b0c1931ee312804a98ef051c1948c75813205da5f6c4a317d931be2b2815e9897239c35e833717dd012e02582b68f232afc3c84c2f959a207a50dc499028a17442e98c2f143621641e0836a988b2b942254a778656271445b8329036229da331c9c50cc622da621c5ff0bdd30be2e985d10012126c03bc07702892b460b384b6813b0c842ea808d00a6027456883429857101c2254c1197a621c2237c5c308dd29862518acd11ae26e2487cbd310911e6e43688690bfe1e6c2a5899f14c21c623cdc8710252101c1e9890f157217bc2cb85d10f36159a5ffc4a3161d2f9e0d9834918552f1e251816f01052e6e577879c972b2bbc3d24b7f8f7a) (ReplayFast.packedGroup 6 0x2c43885c3094618d443881d501ae2f4c43184a30b860bd415e8591119618ac38d871902c21af4088843300c60dcc42342bd90e2075406b84a305ea0af40888063108e0dcc21988d712b90af643881d501da035c5e988630946170c3b482f502c205fc38d808d08b630f4213874b159a1cac39888ad0d8a267c1cd819283ab2f4c4318769010e257428985910e561d2c46588ad0b91021e17a810d02160b7402b87830b3e2e642114085813a0bd400580850b22021c15e87690fe6128c0ea8c35108e018c19180eb01da0b84283870b00720b7a191c06305ea24aa16fc50f0fb50af60438713013a002c43684a303aa30d4423825d80c608a61ad852f0719021e0428591013a002c528822904ba1fcc43184d507ea0c8c3b480630b1a164c17a808705be17fc2f585e90aaa230a12ec84710c6128c1b9834907ea203435886c1081908a6389809d05ea002c5cd806306d21da4436852f071a25ec1eb4115937210cc1b98840810f16342c989a7021e323c4cc40858fe6002c04e82f5010a2e6c0318087007e1e9c1af80d701d603b408a412f8fb6325c2ae8854822b05bc25184d50ece20d442b838b0e96173c1498acd14221ccc395873108da118444786710d0a18a436b832d061626d41fe84bb022a04bc12e809b12360af43138229037218121c5cc3d011a191c5fd81e10dba265461b87da86bf018c155c2f50219021e04e808500160aac3f9886309aa0fd404383238e96173c1498b3b1599021e17a82a91725021604e82f5007e002c5cd871310da018c17a852f12f60e3c1c6835f12b22e64075810f01521e0a01fc03d007e0214043883f01160c8a1b4c0eb021909a600483688143271433388850cfe1a3463b409d813a02842d182f90016295204ec3a3013a1efc05085a305f2002c14285bd0fde09a4295886703660faa134c09d0fde028400588430f7e168c17c82850b7a14542998adf103209a442f838b079a1f5a1c5c5d50ac22d3c4ce8483092a15b442e8343846a137c2a0426986e61efc56f8a29103102761d180a1013a22ac13485fc80a70aa43ab8053068509a6050809d103a1eb439e87b30b460be4483851505961c7c29587c109aa09a402385cf05262b34399872b0e5e1a1436f86290d920c2461b83fd152209840c781f10ca2197c302822d03722caa134c0a10b460be4483800b0e3e14ac3e084d5094614542ea879117f61e3c34486d10dba1be40b78c370f5626741348321065a25dc25c857509de0f6c1c544b98a8615c425c815e910706cc56d42e386561a2434588e711020b8a40ecbc9138d1e461548c210baa269c02f8269063e02321f5c9dd07d506fe61a879c813b002c050809d05f2168c52a409d8142002c04e85a305f21ef42de871f07ea14ac3e084d517260a3c15480470b9e2cf204ec00b0142168c17c85bd0fc20aa404e8791055220743d081bf0e66271a40ec4a30b460fd44e58b550a562e4c3d247e195be011a04ec5a305f216f4154809d0f231fb46268b930a561fc204ec5a305f20aa461085d5134e09a418f808d02fe16f428a809d00be04443c8889f00861a3413d81ab0cb2082204ec2a90baa01ac4d3899d184209a4046817f013a04423c8cabf113d1d5657d832a8de32e24341c725012f223c33880968b1724ec15f42db959a1f820dfc671111e212c3ad8829012d02860508868812f31f463d8297012d02860508ab30f85028615480a1037e002c16d88710586162a331c5530bc5162e2e184a30b1618d640e87a68b171f0c2e184a30ed2162c0b0817902fe023418f86350fb61a4c64546358ed21d5c54085d90eaa2aaa2c5c7c30216035c2c5895c85b7002c0df82a90f86028420382c305b518b644787908143028410bcc1110c502860df80a10d661fca050c0a110ae20d43b387c3042e218a050c2b317fe218c00581bf055217543e187690f4e269c25180a101ae26e435e8acb0fb61d5c4c08ad881430aa4086810b191e028404646138932255c2f641bf8f8606fc559458b89461cac39886df115a1b14315845b084e0d141cd886d135e135428d84f287370d6c465884707e60dcc21a41bf837e002c1cd887110c60bc43f984a30f8629b439586df115a18ac22d8427068a162c26a851b17b9162e431886d06b62e6a1cdc1bf10c60bc43e1800b05b72b943d3816f11ca1a24345869111ce220436f86d70946218c3f982db0a42146c423839b10d90b6e16d886287370d6c21389d108461f2c20d81a105c726cc15b42db82de128c52d84b7108e116c213834506b621b44d7898885571264110c957132d087e44788ee842f05b43a5420b83562a7415f41f78526223c338868514ed075658787a6837f0bc442b88350ece1f0c3f9816d0e962f4c4388a9f16521f6a0b6cacd0e66223c338832b04ea2f2c331410789422d7a073c62d0d0502be5b9832a814f22844738b0c81072f8c1c04039837e085c144828b0119002e041821f0b461124220800b1086217c0b68039173a078457581a103a6219c26a85190692228c4b2403980161fbc10f84410016217c04182f50b4605b44af83f50892210c1b98761105a213c16580f300721e8c068820b0a3a2ee44f58867014e005405782ad05d2078428886eb0de21bb4409888d0d8a1cb42558b570c5e17cc07385cb0c69029e17a8057020e168c4e981d503ee))))) (q (q (q (ReplayFast.packedGroup 6 0x8120b3c52308aa1b54205415980b21ef400587af05221cf43d987b90bee1ccc3958731111e19f436286d70e8207bc195816702ea0fd45f68b590a122f3431440598c620162093c159024d12962e781fb11b617d2234c73315990ff617f82c287d714342f9405989460162107c20f07b71ccc2f943d785fe042a02cc9bb00b10e7e2ea82b1023e2f0418d8235045e0fac09e813f00f2121c0084391879e1c0c5f642d38562047c62b801083ef17545a78487093601d40ed89ed0011016609c800b10061e5425180cf00160b4c02c87df05fe0b2416182a314de011c0eb85cf07fa1f2202cc7490ffe1fe43a388bd03ee1f24023806b0baa2bfc02c845b0bda15942ae8b0502420e74384839f17820c6c09f826b07d501662ea806b096e01640b087090562047c18d813f046a231202cc075096e12d42e3816107b61ff40a28059118a04442ae89ed192e00bc2d8839085a7202c2348a6d12961caa0fbc5cf0bea07dc39941398f8604e40b783d710c5085e43187f303ab03440b6c4d3065504e63d387c3042e05b41e381390e6619f439786c9094a21b428d887a8273129443680cf159a264c3a585c105460b1c0d0813905a619e4321861701ae042401381d50fb609ec4ef42d389460b4a09cc76902fe04e43ac44a5894620d442b89c70e661cc4447867d0d8a1b5c252887701c61504163828f0b322e141678997002e116c5788175096d15060ec891e8a4307240ee870a87fb1a4c55f416d8f860f1c42b88350ece218c3f981bb02da2f4c3a583fd10e106ee3f987db05222b1a09cc139132d033e0678441037621a221fc483111506ee06784410f86033c220843f0376101c6228bc7108d033e00580cf0a27201450c87be89f706bc4a644b3913629ea212c2ff18d9033e0dd80cf0f7a1e3c235816f0f862dfc3d684a305fe28442e782ad98da011a067c1bb0016033c22482ad084a12cc155c8ef05561a42277c0d1112110960b7880307af11ac25184b70db6223c47242ad88921e54156879c830f22d431540cf83760f1c42b883510c61e9c235816f09460fd44758a110da21b6c2c1889b0d7a223c58884a5065e033c1418186806b00d401b82d4878f002c40442ab8dae2ab20ddc2ab088221a4155844103761f0c220887106472f244ae41bb855611040dd83c706461f0a1e3c499058616644cb432380160aac220880909321fcc19189968737265c58185970ba6216421241bb887e11040828a1b03750dae016836a8557002c155839b09de112442187bf10be0f1c3f783d705920b0c47a868b03420a9400a86df03ae07743eb822710cd13be1cd886887af0b2447a82c3054a005455f81d70fad0e6e1eb844907361c7a25dc1e10e6612e633e874087370f5c155800b086611241cd82c3051e0a8c0238acd0e6619f44f444b3855a21021cdc4a3073612ca191c5c10646264a259cb770fcd11b601a864313c111865e9880a8867112410843d78f860aac1eb82c905860a8c5c2874b03ae2b3463387da87fb17544cb84b311850fae0aa832487af002c40487f3073729ec33b8b8e8557002c155839b08920bfc3f783c7908620143df829106e614845d2439b855621a21c5c3b309ed0da60908c8c86bf08cc19442e189f617a2155c00b015a112417f85b30e3e0aac40187ed094622f43ea835f05c22194107873312b90d7e0238acd0647083c39942e1992e17542b288268557128c10882ab055a1f9c422809f0cce203a156c4a316ed0aae2518b77013e1f9c3a98821107a1a245e98abf02da21243e880470477158464b4211986a1ff20eac06b0e160b1c08f80b9027a165c11d407b828a17b41e3807a830f0b3c16880e315e1054603a8a708237165c05c40ad8f86002c043409f9136239c169409d83ba072436c408794322022042c3bd005e108a021c06300ae00ec16281c103a617941de403d821a0b1462d803d0382303419e8422801702745f7800b013a021417a85a3007e23f41658087105a1d7c3f78867013e010c02e8063108602b442f89070422046c376872d14fe20641548018815b0dcc28c80f307ea0d2434f8381035206e434c869b0d7a2234317842d0822054405880ac813f002c04e8085010e0bd42d1809f1826210a04fc2f50b4616f408d86f3111e0752043c087013a0bd404285a30016304c6264087813a0bd404285a3007e002c47e808700ae0174031809f120e084410a818701d603b404683bd187a166c2cf8bd90681061e4af82ad05d1021e043809d05ea02142d1803f001623f404f8c2510560aac06b80eb01da061c61a864711d21a940f08038830f0bd42d188fd184a20ac15580ed01ae04440c3864711d20784546409f810e027417a808500161c4c04f898d057b14c44b5409f813e021e042809d00160b8402b805d00c60af4031805d00ae0bd42d1803f11fa241c04383bd04220854075859b0b3e0d0400c8bd8857b002c04e82f5010a168c01f832301ae03b415e808c8647168c17a895f02161e0c156c2ad193d0b86005809d05ea02142d1803f05c222ac04380f70222035c2fe817f14a202341f98c3d008e128c46c8acc85c3002c04e82f5010a168c609800b013a021417a85a3007e0aac07680d705c2254c04642e18b460af661e804709462b3439886c50229075617a81d4810b021443441d5939a0442042c085013a) (q (ReplayFast.packedGroup 6 0x2eba02fc02f0062083c148846d02ea017c13f41758e260c040ac8b5501ae018c2988a3f021e0e3c05483b707e1017e017803106021c4c107800b02ea018c2988a3f071e0edc02f83f082eb05d418085db068e19ec36b84a302b2227c06b808f073e0ccc1a843478bb61d3c06b889f011e0e7c1a3835181ee1a921a3c4a306022fec368833382160584123407f88923134148846d00fe09fe023825989460fd40ac8acd07222fc407187330676223c3388685116e034c1c9407f889205d403f8b5482eb2fec0b3c68910e501fe0ac80e501ae128c1c883f5052211b422485db113e023c1cf8bfb0da2085c08283330d4a1bd41f0834700fe091c22e817502cd085e2968561039e07dc0d2c36d0a0900c601888628213137c2ac84fe806300c401780e785f60b62018c7f3041e0964017800b0522215c41a8767042e1e9c25183f502b2038c07280d7034a1f6c13f886d06a22fec33386890d621b44084845b08ce117401880e70e95042620684b7069205844238063021106963b3883510ae0692073c5cf09ae039c1c9403184fe176c191808f073e1c2c02b81cd00ea00c4637836686a3034c1a8898307050e5e2538ad08727173c4de415180ae07340a8409b82ea0cbc04d84bc8707034c5e1435d8fda0d6617d88f518560b2212cc259005e0d5e49a87f305b323d429b82c885670bec4cd4105839a015c03a8031000604140a8425984b2083c14882b3005e002c225846d10ae20d410b815901c61e9c13f886d06461d2c2e78acd05b21ccc0dc888f0d0a0ca44be832a8647018c2ed808f073e1c2c0e6807513da230c1ce812106b200c216cc9c5055b1c9c566421782de085a13fc5611886230c2e88a66820b04143198367051227da139c3d10bed0966431820f0fb60a442368857106a09260ac80e501c606965fd86670d122244518832901a6069413f8273112d083e017800b078e0c04124820f0fbd09261e3802f0016200c12487c908660a04577879504b2195c4034259860214b4389821100c6017c1ab42278a9e0a044b082268493002c401824915de1e52124c00b005e0f1c1808433045a201c40185db049203dc3848089008e173c1498c8907ea2f9a07bc30100ae03dc078810c8493002c0178301073e011c2e78c890946298439880d70dae0434085806302c2091c3fe422d91fa14b42b081cf188d083e16488f503ff07040e8870881ab154c4f140cf8b86083a017c02f0f7e002c056ca191009027e09e813f00f2092422b849c80ff128c2e340598b3e100404e82c4805f00bc1ae87c500b211bc3c74059801600bc3d7835d0f8a02b402c8407019e03cc094895d0e66223c338867d00fe109402388e10656035c0b083d680ff1cf43d987ad0522019e15b874f0e8222440c580e301a900be1ae80ad019e002c03f802f00ce027c0ff88ef0f260bfc4ae8c6d0e66011c33e88e10dca0caa0ffc7f50f522c6c17f82ac80cf202c2378794805f01fc1ae8059015a033c00581ff045a2c8c06780ad06ba01fc005805903fe08b455f802f096a011a017c5c3084a1f1c4ae872b115a019c3a282830842108c22d8497090a273c2ee85d7046a150c169833d00ea00bc12c428380ce167c2cb83ff080206741a0836300ea002411a831b05b221fc1298543005e20042ee422d8fea128c21281eb094a011a0ffc7470ff21ffc3a4880b0fbe170c17f8c890e661cac44788ad157e0ca45e582750f920a0c6008549100d01fe005835d00fe07fc11684b30d1108b647783830f5107fe3a387f90ffe202c378879483c71a2c4568396833b019c2cf859707fe10041a0831506c608d4004407f80b204a41ae80ad080e033c00580f306460a4403f86890d16226c44080350e9e1d040f1819d05220adc44881b11901067641c85c3142d01fe1488129157e0e0c3b5885b033a128c0238c2f0b9e129413a832b06522f2c39981e303fe05d4338867d0d0a0afc1dc807f0e9e0c2418580b10c8a198408c839304590e0e1948383065506761fe80670252101c3b6840b0842108c24b8485033a0d1434b823505a60cf44d8850700ea00bc437884904b206cc293854318fd102e3b680670b3e165c1ff840106820d8c03a8009046a0c5418d82d910fe094c2a1855b0342105a191c32310150ff655f832906560e0c3ee435d80160d7402c80ad019e102c3d68425008e2c6c3c78a510b3e0ff2205c4a308161e3c284cb1511dd102e3d782910932102c02385cf159a1ccc447868506560c2c0b089f4881729441ff8597093226443d78291067e17b43d583bf166221cc581882f0d150d760568059019e002c1ae840b008e14242868b1b0f260bfc54982c911ea075c37f450d959a2c6c31687328a1329442cf83ff07fa0b6c399888f157e1f1c5b38612896b07ac25184a48817128c21289bb0fbd0d76205835c88ab116c46f440b894626ea093c315024e0c6a04fc6890946027a19fc9910baa12642f683bf14a20ffc205855d067d0d7602c80ad019e002c25188bd06ba1f22205ca510c26019c1cf83ff068215942ae800886bb1f842518749163230d40b787fd0f2a29444c88067073e0d741a043258a562692102c08106490566321874e80b3128c02c4139979a17ca02cc13900b2033c0ac87ad05fe109416488f50586011c15285cf0db217d40eb80270e661eac088888f0502) (ReplayFast.packedGroup 6 0x4165eb8ad28007002c0018779020a0ab445b41058e6a1dec3c080d3018211a414981048007002c001876f128e0626477811b8d121a2c473808991022e7c15c40038016000c0cc808902360622044c7710e2a01fe481828503a9000e0058773000601fc3bc4003801605fc0018aef0edd00b64ee82b880071dcc2ed81eb034206ac0db87710f1214b404480030936121c0848012800717542f68b030abe004c090823d06d2050c386802d00e2000c280859d0eb107ae140887303ab1a2c44089dd056d069624d85650bd906662ea85db011e2d3c0fb849b090e0b4c38641898baa17b42b2855d002605560908369028601cc126818902aa0c4a0bfc86302fe002c434878b112621c20bfc00b0f16218c4348173166a1d2c2ea817f08b6265a0bfc00b0f1621a443180cb14561a2c5b441798bee05d62c085cb16a505ae4478b68816302c423d86cd0c42182a08dc5db011e175424d848705a6004c386855d046a29d2058c5cd094217d204cc339066a20a44fd877a80630ebc1c5402180421d3c058803081030d6c52486010845019e0f58c6480630ca419587410132097c1dd400b801600c4040886b0b8600bc43484410dc61c64542859100cd040e2b7899e801700c401788690016046a07bc59d0589001e003810281c72a2c4da400b805e00c40058805010221ac42f875f105a213c0fe80f301570fd4042c5c3052219ac57e8abb0cce1a2438c8a31112202144cf862b0042030423184710c9a28f40c584b90d5902161958c3b02922d2446d874e810300c4017800b015602143f782fb10d211043898081007a0bec3b08c2d054e0a9400a8057141d0216055803100161d7c416884f005e021422083010e260204421851d06e6029c333868910e61f5c11688671442012c37687a30e5a0cfc648404b86520cac4d1809902c6012a055c031005e021408d800b005e038c0428713015600c442f88050ebe213c079829101ee010c40c40ab860202aa021c5cf14fe2494399828704f2223c338868506560ae40a3804281ef00c400588050522217c01780e3010a1d7c416884f01ee1e8c06881d5057205ac0b186670cde221447386190d1a17cc4d181518b022d5c5e640f78602176c402808901ee1f5c14086af17f2219c0d0852d11fa040c62f40f78bb602241cf80f70029038e018802f010a038c08dc11b0fdd04b62e7826482370c041bd810197fa2b02071c00b00620214017810101c62062080c8050522217c1fa85cf02021e8c06881d514ba0ae40968a868203173c402829110be0fd42248843021a1f5c080828d0a5a15840e781a4820311240038101039a040a086c2811249040e296830104c5038e0058031100a0a4442f808507ea1124421875f105a213c08187a301a22ef40ea8a5d0572038c072816b08e6199c337888511361864346874108220ca412f834b106e2f340c887068207002c0178031010a11242ea885f100a040c1cf806b042e040400a410387ea0c043eb810d0bd616bc43982810d121a2c4ed889b110207843a78a3101ae068416e821d0206015c03d410d88b6121c24d885d10e61a2c440888d146210340d081b7068a219c078c4df115d02160188868808703440bb403787fe1d32018c031005e00dc02182fb01ce1014033c5fd1439017e0e98a44808700c4017800b00861c4c02f80811899017e0188043005e00dc005805f0e260c0422080810946056459780d70d122734085405f805e00c401b80430882002c0338a1d131a164402f4067806e17f202fc4a31016108422d862b165e1c62021c0370062002c3f9840701e6202441a876700ce21c201bc031005e002c01b805f08820c043898081189a00f42c9859f11fa0214164403d808600f420082c503a6275206dc7f7159900de018802f0016017c389808104220a4406d81bf02de23bc48b86890d161a4401b889b11ce220436b874f0946264c07185cb0b9a0b8c448818b019a239c1398c4b0752222206dc44114a2126406d840112ce03c40bc813e81b70c042208a5109322614085859b0b3e1644200803b00ae058431989070e3a0cac0f98215033e1a2411182370cfe26d40234081860211040318531147e0e3c1aa808080bf017c01884a30a12176c20383d30441017e0208031080e176c62283d307361e6a025c6270c1a036c025403180be00bc1ae805f0016200c018886510521d6c0798067852211bc4ae87330ce219f4033405f805e00c40a88175006205fc0868bd300bd04360b781d480bf00c442d876b10720544017890f02fe0c043d4805f008e056406b810d04921f72086c76d011e043408580570c661c3c11782b1023e046c18d417f801611820bacbd306022fdc3fa415180623042087c93515621fca03fcacd03321cca018c0310083233c4774031808200bc0188301041e043c1ac87ed0f421c4c0ac8c3501ae21040318531147e01fc1c7410f8892326a082c88f0ce21a141c940ab80c614c451f838f076e02061f8808101562c9435a410182a20404082407f876e0fc40bf810e80bf0a442368258808300c4017805f060223d41bd8bfd008201fc531844900c614c40e9894280ff0c0447a837b17fa298c35281a10396074c36782270de9017e155820f005e00c4180800b00fe017c3c98713189a128c4e380630a6228fc398838f0d8a0edc1f889b902fe))) (q (ReplayFast.packedGroup 6 0x3fc208801b069213ac4df8248820b09145b44001802e101c00187c701ba002c3ba8bd30fea03643d6815b02e61fa43f18743017a03240aa80470b9e046422d8467081209643f8800109b21a2c3958104823306b42e78173142212842538355017a2f5c3138641129e046414f818d061a1a041274155802e101c00180dd00161dd45e987f501b2056c3c985d5034a05ac22d815f0aba0554567416b880e000c00b800b0eea05cc1568b690ee9056e0b987e90fc61d0c062846b155a0d1c369833f022d036600b84070006002c15d8774802f03740d08189044e002c16382a3051e0c1416482ef02e61d9c41a8b8510121d2c00b85cf02d6056c5b486890d22226c33f86d705a20b3c18581070316036430342738d12239c132ca7f0e95089e005878b0313062411382f305fa09cc13287ae822f045c55d86d0822f05cc1aa824517ae28540ea81050e66186c08b80fe84e7089c139865b008d09ce06e81a114ad089e005818905e606463bb82fd14321dc20c4c0dd03420b2206ec40701ba09cc203801d01ba06243e2819100062fdc1134189880e0074001822701ba06241ae87dd06a20b0a1aecabf0d12239c617435191ea0a9459c870e8313101c00e800318da089a06ec40701ba062216ecbb712922e1a139c1910006007411382f30312202c132c4a30e6e270412fc8d71365056e5c088db02b5062600e800b0311089e00587f50b8622c43ba4191801600743c5887101bb170c458401d81ba007416e819102030dec17e81008323007416e80dd1602144a0bcc49b04bd037600e8868806705e42f9401d803a099416e80dd006505ae06285ac81bb05cc06e8226809f128c02740dd8502037407ec173065e1a24473889b07c6288a06ec17318da0bf4580891d0f5d00ce132803302e60a1c1f38bce8067099416e801d02d603745a1845b008e17542f6854302e62c041ae832f0d121a34473863b006603e42338a0d04e605cc3fc80df0331037613282dd003a05ac0b98191065e1a24345868d1136239c36f863b006629fc1398b0108ce11ac22d8173008e175415185ed058e150c1a88b9f05a203740cc833b0f9a0bac07e43518f921e54549825103ae30cc384419186a22c0420480c906ba173c13c82850f721ebc3d982990be61ccc395867d0c5223841678191145d0d761a8846b08b6011c2ea82a30bda0b1c142878f0f5601ac12881d718661b621aac28707ce15a21a8c37b05fa298c16181d103960a9c3674347894e0e5c50886d3067f223451942458d121a2c4738244853b0a7455343398542089617782c282670cc449b8132813717ac2ea8b6080df0a841778970803b01bc3d3846b04ca031442b8173044a1ccc3958731111e186c44686d7065e2f5c07f8415072e026c50a82850039089603787a708d6099406282250d1609164468a330be5089648087a680df09942ff8857106a1d9c19c87db050204a40b9832f0d12239c037845b083217aa037c1730d221b5c0ea81070d162234332868911ce0a041cb84bd07ce04e42f985c10b02172c1fc85e9081e1aac2a180c90c46183c037822504890ce655c864f118503f619a84f51061025604a80fc86671a2447382da862714b42b086f685bb000c13285a90fdd0b363d687ef02e6096416687c705022c5a166c4a30fdd09660e7825882d70b340b586da859b05cc46f4105865e0a1c08242bb82e62472156c6910dae237a146c54f04ad0996001826500161dd414682ab8ee20bf4354428d960209fe50c877684cb002c3c5426395e60ca212fc55f0bd90966296856109a109262f980510b96180c30f41098a5a04220bfc5d50bd5000e0bf800300161e1442f8865042f170c4798b68830f1e8c5838475030d07ae44089ab0572118c5b2417f800605fc005821703d6002c10b80cb0bfa21ac2e182d70f7e092440282559122093655d86668493170c5548be910cd085e3c3818997a61e32001c0030016085c42f87850f42030c0c487a0845b1a2c440802c844f1d5402342178252000c42f800b0f0a05cc42588290bb62da425180b082b303840ac40b18d221b5c34488e7075202c425b40739696221434688728007002c001878702fe085c0398b2d1031085e583832b0d121a2c4738881173e0c9a039c1290baa085c3eb81a5044e1a2c33a86eb0c721cac03942278252032c3af882d0bb622044468a2b064e275c2c48295052e06844fd8b57044e008c22686090d9611e210bc28110e6083e345888113ba0c9a039c7a30baa06943b08073100a0a443a780d901ba08b40b08171041e121c0908215042e17b2107c5d500d61d84416884f10ba0b4c10783a10f7e005c553422d85221754065875f105a213c5eb832f04660a1c10784870242116409c8b4f16ae2eb441d86bb0ce2256a107c5d500d61d8442e82d3044e07341d040738f4617540d280cb0ec2176c154875700e6083c0b0821510ba089c29a81a10bee08b4337861916a616042f9422d973e0aea113c5d500d61d8442e82d313da01d41d042218aba08d412a421d8a62169a10bc075049a1cea10ac48714e5083e2d1832f01f209c411980d705ee0ba40f08a9110ce073c62041f78a46149446041f38baa069403585a305522a0418b81210e2d000e00181eb82e6032c195889d0d12160c55741d588ce0f7c25e4199827217dc13c84b10599) (q (ReplayFast.packedGroup 6 0x31c42ae8244849f1e4c124c49302fd091623f8ace845714cc4b782ff044f28643ef420f802e1dfc3c48ae30bf217542f485eb18e211fc00984fb0aba1dca05ec017006617e40fb877505e602f2101cb470f5d07e61fa83cf07a22b820fbc5a313fd07ae46d88e083bb077434641d78d16068444681d683d30a14194868d0cb21494022869d0d12226c0268349070a0f944ee8aa683c72f940eec6591611023e38c872511ce223c0478a6c83af300c28041d5829631d20e4c06b028a04fc03a811f0e01032608f80c9027d061e19a88310a4a1c8a019c033030e1f1450c880b05e60be43fa818b0f190716446893e83170a141078328830f00cc2e182d70e7a1ecc3dc81870f5a062c0e0c0cb0be61ccc395888f0ce222b44d5832906562d2c0d6cb7508c609e40b28833050e189c32f828117661a5438c872509b614e4338822b052a0c9a0c5c7b90f661cf42e18017095e1dc417c87af010a17cc399872b0ce222b444884090bc1061e3dc87b30e7a170c17f87710be604f6399872b111e22b4075c5c316ea0ca44d1832b0bc2309c143816510210326240849105a6175c00840338066032406ec7c501b3286440540c98066170c16b87af0e7a1ecc3dc85f30e661cac44786710cfa22b407780c90f5a28c43a7832b112200860a48020819323d402882c8811f09d4649405385462ba2019c0170b46014c019873d0f661ee43e285c301921eb40cc80b90f6e093c336847101962ec41a5808e809305c402489f08193170c0c38c18811f22b461381ea8067014c2d18017095e0a14492804705ae2c043fa80cb019202e4424804d01b204a410587dd011e24bc06b80fb0c6e18e4473888d0065036631e87a88193037443740b9888614ac2de40538b4600fc00b84af0172062c06c87710f5a1cf43dc87c5088e16f428a852b0f6e117c3d58043008e0aa44d6878f030201ac49780d701d61b64064807503c2044409e82e50622014a021c293008503660c580b90b4600fc00b82d70f1a1dac41c885b0fea111c142851f0b7a2494295804710920dcc10187dd01b2025c3d4818100d6042c08880eb00a61c3c2ca869703b600a461440d986e6147c36386f30e0a1e5c06c41a7892205120c5c18b03331f14091c5c3024630620c5c0b90b4600fc00b82d70f1a1fd4437844703660a1456d804705521a7c42480ed063e0b940f080df9522297c1fb40dd83662fca05cc01715d602e45c681d901ba1f143db87ab030e147461840dd95d602e40ee81c90542168c06e82d70e1e2b7c075892f008d02e657581a1190e320c16b886f050a02e406f87dc81bb1e34142851f01ba1c820c4cbb5008d061e15081230aa62cca0c2c53114b2018c2c9871318b905ae22388fd0b260aca08cc44702d6164c62d84070e2604642988c6082d7132c52c884880bb017408840b58afe2e42045c5f30e661cc439786850d8a1b24317850b0a22035c2c38a3d03c202d404585ba82b7228426a8ad5145a1c1a0aac5330b79054e0eb81c50e1503b6222875d021604440768976829b168c22388fc813b2ed447a809c823323d44a486a4822f146c05c4107908a25b455887d082032ac43ec40d9850a0dcc08084ab180e0362082c3370676142a080c3f507d9037e57588f5175102f600b85f90b46132c221877f06e60fd445385150ee20a843c0877b0e6a0a1405385330df202f4174857901ae12ac064862f03d21b0c36480d8817b078405e80d70ad609b42e281f881bb2ba42a9877281b30dcc28e8bb90af615dc28583ab07ca136c48d40c98a3a02f61b9862f17c2144205cc1af051902760e9809c813f20fc3cf805d030a0442028c051039607040e886ce80a31eac0eb81c50db1005e00080170f7e101c00187ef020221a2027c1710c4d005e00088690002005c20380030fde068457580ac803b1bbc59340178002101c00e886b002e011c0058787030e04a42e180030fde20b44278b01100a0a641ea862b0bbe11c4231804f0d12226c33f814d11c1013e0fe835e802f0004203801d10d6170c00b81e3157d005e203800300021fbc151800b0f0e007443581870fae01ac16381d7002a006c22d80168037047c0a98c33017201e42cb840305a5005e20380010ec20074005878710d6061c3eb80030fde01ac15182c703ae005408f809f02c200043eb8001080e007443580030fde0bac43385c3002e0cbc34588ad0a96177200bc1fd046500062038003002e1fcc00584070006005c3ba81730fd21f8c3a18bd30fea03740d080d90f5a00045b486890d1a1a44473863b0dae041c0ea88df08b6032405e80ff0036013c2f981990b96129c30182470c3e0142064c5430a9e17b43f8859511d902f600584070006005c3ba80c9017a05cc5e980dd0fea03640008b690d121a4436b88df08b6239c3f487e30e8617cc2e58add0c1e069c16687f08003005c203800300162f4c3fa877501b21eb406e87e90fc61d0c3e38001020a011c2e7811708b6117423382590fe20ccc2e781730fd21f8c3a1832f17ae0a1c2f987330e5e186c37780f901fe006c06f891b118207dc2a28386822f05cc1a38116820b000400b840700061f1c06e800b0eea2f4c3fa80d90f5a056c3c981730fd21f8c2ea81a5020a116c22e846702be09642a1855d0fe22b3c0908b690d121a2c346868f11ce223431d86ef08b2) (ReplayFast.packedGroup 6 0x1454036c37307ea0d240368a2113d603d46074185860206b208cc017001e00940e085db030a04620e0c5f90a62263449881ad85fa1dd208cc77f0fce0c0408c418586e60d2428c84d5014e0dfc34486dd065215c44f24175968e1ff20adc29317ea2d2a0a4c3f514161ac41b986bd14d2056a093c5c3038104561488175177d00960128017022a011c2e781270fe205241268b4a8293214c3b184af0085049e093809d165a1fd2093c017095e02743b5885b00861fd208ac025060e049c43787631062214c3f881150196170c2f987330e56223c45689ab065206b419541158b86214c3b1800f002e12bc20385f30e661cac398888f0cfa22b436283290656231c143827902ee052c0a4874f100e04f408a4127824e02743fa800f002e0614405829103be2efc00b84af02eb0a4406580e114462ef433a888d02e9077e1488b40830b032c09e89eb109104f6221821c809f05940274127801e049c180809d0f19049e0078017013a1dac41c885b0f1a1fd4223850f0fba041c08087a8820f01ac0c0811100ae0324387410181a2012c35d87330be6160c2c085cb0b9a0ae4442868d06520cac143827902c6246c1a684730825012e4478671009502762a58c1a8067194c0f84025804a003c0198047013a21bc42988310ec604f453f409d801e011c2e782fd14fe145c395872f115a1bbc256863f15621f72019cbc5006621bc3ec8b9701a900ce28b82fd17ee117c5fe82dc804b003c01280470b9e003c17e8017080e29fc39588ad0202027401984430309040643780ef0201027653f872b115a003c17e8069020e2122034c5cf02fd00ce31f878c804b0bf4636400f80d2003c01985db002e101c04e87ad024e03cc0ef8047166a05840b4802483bf003c2038017006601a404e87ad024e032c2fc824904761e3c3d58169050219a419885870406168c5028b790f6d049e203809d0f5a1ee439e85f9095e1dc40fb87af0086011c124823b0f1e1eac06880bd89a621ca04ec5f9013a1dc40938047017a2e3455287ae831719f451140bd8bf202f4093c5d516e217a4638847f0ab22cc204ec5f905fe28d404e80bd808e249414080bd0f5501a60078017006601a409387ad0316221434680f30bf2176c20381df008e2cd44808161004b1e3c249802483bf0924049878f0f561fac1408c72831717e45a589d7008e024c3f54127802e00cc2fc800f024e011c0348407031600443d78299153203cc2ed878f166e124c1f4418b8bf2049c02385cf0f82110c3db817f8be6238c51041278baa092404985e90bd631c423f809080d3003c00b80330ee21f040348047001e005c01985f903ee1ebc14c85cf07ea2cfa034c5f903ee1ebc124878f00d21eb414880d1057222143468b6d0127175464b81e30aba17ac23f8b3080d317e412485d505fe2ed447a85eb0bd231c4028847f047e0242007c017006617e4034800f140a281c2d185f90bd617a4638847f0ab22864582400f801e062c049400f8066005c00787e08023168c17984ca801f17e42ea82490bd617a4638847f001e026c15180910aba00442d28126812700cc00b85f900d205fc5028a350b4609fc17f8093044d05fe01980170fc217e40bf81df03d30f0c64b41df8bf21e240fb81839432201a0bfc5f90baa09242f585e918e211fc007809b054602442ae801300220bfc093824b176902462b3853d0009003e2a1823f04f6159c29e80050fe206bc2928256800b0a8c0938005001e077a034c0690316024209ac04704921e72048c069002e00cc04880a30fce27e42fc89250c7a093c02340a38bf2028c50c8285124a1ff402388a705e6175411540a38bf2028c3f040bd8ac207640f1893d0efa140c2e885d304d1028e2ea82490bd217ac638855908fe18f440b4091817a1f9c142884518f201a400b80330bf205fc3fe83290d121a2c346868f1136192432c86ef008a07a41428753104220f425785d5049217ac2f4879d08b6150c0b480c50afa04d404883ad053a028a0bfc017006617e429988a6817b31e40348033002e02f40198183050a005c2fc863d06521e94344849302fe226c0f4cabd008d078e24785650bdd060e1a4804d050a0ca45ae868d0d3a0e0419b81e8817b013463c80bd0fe2201c1798082817b31e40c180bd050a013407985f90bb6101c31e8795092605fc10d80250bde17442e98161160a22642b281af0f91060e2fc89f9009a03cc2ed84070c7a1e4c249817f004a058444c81af15421f1a05ecc7905e60134041c28503c501b65108373010501a600b80330bf202f4034806d03ee024e50c80170bf212bc3ff87470086011c124879501a208ec10587c880db005c13f85a30f021cd42fc84af0086011c154806d0abe1564009847f02fd01b62ea87810ef61cd4203877d06de179c2d0876f08b60fcc4a380970d76103a034c5f9041e07dc0c1820f18f217e40fb8447050a024c1488329056a2b1c344868b0fb2226c440874f1462224406b80d10ea2124c0c08a6b00da01a2049c80703660d245b18adb0dce024c023420f98f217e439a877b0f021dfc3c4871515b6011c10786e7012e0916124876e841f0d24049c0930a86325a05ec017006602f4107827f1432111c2fc87df15be0bfc4fe80470b7e1634115c2e11769083e05e8017006608ac107409b8f8e0c1c2ea8c970136)))) (q (q (ReplayFast.packedGroup 6 0x2d3c2b0848f08fe0d0c55540eb90e60a04116402d800e0aa43e1828506521a2c44083990fe6034401640d5800e1e2a060c0c1052e0ae204ac7cb0bd901de11b82390e1601dc5554047800e011c438408582d2031407c40738bee029c2c1842b05a1011e003876710ae025441a8127000e025403981fd008e20241ea862b000e215c3b38835002e12bc04284090131011e003878b001e1f6c42b8767012a005c25783d5008e010c3a540478c56116c2e188c70f4e1da4023831f06423252023c2a90b86231c31587a708b606045408611008e2aaa05ec1711209025604a8007106a1d9c42b86e30d121c64075409b80d61da43088315178208bc11a870b02f62aac03a81a6812b01cc003878b07aa043c07787da80e701cc003887080e7001c16b87c2808f01e40a24025828a01d4385402395be1d2a007c28101a9001e012800f004614b400b80070bf22aa40368095168e005c00780230a5a001c2fc80ab004a2aa4036809501961f2403982810136011c0ba8249140a1e542c7816918e6075c19840ab8ac21df44ba409b802e008c0128007001e17e4554852d00da025406580730502011c124879502d219a4198858716f102562fc84af080e1cd43c087770086011c124823b0ede1dcc4a380bc80db0c044b74007812a001c012800f004614b400b8713019612bc04d8443043a01b404c80fb022a17ca04dc849107a1d4c4108126812b009400781fd002e12bc04a830105ee1e3439a877b0f0202ac3bb4095800e005c0078023004a14b4389809b012a1e3408c8848812b170c04a8abb0d121c640818328813714b4389809b0eee04643fe409b827a05343bf40998b860952003c007004a032c079800f004614b4203851d07ea0dcc05386370d121ac437c8b1f10e627ec04c8b57068a026c42d87dd039e141445d85430a1615dc3768813050e09e439684ab0271026e2e181f9024d01b640587ff0e8e1fe40934007804a003c003830105ee1e343bb851d0129001e03682cb002e008c007852d06ee0094203851d012a1e341b98447014e1a2443980070fb902562e185f30e661cbc44786710cfa1b24195889114621d3c01a810503f20082036c377001e008c2968017080e1474036851d002e008c007814d0f1a1cd43bd87810b860fd41b98bb907aa2b84053899f09561a24419832880db202c3bb845f088e1f24003c8fd039e001c62f4025801e008c00b80250bf22aa403680950fbe038404d8047016b07ac53f40958bf22f7a036c5f90a5a2f7c0c2896f0ee9009600b800f00460094036852d0e2603dc05a87e30e861fa43fa87df0fce170c07084430be61ccc398888f0c3619f43628a2305aa270414d81ef0956025407dc7330c3603840a48a4701f502d6007802303a60bf42968017016a04d44248c55017105260e2872a826b03841fa85c30be61ccc3958731111e19f445686c50656268c01a8b750c56309c4e0843102e2118c45240b5901602d43fe40f78e2614b40c280f70eea1f9c08cc447131a018c1c784c7022103de29681d302d61e343bf80b58b8602e42f98c470e56150c605406d89ce04f43f3893315d5009601280f306ee008c007806d016a016c0f0808a816b1fd43ef85c31246270a02dc52d05fa074c61f80f700b5022e28e8373148230142e1880a80db00941b9851d1772029c38c868906560ca40b28b010fc61d0c3f487f51066267a012c00f030a0ddc011852d002e101c1b98025088e05ac47e87f50b1e170c28e8c0508be07843e3805b039e2a52012c78d0eea170c0e9851d180a029c0f0868904de0862011c06d002e00942fc800f016a1fc40118807011621144c68b470f11022e03680b50fe2008c4038b470a3a01b40118807002e009405a87f110a61d8c2fc84af0086011c12487a506e6034405386671121008e00b802500da02d43f8840710a61d8c2fc800f0b460bdc09e81f70b7221143c4820d0a2a2ee41fa8373014e199c358832713ae26dc5ab85830046022a05ac06d002e009400782fd031221141b9851d016a1e2407a8379100d03d617e86b2816b0bf40c488450a3a17e41b989fd0b26029c4b88689172e0ca2036c02500da02d400b800f023203d42fc81750a62110c2db858d026a2cb40234135802e2d1c28787c9192e15742b289a90bd503d62fc84af01ea263441e87531042010c08081348233135400b85f9001e04f40fb877f07ea046402385cf02b504664108753107a005c12481010f3902d600b802500da0d2408c8bb10d7e02d44e1834917621cac31c86eb0bf229fc0238249019614643ca8a1f02d203fc64b837d0a8613c205ac06d004a04640658519001e168c17b83731416052405a86b08233146400b85f9001e03d4223830109960fd44aa40f58bf212bc39a877b0f02010c02381010489026e124809b0f260a040b480c513e502564a7804f012a189a036c0250232003c00b80f500da0fd426a85f9035a1f7c28b81c10b06173c51180471136059c04d41c18bf217cc631872f05321bbc02384ad013506b626a82fd03121ff428b81c10b06173c51180470cf22f140d641df8a7613920e0cc630be60a3c3978971035b1bbc25687d0831314c4498406d8a3201b207ac0170bf2003c2d182f7027a16e428a80f50fce01bc3e882810a9e095c13e81a10b9e062207ac00f05ee005c2fc85a30b72) (q (ReplayFast.packedGroup 6 0x1cac39786710cfa1b7c364874f143e21e40728429163a052c31480350b9a2f340dc8bc3003e0dd42a68031069e0ed203dc5a3043a0bdc265807b0efd026e01780130ee21dd40038785013a1e2429685a70eee1b8c043c5c30cce1c645188a85133e068427e40138eea00bc16b878d000e1e1401e878701360a14043849509061264009876f0ab2137c0b783310d1e1bbc19289510efd021e04d803d0f0e001c3c282850a3e23dc4bf80870aed026e3c481fd0e2a00f43c380070f0a1e043bd873509aa146c04d84990ede025c37386f30e0a1a8427983b102de0a14548892912a2079405f80cd06a5026e3c481fd0e2a0a1456d81390ef2150c0af403d800e1e142fc848b0079021e3bf85430231011e2e185250d72152c2c38a43133d00be00387850872011c3c34029805200bc3c582f1010e249a02fc153058d016629281af0a9e22cc55f403d8bd617bc2cb8aa3077e107a017c2f305fe0642014c017016a00a4431800b087600bc438848b013500be05a80170052218c005843b0ed200bc3e1805f013a21b2017c0b5002e00a443185c3001610ec3b481bd10da30043ed88f3157d00a605a80d1005e00a4005844101ce1db43e28c2d019600f2014c00b0b86110401480cb182e1cfc02c8c0108421eac22d8662807b108406a8111098627f44c68593007903560318057077900a62e18441013a17cc3e087650e5630b445684210846116c2f185530fb2072c1628c55054a0a9c45480290de900be05a80d10d6607f406a802f01b2039e2da84e88053130c014811081ab02d406884410d6603542e18a19050a147c3a4827d18022c4a06ac6b301a728641428ad7100d034600b80b50d6603441ac87bc81a3286440140b58d6602d43c540cb91fa074c064c593058903160f083730a3a301205ac27f0555026e210859f0585021604e886080f730d43c34047887a30d43bf401188720042012ca4f0031005e0238017004a2cb43a54047805601ea00bc0850056011c0128017000e1fcc3d380cb013602d4060c0eb0fb502d624987690baa01ac060870b00ea02d41458289011a05ec08e814081831da4158811f17820c6c135817b019102d63b481cd00ea0884129825b045e15940bd82151555026e0038047002e02143d384930baa009401587f301961f0c10587db169e26bc576409591ce22840f083ea810b0094062802b00f6046c480802480f7001c3f9402d8fe62a0c3e1402b805a001c404802501c200ac03bc0b50e9500ae023802d000e202400b802501c2010c31b80850f4e124c36e802b0f860a8c2ea85ed0a860b1c0d081d316f621b2021c89b11ce2e7c511402d800e0a8401582250f8500ae0038087050a00ac492874a8057011c2ea80070ed2005c142802b06420c7c046802d0f4e124c0bd85ed0086045c43683690f95010e3d38b830fb500b6012851f050a05a4062832f13e62c64344842b014d00ae0238007002e0a84142881b022600ac02385d5004a0a1428f802d0f4e05a402180c50bda116c0994043850a150c2bb8ba70e0900b62ea84930c2205e45818aaa80570a842ea8315103621b408b87db1502295c0a9824b024a17b42478aaa804b03440158025005a1a24345867f11ce2204003878b0f86039c02187f2805b009401580d1002e12bc00381470181009600b8007008e00b4068802b10121e2c3d381810926030401287db10e61a2c44085d5146206dc4368369012900ae01180d1005a005c023800700f61e2c3d38181092600ac0dd8025873e01ac012402b892606042ea82a309da00ac18a85ed06d20b1c04d8077032a2e2a03dc02d000e2022015c5d5054617b40a282c7027e00ac128811d040a01ea068c0d10d1622040168007101213bc003802d1012286406040d181a60ca4195816304f20a1c068802d000e20243b3883510ae2244333866f11ce18640a885f280e7239c03940d3800e0ca414280c080e7226c03985f281831f0c1ab878a805b035401680ef01ee1a24345867f11ce22040a780438182001c3a58767106a173c14988b7138a17d4184830b01a60634021414f800e0e8c3f940f781ee03bc0168017095e001c0a3c329050e09e4087c32b0e961d9c42b814681ef03dc06a800706520a0408787da81df03540168047000e03bc00b405d80ba0232077c5d50f4e0e8c0c084930fe603bc3ed828110e61a2c347836911021b7c3778c37158627744368515056e1f2c0d084d0829b0ca41958903050e09e43dc873d0f62051e0bb814d0b9e0a4c2fa8a8b028d03de07b802d01aa005c25780070e961f0c3b3883510ae173c1d187f31206028414986890d16068c0d8867f11ce220418585f50182010e0a78452805b00b4139802d06520a040ad8017095e001c3a5876710ae1f6c03780430fe5056e00387c3005a008a0a6c32b03aa0ca20a5c5cb15f9006615480188293071c0da4035806a07b204fc2f5013d04e628b8256807b0bec01e40199842006201cc51f180d00360068038826b0be40a641278baa0c5a08cc52b02b904562438c6a820b122c21f410386ee279a080c3c106d503de0168047002e001c07b80d481f70ca4195828704f205dc0a585f681ef17543e187a709260e8c3f980ef15121f6a077c769121100b602380d5005a001c00b82f50baa20d43b3885705b21fcc06880eb0fb626742b6810110da) (ReplayFast.packedGroup 6 0x1e2c00f800b0042122c21d80330fb6158403f86130e9629fc3d385cf0e66223c33886850656321415f407f8baa2d3a019c01300521fcc0238033101101ce3a5806995ea2712031c02900261fcc0238809146201cc333404780261e2c00f800b0042122c21d88c900fe0bd4023885100c61c2c006886d0a5e25ea006c0130f16018c00f80290fe6002c245843b1192214438581f505ea01a400682de80d305f42ab404780fe004c3c5801f00521fcc0058021091610ec4648047013e213438581f5038613840cf822300d21d2c14980a181c629fa034c01300fe00843c5800b008e007c245843b1192027c385884706e6147405386f90baa1eec3ed82811585011e009886d108e011c02ec0690e95011e009878b00fe0bd400f800b0042122c21d876905520174023407f802600a43f9807f0f85027e1b28426812f1bcc5104021802621c42e180290fe6025c00f8021002621c42e180290fe61e2c60b85e108b6027c050874b138a1b8c33340a185ea002c21d876900bb0c8418f875d00b9027e005843b17a2011a04bc809049a28c2047c01300f721c4036c1931835011e21d806d013d008600988710b8600a43f9878b0016007c21d8407095e1da442b8767106a1f0c010886d00621e9c050808f091a1d2c4cf85e1084e244c1d9836107fe2aac14185350fb611dc25488bc8063170c04b83da8043004c3e18871002600a401a87f2803f004c00cc01710c5004e0148013003e00c400c8021060214b4389800b12de0974023852d0b4e01ec40588490a3a0dcc053868910e60ca43ee8271184607845d1874080f714b447e858f0b4e170c03d8abb010d01ee29687fd0a3a0dcc22f87c9039e13fc2a1899f0e421c6413888a1182a308a023c7f50fce170c28e8373014e301434481e1065209c41408c230f8d008600980310032002c00f80210bf222ac03d80470f6e14741b980a70d120cac43981610f56158444385d10ba6205203dc48b0bf228142c88c68808f286456f874b0baa221c2af8559006e2c12010c029002600c400c8021003e02d43e280d90eda002c2d182f9120e0a14492874b05520f343ee804708fa122434b807b16d502d6014801300620064010800b095e007c2e182d70e7e02d43d786e30cce1a2438c8a3111220ca4195899f0c562a140d082410262150c2cd84010a061eac3c7814d06ca01ac19e40b58f661ee439f800b0b460be405c89070f6e145422f83730f56015c3d882a9008e11f42448b310bae01ee3e7855b08022f5420d405788be170c1498a7f014e301439987190d0a267c613862b06160c242a88451031e09841ca404791920aa402380b500ae0f640cb853f00f60b9a05ac2a9008e015c2cd80b50ab6326205ac3ff10b2109a02bc41f09f21682023c5970bae176401cc859083d008600587ad00421fd42fc88ab044d00863d685c300161f8c3a1801f050a286428f87df0b460be405c87e706e600e4010850b0b0a136c39085510be6029c39886890df21b14196857b02c20f94325843501ae042a010c5c311421bb437c872d0aee15ec2f885470aa20f9432540198062004c00f800b0032008443780470f820c0404c4047802600c4010800b003221bc2fc88ab0305008600c8029002600c4023800b003e0084180809900ae202c148800b0ed620e442d86af0fba02fc3d4804b0de602d44c68a21109102fe1808c4f020e244c612874b07e604b442440b58ed620e442d83010f52012c3798a1f06e2288415e88488133122c03684ca80af002c18085a3027a00fc27488491442143c37687dd0e5a29fc3a58c3d0f761d7407480570e1d024e24585f9006e27644ab8973104a221a019c873127628c2010c029002600c402380190042002c257850f00661ee439e87b30f8a1eac2fc80930e9629fc399888f00960532019c1b3050a286456d813910161d2c2a185f9192d0086005801f0b4622ac17c803f0bf205543e281b3050a2b6c06f881f03c20aa4172831f01d9006601480130062011c00f85c3016a02743b1883110a6006440380990be61ccc44786710cfa0cac51880210e9d0066005885310620c040fe85c30596168c09e85a7108a14541b9845f0fb217cc0538c050e661cbc38c81e10d0a1b244cf862b184e142c2a8845b0b0e137446480190e960c2c184845104c200cc35340198f76006454686f480af015c08840b5816a0b5c3e040b58052004c0188123006a011a03dc59b0b2e067418e4047803e1fc4005809d0fea17e42458047143a01b62c88420808f02743fa800b0bf222ac01ec2270f5900c6009801f0062002c003803d1006011c03d8865013614b4036409b94321ef203dc0070b86033c3de83010a5a23f400785f30faa1cac0e788ad1342311a023c007007a200c414884b0eb6002c2578861013a21943fd87bd060206244208a210de61bb4447804b0e5a03ea01ec0070016168c17c84e910ca170c01e8861026a0f143de403d800e0be42d1800b09d2027443240358366011a018c029005f005c3f6401f888e002a009c02900261dc4017809b0f1a007c0188787000e1e1461a89c70efe1ccc1ad888f0626098a018c52d000e1e142fc848b0b6e02ac2c8877310ea1dfc1b9851d10e6029c344401f80521dd40098771005e026c3c4878d00f61ddc3c0877b0e6a00f43c384a309aa0a4428b89c70e66))) (q (q (ReplayFast.packedGroup 6 0x40c142804d160e0cc444c868d03661d4431d88670186055a010c86103661ef4001804d049223343d0401f8b4607cc15485d50932049c2f68315016e15545dd82ec8027004c4238373001621c42e188570ece20d445c832b065205942f9872b0e6222b4362899f0c560ecc0108bb2801f003c438401591020222009c01317d6004c00f8015002e219421c852d0b4e202c00580e100ee005c43284390a5a169c424880b06e601cc34480f30116078402d87f510e601ac3ee401580261f1400988490a520a141b980a711f1004e00f800b002600c401e80530e96009410b852d100a0a645a68a230fde226c0e982fd0d1224043d187d3183e0b14152801480a7009410b8805169a014c3f7403d806200f4005407d8f7e05cc25180da80eb210c6288804807b0b5c0144031803e004c21c803d0a5a169c018800b0b8617cc399872b11ce223c456808706560ca44cf87fd0ffe1fe43a38165177220ca01ec00b0b860f142f987b90e7a1ecc3db87330e56223c4568bb906560ca44cf8165106500c60098439003e002c01e852d0b4e00c43a580750fbe170c03e8abc80eb10e40e982fd019223f2018c053006101ce07080748063170c2f98733111e0ca4195828102d21f1c018879280a7074c17e8bb4807b004c00f800b007a1d2c02984390b862b7c2f989250e660a0444787ab1202076435b878e80a72b7c3d6403d803e014c039803c80eb226c35e808280e7170c16b85f30e66223c194828105d61eaa029c013003e014c16b87ac80a710e41798af700a6145416b845f0f5500962fe8aa88027007c00580130e9601d40038841000e20a442580b4802701d4003884100e6004c29680070b86168c17b851d06e6003c60287d503c2073c0124073800e01ca044c0c70c4a02ec547407581e601d42e1800710821fb4062805a80eb005c039c2d70f79015e00b87bc809f001c3f6401f80ae2fac02b804f10de007c0058073037206a403a80890e95010e02186888113173c3b5883910b617cc399888f0ce2249405e8b51079501d602b804f10de007c03981b70fba10e40058089101601ae14880b90f521234035842108021c3c03a8a23028a226c0b08914817305a4061816c811310e43b5883910b601b43d481690186012c195873301121a2a039c00b00e602e440582911462187433340b98872143c3ee806d010a1ea2047c1e1152101b6246876d011e0c8418f817b1706023202bc04f003e002c16b809d0142002c3e0806d05ee168c422876510a620c42e1800b01e610e42d3851506e6015c22f874b0fb20aa461e80b90642301404681e112322a3420083bc81730aa43b2808f05ce1e9406b81690186312431b80f881432d34403409f969a2012047c19d122502160b480c30b160caa031c373143e05fc37985830315013e03187f5009e1f14424886f0a460dcc50f88a10dda1be439684ad14fe1f745e2874a809f018c005808510162124070876b1072216c4378285008901260808426808b0134293820703ce0ca44f780490d121a34027889b0cb2011414e408580c62c043fa4063813a1fc4005801f00c61f0442285c306e603d440380e10be61ccc398867d0d8a020e5138a2280c7002c031806d842e219a031c8450016013421c80630f4a1234213810100da201c07089ef02c20512036c43905e62bdc28a808280c705a40318b21100d018e21c82f315ee145414281dd11b900c60358745087212344898401033a1c040e680750392050c3da830e8053085c3df402381c215ca010c44f07f610b200fc007010a2192009cb4d1005003623e898a801700a400987f30f16007c01180310042002c21d848b10a22324385806d0f860684031886d001a06dc3ed808f0e9612bc42b8767106a29fc4928733050e09e4447804b021d023e005843b09162144464870b10ae1d9c41a832302be1e9c2a185ab09aa145c02583ff0dce28da036c7f3135e06ac1ad81490fb500c601180210342004c3c5800b003e10ec43880310f8601b4031c52f121500c601180210342004c3c580290fe6002c00f843b135e06ac1ad87db1282158a011c0130f1600a43f9800b003e10ec03180310916027c04784e100461f0c05c874b0142173c1498809017e15843098a7f0f4e1ccc44786710d0a0cac185812b112102fe00980b90e9604343ed40b98026018c3c5801f001600c4245807f0fb60a0424585d5108e14741b980a70df22b0a011c0130f16007c01487f30016018c018848b004206ac3ed807f004500c600980290fe621c4018874b108e215c41a80b58a3a0dcc02b40a18052004c3f9874b052600840d0884d03ea067c11180a08063004c43885c30062116c133403180c6004c43885c300521fcc01081a10f16002c00f843b011e138415780311012003c3ed8231033e12ec2f9403180261e2c00f800b0876018c047803110e21eec00787da811f027c464870a8063004c2fd80290fe621c43c5800b003e10ec42b8767106a1f0c047890300621a243d388e703022b24536408f8052004c3f98871003e1e2c00588570ece20d422d848d0c561a0c3d340638042004c3c580290fe6002c00f843b10ae1d9c41a886d036e1f6c047848b0066184c3d3815f0e96012c3998a7e808f05fc42340338aca15744a28aaa8043004c010886d0a2e018a010c02900261fcc02388090522) (ReplayFast.packedGroup 6 0x21a400b802110c625e43ed848b0f4e158432e811516062d3c5558859007201e426283c880430004086874a8003002400580130bb617540108869000205cc251899708b60f4c25b821f0db5008600480130baa006c010801710c6122c03f85eb0bda1f2c1ff802b0f4e1f9425f8036805700243f9800b01860302010c0090026175400d82a30056218c245807f0bda1f2c11e8521058d006e004801b10d2128c0058847011621a200dc00910da006c3f9800b10ae1d9c41a80210e96173c47985cf017a2d44194827900d206e40d4824d10f90086004884710da004c00d87f3002e218c2ea848b0bda17ac42b8767106a143c3ed80330aba159425f8aab074a048402687a6803f190c511825f085d006e00f801b001221b4423800b05460b0c17780631011006e004801b10d2128c00580090f8602cc423401b8036007e3a585cf0012011c436401b80261754004801b091621b442387c30a4e17b42a182850dd2288200dc0090031004640280b90f45002602480210022004c0058009006200fc3a5803f003e010400d809105262a5c40240418a5a169c02088bf0626107412c403f807e2254029804102b203843eb8073039e01fc084819a807f14b42d3803f117e0106439868911ce271c42183730a3a029a01fc313083a01fa018c0090042004c21c848b00722f6a004c04900420044009800b008a00243a585cf1686210c0bf8866803f1f9c3f7817305b62484043401b803e1ff2004c82b0012014c00d801f8fce0564421401b81c2006c0ac8c4c80371fbc3a78ba1144100262ea80f30b460bdc61e82a9007e289400d8515008200c424c801f027617b419085af03be023421088d308020d0448c836300e2051400481610aba22fc140832f012a1a22020c0550082210a02ac82b186a1d7c416884f009a1fba00dc2a905ee168c415801b108605cc4e387330e5e04dc364808e8037168c07982f7144a00fc4158091055217543af882d109e1fbc2878a210fae1bcc02587a309321d5c02a801b0e39011601080110026002c21c809905ee01143a5848b0872173c02e805b0ff901762fc8abd0b9e226c33b86890e5a17d45d5832a80b705fc403404980260044010804905fa002c079805d00b6074c0f08bb5017e1d2c496805303f6226c344890100610176009801100420124005805d0e9601d44218acd02e61ccc447807700de28243e8407796fa1ff203ac0490b9e05fc415405d80920bf41bd8bb511ea074464e80910d49012617e89108043008402480110026002c003807d0fda17e402e852d00ee02ac1488a230faa226c0b3407382d2030c339405d800e01f43f685f910c201cc3d0824900b901ce414884b0eb6013602580968043004400b82fd17fa23d41bd87108023004c005801100421d2c56f80070f7a1c7c2fc8439091600e444389250ac22dba01cc5970ba2174c01c402180421c7c00387bd008b17545ed4021804201cc022804d0576210a026c0450baa0224026816102e62c1c24c817916060da442e404d850a14a402685d5113227c419781a103560384346863b01fe030c02985a3055222fc2b0807f08361f3c0cd405384222012022c5d50bf20924443823b008a1f9c3ce80530fa101162a18529050a23ea010c5d50042011442184a316020a1427187fc808b00845808074804317e45ed80a30bd631c42f4847f0ab21ca2008c013001600843a58011008a1edc3f38883108901f600187ec808b004402280b5009a022414289030d121a344738659159a294c43340458022001c2e785f9008a1eb43de8439091601f40b084cd093e17d4399888f10e6024c3d5407d887202bc04987ea808b0044012848b087217e42e7828501520584266849f15f1009600387ed11062182008c025008a1edc142801115ce210a008c011016e1ff451c879c808b011403e8045004a013463c80bb160202fc0d08285113208240b98655158a201205fc49905920b1c2cc859f0bd616cc21040bb809a173c5838285065e27c4344868d11ce18ec32c820101c23222022c025016e0044022878f15361eba05bc4390436165c48940458022173c63c804d050a2d7405481690f4a1ce43cc879501c20112054c48b087217e4197868911ce17d424f84cd099227641db80a907dd009601280488107001c42f4049800e2102012c5cf000e05fc43040218042012404184070bb600943db87e7107a20844228843050a06cc251817311a231cc05840258baa009405ac7bf0123128c045c17315fe091a012c103050a013401284990bda150c044808b02e60f74433408b809a0a1444c81b31616219a044c2770fdd00961428b07065e1a4436b8025010f30e43f740838bf210e448685910a6616da024c5d500422f6c580808300921edc421828501f901262ea802117b62c040418049027631c42f485eb090602442ae8087020901262ea802117b60a8c5808083010e1efc119804d01c227c40b08b0709320b0c0a285b30091021e0b980e10946190c2178615048d01d638f827700e9020e3d787fd04ee2012010c083000e1ef43f68841000617e401040839602001c3de880310820384026808304ee217a041c7bd0baa086c3d08169050a27c203bc803000617e45544073800e1ef43f680030bf2092411d87a10faa014e0b480c314f100f614081b718e500c60df87a2804b)) (q (ReplayFast.packedGroup 6 0x4001801110da0d6c00288090016003400384830df6122c24c87cb01e2272458381a10f860cac346865900cd001e004800100060044436800d000e003c4344007800600140038808801f10dc00788750bda0ffc3e540118012000c0058005101200340098003001600144048011001a00240008003001e17b421b80051012002c00a87db0aba159455583ff12261e9c0b480430655005614083290d1e1bbc2674013891600460118868800b002400680030002001400880150fb6004c24a868714cd0056001800b000200340048005002221a40b984070bb608fc00a87f30026120c37d83d30f96030c4e4802c802b000c0058001001a0024002801110d205cc19c87c304f60cc434886d708aa004e001800b000200340048005002221a44cb85d5006500461ad848b1495001600180050f4e0044434800d0012002c5728032802300342ed8009080e000c00283d30f4e000421b800f0bda00443ed81a50aba004a008c00310da004428787f280230004001800d0012003c21b85db080e00141e987a710da0a844898339058e17b452684010f8606842a1834500be149427b87db0dc21bf42564005800621b40058169000a00443f980c314fa1d2c00685d50012000c00585ff007a04ba008c00d0012000c2ff80110fb62ae424a86fb0d0e314a008c00310d20044005854f0672208c3e1801d0d1d00160008003001a002421b848b001605a443680050fe6030c01e8a7d0fb61d2c0af855d0aca004e01b8aaa800b000c0028011850a0a043e1806f0fb50016001886d00020034004800f0916002c0b4832f0d1e1bbc00287db00de17b43e18543164d0016005816900060cbc345866500020034004800f086e122c00280110e950016436854f047e04a419c87c3035e016412183450446107c1ff80048023002c0b488f0801f10dc24585970d461a1a006c00310e200344348217001500360048003000210dc008835b001a003c3f980130fb607642b140138006003c3f980010012004443884370502004c194400f8002000c0048011001a0d6c21b800b001e1f6c2b181db038e068438580850802244c3d3400d886e166c26f800d10e9004e345868f115a1bbc2a985e308b621d42cd84010a4223fc4b14011800601ea007c003001d002600c8003800200242988713002a10f400b802100060d6c114838900c20c6460481188007000c00880078046002a001c0110006128c00588070ff21d1c3ff801b0fbe05cc00b85db000e004c058832a8023006c0008015002e0084001800b100a1fbc070874f0cee1cb40008021100a219c21e800b002229fc2f986af09321d2c2e087d702be06942ae803710b9006e0008015002e008400d4017802a000c0058017003e009c012821702b21fd2013c86b013e1fba012c805042e202a00fc001003710f4001800b00120bf447a8a590b260b0464e802303fd005e0008015087a1c4c0048531002e0d6c11483890036164462c8c69042613042df401b86b610f429885b70b7a1304109893918d1005e00a800b0006005c012801f0035009643780a10fe1007e00b8001087a002c04e87f501c21d3c35786770fba1cb403582648037202c04e8806802f000421e800903fa0bf41bd88f5002e29642c982c103a2014437a8c1d0e1d005600180070016200c070801b002a020c251801e802b000c00388030016038400080090a62110c0c485f905fa16dc017858d0e9e086c33a80151102030c448401b8006001c401800b0062006c01180828037000c0038803001200040058443169a013c17e8a590b260b0404e81d310c1000e00080090b460bdc612813d1602000a009c0c30096227439989b2801300240008013004a002c01380f30e26006c01485a90f7d00a640e800b04661fbc43383a70366150c56d8c730e961e8c24c815e804f00240058b01004e00e43df402780162c0400480ad02e6009a00dc43d0a56006a013c32b0d12239c4e3804310090096005800901060aec02b40098026000400480218886122c4ab8bda8013004c00084430bf2001c02b8a19100600245808a03005e009443081e90e95005600387a080270054009886b00761fd400580f30002000c010886f0f8a06cc00584a302e60b8a009c00b01e6000401d80150006004c010c43d0a561c4c00dc35b071a0e240528065004e242a009c015001600a401d80070016320c00d85c3156a004a00ac00b007600040798015006a0c0c38980dd0042110c295835b005628d201ac0350f8a000400a803b0fea168c221803f10de14ac1ad8a050e2600aa01fc2850002110c00581b315b631cc3a587a900da143c3ee40358b46005400084430e260084295835b140a00ae1c484c1084d008600584af0076001c0108c830332004e2e18187006a004c142876316c61c94399802b0e41005601d802f0062001c005884b105212bc3ad87bd16c61c94399899f184e18ac2a8801508ee113c536403b80022c0401f843d0e260104295835b071a00ec040404181ba034c091403f9602001c04d88028073008c3d740038006013a019cb430e9500c600388648027170c5a2885300261caa015c62b184e154400a8477089e17d200acc2711ba119434580150d4d00863fa801b813a1fc200bca5903a63162009c8ad0c7d00262d180071005000600480130016006c000874b1686) (ReplayFast.packedGroup 0 0x12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok830397 : (runProg 6 (evenMask 217) (s830397,get4 s830397 0) p830397).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h31 h32 h43 h44 h51 h56 h58 h60 h63 h74 h94 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u115 := (R u51 Z2594 51)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u51 Z3010 51) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s830397 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4040,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z991 u28 28),(R u121 Z2100 121),Z3317⟩,⟨(R u71 Z321 71),(R u56 (R u32 Z1197 32) 56),Z2359,Z3591⟩,⟨Z579,Z1440,(R Z2591 u122 122),Z3830⟩,⟨Z797,(R Z1842 u44 44),(R u57 Z2924 57),Z3949⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4079,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1022,(R (R Z2166 u74 74) u122 122),Z3353⟩,⟨(R u71 Z365 71),(R u121 Z1265 121),(R u63 Z2385 63),Z3660⟩,⟨Z635,Z1591,(R u51 Z2657 51),Z3877⟩,⟨Z864,(R u101 Z1899 101),(R (R u121 Z2945 121) u122 122),Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4105,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1089,Z2265,Z3443⟩,⟨Z450,(R (R Z1336 u94 94) u122 122),Z2475,Z3719⟩,⟨(R Z702 u94 94),(R u101 (R u65 Z1703 65) 101),Z2748,Z3902⟩,⟨Z892,(R u101 Z1938 101),Z3105,Z3993⟩⟩,⟨⟨⟨Z186,Z4134,Z186,Z186⟩,(R u7 Z1141 7),Z2333,Z3524⟩,⟨(R u43 Z503 43),Z1387,(R u121 Z2523 121),Z3778⟩,⟨Z758,Z1755,Z2797,Z3926⟩,⟨Z917,(R u56 Z2028 56),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4047 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z996 u28 28),Z2124,Z3322⟩,⟨(R u71 Z331 71),Z1209,Z2366,Z3614⟩,⟨(R Z594 u74 74),(R (R Z1469 u30 30) u31 31),(R u51 Z2610 51),Z3835⟩,⟨(R Z809 u96 96),Z1865,(R u57 Z2928 57),Z3954⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4085,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1041,(R u43 Z2185 43),Z3385⟩,⟨(R u71 Z369 71),(R u121 Z1274 121),(R u63 (R u43 Z2394 43) 63),Z3666⟩,⟨Z652,(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),(R u56 Z2666 56),Z3881⟩,⟨Z873,(R u37 Z1907 37),Z3085,Z3978⟩⟩,⟨⟨⟨Z159,Z4112,Z159,Z159⟩,Z1108,Z2269,Z3452⟩,⟨Z455,(R (R (R Z1340 u74 74) u94 94) u122 122),Z2482,Z3733⟩,⟨(R u7 Z710 7),Z1726,Z2758,Z3906⟩,⟨Z899,Z1957,(R u57 Z3112 57),Z4000⟩⟩,⟨⟨⟨Z190,(R Z4150 u60 60),Z190,Z190⟩,(R u71 Z1167 71),Z2341,Z3564⟩,⟨Z520,Z1391,Z2553,Z3784⟩,⟨(R u32 Z770 32),Z1760,(R Z2803 u120 120),(R Z3934 u60 60)⟩,⟨(R u51 Z924 51),Z2033,(R (R Z3206 u94 94) u122 122),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4053,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1006,(R (R Z2141 u44 44) u58 58),Z3328⟩,⟨(R u7 Z338 7),(R u57 Z1239 57),Z2370,Z3618⟩,⟨(R Z598 u74 74),Z1489,(R (R (R u51 Z2619 51) u55 55) u59 59),Z3854⟩,⟨(R u1 Z827 1),Z1870,(R u121 Z2937 121),Z3961⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4091,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1054,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3424⟩,⟨(R u1 Z389 1),(R u121 Z1280 121),Z2437,Z3707⟩,⟨Z665,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2693,Z3885⟩,⟨Z878,(R u37 Z1911 37),Z3096,Z3983⟩⟩,⟨⟨⟨Z164,Z4119,Z164,Z164⟩,Z1121,(R u37 Z2285 37),Z3500⟩,⟨Z459,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2487,Z3758⟩,⟨(R u7 Z723 7),Z1732,(R u56 Z2767 56),Z3914⟩,⟨Z904,(R u37 (R u7 Z1973 7) 37),(R u121 Z3136 121),Z4005⟩⟩,⟨⟨⟨Z284,(R Z4165 u60 60),Z284,Z284⟩,Z1182,Z2346,Z3570⟩,⟨(R Z545 u107 107),Z1423,(R Z2563 u58 58),Z3791⟩,⟨(R u32 Z775 32),Z1765,(R u56 Z2875 56),Z3940⟩,⟨Z938,(R Z2061 u120 120),(R (R u63 (R (R Z3232 u55 55) u59 59) 63) u64 64),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4058,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1018,Z2145,Z3337⟩,⟨(R u7 Z342 7),(R u57 Z1248 57),Z2374,Z3652⟩,⟨(R Z621 u5 5),(R Z1497 u94 94),(R u51 Z2650 51),Z3873⟩,⟨(R u65 Z849 65),(R u101 Z1891 101),(R u121 Z2941 121),Z3966⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4099,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1064,Z2261,Z3433⟩,⟨(R Z436 u74 74),(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2459 u64 64),Z3713⟩,⟨Z682,(R u37 (R u1 Z1677 1) 37),(R Z2722 u55 55),Z3897⟩,⟨Z884,(R u101 Z1933 101),(R Z3100 u122 122),Z3988⟩⟩,⟨⟨⟨Z182,(R Z4127 u60 60),Z182,Z182⟩,(R Z1127 u94 94),Z2325,Z3510⟩,⟨Z496,Z1373,(R u57 Z2497 57),Z3763⟩,⟨(R u71 Z745 71),Z1751,Z2784,Z3920⟩,⟨Z908,(R u101 (R u71 Z2000 71) 101),(R u121 Z3150 121),Z4011⟩⟩,⟨⟨Z293,(R u56 (R u32 Z1191 32) 56),Z2353,Z3577⟩,⟨(R (R Z569 u28 28) u44 44),Z1430,Z2570,Z3826⟩,⟨Z785,Z1819,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3944⟩,⟨(R Z966 u115 115),(R u57 Z2074 57),Z3302,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4041,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z992 u28 28),(R u121 Z2109 121),Z3318⟩,⟨(R u71 Z322 71),(R u32 Z1199 32),Z2361,Z3593⟩,⟨Z590,(R Z1441 u96 96),(R Z2592 u122 122),Z3831⟩,⟨Z799,(R Z1843 u44 44),(R u57 Z2925 57),Z3950⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4080,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1023,(R (R Z2167 u74 74) u122 122),Z3380⟩,⟨(R u71 Z366 71),(R u121 Z1268 121),(R u63 (R u43 Z2388 43) 63),Z3661⟩,⟨Z637,(R (R Z1603 u96 96) u127 127),(R u56 Z2659 56),Z3878⟩,⟨Z866,(R u101 Z1901 101),(R u121 Z3029 121),Z3973⟩⟩,⟨⟨⟨Z141,Z4107,Z141,Z141⟩,(R Z1098 u30 30),Z2266,Z3445⟩,⟨Z452,(R (R (R Z1337 u74 74) u94 94) u122 122),Z2477,Z3721⟩,⟨(R (R Z703 u74 74) u94 94),(R u101 (R u65 Z1704 65) 101),Z2753,Z3903⟩,⟨Z894,(R u101 Z1939 101),(R u63 (R u57 Z3106 57) 63),(R Z3996 u60 60)⟩⟩,⟨⟨⟨Z187,(R Z4137 u60 60),Z187,Z187⟩,(R u71 Z1161 71),Z2335,Z3525⟩,⟨(R u43 Z509 43),Z1388,(R u121 Z2532 121),Z3780⟩,⟨(R u32 Z761 32),Z1756,Z2798,Z3927⟩,⟨Z919,Z2029,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4048,(R u65 Z25 65),(R u65 Z25 65)⟩,Z999,Z2135,Z3324⟩,⟨(R u71 Z332 71),Z1220,Z2367,Z3615⟩,⟨(R Z595 u74 74),(R (R Z1470 u30 30) u31 31),(R (R (R u51 Z2615 51) u55 55) u59 59),Z3837⟩,⟨(R u1 Z814 1),Z1866,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4086,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1044 u5 5),(R u43 Z2188 43),Z3386⟩,⟨(R u71 Z370 71),(R u121 Z1276 121),(R u63 (R u43 Z2401 43) 63),Z3670⟩,⟨Z653,(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),Z2687,Z3882⟩,⟨Z875,(R u37 Z1908 37),Z3086,Z3980⟩⟩,⟨⟨⟨Z160,Z4114,Z160,Z160⟩,Z1109,(R Z2270 u107 107),Z3469⟩,⟨Z456,Z1341,Z2483,Z3745⟩,⟨(R u7 Z714 7),Z1727,(R u56 Z2764 56),Z3907⟩,⟨Z901,Z1958,(R u63 (R u57 Z3116 57) 63),Z4001⟩⟩,⟨⟨⟨Z191,Z4151,Z191,Z191⟩,(R u71 Z1169 71),Z2342,Z3566⟩,⟨Z522,Z1392,Z2557,Z3786⟩,⟨(R u32 Z772 32),Z1761,(R (R (R Z2853 u115 115) u120 120) u127 127),Z3935⟩,⟨(R u51 Z926 51),Z2055,(R (R Z3207 u94 94) u122 122),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4054,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1010,(R Z2142 u58 58),Z3331⟩,⟨(R u7 Z339 7),(R u57 Z1242 57),Z2371,Z3619⟩,⟨Z599,(R Z1494 u94 94),(R (R (R u51 Z2620 51) u55 55) u59 59),Z3861⟩,⟨(R u65 Z840 65),(R u37 Z1885 37),(R u121 Z2938 121),Z3962⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4092,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1056,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3427⟩,⟨(R u1 Z392 1),Z1288,Z2439,Z3708⟩,⟨(R Z675 u30 30),Z1659,(R (R Z2696 u115 115) u120 120),Z3886⟩,⟨Z879,(R u37 Z1913 37),Z3097,Z3985⟩⟩,⟨⟨⟨Z178,Z4120,Z178,Z178⟩,(R Z1123 u94 94),(R u37 Z2291 37),Z3501⟩,⟨Z460,(R (R Z1365 u28 28) u59 59),Z2488,Z3759⟩,⟨(R u71 Z736 71),Z1734,(R u56 Z2768 56),Z3915⟩,⟨Z905,(R u101 (R u71 Z1988 71) 101),(R u121 Z3137 121),Z4007⟩⟩,⟨⟨Z287,(R u32 Z1184 32),Z2347,Z3572⟩,⟨Z546,Z1424,(R Z2565 u58 58),Z3792⟩,⟨(R u32 Z777 32),(R u51 (R u43 Z1773 43) 51),(R u56 Z2878 56),Z3941⟩,⟨Z944,Z2064,(R (R u63 (R (R (R Z3233 u31 31) u55 55) u59 59) 63) u64 64),(R Z4031 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4059,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1019,Z2148,Z3339⟩,⟨(R u7 Z344 7),(R u57 Z1250 57),Z2375,Z3653⟩,⟨Z626,(R Z1498 u94 94),(R u51 Z2651 51),Z3874⟩,⟨(R u65 Z853 65),(R u101 Z1895 101),(R u121 Z2942 121),Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4100,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1067,Z2262,Z3434⟩,⟨Z443,(R (R Z1312 u28 28) u58 58),(R (R Z2460 u44 44) u64 64),Z3715⟩,⟨Z687,(R u37 (R u1 Z1678 1) 37),(R u101 Z2732 101),Z3898⟩,⟨Z885,(R u101 Z1934 101),(R Z3101 u122 122),Z3989⟩⟩,⟨⟨⟨Z183,Z4128,Z183,Z183⟩,(R Z1128 u94 94),Z2329,Z3512⟩,⟨(R u43 Z497 43),Z1378,(R u57 (R u51 Z2499 51) 57),Z3764⟩,⟨(R u71 Z746 71),Z1752,Z2786,Z3921⟩,⟨Z909,Z2011,Z3158,(R Z4014 u60 60)⟩⟩,⟨⟨(R Z296 u69 69),(R u32 Z1193 32),Z2354,Z3578⟩,⟨(R (R Z570 u28 28) u44 44),Z1434,Z2580,Z3827⟩,⟨Z788,Z1822,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3946⟩,⟨(R Z969 u115 115),(R u57 (R u43 Z2076 43) 57),(R (R (R Z3312 u96 96) u120 120) u127 127),Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4043,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z994 u28 28),(R Z2112 u107 107),Z3319⟩,⟨(R u71 Z327 71),(R u56 (R u32 Z1200 32) 56),Z2362,Z3596⟩,⟨Z591,(R Z1445 u96 96),(R Z2593 u122 122),Z3832⟩,⟨Z802,(R Z1844 u44 44),(R u57 Z2926 57),Z3951⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4082,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1024,(R (R Z2168 u74 74) u122 122),Z3382⟩,⟨(R u71 Z367 71),(R u121 Z1270 121),(R u43 Z2389 43),Z3663⟩,⟨Z644,(R (R Z1604 u96 96) u127 127),(R u56 Z2660 56),Z3879⟩,⟨Z869,(R u101 (R Z1904 u69 69) 101),Z3083,Z3974⟩⟩,⟨⟨⟨Z155,Z4108,Z155,Z155⟩,Z1099,Z2267,Z3446⟩,⟨Z453,(R (R Z1338 u74 74) u122 122),Z2478,Z3722⟩,⟨(R (R Z704 u74 74) u94 94),Z1712,(R u56 Z2754 56),Z3904⟩,⟨Z895,(R u101 Z1940 101),(R u57 Z3110 57),Z3997⟩⟩,⟨⟨⟨Z188,Z4138,Z188,Z188⟩,(R u71 Z1163 71),Z2339,Z3528⟩,⟨(R u43 Z512 43),Z1389,(R Z2537 u115 115),Z3782⟩,⟨(R u32 Z764 32),Z1758,Z2799,Z3928⟩,⟨(R u51 Z921 51),(R u56 Z2030 56),Z3198,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4051,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1001,(R (R Z2138 u44 44) u58 58),Z3325⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R Z1232 u96 96) u120 120),Z2368,Z3616⟩,⟨(R Z596 u74 74),(R Z1473 u31 31),(R (R (R u51 Z2616 51) u55 55) u59 59),Z3839⟩,⟨(R u1 Z817 1),Z1868,(R u121 Z2935 121),Z3958⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4089,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1046 u5 5),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3388⟩,⟨Z386,(R u121 Z1277 121),(R (R Z2434 u107 107) u127 127),Z3672⟩,⟨Z656,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z2688,Z3883⟩,⟨Z876,(R u37 Z1909 37),Z3088,Z3981⟩⟩,⟨⟨⟨Z161,Z4115,Z161,Z161⟩,Z1112,Z2276,Z3488⟩,⟨Z457,Z1355,Z2484,Z3746⟩,⟨(R u7 Z716 7),Z1729,(R u56 Z2765 56),Z3908⟩,⟨Z902,(R u37 (R u7 Z1962 7) 37),(R u63 (R u57 Z3117 57) 63),Z4003⟩⟩,⟨⟨⟨Z247,(R Z4155 u60 60),Z247,Z247⟩,(R u71 Z1172 71),Z2344,Z3568⟩,⟨Z525,Z1393,Z2560,Z3787⟩,⟨Z773,Z1762,(R (R (R Z2857 u115 115) u120 120) u127 127),Z3936⟩,⟨(R u51 Z932 51),(R Z2058 u120 120),(R (R Z3209 u94 94) u122 122),Z4025⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4055,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1012,(R (R Z2143 u44 44) u58 58),Z3333⟩,⟨(R u7 Z340 7),(R u57 Z1244 57),Z2372,Z3620⟩,⟨Z602,(R Z1495 u94 94),Z2647,Z3866⟩,⟨(R u65 Z843 65),(R u37 (R Z1888 u5 5) 37),(R u121 Z2939 121),Z3963⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4097 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1058,(R (R u43 Z2196 43) u59 59),Z3430⟩,⟨(R u1 Z398 1),(R (R Z1309 u28 28) u30 30),(R (R Z2456 u44 44) u64 64),Z3710⟩,⟨(R Z678 u30 30),(R u37 (R u1 Z1666 1) 37),Z2700,Z3895⟩,⟨Z880,Z1931,Z3098,Z3986⟩⟩,⟨⟨⟨Z179,Z4121,Z179,Z179⟩,(R Z1124 u94 94),Z2299,Z3508⟩,⟨Z462,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u57 (R u51 Z2490 51) 57),Z3760⟩,⟨(R u71 Z739 71),Z1749,Z2770,Z3916⟩,⟨Z906,(R u101 (R u71 Z1997 71) 101),(R u121 Z3138 121),Z4008⟩⟩,⟨⟨Z290,(R u32 Z1187 32),Z2348,Z3574⟩,⟨Z548,Z1428,(R Z2566 u58 58),Z3801⟩,⟨(R u32 Z778 32),(R (R Z1817 u107 107) u115 115),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3942⟩,⟨Z945,(R u57 (R u43 Z2067 43) 57),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4062 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1020,Z2154,Z3341⟩,⟨(R u71 Z361 71),(R u57 Z1251 57),Z2376,Z3654⟩,⟨Z628,Z1499,(R u56 (R u51 Z2653 51) 56),Z3875⟩,⟨(R u65 Z856 65),(R u101 Z1896 101),(R u121 Z2943 121),Z3968⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4103,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1072 u69 69),Z2263,Z3437⟩,⟨Z444,(R (R Z1313 u30 30) u58 58),(R (R Z2461 u44 44) u64 64),Z3716⟩,⟨(R (R Z699 u74 74) u94 94),(R u101 (R u65 Z1692 65) 101),(R u101 Z2736 101),Z3899⟩,⟨Z887,(R u101 Z1936 101),(R Z3102 u122 122),Z3990⟩⟩,⟨⟨⟨Z184,Z4129,Z184,Z184⟩,(R u7 Z1132 7),Z2330,Z3515⟩,⟨Z499,Z1385,(R u57 (R u51 Z2503 51) 57),Z3775⟩,⟨(R u71 Z748 71),Z1753,Z2788,Z3922⟩,⟨Z910,(R u56 Z2023 56),(R (R Z3179 u58 58) u64 64),Z4015⟩⟩,⟨⟨(R u7 Z304 7),(R u56 Z1195 56),Z2356,Z3579⟩,⟨(R (R Z571 u28 28) u44 44),Z1435,(R Z2588 u122 122),Z3828⟩,⟨Z791,Z1825,(R (R u56 Z2885 56) u64 64),Z3947⟩,⟨Z970,(R u57 (R u43 Z2080 43) 57),(R (R (R Z3314 u96 96) u120 120) u127 127),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4044,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z995 u28 28),Z2117,Z3321⟩,⟨(R u71 Z328 71),(R u56 (R u32 Z1202 32) 56),Z2365,Z3613⟩,⟨(R Z593 u74 74),Z1447,(R u51 Z2604 51),Z3833⟩,⟨(R Z808 u96 96),Z1856,(R u57 Z2927 57),Z3953⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4084,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1028,(R (R Z2169 u74 74) u122 122),Z3384⟩,⟨(R u71 Z368 71),(R u121 Z1271 121),(R u63 Z2392 63),Z3665⟩,⟨(R Z647 u69 69),(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),Z2663,Z3880⟩,⟨Z871,Z1905,Z3084,(R Z3977 u60 60)⟩⟩,⟨⟨⟨Z158,(R Z4111 u60 60),Z158,Z158⟩,(R Z1102 u30 30),Z2268,Z3449⟩,⟨Z454,(R (R (R Z1339 u74 74) u94 94) u122 122),Z2481,Z3724⟩,⟨(R u7 Z707 7),Z1723,(R u56 Z2755 56),Z3905⟩,⟨Z897,(R u101 Z1941 101),(R u57 Z3111 57),Z3999⟩⟩,⟨⟨⟨Z189,Z4147,Z189,Z189⟩,(R u71 Z1165 71),Z2340,Z3563⟩,⟨Z514,Z1390,Z2541,Z3783⟩,⟨(R u32 Z768 32),Z1759,(R Z2802 u120 120),(R Z3933 u60 60)⟩,⟨Z922,(R u56 Z2031 56),(R Z3205 u122 122),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4052,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1004,(R (R Z2140 u44 44) u58 58),Z3327⟩,⟨Z334,Z1235,Z2369,Z3617⟩,⟨Z597,Z1487,(R (R u51 Z2618 51) u59 59),Z3841⟩,⟨(R u1 Z823 1),Z1869,(R u121 Z2936 121),Z3960⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4090,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1051,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3412⟩,⟨Z387,(R u121 Z1279 121),Z2435,Z3690⟩,⟨Z659,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2689,Z3884⟩,⟨Z877,(R u37 Z1910 37),Z3095,Z3982⟩⟩,⟨⟨⟨Z162,Z4118,Z162,Z162⟩,Z1115,(R u37 Z2278 37),Z3495⟩,⟨Z458,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2485,Z3756⟩,⟨(R u7 Z720 7),Z1731,(R u56 Z2766 56),Z3913⟩,⟨Z903,(R u37 (R u7 Z1971 7) 37),(R u63 (R u57 Z3118 57) 63),Z4004⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4156,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1175 71),Z2345,Z3569⟩,⟨(R Z541 u107 107),Z1422,(R Z2562 u58 58),Z3789⟩,⟨(R u32 Z774 32),Z1763,(R u56 Z2872 56),Z3939⟩,⟨(R u51 Z935 51),(R Z2060 u120 120),(R (R Z3210 u94 94) u122 122),Z4027⟩⟩⟩,⟨⟨⟨⟨Z35,Z4056,Z35,Z35⟩,Z1017,Z2144,Z3335⟩,⟨(R u7 Z341 7),(R u57 Z1245 57),Z2373,Z3632⟩,⟨(R Z620 u5 5),(R Z1496 u94 94),(R u56 (R u51 Z2648 51) 56),Z3868⟩,⟨(R u65 Z847 65),(R u101 Z1889 101),(R u121 Z2940 121),Z3964⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4098 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1060,Z2260,Z3432⟩,⟨(R u65 Z424 65),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2458 u44 44) u64 64),Z3712⟩,⟨Z680,(R u37 (R u1 Z1672 1) 37),(R u37 Z2710 37),Z3896⟩,⟨Z882,(R u101 Z1932 101),(R Z3099 u122 122),Z3987⟩⟩,⟨⟨⟨Z181,(R Z4126 u60 60),Z181,Z181⟩,(R Z1126 u94 94),(R u101 Z2311 101),Z3509⟩,⟨Z493,Z1372,(R u57 Z2493 57),Z3762⟩,⟨(R u71 Z742 71),Z1750,Z2771,Z3918⟩,⟨Z907,(R u101 (R u71 Z1999 71) 101),(R u121 Z3149 121),Z4010⟩⟩,⟨⟨Z291,(R u56 Z1189 56),Z2351,Z3575⟩,⟨Z551,Z1429,(R Z2567 u58 58),Z3823⟩,⟨Z780,Z1818,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3943⟩,⟨Z948,(R u57 Z2070 57),(R (R u63 (R (R (R Z3236 u31 31) u55 55) u59 59) 63) u64 64),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4063,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1021,(R Z2164 u122 122),Z3351⟩,⟨(R u71 Z362 71),(R u57 Z1253 57),Z2382,Z3658⟩,⟨Z631,Z1590,(R u56 (R u51 Z2654 51) 56),Z3876⟩,⟨Z859,(R u101 Z1898 101),(R u121 Z2944 121),Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4104,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1076,Z2264,Z3439⟩,⟨Z446,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2467,Z3718⟩,⟨(R (R Z701 u74 74) u94 94),(R u101 (R u65 Z1698 65) 101),(R u101 Z2742 101),Z3900⟩,⟨Z891,(R u101 Z1937 101),(R Z3104 u122 122),Z3992⟩⟩,⟨⟨⟨Z185,Z4133,Z185,Z185⟩,(R u7 Z1135 7),Z2332,Z3519⟩,⟨(R u43 Z500 43),Z1386,(R u121 Z2519 121),Z3776⟩,⟨(R u71 Z751 71),Z1754,Z2796,Z3925⟩,⟨Z913,(R u56 Z2025 56),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4017⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u32 Z1196 32),Z2358,Z3589⟩,⟨(R (R Z572 u28 28) u44 44),Z1436,(R Z2589 u122 122),Z3829⟩,⟨Z795,(R Z1839 u44 44),(R u57 Z2923 57),Z3948⟩,⟨Z971,(R u121 Z2096 121),(R (R (R Z3315 u96 96) u120 120) u127 127),Z4039⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p830397 ok830397)
