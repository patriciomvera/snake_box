import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2401419 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 10200743943) (lf 286739) (lf 286739)) (lf 11812503688) (lf 52232641470535) (lf 13577312605488510795824)) (node (node (lf 5436088337) (lf 100067101294636) (lf 5436088337) (lf 5436088337)) (lf 12550856883) (lf 139103322218709) (lf 17249050845)) (node (node (lf 7896026205551422750854) (lf 15302418532) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 17248542897) (lf 15504023779) (lf 3522841)) (node (lf 18143888220177) (lf 14027432133) (lf 68726792478821) (lf 3359063))) (node (node (node (lf 10000343173) (lf 14228185172) (lf 10000343173) (lf 10000343173)) (lf 11068532859376786243596) (lf 14564384981) (lf 1007699)) (node (node (lf 10403094675) (lf 1597492) (lf 10403094675) (lf 10403094675)) (lf 105015642742935) (lf 69825498701911) (lf 1153061708313116862)) (node (node (lf 32437673631771) (lf 15302516836) (lf 32437673631771) (lf 32437673631771)) (lf 46734412128261) (lf 13134568226422339960868) (lf 3195179)) (node (lf 15100813457) (lf 1712209) (lf 139104127639781) (lf 3457381))) (node (node (node (lf 1630343) (lf 100065759117336) (lf 1630343) (lf 1630343)) (lf 12819243183) (lf 16711884953) (lf 2097401)) (node (node (lf 29138736029701) (lf 13893025846) (lf 29138736029701) (lf 29138736029701)) (lf 1532061) (lf 53332690051153) (lf 141303956250849)) (node (node (lf 10478164980977407000588) (lf 136353669906516) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 8486466157489704943750) (lf 13208364209916567371814) (lf 3277119)) (node (lf 29140078338053) (lf 5839167571) (lf 9298226494919463764140) (lf 3375473))) (node (node (node (lf 42334217805837) (lf 100066027552796) (lf 42334217805837) (lf 42334217805837)) (lf 16174686383) (lf 53332555816989) (lf 16980598971)) (node (node (lf 954848893111279748) (lf 123157785346106) (lf 954848893111279748) (lf 954848893111279748)) (lf 12819325103) (lf 123709890896033) (lf 3482023)) (node (node (lf 4228112407) (lf 126459138850916) (lf 4228112407) (lf 4228112407)) (lf 745549) (lf 1925227) (lf 3293515)) (node (lf 12282290339) (lf 1531270608053633044) (lf 140203773485231) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 11543830572) (lf 1335429) (lf 1335429)) (lf 58827831877675) (lf 1540282755446259734) (lf 132507192107217)) (node (node (lf 14026940557) (lf 13892943916) (lf 14026940557) (lf 14026940557)) (lf 12550824083) (lf 139103322218653) (lf 69827243663423)) (node (node (lf 2214797335) (lf 16107724912) (lf 2214797335) (lf 2214797335)) (lf 17248428193) (lf 15504007331) (lf 3490077)) (node (lf 10625473221738958618640) (lf 14832738501) (lf 62129722662989) (lf 3359067))) (node (node (node (lf 11074117765) (lf 15301927012) (lf 11074117765) (lf 11074117765)) (lf 15906218125) (lf 16711885015) (lf 679987)) (node (node (lf 12013723795) (lf 14362001460) (lf 12013723795) (lf 12013723795)) (lf 100617260679318) (lf 123710025195735) (lf 17249067261)) (node (node (lf 10404368998033204142098) (lf 16107823216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 14295867589) (lf 129757741859012) (lf 3211569)) (node (lf 2886000675) (lf 12396644407632502292496) (lf 132507057823949) (lf 3408231))) (node (node (node (lf 84122371432581) (lf 10201194520) (lf 84122371432581) (lf 84122371432581)) (lf 12819226791) (lf 6376087579) (lf 2056315)) (node (node (lf 46732801187861) (lf 125356540198966) (lf 46732801187861) (lf 46732801187861)) (lf 2072749) (lf 12986944728738600452128) (lf 9482770506747171700960)) (node (node (lf 14832378013) (lf 125358687682646) (lf 14832378013) (lf 14832378013)) (lf 14027382921) (lf 131407143526599) (lf 3178821)) (node (lf 10773348923200854310916) (lf 5839151123) (lf 69826572574823) (lf 3482023))) (node (node (node (lf 95118293082253) (lf 10469629980) (lf 95118293082253) (lf 95118293082253)) (lf 16174686381) (lf 68725987057749) (lf 16846250171)) (node (node (lf 84023517546408279781031942) (lf 136351925076026) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12819292319) (lf 8302034753247350751392) (lf 3178761)) (node (node (lf 10805829783) (lf 139653278580836) (lf 10805829783) (lf 10805829783)) (lf 1679555) (lf 109412288176133265261609002) (lf 3244369)) (node (lf 15503646887) (lf 119311307530437) (lf 9372026984762365821102) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 12214919222) (lf 1597587) (lf 1597587)) (lf 1053937981860438178) (lf 118211661586583) (lf 141303419347121)) (node (node (lf 11879587985) (lf 126455380754476) (lf 11879587985) (lf 11879587985)) (lf 1387137825643986964) (lf 9298167940976811344076) (lf 1720444884831944766)) (node (node (lf 88520954929289) (lf 17047249022) (lf 88520954929289) (lf 88520954929289)) (lf 680003) (lf 57731139264581) (lf 3326241)) (node (lf 15100813471) (lf 663631) (lf 68726792429645) (lf 3408225))) (node (node (node (lf 7231862348606289805445) (lf 16107233392) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719399) (lf 136904298930389) (lf 2056371)) (node (node (lf 15944596496403) (lf 16107044916) (lf 15944596496403) (lf 15944596496403)) (lf 8120623129) (lf 140202833862815) (lf 141304358904033)) (node (node (lf 837756402579759250) (lf 16913129596) (lf 837756402579759250) (lf 837756402579759250)) (lf 15369543813) (lf 1062975421309026468) (lf 3424565)) (node (lf 11476983971) (lf 14027432081) (lf 132507057627309) (lf 3178857))) (node (node (node (lf 1122437) (lf 123155503644696) (lf 1122437) (lf 1122437)) (lf 1450033) (lf 16846135515) (lf 8523833451)) (node (node (lf 117108525670547) (lf 138550679928886) (lf 117108525670547) (lf 117108525670547)) (lf 34638576148511) (lf 1585320401323032608) (lf 3227907)) (node (node (lf 14832345229) (lf 138552827412566) (lf 14832345229) (lf 14832345229)) (lf 14564237449) (lf 127008761233574) (lf 3211591)) (node (lf 15369347237) (lf 14295916691) (lf 69826438291503) (lf 3252619))) (node (node (node (lf 9961593105864873607174) (lf 123155772080156) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16174686353) (lf 68725718556749) (lf 208915598884956)) (node (node (lf 100615985504407) (lf 1597519) (lf 100615985504407) (lf 100615985504407)) (lf 105015911309487) (lf 9445746396616225063072) (lf 3211535)) (node (node (lf 12819095707) (lf 139653412798566) (lf 12819095707) (lf 12819095707)) (lf 1925327) (lf 15906726059) (lf 3277139)) (node (lf 8486322024707295297670) (lf 121510599237781) (lf 62129856946257) (lf 3539325)))) (node (node (node (node (lf 4630585349) (lf 647175) (lf 4630585349) (lf 4630585349)) (lf 26941055131685) (lf 972895731106496662) (lf 9445818464107209818288)) (node (node (lf 1204243) (lf 139649520484396) (lf 1204243) (lf 1204243)) (lf 4228309015) (lf 9298167940976408625308) (lf 1153061709118554334)) (node (node (lf 972861642219094152) (lf 14362992726) (lf 972861642219094152) (lf 972861642219094152)) (lf 1728707) (lf 13134568226422340206660) (lf 3162407)) (node (lf 15100813469) (lf 1712335) (lf 110016824868412175078228012) (lf 3309923))) (node (node (node (lf 581639) (lf 17046757502) (lf 581639) (lf 581639)) (lf 4228243495) (lf 136903762026649) (lf 137454121795762)) (node (node (lf 46731190509587) (lf 102266795671606) (lf 46731190509587) (lf 46731190509587)) (lf 11585104751532957909034) (lf 8265145767599913156766) (lf 17249050873)) (node (node (lf 18143888236565) (lf 123159530176596) (lf 18143888236565) (lf 18143888236565)) (lf 1630279) (lf 57731273482311) (lf 3359031)) (node (lf 1351717) (lf 16174948497) (lf 139104127393965) (lf 3195245))) (node (node (node (lf 1253513) (lf 136349643374616) (lf 1253513) (lf 1253513)) (lf 1369155862660497452) (lf 9224371956933029675162) (lf 8255135803)) (node (node (lf 117108525670533) (lf 12482895930) (lf 117108525670533) (lf 117108525670533)) (lf 69823216672815) (lf 123709890961617) (lf 3326211)) (node (node (lf 4228128799) (lf 131956428636256) (lf 4228128799) (lf 4228128799)) (lf 118760544960648) (lf 66527500755045) (lf 3162443)) (node (lf 56628540137507) (lf 1744981) (lf 140203907735783) (lf 3449251))) (node (node (node (lf 1433759) (lf 136349911810076) (lf 1433759) (lf 1433759)) (lf 3557187619) (lf 123709890977949) (lf 141304224768237)) (node (node (lf 118209782145171) (lf 14362894422) (lf 118209782145171) (lf 118209782145171)) (lf 140200551833759) (lf 6778806307) (lf 3326223)) (node (node (lf 14966841503) (lf 138555109113976) (lf 14966841503) (lf 14966841503)) (lf 1679437) (lf 9224444023324234498218) (lf 3424597)) (node (lf 96768164659336) (lf 972894631594852500) (lf 62129722695761) (lf 3441023))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10201653272) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1400875) (lf 1540282755446358086) (lf 13577312605488242360368)) (node (node (lf 5436219409) (lf 102266124582956) (lf 5436219409) (lf 5436219409)) (lf 12282388643) (lf 123709890928797) (lf 16980484317)) (node (node (lf 1253401) (lf 15435874371) (lf 1253401) (lf 1253401)) (lf 1450145) (lf 15772459235) (lf 3195163)) (node (lf 53328528777241) (lf 14832771277) (lf 59930565189677) (lf 3408215))) (node (node (node (lf 11074084997) (lf 14362402902) (lf 11074084997) (lf 11074084997)) (lf 15906218155) (lf 119311441764505) (lf 1007667)) (node (node (lf 12013707411) (lf 647220) (lf 12013707411) (lf 12013707411)) (lf 855784546461073558) (lf 53332690001951) (lf 1148555359906676926)) (node (node (lf 32437539397651) (lf 15435874383) (lf 32437539397651) (lf 32437539397651)) (lf 55531042021381) (lf 130307497681061) (lf 3309867)) (node (lf 8264866511433774596240) (lf 62128917192781) (lf 130307900350637) (lf 3506533))) (node (node (node (lf 1122313) (lf 102264782405656) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 9150593986187843240088) (lf 17181909208)) (node (node (lf 46730922074117) (lf 116560447045686) (lf 46730922074117) (lf 46730922074117)) (lf 2072763) (lf 53332689952801) (lf 17249018097)) (node (node (lf 10478164982626875768844) (lf 138552693194836) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 14027382981) (lf 13208337187768711561254) (lf 3309887)) (node (lf 55528894341157) (lf 6107603027) (lf 1957999) (lf 3408241))) (node (node (node (lf 9887797112474236461060) (lf 102265050841116) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1450157) (lf 68725718605909) (lf 17114816747)) (node (node (lf 1237015) (lf 125356808634426) (lf 1237015) (lf 1237015)) (lf 12819325087) (lf 141302345474209) (lf 3514795)) (node (node (lf 6375596055) (lf 131956697071716) (lf 6375596055) (lf 6375596055)) (lf 876623) (lf 7315742819) (lf 3342667)) (node (lf 15503515811) (lf 12544200348022960848916) (lf 140203773452463) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 425991) (lf 1597573) (lf 1597573)) (lf 10994736874783114616866) (lf 122610110881991) (lf 132507192107185)) (node (node (lf 10805715081) (lf 116559775957036) (lf 10805715081) (lf 10805715081)) (lf 837769598262853778) (lf 139103053717709) (lf 69826438225983)) (node (node (lf 2214797333) (lf 16643981379) (lf 2214797333) (lf 2214797333)) (lf 140750240481440) (lf 15772442787) (lf 3522845)) (node (lf 10805829789) (lf 15906480325) (lf 62129722662957) (lf 3318163))) (node (node (node (lf 11074183301) (lf 15435874311) (lf 11074183301) (lf 11074183301)) (lf 8707655931444491223180) (lf 14564384921) (lf 1666398938913718322)) (node (node (lf 14161207443) (lf 15033172020) (lf 14161207443) (lf 14161207443)) (lf 104465886920854) (lf 140202833862875) (lf 141304358969585)) (node (node (lf 10404369013426501148690) (lf 16643981391) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 15369609413) (lf 129757741858980) (lf 3326257)) (node (lf 87650737709102135901454371) (lf 12396716465226540220432) (lf 132507057823917) (lf 3424615))) (node (node (node (lf 9731907717) (lf 13892780056) (lf 9731907717) (lf 9731907717)) (lf 16040452263) (lf 104576584825608357357961242) (lf 8523849851)) (node (node (lf 46732801122309) (lf 126456051843126) (lf 46732801122309) (lf 46732801122309)) (lf 2072733) (lf 1585320401457348640) (lf 3162371)) (node (node (lf 10537312397) (lf 126458199326806) (lf 10537312397) (lf 10537312397)) (lf 14564253833) (lf 131407143297191) (lf 3195205)) (node (lf 11611185315) (lf 102157552558725185994768402) (lf 62129856897071) (lf 3359091))) (node (node (node (lf 918828892453707908) (lf 13892812828) (lf 918828892453707908) (lf 918828892453707908)) (lf 1450129) (lf 53332555767837) (lf 2072701)) (node (node (lf 87421443301523) (lf 138550948364346) (lf 87421443301523) (lf 87421443301523)) (lf 17114325175) (lf 9445746397716005191840) (lf 3211529)) (node (node (lf 12819112095) (lf 131956831289446) (lf 12819112095) (lf 12819112095)) (lf 1794253) (lf 16040960235) (lf 3342673)) (node (lf 100617059360931) (lf 121510330785989) (lf 9372026984762097385646) (lf 3441021)))) (node (node (node (node (lf 1597603) (lf 12482723847) (lf 1597603) (lf 1597603)) (lf 1053944578930204834) (lf 122609976533143) (lf 1153054011731837136)) (node (node (lf 14027071633) (lf 131952938975276) (lf 14027071633) (lf 14027071633)) (lf 1499191) (lf 8265136760400524181660) (lf 1720444884026638398)) (node (node (lf 119307817394327) (lf 14227767375) (lf 119307817394327) (lf 119307817394327)) (lf 811075) (lf 57731139264549) (lf 3359011)) (node (lf 88521223381137) (lf 647239) (lf 68726792429613) (lf 3440993))) (node (node (node (lf 73735) (lf 16643981319) (lf 73735) (lf 73735)) (lf 4228259887) (lf 123709622493337) (lf 1859795)) (node (node (lf 29138736029715) (lf 16643981364) (lf 29138736029715) (lf 29138736029715)) (lf 8120606745) (lf 140202699612375) (lf 17249067249)) (node (node (lf 981871590655615122) (lf 17046683727) (lf 981871590655615122) (lf 981871590655615122)) (lf 125908377247941) (lf 129757741613220) (lf 3473717)) (node (lf 12013854883) (lf 132506252353741) (lf 139104127590605) (lf 3359083))) (node (node (node (lf 10268844169) (lf 125354526933016) (lf 10268844169) (lf 10268844169)) (lf 62125695688749) (lf 14832853147) (lf 8523833435)) (node (node (lf 86321931657349) (lf 139650191573046) (lf 86321931657349) (lf 86321931657349)) (lf 69823216705591) (lf 123710025212121) (lf 3252619)) (node (node (lf 8117288054694580748428) (lf 139652339056726) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 118761216065732) (lf 130857387475110) (lf 3227975)) (node (lf 15369281669) (lf 14698602707) (lf 110620845065368920025317422) (lf 3375481))) (node (node (node (lf 1187975) (lf 125354795368476) (lf 1187975) (lf 1187975)) (lf 1466419) (lf 68725718556701) (lf 1711436586065690716)) (node (node (lf 118208171548823) (lf 1695939) (lf 118208171548823) (lf 118208171548823)) (lf 140200551866551) (lf 1859683) (lf 3244303)) (node (node (lf 14966579355) (lf 136355548954736) (lf 14966579355) (lf 14966579355)) (lf 1794243) (lf 16040943843) (lf 3342675)) (node (lf 11879637157) (lf 121510330671253) (lf 62129856946225) (lf 3359103)))) (node (node (node (node (lf 4630618117) (lf 1105999) (lf 4630618117) (lf 4630618117)) (lf 59926672416805) (lf 999917878962077846) (lf 1153054011731607728)) (node (node (lf 1812111379) (lf 12214255668) (lf 1812111379) (lf 1812111379)) (lf 11437260579116744491030) (lf 1826911) (lf 1153061709118554302)) (node (node (lf 972865490711134344) (lf 15033172047) (lf 972865490711134344) (lf 972865490711134344)) (lf 1859779) (lf 13134568226422340206628) (lf 3211559)) (node (lf 10805780625) (lf 1695943) (lf 132507057873125) (lf 3375461))) (node (node (node (lf 1122439) (lf 85772107743256) (lf 1122439) (lf 1122439)) (lf 7449468967) (lf 16711950553) (lf 2039929)) (node (node (lf 46732801122323) (lf 12214362166) (lf 46732801122323) (lf 46732801122323)) (lf 11585104751532957909018) (lf 9371954918371161129118) (lf 141304224686305)) (node (node (lf 15944730714125) (lf 125358553464916) (lf 15944730714125) (lf 15944730714125)) (lf 12027664488512300269574) (lf 61029942616135) (lf 3227961)) (node (lf 29140078338083) (lf 132506252353681) (lf 9298240007368016167116) (lf 3211631))) (node (node (node (lf 1155085) (lf 138548666662936) (lf 1155085) (lf 1155085)) (lf 11879702701) (lf 1810525) (lf 17114833147)) (node (node (lf 702645114753925252) (lf 13893058618) (lf 702645114753925252) (lf 702645114753925252)) (lf 69823216672799) (lf 141302345474265) (lf 3350935)) (node (node (lf 6375612447) (lf 136354475212896) (lf 6375612447) (lf 6375612447)) (lf 118761216065672) (lf 66528037642343) (lf 3195211)) (node (lf 56628540203047) (lf 46734814781461) (lf 132507192058031) (lf 3473785))) (node (node (node (lf 927837191354318982) (lf 138548935098396) (lf 927837191354318982) (lf 927837191354318982)) (lf 3557187603) (lf 139103053766869) (lf 17249050875)) (node (node (lf 118209782210711) (lf 15033172035) (lf 118209782210711) (lf 118209782210711)) (lf 1564849) (lf 7181492323) (lf 3490065)) (node (node (lf 8191210140627843104918) (lf 139654620758136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5436448837) (lf 1941613) (lf 3473749)) (node (lf 11812520100) (lf 990909030104334484) (lf 62129722499121) (lf 3473791))))) (node (node (node (node (node (lf 1106053) (lf 10469212167) (lf 1106053) (lf 1106053)) (lf 32438747504683) (lf 1540282755446358038) (lf 13577312604388730732592)) (node (node (lf 82209907429036952849055752) (lf 13087637548) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12282388627) (lf 139103322218701) (lf 1153060609606910172)) (node (node (lf 18143619768341) (lf 15436636262) (lf 18143619768341) (lf 18143619768341)) (lf 2105521) (lf 15369789603) (lf 3244315)) (node (lf 53328528777233) (lf 15906513101) (lf 68726792478765) (lf 3424599))) (node (node (node (lf 13221568645) (lf 15033171975) (lf 13221568645) (lf 13221568645)) (lf 11611185293) (lf 15101272279) (lf 811091)) (node (node (lf 14161191059) (lf 1695796) (lf 14161191059) (lf 14161191059)) (lf 104465887019174) (lf 69825498701855) (lf 141304359002353)) (node (node (lf 50031738724379) (lf 15436734566) (lf 50031738724379) (lf 50031738724379)) (lf 11953868503918561476612) (lf 125909316706469) (lf 3522861)) (node (lf 2617548835) (lf 53331750395921) (lf 139104127639725) (lf 3539301))) (node (node (node (lf 1188959098322862084) (lf 10201096216) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11745452199) (lf 1794139) (lf 2040024)) (node (node (lf 46732801155093) (lf 117659958689846) (lf 46732801155093) (lf 46732801155093)) (lf 16980074653) (lf 53332555735073) (lf 17249018081)) (node (node (lf 14832345243) (lf 139652204838996) (lf 14832345243) (lf 14832345243)) (lf 14564253893) (lf 13208364209916567142438) (lf 3350935)) (node (lf 55528357404677) (lf 5704933395) (lf 62129856929895) (lf 3441009))) (node (node (node (lf 86321394720901) (lf 10469531676) (lf 86321394720901) (lf 86321394720901)) (lf 11879686289) (lf 51133398294557) (lf 17114816731)) (node (node (lf 47830433718291) (lf 126456320278586) (lf 47830433718291) (lf 47830433718291)) (lf 17114325179) (lf 123709622460577) (lf 3547567)) (node (node (lf 6375858207) (lf 136354743648356) (lf 6375858207) (lf 6375858207)) (lf 12175328519692063703106) (lf 7449960547) (lf 3178833)) (node (lf 12282355879) (lf 1531274456545656852) (lf 9372026984762366017742) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 1105972) (lf 1204359) (lf 1204359)) (lf 102815948431523) (lf 122610110881943) (lf 141303419363505)) (node (node (lf 11879456905) (lf 117659287601196) (lf 11879456905) (lf 11879456905)) (lf 3557187605) (lf 121510330736797) (lf 1720444884832075870)) (node (node (lf 10330320810210796666888) (lf 16644595832) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 565315) (lf 8634112179769926238370) (lf 3178785)) (node (lf 10805829785) (lf 15906611405) (lf 68727060930605) (lf 3342687))) (node (node (node (lf 13221666949) (lf 15436144742) (lf 13221666949) (lf 13221666949)) (lf 1433647) (lf 136903762043033) (lf 2056419)) (node (node (lf 7748434236364146507923) (lf 15301640244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691421721) (lf 123710025195679) (lf 141304358969569)) (node (node (lf 102815008776339) (lf 16644694136) (lf 102815008776339) (lf 102815008776339)) (lf 15369674949) (lf 1062975421309026468) (lf 3375413)) (node (lf 11208532131) (lf 15101206733) (lf 139104396091597) (lf 3457383))) (node (node (node (lf 10268778629) (lf 116558433779736) (lf 10268778629) (lf 10268778629)) (lf 16040583343) (lf 14967087323) (lf 8389615707)) (node (node (lf 86321931657363) (lf 131953610063926) (lf 86321931657363) (lf 86321931657363)) (lf 138550948757660) (lf 12986944728738600452128) (lf 3187075)) (node (node (lf 121506572181645) (lf 131955757547606) (lf 121506572181645) (lf 121506572181645)) (lf 14564335813) (lf 130857387704518) (lf 3227973)) (node (lf 15369281699) (lf 14430150867) (lf 69826572574767) (lf 3391859))) (node (node (node (lf 647185) (lf 116558702215196) (lf 647185) (lf 647185)) (lf 1974449) (lf 53332555702301) (lf 1711436586065690716)) (node (node (lf 100615582834835) (lf 139650460008506) (lf 100615582834835) (lf 100615582834835)) (lf 17114325167) (lf 9445746397716005126304) (lf 3178765)) (node (node (lf 14966595743) (lf 136354877866086) (lf 14966595743) (lf 14966595743)) (lf 1925325) (lf 15906726115) (lf 3195219)) (node (lf 127005875298467) (lf 121510330785941) (lf 9372022478413690945710) (lf 3473789)))) (node (node (node (node (lf 873787397950718084) (lf 12483354682) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053944579064422562) (lf 999917878962176198) (lf 1153054011731837104)) (node (node (lf 14027202705) (lf 136350985551916) (lf 14027202705) (lf 14027202705)) (lf 3691405335) (lf 9298167940976811344028) (lf 141304358887615)) (node (node (lf 720660063086346376) (lf 14228774996) (lf 720660063086346376) (lf 720660063086346376)) (lf 1614019) (lf 55531981545509) (lf 3522851)) (node (lf 10805813401) (lf 778319) (lf 59930162339885) (lf 3490145))) (node (node (node (lf 188423) (lf 16644104312) (lf 188423) (lf 188423)) (lf 7449485359) (lf 16711885013) (lf 1859763)) (node (node (lf 46730922074131) (lf 16912449588) (lf 46730922074131) (lf 46730922074131)) (lf 171531867439156) (lf 122610245099679) (lf 17249067233)) (node (node (lf 981886983952621714) (lf 17047347326) (lf 981886983952621714) (lf 981886983952621714)) (lf 125908377182341) (lf 1892455) (lf 3506485)) (node (lf 15235080355) (lf 16175079633) (lf 139104127590573) (lf 3441003))) (node (node (node (lf 10268844169) (lf 126454038577176) (lf 10268844169) (lf 10268844169)) (lf 62125695672337) (lf 14967070931) (lf 8523833403)) (node (node (lf 117108525703317) (lf 12482797626) (lf 117108525703317) (lf 117108525703317)) (lf 69823216705583) (lf 123710025212113) (lf 3285391)) (node (node (lf 1302559) (lf 125359358771296) (lf 1302559) (lf 1302559)) (lf 972891882010476680) (lf 1071983720075411622) (lf 3293511)) (node (lf 1026915284114751620) (lf 14430134419) (lf 132507192090855) (lf 3408249))) (node (node (node (lf 1302673) (lf 126454307012636) (lf 1302673) (lf 1302673)) (lf 3691421747) (lf 123709890978005) (lf 1711436586065690716)) (node (node (lf 118209782161559) (lf 14228676692) (lf 118209782161559) (lf 118209782161559)) (lf 140200551866543) (lf 6913040483) (lf 3260687)) (node (node (lf 12819095703) (lf 138554572243056) (lf 12819095703) (lf 12819095703)) (lf 1925339) (lf 16846282987) (lf 3375445)) (node (lf 11208532105) (lf 990910679573217476) (lf 62129856913489) (lf 3383707)))) (node (node (node (node (lf 4630683653) (lf 1695879) (lf 4630683653) (lf 4630683653)) (lf 11068532859376786292772) (lf 999917328870719638) (lf 1153054011597390000)) (node (node (lf 1812127763) (lf 12482723892) (lf 1812127763) (lf 1812127763)) (lf 105015642841255) (lf 53332690034775) (lf 1153061709118423230)) (node (node (lf 972865490711117960) (lf 15034081376) (lf 972865490711117960) (lf 972865490711117960)) (lf 1613893) (lf 13134550210374361710628) (lf 3227943)) (node (lf 123705863905425) (lf 1827023) (lf 139104396091627) (lf 3391845))) (node (node (node (lf 1237127) (lf 94568200896536) (lf 1237127) (lf 1237127)) (lf 7449600047) (lf 15101272217) (lf 25233924200)) (node (node (lf 29139004497941) (lf 13087719478) (lf 29139004497941) (lf 29139004497941)) (lf 9224227823600260169882) (lf 9371950412022486253726) (lf 17249050865)) (node (node (lf 18143888187405) (lf 126458065109076) (lf 18143888187405) (lf 18143888187405)) (lf 12027736546106338197510) (lf 61029808365639) (lf 3359035)) (node (lf 55528357404707) (lf 8855446076609906966672) (lf 8855504637150434525356) (lf 3285391))) (node (node (node (lf 24740957921293) (lf 139648178307096) (lf 24740957921293) (lf 24740957921293)) (lf 1450159) (lf 53332555817045) (lf 16980599019)) (node (node (lf 954848893111279762) (lf 116560715481146) (lf 954848893111279762) (lf 954848893111279762)) (lf 11732412989545260630046) (lf 123709890961569) (lf 3416479)) (node (node (lf 2080595991) (lf 138553498501216) (lf 2080595991) (lf 2080595991)) (lf 118761216049288) (lf 66528037642341) (lf 3244363)) (node (lf 10846928735012479320070) (lf 1531274456545771588) (lf 140203907735727) (lf 3506553))) (node (node (node (lf 1187857) (lf 139648446742556) (lf 1187857) (lf 1187857)) (lf 3959873587) (lf 121510733455517) (lf 16980599021)) (node (node (lf 6715326495144419672198) (lf 15033983072) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1564833) (lf 6913024035) (lf 3277079)) (node (node (lf 1318945) (lf 139654889193596) (lf 1318945) (lf 1318945)) (lf 6241787981) (lf 62129722712165) (lf 3490133)) (node (lf 11141415048) (lf 990910679573102740) (lf 13577312605488510992464) (lf 3506559))))) (node (node (node (node (node (lf 1204357) (lf 11543085063) (lf 1204357) (lf 1204357)) (lf 32438613270563) (lf 1540278906820018198) (lf 141303419363565)) (node (node (lf 9731940489) (lf 11543371820) (lf 9731940489) (lf 9731940489)) (lf 12550824099) (lf 123709890863261) (lf 2089087)) (node (node (lf 1677910037) (lf 16107044931) (lf 1677910037) (lf 1677910037)) (lf 2105505) (lf 15772475619) (lf 3293467)) (node (lf 53328528744465) (lf 14027432077) (lf 68727060930661) (lf 3490135))) (node (node (node (lf 10000375941) (lf 15033491552) (lf 10000375941) (lf 10000375941)) (lf 15906218149) (lf 123709622509721) (lf 811059)) (node (node (lf 10403111059) (lf 14227767348) (lf 10403111059) (lf 10403111059)) (lf 104465887019158) (lf 105784551419033653416149022) (lf 141304359002337)) (node (node (lf 10404224882845128286226) (lf 16107044943) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11953940561512599404548) (lf 130307497435301) (lf 3178801)) (node (lf 6644080675) (lf 62128917192721) (lf 139104396091621) (lf 3359079))) (node (node (node (lf 1188963496369373188) (lf 13087473688) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 16040452267) (lf 6376104027) (lf 17181909208)) (node (node (lf 29139004465157) (lf 123157516910646) (lf 29139004465157) (lf 29139004465157)) (lf 1417373) (lf 1585320401457348688) (lf 17248952545)) (node (node (lf 10805813397) (lf 123159664394326) (lf 10805813397) (lf 10805813397)) (lf 14564335815) (lf 13208364209366475784230) (lf 3547567)) (node (lf 55528894275589) (lf 6107619411) (lf 69826572574827) (lf 3457393))) (node (node (node (lf 95117487743109) (lf 13087506460) (lf 95117487743109) (lf 95117487743109)) (lf 16174686381) (lf 53332555767885) (lf 17114816699)) (node (node (lf 47832446984211) (lf 131953878499386) (lf 47832446984211) (lf 47832446984211)) (lf 12819292335) (lf 9445746397716005191888) (lf 3383707)) (node (node (lf 10805829787) (lf 138553766936676) (lf 10805829787) (lf 10805829787)) (lf 1695949) (lf 7449960491) (lf 3211601)) (node (lf 15503581351) (lf 121510599237843) (lf 8855513644349823500462) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 12214255623) (lf 1335443) (lf 1335443)) (lf 837765199746654370) (lf 119311441649815) (lf 132507191877809)) (node (node (lf 14026940553) (lf 123156845821996) (lf 14026940553) (lf 14026940553)) (lf 3557072917) (lf 139103053717661) (lf 1720444884832075838)) (node (node (lf 119307280507029) (lf 16913031292) (lf 119307280507029) (lf 119307280507029)) (lf 581699) (lf 1876069) (lf 3211553)) (node (lf 123705863954585) (lf 14832738445) (lf 62129722466349) (lf 3375457))) (node (node (node (lf 13221798021) (lf 16107044871) (lf 13221798021) (lf 13221798021)) (lf 3288719403) (lf 15101272277) (lf 2056403)) (node (node (lf 1220629) (lf 15435874356) (lf 1220629) (lf 1220629)) (lf 8120623157) (lf 140202833862871) (lf 17249067257)) (node (node (lf 120407194820755) (lf 16912449615) (lf 120407194820755) (lf 120407194820755)) (lf 14295801989) (lf 125909249589412) (lf 3391797)) (node (lf 12013838499) (lf 16174948557) (lf 139104396091565) (lf 3506535))) (node (node (node (lf 10268778629) (lf 117657945423896) (lf 10268778629) (lf 10268778629)) (lf 8781505959783715651750) (lf 14832853203) (lf 8389615675)) (node (node (lf 117108257235091) (lf 136351656640566) (lf 117108257235091) (lf 117108257235091)) (lf 1564735) (lf 1585320401457250336) (lf 3195139)) (node (node (lf 14832345237) (lf 136353804124246) (lf 14832345237) (lf 14832345237)) (lf 14027366537) (lf 130857387704486) (lf 3162439)) (node (lf 11611185285) (lf 14698586323) (lf 69826438324327) (lf 3424627))) (node (node (node (lf 647215) (lf 117658213859356) (lf 647215) (lf 647215)) (lf 16174686353) (lf 68725987057693) (lf 208915598884972)) (node (node (lf 118207768879251) (lf 647235) (lf 118207768879251) (lf 118207768879251)) (lf 17114325151) (lf 9445746397715736690848) (lf 3162383)) (node (node (lf 10671579287) (lf 138553901154406) (lf 10671579287) (lf 10671579287)) (lf 1794255) (lf 16846266603) (lf 3227987)) (node (lf 127005875364007) (lf 121510599237829) (lf 1974385) (lf 3506557)))) (node (node (node (node (lf 1089541) (lf 1597575) (lf 1089541) (lf 1089541)) (lf 1417261) (lf 999917878962176150) (lf 1085498367919390896)) (node (node (lf 7674638256168252833928) (lf 138550008840236) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228309031) (lf 9298154428528259072156) (lf 140203773386943)) (node (node (lf 972865490711134356) (lf 14362001487) (lf 972865490711134356) (lf 972865490711134356)) (lf 1630403) (lf 57731139018789) (lf 3309861)) (node (lf 10805813393) (lf 909391) (lf 68726792233005) (lf 3514795))) (node (node (node (lf 319495) (lf 16912539772) (lf 319495) (lf 319495)) (lf 7449468971) (lf 14564368537) (lf 1728691)) (node (node (lf 29139004465171) (lf 17046683700) (lf 29139004465171) (lf 29139004465171)) (lf 1531963) (lf 140202699579551) (lf 141304224751841)) (node (node (lf 1286173) (lf 117661971955796) (lf 1286173) (lf 1286173)) (lf 8412670172895966150788) (lf 61029942616163) (lf 3522869)) (node (lf 8338730055520019054755) (lf 15101206673) (lf 130307497500845) (lf 3457387))) (node (node (node (lf 1187977) (lf 131951596797976) (lf 1187977) (lf 1187977)) (lf 1369121227842879504) (lf 14967070875) (lf 8255266875)) (node (node (lf 117108257235077) (lf 13087752250) (lf 117108257235077) (lf 117108257235077)) (lf 69823216705567) (lf 123710025212065) (lf 3293443)) (node (node (lf 2214846487) (lf 126458870415456) (lf 2214846487) (lf 2214846487)) (lf 114362498449544) (lf 62129454243941) (lf 3342663)) (node (lf 1368103) (lf 14698569875) (lf 140203907735787) (lf 3424633))) (node (node (node (lf 1433745) (lf 131951865233436) (lf 1433745) (lf 1433745)) (lf 3959857203) (lf 139103322218715) (lf 208915598770268)) (node (node (lf 100615985488019) (lf 14362001475) (lf 100615985488019) (lf 100615985488019)) (lf 140200551833775) (lf 7181475939) (lf 3293455)) (node (node (lf 14966579351) (lf 139654083887216) (lf 14966579351) (lf 14966579351)) (lf 1053962173398220994) (lf 16040943787) (lf 3391829)) (node (lf 11879637129) (lf 990910679573217428) (lf 62129856716849) (lf 3408255)))) (node (node (node (node (lf 4630814725) (lf 14227767303) (lf 4630814725) (lf 4630814725)) (lf 11068532857727317475340) (lf 123709622509781) (lf 1007715)) (node (node (lf 10134659219) (lf 548916) (lf 10134659219) (lf 10134659219)) (lf 100617327796375) (lf 69825498701915) (lf 9445881521099197104318)) (node (node (lf 1269787) (lf 15301640271) (lf 1269787) (lf 1269787)) (lf 55531042086981) (lf 13134568224772871192612) (lf 3309863)) (node (lf 15100813465) (lf 1958095) (lf 132507057873069) (lf 3424613))) (node (node (node (lf 1368199) (lf 10200973336) (lf 1368199) (lf 1368199)) (lf 11879702695) (lf 136904298930329) (lf 17181909208)) (node (node (lf 46731190542357) (lf 12214460470) (lf 46731190542357) (lf 46731190542357)) (lf 1532077) (lf 1843297) (lf 17249050849)) (node (node (lf 10478164982626875818004) (lf 131955623329876) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 15503909063) (lf 13208364209916567371846) (lf 3522875)) (node (lf 55528894275619) (lf 1728595) (lf 9298240007368015970476) (lf 3342703))) (node (node (node (lf 24740957888517) (lf 10469408796) (lf 24740957888517) (lf 24740957888517)) (lf 16174686383) (lf 68725987057755) (lf 16980599003)) (node (node (lf 954848892909928580) (lf 117660227125306) (lf 954848892909928580) (lf 954848892909928580)) (lf 12819325111) (lf 141302345474257) (lf 3449251)) (node (node (lf 6375596059) (lf 139653010145376) (lf 6375596059) (lf 6375596059)) (lf 647245) (lf 1621361843598311524) (lf 3260747)) (node (lf 10847144907794593103878) (lf 1531274456545771540) (lf 140203773485287) (lf 3539321))) (node (node (node (lf 3288604689) (lf 11543150636) (lf 3288604689) (lf 3288604689)) (lf 3959840803) (lf 123709890928845) (lf 17249050861)) (node (node (lf 7895918115861830975622) (lf 15301640259) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 2105535) (lf 106993846205060452603936802) (lf 3490073)) (node (lf 53328528793629) (lf 5167947789) (lf 62129722712109) (lf 3539285)) (node (lf 11812520072) (lf 1761367) (lf 13577312605488510992432) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p2401419 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23b413b83c10dba0f843be86e30e6a0a440e182c911312d2608881f88dbb196c33088ed04ee0f0436e863c968f18b42944b4581da0052373c43d15911b7618e86490c5a1f4c3ea86e70dba1f2c397862b052206e428a853112d126ae32d8911126a2b1c32e862f1355144e330865b11da09dc4888935158e192431687750eee1df437386dd0dc61f2c3ea87350c5618f41488513037225a42d9852a8ebf078415246d586ca1b543af4215848a06c410a4b43866214ba58bc501162d293607c80fb00f609bc0fd81d3149927460c789d0968300844f04b3f8a02290259ec64b094211a43488ac10ce11e763ce87e71677146c30f866e96731b0c3204b3787460e9c1b280630eb21f843764b358fea1e02599c19b04d60c2a598c6f50f7a1d02597c55d0b0e2cb631e899b0cdd2cae0e981fc965305b4048807a964f0ccc1fa4b258a0229fa591c1d3066a14ba590c5d70b3a184a58fc4a907a6105258ec1d30a5d2c6e078807a96331b1c0cf84f093b3276439e4b17839a14aa58ac7f30fea1cb2589c5750c712c462cd8b0f8a0614a2586c0d707f12c2e027832f06b12c260f4854e935726ac19483f4960f09c4130807a960b0eec27746cd8d9a1d641b24b038b9212843494b0189ea146a57fc3a70c092bf6325866e95f709dc14889bb0cdd2be63ec87ea95ef0f042024af583ae07a44b68af389ea1502578c65505712bbe311869095db092c12181fe95d71fac574c7d90ef10b8e13182e284b700f407680f1002a01ec0f081cb04b607e2573c6230ce1092612481fe95cb0cb42944ae38b9217f2570c33f08392b7e3ad83648e131b8c3844add84ee0a4256dc2af11892b664ef829093c30a0c4f042e3839607e2170c2e105c52b5e250869095ab0bcc1534ad389421b9c3f9869095a3079417882a2959f09d41484acd8c660fda565c43b0c892b261d684f0958f197432f8376958b0ed421e84f09587286442d4ac193f21f9255fc2ed05de01ea55ec19502352aee0ff81ad04012ae623484d094331ae432047a794321e9a55bc2df054d2ad60f082a89567079403d425f84be07fa558c26703a20802557c4410c8d2ab64eb829095570a241438014955307340fe4aa78a0214a22dac5b50a552a962d3852a9547050c2bd845b0d092a861338200953f180c54ec7c50dbf1b7c3eb863c95370e2c1c48684953307a40fe4a978cb61a1254aca5706b20d6c19583bc9527199c15e4a91867e1062547c64b0b2619ba546c1e100292a2e2398a898c9e19c2543c6210ce129f653e8380950b0abc4204a838f921fb2540c4350c8929fe196852e94fb0d6c1ac8329077929ee27a85590a3929e628e86e18dc21e8253bc2eb0d3529d615788c894e70054538c315062e0d62537c2af118529b615788c694d71df431e86e30fb90b8e171807a94d3079417382aa94cf264400a4a658f2e1fba531c4f50a3a29863ce8a5f8dba1f5431e4a5d848205ac03d4a5b83c20a0c1544a5984ba07940ff46e185221b843994a5787320e6c1ad4a37888228da385c6e50e1529564cc879c94a7097403d4a518f86293e3f4879c949b073400a4a4b840207fc0d681d487030d6c1ac8381066d28ce319850514660fe2524c3c107c1291e2208644948b0cfc1ad4a4388e619d2520c33f0aa128fe3f187029407280c3bb4a3d84c609b44494a3b886e033c08c4a3988d60f9247ac8f5002928de35c8646946b110421b89409467033c00a4a318fb21e7a517c8d7102a0052516c43d033e046a515c6bf09e128a636f877907c9289e1368614944b09b40ff4a23916a1ae44594a21888210ac4a74a1f84da186a50ec68d13f21e3a50dc173026528663fa87c0942f0b4c3484a158b961714509c07106ca1bc43f1875a94230a94154817501fd283e31983e90a5d283624183f6941712041fb47958f2e1e52504c4390c89281e2658a058fce280e3f4879094030f3420c49ff936e1f0a4fec9f90f811eae3ec87aa93f703b415349f98fea1fca4fbc7d90ff127d63ec87d693e71e9c2a049f18a02153a4f7c54113db26c43e949eb82de029c07e49e989421b9c3c0840493cf128426541af835e278614280148cf318b432e865f0cf227841bb49e5880a278e3fc87858fb21e124f0c3330a51277e372873693bb0f3420a49db8c5619c43e589d98fea1f924ebc9b90e69275606783d107ed274e0dc820093a3067403d49cf8f9618aa4e6c18d00f5272e1e0847307bd2726136818d06151ba603880450dde1f8437449c78eae1b6e03886db0df127160c6819b00f5270e23784ca938306c40f849bf8322068403d49a185de09b403d8053134126f618e83e093771cc43f549b98dc61df24dbc7e90fcd26d621c864293670eec27649b18fea1e9a39cc7f50e7126be00180710d9e1f8c37846d380061b4636986d0935b1f243d049ab88f6122c1bb49a98fd21dda4d3c00306ca1b443e8875c934b120434249a386ea125a4d0c1ff040206b40f847318dbe1cc24cfc3bb04de186a36cc0030db61b624cec64f0cdd266e3f389998fd21f524cbc7d5132b1fa439749938dde1f84393499185060a9a4c7c6630cca0dda4c6c1e903fd076e0ed85cb0a81262e1d1846d09a12626230849d0995261e465855b119926164ab855b12b1260e19683f4930326044b0855b12c526062ae855912d525fe464855d1199) (q (ReplayFast.packedGroup 6 0x138410b866b1342085c3358bc917c201d40298baa97c30e6455f8059023a053c5f049a189b213844d0805316660474172814f0599268627083991342097402c8a2d007a03cc03d4bc185662a140a48217033e2f04135825d087a2f2a5f1cb350fa52f8616686670d392f2e277839d096201ec5e4c03d0076046a5e0c66b033e0c2c17282cd02a22d144d08ba5855e23025a2c053012d268e0e1885293430c2c17282ed05de0b3403d814f17491a7e1b689a28933140c29541498566126434f81488f3f07340e98b448d3f19ac1ec84950d3e1e7c0a7815113422e9601e803b02292686359826d14ea0c2c17782eb05da01ec4d080530a022e9408e8347012d29d61cf83990c351e7e359826d06160bac542469f8d662f7c24a819703160654401884b04da01ec5e582ed0bba16a4248898f089a1a7a0a4c4990cd60f6424a82b30d661e7c13682af10820bac0a4830a8f3f1acc22d866b07b212540ca879f0fae1f643f58a890cee164c471826d05ca0c2a3cfc66b07b212540ca86b308b6085c3cf882912422f2453a479f8386164c33b82af0fca1fac3fa87d90f961de43cf863d17c22f04312851107b92f065e0851e97c31acc136830b05ca0bac45c4bc184ee193c57d83db0c55126633583d9042e2f4c5ef845b0566126442b858d0cee1f9c3f587e90fb21f543bc82af10820bac5d88853100625fc1ee831d0a66074c0d782a503d221545d7c55b0c7925fe1e0863d109e156c5e08854893319ac1ec821717a62f7c22d8499037225fc5d782eb0a660c741c4849106ea0dbc332844d0d462f842c686770fd61f643bc828f07c92f864188bc50bce090c12581fa975f25fc0dc8533063a0abc14788cd07ca29962c6877d8efa299433b497f83722ebc33b8bd517c20abc4bf4be1930207a452fc05903f9126622d849914be0bac5d786770fca1f9c3fa87e90f021f5431e898117a21574414892103d201641558a5903fe03c45edc26b00f52f460f482a5055618d407180f50aa2253419c8bcf8782101a5d7c5930b1a258a52fc2af119a25fc464858d0f3b297c3ce449988b61264157866b07b212540ca8bdf17c2203c45d88bf11822044466858d0cee1f943f387eb0fea1fa43ec87810f221f543bc8be30a6a14045e88bdb039a074c00a80cd179e0c7402c811501c603ac077807b118a01f41e08af7080e2e1c2518339067a0d5c3a783a10fc22ebc2684be3930e18f25f0c66b07b212540ca821717a62f7c1758bcd17b618d428282a7007a03b400a8bdd866214ca5e6c66b07b22f7c24a8bdd054e0a9401e80ed035a2f325d7c70d175d2f7e1b4837309212f765ee803d03a627825eec2ab007e2784069802302292f6e33583d9042e2f4c2954bd9804a07e25e7c811119a163433b87e70fd61fa43ec87d50ef20f741e0863d118a261c5e7805908560cfc54a4bd78cee2f5652f87e697a70e342df837509212f460f385e30a9d2f3e1358053022a080455d80ef179b074c00a4499856612644284bcb80f6177430a4bc78a02153224cc66b178e24744138217179229b224ac49906d612525e4c2eb16662f240f2807b01e20634153830b050207dc166814f02292f2615282ab0c6203d4078869d089a12e25e3c45b0d660abc46382eb12b2163433b87e70fd21f545e38bb112a92f1e41388fd178a261431e4bc583d20a944f08bc380a22caa5e0c1e9167d2be657c8670977f0f045a84bbd8a02140c2f64bbb8aee08425dcc1d30a55083610681b6976f09bc3b3c05703fd1d663a587490fc61f843b3875907560d94040845f09952ed61e3849d08052ece32586908d971f8436580028e9b1f443a64bb18aba18f25d7c0c5019206225d6c17d09a12eae08d811d013e04025d4c1e9174f01640ff470f95ee131c2658157074e0c9c0c4874b0fc61c3a5d2c5d90a992e8e2d6868497430ab44694b9f93621f925cec64f173711bc33847638ec60d9235bc6b70c7d2e6623d8458972f0794152416b82d60a9a5cac4690782193c5c9cb7d170d2e462c38676971f01640ca811d1576034c0668014971b1e8428d4b8b80b20d625c4c4fb09fa269a5c3c46907bd2e1619f8b1f0a9a141c1bb4b838c420f7a5c0c3c116ff0f7c5bec77d0f2e1fbc3384b7b8cea2de657583de96ef10a43224b758cde27fc3024b7383c228424c9c257132601c2541c18309a11e8654187a0886310c4321c6c50c851bfe53286fe96e3161c3374b6b8cf62daa33ccb6b0cb624d448885130cf22512380c2b312f51b96372870096df10c43214b6d8de201c25b5c65b16d619044bd4b6b8cb622dc32d89ab16d30acc42e4b6784da26325b2c4f50a7d26ae32d8513128a10dc4d54b6382e604d25b0c1e905492d7e31e8a5516012d7619c85508ebb1d741b24b5b87820f72289c65b0a2628644bd4b59893613225abc42d0c852d3621f86428a27196c45b8513169a254a5aac62d0a552d4e07c82a896a303141f04b4f81ea0a9a5a6c65b126a20e431882af0566234c42e80f514d20a9c174807b0336014c563c42b0235198619585288a2719ec32d851301920b2c43e45138cb619844768911126a2b1c13b85130b5a16cc2dc897712d222642ae8b4b83861cbe14886dd94be1cba289c65b122224d4563851312d21b742ae8977075e1b8e136861c8a270f045a3831d0a260f8236ec65b0cc2) (ReplayFast.packedGroup 6 0x25c0348067145a047404f80de966305145c78a4c8f7b2cc403846f58f7a1bd25c7c66b07b20b1c24a4b8589422eca58fc31d07422bb619c8356957b238447684a111bd1d06243874095670abc15988409557073c1004337862a0cda526c2af110127ce3fa89f293d3135c0d089bf157e1774350498f8c9619c20d7c0ef082d05263eb87d90fd619da0a2c2b3029205140d7498781ea105a3c0c3c107bd114e314828d07bd05ee1cf839b0aa5054615382a501e22aca0a2c3d9028a116c33587d70fbe1f643a387eb0e6e2b9c33886770c96164c488883910ba25a437c805904da2aec10081b903a60a4400a82af015e234c0768114828b085c296885d028a0ed4363845b0c9619c43f287f50fe6212c40188470cd609b430d87410b8611e422884530d1e0b3c18589bf059a091c57682bd00a22aaa0a2c45b0a5a217432586710fce1fa43c887e50fea1fcc3c0884b1006211c31d83d90cd6125442882af0c7a21041368987149a21544c78443028a27a40a84145831603ec174814502f50546136849500f6065c02b83b902a2025a526c26d131a07a402b805113c21364152498f90a2212c401885d108e0f6429a855910a6263c42783c109421a3429d8402931f1254526898f032e062c03d89e985ce27a452c4a4d87060ee4248844f082e105407d834914b201ea4c7c26d092a263c248844f082e03ec55e82e70542293255ec15113d2296404b807a93d3015c028807b13c22e5a4c7c26d06da0e241c6835d0a66185c02881f50bda278417382a4930f116c24d844d0d1a131c24885c307420e3430b47418c3618741c6856b06ed14b61ec852d0e8218f23cfc2df05991d06157866b0df21d0424a8bdf00b209b40ff8abb040200fc5c7842b118a26344a585591292074c00a875981da033408a4741887a1b1c1da84ef073a1134136830b0c3618740bc838d0ad612f44c783768a5b18f402c852c8e1f192c250868d098e15941bd8759064d14b633583d90df214b45168115029e125237cc195033e1252296c45b07b219ac136852d0402125421e811d013e1a7e01580de8a5b00f407183c1055e09b455d82010a5a263445e88d3171e192c21e8671118e27a43f2452d81c60f04157869f0c9619c43f287f50f022bdc29684068d3f00f448888d312e203b42ac801503a625a2296c3c10c96128433887e50fd61fd43ec87cb0ef20f7c057828d023a18ac21e853912ad06be0a482b308b60f6433581af10ae25dc32586710fca1f9c3f587f50fd21f643c087cb0faa1de4296896b0c7a016434f894d07820f7c057828d019218ac43b8539032a101c07181148d3f016415788cd08561a7c07a8abd09291a7e15788cd01ea0164516452d906224a415788cd03d22f4402c82e705d22f6c0ff437f859e170c34741af88b6163433b87eb0fb21de43f887470e4a1f9c3f487d50f221f943fa87f30f020524159821707b219ac34f849517be2f4c37c81af078218f41ef83dd17620abc05780cb051e0c74296870f11a6217402c837e8e1f192c250868d0bea131a1bfc30d026e07a40ff825104420dfc38784a1126a20e44b4819514b209ac5e2811502ea01ea296c851104e06544aa88c700b21404296879f022906be22d82b30cd60f6434f8149092a1be43a08bdf00b2261c4a9891910462b6c325819503d2296459781ff03fa252413581d3035e2f3403d81750551261e215833f179212444c2c44f089a10523a0c58d0cee1f9c3f487d5055e213c4208bb103d22cfc42946f98b1a19dc3f387e90faa1be431e87410ab621523a0c1950b1a19dc3f387e90faa18f4157855b130e252c07a842b00b2046a37cc58d0cee1fac3ec87790fce1fa43ea87e50fea1e041e0863d07be26142ad80af10aa25c40ca84a100b2045407184048d3f0524159869f097e116c2c686770fce1fa43e187e50fea1fcc42e88011092192c3a0884f0df22c7c42a46f98b92156c346868f0bfa17fc0b2808304a601c437c87450f1a1dac253836107512c7e212884b108e0cfc58f8bc9170a0ddc2b9855103d22a125e4c38907060d4a3a0c58d0cee1f9c3f487d50c961f943fa87f30f020f0431e8bb1055e156c429884110aa14040f4854f0aa2170c19c868f080e0b3c07182aa8d3f116c2c686770fd61f643bc814907b2067c21e87410d3e0f041ef80af1783016408e469f8b1a067c21e8bab148a085c33589530c96016408e811b013e2f0434f80df005a00ac1ae83a109be0e0c1db85bf059a0b84185825116ea157429989489783016421e819f029e04723a0c43d1756263c3a04bab80b2295a522c03d007628b24c7c059145a03d415788bc8e83116c2c686770fce1fa43e187e50fea1fcc0a482af00b228b407a819f087a04742c6866b11a6203c45f864b131e1a3434781650e8217fc3008987074229123a0c21704aa094c038814f0dea0b343de82b70e820b724c7c5c30b92232c19f8b8507120d6226cc2e905ce01ea269c03f0082154a243c315062e0d4a0a4c1490566085c33584d90d6a134c423880310960bac5d5869d0cce263c24382cc9757135c258830b14a709ac52944d3833e0bac599830b04da09742ba84d509a62f2a2bac6a10d3a0e7c3188575054a07a42f34a8d80a601344f089a1054e0a940768a8c93430bdc17c807a89b3052435a814905662f0454284d509b2))) (q (q (ReplayFast.packedGroup 6 0x1c4c0d540858df60212038c6f700e11bbe37780708daf1bcc03840038dae000a431c6950ad6181c2f4480594e229f23a0ca750e811fce1c88b36828b0e5c0a246e9863628ca1c0ca71070100ce01986e88fcf067c4e747d7879e2e623e5c43716151de63528b208eef1564580476185022b420eec03703b9077e01b81de87970c441e544ff862613fa1d5c39107550c9e18683268ba70e5c2e944a7872a129a192c30d064901160198044808f00cc023433d80720cf219dc03906750ea61c883a881d300d40744737873e2ef238bc2f3133d1c3e1ce8b28877b0e641de40ff807a03fa080c03d020103f601e80fc8bdb09144e045e7873e179a0f8c03f03e112ee1ce84ba8bcb0e7c2f245e9873e17a22f5c39f0bd5143618d850c897b0e7425e44b9873a12e21a0c3170681145e1cf85ec88a7091c5dd4365807a27aa0d3c001058e0afc0d34229876e01ea0e4c2eb0d660c2a0dac5c915e5069e15981a708e603241b287050c7a07244218a890fe21fac3a387d90e6e1de456e83df07ca06e428b831d10a625fc0da885683930d940e482eb06161acc11441c988a6192c0e4867084531c1431e83650452235c46d88e7151a157410081d111c51c163eb87d50fb21fa43f587770ac72e0c3384453845223b21b2c2af156622e4114ca8903931fc43f587470fb21cdc3bc805908a5069e15982af10c620ec43082770c9e069c54487e50fce1fac3fa87e90fb21f2c3f987910faa1de40e4887d0c7a0d9405780cb045221dc597856303a221ca114c86b10d2219443385ef045221c4382870f10de03d41538115009a2782387c3c10c560f74288870e8e0b21ac16784d9167a014c382886e86cb2a243f387e90faa18f43f587d90ef21fc43a3873715ba0f940dc8517063a158c43985330b5621da0e4c86b10ce0bac546830b0d6621dc5d7887503d207e415281cf13c1069e327827710d621a4432880510ce085c234846308e221c4526887d045221dc597887303a2221c0e4886f0782158c3e987f50f9618ac0d380cb01762e241b241a78fbe1d1c39b864f04ee069c56e4563975e0d9643a81e903f5069e1e087d30fae1f543fa87d90fd21f2c3f587770c562bf40d385630e2e0d943c587608393109c07a811b022e2d0415341a787822924315801f034e0722443c86b09b2014c100452d910e18f2114ca4d0d8e0c2c17484d904520eec1ba852c949b0bac4e9c6b50615114e22989d3052127de19f8b8a8deb1bd403849cf8d8e2b124cfc6670d450d9623183648f7b1ef416e45158a2a2d42367c6cf0005266602581f889d310f4274436588e20d92443c5c90fae27dc347480780a60b8a3ddc5c30a811cfe3a3873e8e7b1fd439e4091812229723cfc7e713322eba3adc6270a351c8607c82a68e0b03d408a46f181ea2b1a368c7f5139d14b627884ed084e12f2271c26500f5125600186d10e0905161b285d30eb61f8c3dd406993f21f4a000c14500d20acc000883c8613013408d4001828a293403480010cd60b341408145149a01a41848495111220241358150892f1f5c3258af8892b2224404844984d61362184c0010cd60f6424a88891012116c18486b50d8e137c27184db1132192c33887e70fd61fa43ec87d50ef2267c01384d902a20a04166402780a62d1408e838f004e01aa184c00107b219ac37886f90f3e0c2a000c6f1092e14b4184845b026e00044448809110a09ac12e844900f6033406980f114cd14b629686f08e07126c20a452d892e0f6433586f9029e14b426d8bc08a5b125c22d866b0582220c54487e70fd21f544448809110a18ec29688930d922ebc546898d112114b6359852c892f125c378c2b31079125e22d813700020f6433586f90616053c4428809111219ac1ec86f9089309ac12e807b01e2045402681f713c20a8a000c8891012221c40382cf05d60b7c26c8899110601f4325827715121f943fa873d0fe62bc415d868f1766159c11b815f089201c437887e30e061c840948001041501a652682c704c601a2243c0fb054d1146318869c84b71144226869c80d301a412d866b07b2125c24a84870d0e0afc5c782b30fce1fc43f5883b1006210c3f487470fb2032413b87d50e6e1de414881b917a60c2c4df8bdb83ca07ea5e9c66b07b2125422d86c7133d121e034825b0cd60f6424a848716d21ad418584d7145b15d434e81e513d318c4152448780d2096c33583d9092e1254363830b09ae2da44f4869d007a18c4153425b85be0bac167866b07b2125c24a845b171e1f943f387eb0fea1fa43ec87f30faa1de45b4864b0d1e170c12d8487133f18f4159883b10ae03242ae83df12fe214a243c6c7133d096e26c82b3100501a633583d9092e125437c80690616137c26d83d917a601642438a2d06ba0804017825a97a7014c5a2811b023a019c07680de80d30f6433586f917a6125c03484d897a7003401e80050076037c08a40698cd60f6403484948453014c17382eb0d8e0eec4c68b450bda08a430c4bd18bba18625e6c1cf03f1106e07a841a97972f5433641b58b5614ca0d9c1b5036618e2598c05302291c3603881890dde1f843864a4d828a2cc45598a4d0cd60f6421e86f904c6016408e8a2d013e0b1c55580de978b0e741cc84ee9337266c3384b8f88b62a244c788ec892f0d9c1b7849680d310f437c83b700aa) (ReplayFast.packedGroup 6 0x311e012802f03f9310635788ed0d8a23845238843143223ac62086c311ce0ffc55e8c49188e2864475864b17662fc416785c30b920a9447286350a9d312e0e881fa9893286447586af11da192c36288e10d86239c6208a47108607a447285c917e2311e3fb87fd13521e1c3ca810515022372622c1831385310e4db867698832ddc46f4c3f95822bf25cfcb9f15f930f60718bce940b19b450284c69877155c2e48b64836b155c0da4c3988b619c24f1cbf113c6102261bc355063a146261ac4690ced114622882a69867106420a8177013e03f2618c389066d280e50184ca93cb0a9415482cf01c627943494c2f88520d02616c11d1857027c0804c238ca2308a614c3c1080527062be89c0984f0f341fa4c258b92221c349865110cd308e3298a129843141c31c4c1f88f60fda60ec6530d19306e1978b0c8e470e9c3914c1984a2180a60bc6250a3d090e30e861304861cda60ac33908111eee3dd869a81c318845f840dd81ba001c0704c1387820f7c2018c1193521e0a607c335005614ca605c8db08f6302a606c5010aa1302e245884693ff10dc1fc46738ce627fc3004c099172193c4684c07857a0b040994c05817e11cc5bc8a8a98070f041e285430d9e1d4419d41b1848a06c41084ab785022ada58dc33b0ea61d724e3c9c7067502a60548100845313ac27884b1045107be26c82a5054e07bc58d43c9878e0f244d34c0185060a1418a4bff864a1d2c3754bfd865a14bc31983f897f71a344fe85fc97f3178434d4bf795fa2fd64ff85fe97e726b43f6866e97e312843464bef8cde27fc2fe4911966a27e420189110d1928a605f847314522a2a5f6c5190c4a0f7250eca1d098d2fae1e084690cda1f943f587ef166a2ba43ca83df020a031445b4be9911e0b1c4384be788d228a43364be5874e061c55c4a158c0a17fc1d383a31429041623483c109422e1c202810509952f86357864097bf04940ad4a2994521faa5e9c5c30d19058e1e283e082af055c0b184ca977b09fc27c876e9777175c331869897331d7427c86d2971f09a40d34b898a1207b42a74b4185a61a3a59bc5c70d1d2ca61c88395098d2c86188830d07b92c2e280852a9603171429f49b3859e1364348849b136527864cf89e10b121e2257dc2eb054d2be64988013001600443e64adf863a14c2568c5a70d0916e62d785b9158f24a4009800b00220052562c8b10b4e22b254ac2db05b22db2549c18509a12a3622e84ca94fb1aa435f895e94e30e441cb860286fb0df41bd83e494cf0c6418d8638825b1d8c36686d90e9209fc096832688cb0e8c23384c688971afc35e8958888f0f0c0928465088e112a253c447094d297635488b6888f0f0c22383de82b70f0c22e849f089505660ac815b0d2129261cb83950d1928ce18883130da11bb632a84a50dd927ae32a82d50b9a1a3a4f0c99f0a420c7c3c449cf82860f9402d831d006127062c4875c935f1724346499f8afa13dc28d497f878611741ef46ed85ae1a4210ec9fd0bfd018e110821d00c6082436686ec92230ce42e1854c921f16cc2d08863914a218a486c56b0bcd24264608013001600443dc4905935223f2480ca510bfd23f605f846b07bd23e6055863891eb195456b48f3868a14a2478c655110d235e34689e3080522f612185e691431e5426848878b921a3a442c6d70ea60cf2423c00b108d05c60b8817908b120c6005883090cf127c2528a128de7081c27e86f290cb0f141ef48638026004400587b68e470e8c509420b8ace000e00187230415211e0098011145d20c600980110f8d20a610289ae904705bc05381008ec3033c07680eb022a1d84029807a903b140c31c481b85020bcc549481780aa0ee404b48098096025a402c4f70da10a2624f84a10ec61b5437d86d9025b13e436840eb85120f44075812d01591fd608e8115084604023f4c31507f51f8e54a88048fc3193c57d4015906200523e7c8270f9d1f3641b87cc8f93200c3e447c7906a1f1a3dcc8110f711ede40687b68fb3208447a47b590461ed23d9c82d0f651eb641487ac8f3320e43cc479790121e5a3ebc65f0fad0dde40e83768e8b206c3a2431780820c5a3e8c24d10c517b601f85ec86830e6c1a0478b903a1e2a19ec39306790cee1c9833a867b0c3c19e433b861e0cea1bbc81706ed004e00983768017002c1bb401180220dda00ac90900291f3e47e80148f9b243c00a47c9908e00523e3c90d00291ee645e80148f6f228400a47b591f200523d9c90500291eb648080148f33244400a4797910a00523c5c8f300291d16478801486e70dcc00a4317862e005218cc31900290da61b48014862b0c5400a431b86360052395c7450e551c463a2871080e31e2c03840038f16000a383c78b0e0d1d563c5875487971f441e5473b8fa21cea38ec7d10e391d4e3e887528def1f8c37b47898fc62b7a367c7e30d9d1d3e3f187b88e971f8c3a546ef8fc21bba38cc7e10e311d1e3f0874e83571d1c0d547258e8e1c92315c7d90c551dbe3f4876e810b1e5c04247878f2e1e1a38ac7c90e291dce3e487c68ee31f243d6476d8fea1db2225c7f508951bce3fa86f28c571f3c315476f8f9a18aa2b4c7b50ad11db63d985688e2b1edc2b444ff8f3213fa225c78908950f2e3b783ca8e271dcc1e546fb8ee20f2a37bc76d079506ae38a81aa8de7)) (q (ReplayFast.packedGroup 6 0x323a5cdc251040201440fd803f173219043578935116e0ab446981e103ca13643cc807b050a2e6a647cb9b00f532361cf839d0d31322e03d8abf061605b434e46ff8dfe0432644c8cd055a22c2643c56b0a2d32162378183140d320e2e487e51362304a070c4a10b92304c3d787ab0f0e1fe40708404990309f4169829a98ff161c5cfc5c9173e304e27a85570a81190e32186c307792e6e07b82a69733015c100476d8e4617dc3b64b7982de03fa505c41f14151d6e3ad829095df009419b4ae7852218a45bc8ae691e71cd439889b90fd6158a3e8c5010aa2153c3e888f28c1b0a0c18b440f8aa2154c3068aee811b07ec04681fc84cb0104154840f069628440fe81ff000e003c13281d4965716343f044e383d218ec320864516ee138c2698b99054a18d413982830502154418b8c4106720d2c2208a81159607f40ff81b9039e183435c86af16562e6c437883b10e221b442f887d10f61284062846918252e6e5cd8c7f116e21fc45688a7144620fc45888a90caa162c5f54c7f98720a4439a873113721fac5ce894312a211ac3c04c39819202f44264b9b90a2223c4ae89551156256405e858b0fc12e6632284d30c8207a41268b990aa20d2c18081fe973319040f4854915de2af430681fe89a707a42a784d30c6a110450844e38c8a07a40bd8007001a003c14282a9054a05d45cc85530a9e0d2c28081fd03fe075412084e2973307a432086c301552e363258b1388de281a34ac64b173502ae14282a5049a1a5415480ab15de2c4c2f44b53850a2d4a577c6350a0e0a9434a85e895db14040e981cd062e154255ec03b03d205ec2a985510c5a18d428482a9054a299c0ba824d009601ea500c92d0b4216cc41849b3925a16b42ce883088db004c23648d58022002c06d446d8022002c1bb828b14cd11865c1866c87c30f84151c6250a31016e5008843171a23ac4d988e100b611ac46e845b188223a415788b9054618f43ef87d513be293c230846d0522189c28d851d157a0c742bd8b8d11d6162c47386bd0d0a18bc409c43707e911b65c688eb03862af2230c9b311c211ac46e846d08c2116c5c688eb188223a440988d511b202bc05b80c7051e2bb447386bd15de2d9e27b8b9885473104474855905462392577c63d0faa293c28d851d0af60c74342862f07f52bb662088e91026235446c855d0c7a1f54527899f0eba1b4c27c851b0b162af616488829403310415988e8939b09ac12e84d900f6205607882aa854707a446d881500b210dc52c81ff04d6273415149c581da28ea24ac0f5084628020a0c05903f1016e62088e9055e0acc45c884300b615642ae88e511ce01645b3405b988223a415788b90566210c46d88150c7a1f4c3ef87dd166a27e44ef870b0f2a050402d80f514d226441538285145e01344e286f080b7310447489b311c218f43e98b3513f21f7c4ef870b0fba1e540a08b8d11d6016c0be84cb09362af4354865b0d39016e62088e9055e22e415988430c7a1f4c59a89f90fbe277c38587d50fba1e540a08a4f11b6205402d849504da098c12e88e7110601ec2c581c301e2146c02c8627022a237e0578290892b237c62088e91366238415988430c7a1f743ca87d5149e1f4c59a8b8d11d60c2c16486a90d7a220c55e88e70386131c2c5851b0a420e84312831d00b22bb4201405b91be310447489b311c20acc421863d0fa62cd44fc87df13be1c2c3ea87dd0f2a05045278725171a23ac1358b330d521af416488ed157a239c44184c70b16070c1d0851b168a187c02d8bf10bee08820a0c9b311c2310447482af11720acc42188db102a204c46a82cf09b20bac135819b00a623b437888df157a2b5c2658aef098e1884329817f074210145a280e300b604540578291028206fc0e3809d092a04aa5c6c9b311c211bc5c68c7f04da30e263fc9b311c22e342378c7f1873239c2c386770fd627d461c4c7f988223a44d988e1171a11bc31e87d50fba26dc3ca86710c92192c47686b3055e22e40e482eb02fa1a7424d89c29873310431e88e8971b310447485590aba23944738b8d0566210a5c6c26d188223a402c898d055e22e24d9cc4111d20abc15988b91086067c63f88eb087a0a8c4d98559175223924d9c19f087a0a8c4d94a4d971a2a3a4d9ca4d11da192c62088e911b62054597863d11ce1f4c3ea86c713f226dc1858c39136531fe62088e90566210c15788b9026e10f435f819f11b62054151830b09b2014c08e811b0542027c0fc802b01be12041db84f08547236c40a826b04ba136403d80f118ea264408b804d03ee28bc05182a298fb175c53b4c7b8d9631e63a4832498ef178c176869a98eb03c408d4235823a05a408c4231846a08c42a04c7380b20802638c05906b531be0df86d298d7065c6354c6d8baa141c2a74c6b831601ea630c05706ad310662088b918c20ab444e421d8aae0872634c58715f9319e3d08afc950f26dc4d48469150e2e1a632c7f7149e1462061c0b501861b3a10ec8870b920872631c9f917e13186523884298bf2cd45e74c598c9a2ed462c867098bb140428281f098b705dc0804c59936e1e0a62bc4a3093a284a620cc410c8111460b4816d08a131562c6867698a70c741fd4c51865a14ca627c5cd0b8e284a5c9c3c108d22e4a626c3c1018a2e1a503ca070ce13126010802b03f9) (ReplayFast.packedGroup 6 0x2ce442b868b15022134132864b0caa216c620828116ee213c21a8855058a138a132c85710a61b2c42a81e915022134425880316ee19043228abd109e12841e087d10b86153c26985530c6a099415482a501ee090403d47d193ca235c31a8b5c8d972a0442684f50b922ddc42783c117e210d43fb82730edd1a2e4208be110ba2ddc32086b910b62a04661884d0fca32ca266c68b099909ee3208ca70d9621046678be110ba2a044268ccd16ee213c1e086450c8212843e881e910aa17245f887f7136e09ea667c63505060a143e48b1d86622c723e8c9e5054a17243e88854999b192c56146cb8d962ddc136826310ae20f45618be110ba163457e8cc30fc91b2e5f0885d1502213466687e504f732cc5614279864e1d2436684fb0c5609ec13c86ca999b2ddc540884d19822f8442e884f09422cd44fc8cc315ee21040718a1910b62ecc16782a713220a143e44cc3909e2f8442e8a811432213442d864b194533060288cb783a60802654c38507790d2e1a581f70aa1326e234828f0cee2bac5c34c919596214210ec64b0b0e0872644c9471272330443883c10215319e2e4877d8aae1df2084c4a1021130fe16988f496fb0dd42494a05943223423bec58717ed1d0e2e18600871702fc239877d07bd042e05f847316fd04261e0838b021604246448b86871711a41c5470796ee288a1c5c4cb0f1e1e4459a89a915ee041c3c0433787160cda21ac3c1094203842e481d713c904ae21a8641195204ac50245f393721fac230412b8be609445be8785150206e43628cc30c9632442e48ccd0256031416e893b16ee074449b888b17e2163461f42dd8b0e319c657412b999a17243258a81037204ac56e872d0e6227e43f58bf1151211a45bb8936825706e465b8ccd15020a4c6208281054e038c09582c110da326c5bb886e82571724325818308de19c43f287f113f2277c38588870d1a0a4409f823302ca127c13d812b05ba1c1c3a14ccd8c962a040dc8939018a33343f08c41058221c423986710fd62ba45bb8781128d33362c68587111e07444aa4cb78c960b3c16f8887188232dc3ff4c9184a2330c36285ef1976324455e895699772a0455e893c992306e40628469192232ec620828105be0a940f48cc596ee252a661c6c50d5e17bc540894512be330c55e8970998711a46618c4d16ee254a661c1b90ef62ba44d687eb195e25a40e88c5511311e163c286b90d5e25f2617c623052103862e48c1301c21eac07187f9054e0b3c5814abd8c8a07a40ff834b0aa602ac55e47859502330c65c86b90d8a24c4660878512de07a40ff802300ae13641528283050a1f323c2c0c5197206e46178785059e0b7c6208277198a23c2617c5c90a6a0a0c14282810c8a2ddc3e68c41185e2544017805103a6073c32a83570942259c44b83a10aae162c5fd47858b9206e415282a703ae06b43c287cd03a6073c4b388971826162c3d48a4f19551e1607180f912a212841e08af70f061e144d487f911fa2fc443d8655058231025becca116fa332e36186b912e92df62f986c51502325464e84690c9606e45be8469018a2e1c664c629198f23cc1484cc595b21ffa64dc4a1189a32266088af694471b0c4a645f38be61b0c45845f38c76288c2f986af116d17ce54088a70d8a22ac23485f30bef2ddc4544435995219043578ba10d8632243628cbd0c76326c5118645086a10a465f85f71931326e65486410d5e2e843618c890d8a1ae415688d10c8a10d42148c9b19312e865d088b68c870d641a980570c85330e35c894299831ae44ae4cbf91860ab44534cbd91560ab44634cbb91e62b7265cc03b007e07fa65bc9df15b932d63258c8589423212659c469131d2416482878299630bb42ee869a995332a45f0885c995f161c6554a95952a2db42528690995b19b43f58a310a3e0f6c4ed4cab89ea155c28d4ca98c8232a435c885a99532a0442686410c8a10ec2148851109e11a42f98ca78d86215a652c45b02fa132a651c4a1166a27e457b829915ad2e6e2bd861c940b281432045f38c9612842f94a0597362ce442b8b77109e191421a843b109a214435786b910ba216c2fbc64b094211a42f9cca317e217dc2f98a0499471fdc3fe89b70f2a19b42fd84c69907161c3258c8299431abc3618976973709441008b9b00a207ec5cc8c9f0c81318e6318774993f00fc361892911620ab446681e103ca323c00a4c9d8d86256264ac6c3127d2e6e5cd8251040201440fd8b99192a286464b4c95992a190264bc03f126222d415688d103c207943e68c8f850a323a64ac6c50d0e2a04128820100a207ec5cc864b192e325431a864516ee0d442978beb193a1ed41428c98993b326c14287d919221f3a5f5c8a7115622a4456858717d5325e3258687150207840f18b771932326c45388ab115e11a45f584a10b92325a64dc2ad118632444634c99918a0ab44544c958d8a17bc5408051007e32543db83170fb21f3c18a836919220ef43da842906a5325632586c50d0e2a0459e8c95114e22ac2348b77115212845f585f3192f17ec50e4c95855a230c4638c9119272ddc4624c83990619b2648c64b0d0e31345f587750be6318a59ec6c5150200fc0f281e9191e247449288a5122a32441538b77059e2cf448c4c918b92192c07c891917e21fdc32289a9086a313448a4c8f89b2)))) (q (q (ReplayFast.packedGroup 6 0x23403887b704d60974647408d8212073404684d8834b229440681e90a022cfc2a7826500e209ac12e85e9191e15ac576852a80e3229466081a504f5007e22488a51016227c451855d003e18f445387db0ee617fc1288071115e07a413d838b0506069614287b680e3157431e87db0ee617f41d383a30bfe1f5452787d313f226c459a829309ea304c29f87770462075c0d28c2503ba0b3c38f82ab0eaa01c4071833b094a2bda366c63503d209ea224c8a5101a172456088af0c6a07a4224401f8aba18f43ed87730faa293c3e989f907b2227c45185fd07462af4346861f0ca2194c28d85190d9a007c63c4abd8986130455e4ac18b86172458488ae88930a94224827a957b157431e87d30fba26c43ca84cb09361284454842113ba0ce419f8c3b115d29462c582530bfd288e1968b0e9423036406887b6940b27d45d749e58b0e162c41bc837116926f63d587f911e125f62798625137a14ba488c637053e1072482c635090d235e2c5882114a22b8a43dc5f7142121be17f82a6890f1364243807a85e30a040f282f1054920de164887e904f040c02148218386162c655480384d6012c10047d18206010c3d7c7af055a0acc46747af91660ac444d47a7958223c2132c00f04c91e16325868e8efb0f5407c841c8ebf075c640473b855205d415247078c961a322b4c5c5041215a2370c36d16f91b2e2c581c30dc232aa345c03d007e0aaa321c6750fd62ba45188bec8bf3070c14845f7807a00fc15444e383ca0bdc15244358b0e13d42a187a90f5e26dc3c3866f0c42101a214c58717e632ba1c5c1fb004607fa132c28316e50426141875e81570f4404f83fa8087286402180ab17c22b2c4af40ab8c8a02ac540810904ca010c2148be1128a254c4be8641189a2ba43c987eb0eea26c41e08469018a32845448c4105020b0416f82a510fa138c0eb8183071625c45c98ab90c3e17c42fc8540881f1e9c2ff410980862f8445b40ab808609945f08ba0808702ac021864b081d02ae021864b04ca0ab40848a81086a02ac56584d39432257221aca1912850426021864b140902ae13280430c9619546208b770c420a0416f8a19054e254407182c109422bdc482887a808709940558043086a0ab464982ad150232fc0848a04886b099402180ab16ee326421a8a81114d10d6084840f943222d2162c05106620d5a15ac57b0a5104ae6648b7e8087190405582650256010c26982b514321b0c21a840f0d86286434582c503f5103e50c86c3086a32e423481090ce2103c3f58ae90bee03141a583e503720c740fd8b9903c2327c59e87b5062e0da42148642886b0144660820103fe06e40f482c508d219c43f58a31069622c44578caf11590b1645a878512e90ad63618a1904c6097418082b504ba09ac50c84bf058a042420782a5054e00fc0f081f7086a03e448c8c8e886b0c5c1b48315077a0d5a207c283050a2ddc3da42c5906e24c464b8c8f054a0a0c3e642b59502001402882b5116a25d444b8277018a2ddc4a883c1058a0a940f481f3086a0d04198853306ae14bc2b683850b7d0b162508635058a0a4439689f912222fc42e4896e858b18d40dc81c31686259a15ac63b02121c1c23486710fde1e5459487e513f226c4084805105262f9420785c90dda27ac15a8277018a0b145bf81b90c4a07f40eb85470072271a15ac80b056a1cec36b440f80a2005c36588af115207a419f840e8d9711a433887ef0f2a2f9459487eb15d22c843f289f904ee03141628b7f03720f140fe86ed13d607a441588910dae06ec36944d394322a044a18c950d960a0c1428b770c8a1f6449b877d04c6222c2c68afd0fca27e45f885c30b92134c49e477d9502325450c89430d8632ec66085c90efa24ea365ca191502325448a882112861b0c36582cf0602136465d8b99043a221c49d87f703a226dc445858d15f91b2e50c8a8112860a940f4893d0b922ddc49b86cb17e21fdc4db8afd0b1a0b1c445404398822ddc02140e184d62e62021c28105be0a9c07182a503d200fc0eb86410d86286454080ab04ca04ac1a0830505820afc365804301c23304345404388d2042433888a91446252c446886f0fe203142e4858d03061b945f38673021a0c741d0804306ad1b2e4a18937190a21b2345c6c3143222d44ba8c970f0a2e6228ac0a716f110d621a8943127e24ec10e893c886b14544ba895112ce10d44b74515897e1a1c34580c50a291a2e5f588b081c325d44a8896701c225ba28acb93129a252410e894a869709dc162c0c508d2331a13dccb9054a07fc13cc05709b102ae13d8a8104ca09e456588ab12ae138c1608a191882257432280ab193a1902055ca81127210a44a383c103d217bc16289550c82140455e854f069602ac57681fc858b09dc062858715fa1f843f287eb0da22ba428a427b84ca2b2c65e427984ca04ac56588ab1272209c47d891d1236209450c895d04f625545bb8b390c82251c4ac83c119120b046208279111e098c62581d1198207940f08b99191e1f3a13cc0c516fe118c238858d15fa1f843f581c115d209e45a8427b9432257427a8c67018a32743238429128e0f0413d862b0da21fac3ba878108e62a3c5f4427b928e0f0413b8c4102160b04438421d8b92161c2ab821d0bfe0b3c3e082a51362075c609426599222f8442e827b10a6) (q (ReplayFast.packedGroup 6 0xd9e1b8836f06ce1f141ce839f0eca0b943514b3f8b1a19ba2dcc39b073a16e2587c185099d2c262508af688370e6c1ce841a96030e741cf865b0d450c86190886694eb18844d7492988b6263a360c3d106311aae21f826682f70e7c1cc817b125209b430b461187360e7420f89dc8b7303d420e459f873a0e7c5bc4267833e2f120bdc92906de18442dc859f04ce05ec4968a750d821aac48e893516121bbc580417b925218441b785b90b3e2cfc2d589210af62df40bd892504ce07ec0dc877714621fac5874b7d82f624942ac8b7c967f24a4308826707320e7c59f861a96fb2cb4324864b191a24d25bcc2eb0d412cfe45289290c2216ac4908b3f055e23040f48aa712492cfe3ea89b7125218441b785b90b3e15ec587c6b3161d18464948b79125a2cfc1b883670d7a1704452861107360e64159884b00b20d5c29382b318e6212a59fcb3f12512de649486c3167d2dce1cd839f178d2d7e4528b5d8566212a5a9c32d06a52d462ac8b5e9687298428d4b3f84da29d259ec19909d91b7e36f87eb15f92c6e0f4817a961f2bf449a4b0996ee2462580ca81122924062c588210aae240257cc7330e6226b43f58b3a8e0726c44fc8c3b135e0ce43814af5818a2162106c1e304192b664b289730b0e25e252aca550eed02d605a8864958318c446f4abd8c360e1430a4aa78ab218f252bc469179529462348a14948309dc2fc4a338d2208f43464a158b26070c37ec64f15ba26ec33a46f58b3a24220d7c3d5035d03a637a86fd01d10a1e2398b80841b0a1c28481cb0419167e2d8859f15f119a633485710579278e23d8684851328cc14444358aae10d23b0c31113c500360068760811b0c3c0464a0b879a282a3b2c6670cc619943e246ef88d2192c33887e513f22fc459a83c10942100c3f58ae907ba1fbc3ca8ad7047a2bdc0b08397006a132c26380810dae1d4c19e837b0dde1d942e483aa85130e54144412d861a04b2127c391049d27965388a1493c7189460149c7991a322a4ccc397189d1c8e1c887228cb30e5462b4229978a08a2223c659088d219e1ca88668fc7295c3f1408d872a0232482c00d191d11461868c7a87930c441e442f985f21142474c65917bd1bce13f86f291bf1acc658415b8ca6056a450c5010cc1211e3628c9c9063169c55345b98b4a16e23e2c8db108d1f06496883081d7033c075434180820d023becc4111d11db61e183c50db21d5c3b1833b16011b3632c86d08bf708d408045eb865a0fe22f2c3a1114109ee03a80530202046a132c3c108e62dea127c5fb0ed9080e4a083cd129d01c615e816f180d0096040807f0c01007e3e88827003e0acc0388965004a23a416f82810406042415382f101f21f1c0e9821284071f44413801f05660094474807112ca20d425f85ef0d0e253c250827b12da0d042e482030fee1c1c16189788407253c16f89a9049e09940e681d30f8e1794135805706ae024c18582c30d910096413801f05661f440388965106a12fc2f781030caa080c012894f04f625b41a085c9135e1fdc3fe89a90f2a093c0e681d30f8e09942f5805706b20d5c22183a107a22874267845b03060fec06888788bd70acc0e981cd0bd5099618e832d177e2502127c8350206038412782650bd71f1c2f2c835125a136411181e5191d093e19882c5195214ca111cbc3054a047e14287c6804b080c32a8827003e0acc3e8807112ca1b344b68025135e07940f087ff13be1cfc08f8213925a20d40708c8f090e1f1c31a8b42823f09dc0dc81d30f8e0a1407c83d5054e0b3c15d811f11be02b2101c01f04ee209c15987d100e2259424d84a1129e1b344b6802503c2080c0dc81d30f8e0a1407c83d5054e105c167842111e225043ff80c515b1080e41387d1003e0acc03889650942253c366802503ca126c496883501c2121c31a863712220a7c20b83450a5d00964b68277056e17bc3438025050604240e68505059e06dc47882030ffe1cfc578402596a624b441a87c703a6084c26c82ab01f60a9403d86350bca0092109c26b133100960e9825d05ce093c0fc80250a6215c411182128bcb074c2f585e504ba15ac0fc80250a611b364968835034917a606c87c68983070c44a444985be1122038c2b300e209ec4b685c90aae13043cd8821112a1e3c16382c910f231144bc44c1936227e457a868d0d26195416788e908930a04152427b925a20d40f481a5129e09ec26c805704d607fa13dc2ab054a038c31a82810aa2153c47483390b8619544f141a583d20692038c92d106a24ac41984a1094a253c13d844900e22254260896d034b0cfc0d2855104d6097448244c18b92155c41088d70f3628c41d389b10f8a30ec52889c68893075c0f4896d0b92155c60987a91362293c4db87c1104217f444a84c10cee0b244bc427b8b0e162c13cc97904630b2444a407184c624b441a8b5300e21f1c0288bcc80e3042413c82e2803f209c3e8801f00e2279445641a583d21b34520408d8942127c58d4071916615ec22485ef0d0e040c0d288af0ab601c45d781d703c21f4c4d889f90a821514279861f06722fc434688a909361df45dc87b6803f1124459880b113e228c2f786870206007c45681a5115e156c5d787d30fb626c44fc877300e217f42ff81d707460e9c2a0861f09f61a34347823310cd01c65e188a5101a) (ReplayFast.packedGroup 6 0xf8e242868485470a8c1f140f381e6046a64ac6550a59212e02c81e903fe153c5c4863506360a94624824110952f9e0668be6909710f44258c93822e04740788b3c992318f44b2430f861e0c4c29f452d8ab614b23d0ca8f0b261e843bb40e98086256a01ac03501d1323e2d5861c991b0f5407c8416982f305c336476b808621621d5c6db10ce1dac1d54c8b847215021e5c3cb0da12e7e2c381d7173d32262ce8b728f1b1b643c64c858ca6127c3484c7b81ae1ba263cc47310e1307e1e78c1e98d704640718c80982f1fac5188ae9182e0f725b2c55916c9275e4eb83e482c702ec0b149018b9224022e9c1d30ba51efe0e781cb0f71174e0e687b8828b1c8c2e981450f7e0e9436d4c218b9231aa432c0bb10c90e061c0802f06b1294e23d8a5287370e6c19e407f80fe3082635c9b113f2150430f89ae94eb29d42024c578c7a01a44d74aed9476035c18b49d193a218f254cc1e915da2a62627c059189b0cb41ac4439906a25941ac8aa90871312e06b87c693db27b42a14c4187720d6a614c1610809308604184ce951b127c5464c0d97aa19c25fbc0d317ed300e367871b03b92fde06687ce97eb19c45f9c55917a927463ca87dc8fd30c643f4419380a6064c08a48f78c7a1564456468b8d1627441554311861e0c4447b84a108052cf601d8b3c97d716b4431439d88d60e725f4c7d30c792f9e06987b68e3f1d5438f4be5894230a2442c39311092f7e06680d30f992ad632e8c208047008c017835690f7003c43d460d81ea108c24a80591476046406b860d156a1eca5e1cb33177f2efc34e4a0b83d22f0c5054bcd89162dce005801316e52c3619a8b0c978f0b043be4bc583d224125dfc4b700f509c6138861c977307a448281fe975702bc08a4ba583d20aaa5d0c19b031a01ea5c0c0f5156d2df602a811c96f3074c0e687c68b6b07442da4b7380221f225afc117023a03cc59e4b5d81a603343e3461390d6263204ac613012a18522fbc5f7114a0542554c1e115510126024811c967b015403d4b1b97ea19ba154c33d0e8e1d22048c04d03d20aac1548ad51892024408a4b07805607e2580c11f0e421f1a111c1e90212088a2f4c0d10bd12b5631a81e90aa20e2c3064abf8cc620721a2c3f7068a0fea549c5011646282c31c4a5389162682505c1e90c1a30324e8c1e500f51836142860c939b11fc2178ac8937f002c00880130f692686008800b00261f3a1d5c3ab098d0cce19a833306ee24d60088013062924c6008801300161eca2dbc3330b6e14ca496c28115a9249635384af079a107c2408a0b082e1c54275809f028e036a43dc1ed10f5248619783fc923b199c1408638823f0a0c08f49198f82123419983fa922b16b41d786128c23177403d41a5879a18420bdc17b034924460bd8a52920b05ec4e648d582f62352236c17b08d9236e0bd8904890f05ec24348c182f631aa0f7c17b03dd002e0bd800a802305ec008400d82f60032009c17b002513660bd84d8812305ec04848a582f62682444c17b157d05460bd815090d705ec583484b82f627423c5c17b137d0b860bd82e080f705ec03d476595da07ea38ac3f5005a0fda35bc47b09161f022bec57d1425184621089828aab197432f87c088730cc418a436f865a0ff2133c94110f2123c4bc417b82f6099c1b7804308822eaa1ccca4f1041099e133892d148e0e6220dc43f0d6d0e66133804312590d9e2e3871484cf099c1b3893505d60e621cfc3a715250d9e0bd8267059e1f4c4fc836711820b7c46d88f1163624921cec3c101920f7a1cdc6d90ead099e133839991820d9e15788a484cf05ec1338931160224d41b389250b92156c3e989f913620e640eb85410c3e26bc5af826712622c0449a839b1232128448e86bf0c210e6e1cd839d01ea2444153439986ce249408487d5149e0e6c1cc82a5050a1e2c452839f058a24821cfc267126205ec41082c911110d9e1cd839f03d20a9431a855484cf10e413387d5136e05ec3b282670582236a133c7d5136e099c48e841b126a21ac5ce83668ecb193c337858d058e22222cfc0b301821b62274c64f165d10e60bd843906df24b45d7863d124a15745b9892084cf0dbc48a841b126a1ad4274884b0866099a274c41b126a167c5bc88c086df106c49a836709d21fac4fa817b087224b41b7841b126a05ec21c892d06ce13a43f589f516e62ec449044e98c9e2a2c4358671083624d41cc839d08b611a448e86b51679106e0bd8439125a19ac2f78399073a1a1c20d86c916ba067c4528765122a00042744b5d914a10e45ae892c8ecb1d945be839b07322d4a24bc4970c792df60bd85ef08721a1c335841b085e1b22494c263034d1d9649489208837106c4524611887a099a2dcc5870aba295a20dc5b90836246421c892d00020acc42586110dde2472308c399073a067c276441b887224b415782b31182212c215841a8b7324544528439125a2e943b28919079a05ec2dc86111096007c48e4b7988720ac4496492982f610e449687c58c962cba3b2c439125a192c0bd8765124a2dcc59789208ecb05ec21c892d175e05ec2e4864b07320e743e987d513f226dc5f8891d085e24a427346ab948e010a21cc43917c224d221cc0430872247436286aa887310e448c8645885a191221cc6ef122a10e45d543718b922fda1b7cbaf1249))) (q (q (ReplayFast.packedGroup 6 0x7523acc82d1742236c03d87b301e200ac08a40eb84da1acc0e48b3317422b042fb400d915e20b44b0826d170a232c5668b3912da00341598855032a27ec566820103a61d643d9400d92c22e144658b3912da09b45668b6312de22bc4168bf911ca0b7c15988551702252c075820114b2074c5d087b303920034401897081d70a0402680530f6617dc07689710d161bbc075893c97f322bc59c896d17f2309e159885493f7013402987b309b20a144fd4bf992c22e144658b6312de09b443a8b9d0fe2277c5d5cacd115e20b402c8cc1040229643d981b9174203b45d58adc9563016455882cc970b22bc1578b8496c72d8c5c2cb3912d92d8e457882d055e0acc465885504da2b2456687b315db013465b4acd83c2331a564c6bd04da169c0768a6917420c2c65e84d895070f3421183f694f30cb421b8c7a8d4b1a9454b4a178caa285a522c0af13952836021896c93cf197c32e893093b3193c32588e505ca25c249ac46b1505249657489e68a0b141453f484b815e2cc241cc2bb13b219ba28ec64b131e14743f24829855e22ba401c6ef12791ab600e8326892b016421180f5092a296c576811886cf1954104836688af115c5b146a784ee1954368463f83a6200a20ccad516c10f561ea80ef083116962378c548ae30bac4fd43e38caa0aec5788121024620a2194cb850fee26dc34a4229865e0ca449a41b78cc62fe20a3cca9189e2c8c0e68316804310bc5b5848100420fdc1fe8637065228340a386a7134a15ac34d81b70d5a0bb417e8835045106de217848107ee0ff41948637141a1a9c4d2856b0d360bac31d87af036e249441f41b7924a2aca0a3cb6b097e051c53e89a4828f10bc240802107fa0cbc1fb83d10f32051c4bb8b6b065218dc506832d159a16942b8856b113225a418e86bf116e0b2c16181c310fa23b413b81b712e213d42ab8a79017a21740cf84f1069e0472010c147090210bc5b580af07c6008441c8977116e1afc4d289cd0af60b0c164837711da22642d0856b04ee25a40e182910e6626b441089710c7e25ec2ae8521063a0fd41e882b3055e217442588d2836f06dc0d6854e939b12042178a9b15920eb41fa8c27185d00860108481085e1a9c4d2819f139a0ddc2b58925885e067c24086a709e20edc52288890d350086240842f0d5a0084668837680430b2c49284810d4e10bc54d8ac9075a0fd418181a107a2036c0028021138e0d5463b834099a31a9c4d2856b14ee23fe3d7878b907e16be559885887c712fc53e8481085e0f3c4c1837506d6051c5b589a5059216f20a3c481085e2dac35d89a507c616741bb8147183d0dde1bb80130016004418a831907e9051e057842f16d6120435d83b509e226942d7857b09ce05b447f83cf09560fd441c896911320c740a388d3116e070c13a82910e6626b428f84f512e221ac30d85db0f15051e2178481079e2dac35d89a50b5e0ed427384ab11fe20e438a84f107c616740a3842f0d7612041da84f109ce05b44358a4b17b601640ea800f01b5283660f8588828f051c5068c1f0c6e162253acb3513f229d25a0c6551681333e58a8bf0998706e40e18a3d0401279e3c989e6908f211c3778ca08ed31d343b44563935226dc2b14b258772186a360c501164a260c59181cd0d8130be273816d1985057e16b82bb02be1a4254fc35707422a7a5e6c21b0c052be623d8bcc85730b5415c82370d1d0e6e2c3842915f230ba073c3c115ee100c073839a999b1a343498233184530362378c0c9677164c59d45fb8bf604623f4c03b009a1fa2621cc0d0c9e18f444188e30faa164c6214611879e11f43084cc982d203fa308c66508b1138e13681c903421e2c308863109c5266e4cd8bae98cb199c632881a8423084440d45a383d22d8431a85508933168c24c4721850a1c82115c1cf045516a62ab896486670ccc2d44cc7839a07ea5b7c1c308511ab63568b6e98df071c6374bbd977a0c9a0dbc1e3036d330e22a84bc997f02fc4e54cbd87721872452c31d06ad1846452861087c716b41f14cbb84ea09dc45c4cb9934216744ac4cb385e60a922bbc577048e179a2c4c37700221622115c067045505ce40d817308ae12e2658c81b0a2a24b2358c90b106624ac3e0837914251846358869d0d3612c43084a1b88ae286a632c4530d3506c62bb81b08ec72924325892e84ff09fc1038af08b2f155c6324365883a0d9422c45858b2e16143b1446388c60f0c5bf4a4d838629322d4c5a90a5132ae1fb83f50e2a034418a4a4d8b262932550c0591541312e0678c4a99530cb463dca7f18f62ff2653c86b157531660c78c749243035c49048ff8d762b4237ac02f062914764fc8a3282bb16b437a409d81ae0052024c0d7009100e601c80370a8500d60ae809d00690c4e186831311fe157428e45898016004c53342a3863e1624151476d87821db22b4c57f0ad10eae59483aa828b0e5c0a2445f88be31625b3c31316cd024600280908ad3195c2b448d78aae235a43dc28310f527de21589f6910b00e44424c1b886e306a620c05718812cc60cd8b3094a712045294b4d8d8a2d325d4cba9130116d628085b4993f00f407d807a98cb221c27a8c64993b075c0da4c5f98be1cb264cc30d06261462538ca4913fa29c264bc61b0c3a167428b4bdb90d62f6c5ccc86b173201ea580c1091601) (ReplayFast.packedGroup 6 0x144c49e882d1052232c26c8c5901e2013408b8991019e1eca289c96f0a2625b42be88e50cf225ac32682bf112119360068957102e067c1f888af00021bc424786f912e216343268afc8df31ad425884ea8de300344ab8817033e22bc41681a711221634378864d8fd62ba432682c110e9193640b88af01920abc4e5864d11951bc60068957102e067c3378afd13b2274c4b846798afa2394457896d00020fc40068957102e067c4168b190d8e0eec170826d061515f6457896d00020fc40068957102e15f433c8b190d8e0eec35cc00d12ae205c0cf88af105a0c2c26c815e8cf322bc0af8817001a255c0cf88af105a069c448896b0c9e2cfc3f889df0fd627d431e8bab175115f62be896c8c0707dc155457d915e0fc40068957102e20b4488805918b2057a289c817001a2d344ab448f905a24421f8c00d12ae10f440b425b833a2c12116c00d12ae26942d08481102e10cc4e68983079e24c20a2c64f167d0036457800d10062152006c145115e003446582af12da01642208aaf14121ae4357893d12de1be44b8811d0c9602bc5c98cc4801b05144578a4712da08b44b78001127a18341a0870f001a25ac0a2845b12c205262c38149176108b641684c300b2051400684bf045a25c44d582eb0d520de434d825b059612e403c818d01e231d42f3811507e21b82116ca4712da20b4261894b068200344b5814508b6240c41584a10a26038c116893d091e122c23d870f10ea24c44b0856117621f4c3ee8b3513f21e5420284c7099618841e3817f14661c8a116c8af15ee1e0c4d4839d0459144e4168a4712da130c4a584a100b200344b5814508b62adc53488e51742195408a811b015e0fc449e87810eea2ba44d489f90f261f5434684c70bea18f2261c05901ea1bc45348ba086f3196c17586a90d390cae2348a88828b0514119c6ab12d90516457800d0656260431e87d5136e293c0a2887512c208cc163889103862cea119c23312dd0a8e31e87d5136e11a45c84233828a08b61658874828b0034195898112c225ac4578145141a25bc543893d08d6032431e87d51352293c432878112fe0f7c151894b077e08cc4b88513184e25840068981141a25bc35488af0c7a1f743ca87d5149e10ac4c3842b12c200344b588af1246240c416882b02fa05fc0c28379045a2df456043798dae19e45094233915e0324235800d12d618f43ea89a907be0efc3c0894b149e0a8c4bf8b830fb61dcc3e989f91246240c41582b310aa10ac554817f030a0de44cc84c30c061a3c2fe82330af92aa6457863d0fba1e544c3c4cb09360abc4c388ca950f22bc6138437001a25ac19589810c7a1f54527814512c228344b783fd063a22bc554852103862a1a554c58b150f0b244484a0d801a25ac2c3899f88de2f5a089cba1022629a2387c437189d131608487b2865722bc0a2882d05660abc42a88cb00b229645548ba1022a03c4076891119821eca0a2c00d141a1aac4b68145065626040e88263098a31cc06e44c5858e0512195ca0d028a1aac4b6863d098a0caa33ccc6f133d131649e80af150e1f521bcc9990d1a33345c184c50c050cae164896e828b283449e86ab12da02bc4488145065623920afc2af11950516355896d015e22bc0a2863d0fbe277c0af827705220acc0dc8855060b01641828200828b057c506893d0d5625b4006896b015e22bc481882d1056260433c88e504ee0de415982af12de215446586a900b20b2c4b88a5910ea19545d0846b0de2252c1e0878109421dd457489f911d21b443c989eb0dda051233cc6ab12da283449e8891015e0cae19582c312dd0cae006896b065622ba0afc891141a24f4355896d001a25ac05788af02be2394161896f065711a42c6867705660abc3f5885511962ba45c087811295057e506893d0d5625b400680af168e0cac1bc896f13ce1a142d082cb126221d4222846b06f225bc457800d04ee0abc46582b310aa240c416882b00b229645d0890d0cf21954378894b07821e04250877515d21cf44fc86d10f260ae40af814597e215940a284c686f322bc15788cb05662154416846911e6193c5c98b7f12960efc21580f500b22eac08d8a690e1e105a195c6ab12da22bc057800d12d6283449e82af11960acc42a8923120620ac1bc832b12de11a42c687e103722b7c3278b9316fe25c44a583bf05d610ac07a841701c212dc3454adf88d2263c5758b3886570034355896d15be0cac5354b47915e09dc4b0898116952ce64bf865508d216343f0898f16fe21940dd81c10fda18941b389a695bf1aac4b688af015e003413b8a0d127a0cac31e87df13be0a440dc81c312c216cc165868510ea18b456f8a38865726042d9832b168e1a12326cb811295118e3268462941b28344b6804313f628364578a0d11ca09dc006882d1672215406780d70f660abc46581e116c6073453c467992e219e43548a7696c722bc057896b12c22ec43ef89df0522070c448805905c52ce615988ae941b22bc59c88550566283459cc0d7019e1ecc59c88cb03c2112259cc8af055e27ee504896c801b27ec006864112d92b064448bbe801b003441488ca93f722bc00688cb0d860abc4b6400d801a205e42a88af10070acc5064759877201dc30d8c8719790036416826d001a143c02c8201157629645d08803102e1d62401c2250052)) (q (ReplayFast.packedGroup 6 0xa4405780c7183e044c18582cf09b201f41f143e984da241420c43e78bb2125401e870e811f134c460890d12ba0444269808e86d3197402084c50af1023e0478229011e0c74447895b0cba0da4020850b12b20abc463860503d21124470827707ce25545d481c30b1614843d289df052202bc1f486e10c1a0a1440386f517b10fa631b83e912522df40f743e783d217641e8855286d3023c447895b06d222bc4634369863a0da4341893d0cba0f9c1f583ef0a062c34403863887cf0c744aa81c314c50da632e836d12460da42bd85a111ca25521b4c55b0c7a1f54527882107cd023e4ad8369011d24f62ac83e7944625521b4c36907ce29b2340c5a11445142e35e826d0b3a131430a43e7886e0f9a1f1c27f07c50f9e1f38a5307f2033c06b87cf0a161b821f6c68106150f9e31b83e707da24a408e8053126313640a849298c6e20b40cd82e702a1023e4ad82af118e204c1e884371242023c3e74923889632e43424147886e051a047c1e10212205c17384d9157620b4043808f1689244635e8ba286d318bc32e8a5313420fd41fd810f019e035c1b48a5b14d92436164895c91cb157427a8a610a312306465895a8dc30a0c31c400d886e0032088c4d312b60acc088430184ee0b0c4704111860224e4269895b12ba2144472895902221e0c12e88af118e0b2c30282e901e20aac370895f11822eba370c65b14ee106c35c86e1152d22be157895a8223256c53682c311c2256c472895902220c2c16782eb12be32544574111905a29a40f2811103fd239613688e5055e231c4868b3313920c2c345807b02222962486c26d09b2014c29a8020920b09b426c8053040207fc55d82a1166200ac52588910f9d240e26c830a91cb29b4075c2eb01d50c06269895b0602232e15988508603134c4ad8a6d09a6256c4ae8a7d089622bc5d7893900b223040ff8301102a1e0a460c4d312b61f4c4d885c90ab625740eb81b50a82255445e80c9059621c245ec6270faa26a43ef89df052206e44be48af92b622bc53686050bc522be4ad82af118e07bc029857c914307a452f439987321ea20f6c1ed0a2e0dfe1bf82a4800b00145c744c3800a130a089c005022503ae00280ea912300145644889800a29e2006c005001908a600282288deb001437a4147800a051a43dc005125121d60028caa90d700146544855800a329a41ac005173120c60028bda8c0b0014302482d800a2e82415c00516bd177e00285de905300145e1457d800a15f20bdc00502f5205e0028904890f00142434811800a271a406c0051181201e0028c0083df00140f74803800a299a18ac00506290c6e002831a86e700141b947e9800a29ca18cc00506310da60028368834f00140d344d9800a13623f3c0051111054600281508fc7001443542e1800a0b82374c0050dd101ee002807a8f670abc4584783800a24423b2c2b310ad1d66252815909951c7e21084148df30ee463046f18bba0bb435045f388e6032437382910e6a1cc42f946e78c4618a45bd45358a6a1d62360c535117915de29a8576801b1b0400644198832003235cc5351219168e2d1800c8cf314d464b464d96c200322dac5b50019184e54c800c8c1b2ad40064605978a0032301c87b001917b64f8800c8bcf282c0064223844600322f1cad50019177e309800c8bb72e9400645d9952600322eac9f700190246048800c8afb2ee400645538eca00320bdc17b00191546570800c841b0834006454f98da00322a6c831001907be0f7800c8a97228400645499616003228bcb890019144e58b800c8a1b2a4400641e783ce0032284c54b0019078e0f1800c83db07b4006433f867e0032283c5db001914062f1800c89c7177c00644c58baa0032247c54900191106284800c83d307a400644318a6a17b220dc5350bcd07c629a81f087e3154c00643418a9e003212dc551001908ce2a6800c845b14d44c041df8bb20032039c5350a190106283800c807f1404006403d8a6a0d0201dc5350a2d00864c6800c800b001401f803d004220d4039804100761f8c2208042807f00845658834807b00fc01d8a24804300f40104187867a1c7c0ef415f830e134201ec2af10190086408803d007e0aac01d82fb03fd00360af802112da003440b841b12ad00861168021001a255c0af86bf07e2205c0cf88af105a0abc46582cb0466244417d80f10c063162119c30b09b2014c08d809f05422c1c06f422d8cf208ca010c00d12ae057c35f83f1102e067c457882d090228ac4ea8021136a25b4157811d11961fa4047864c804300344ab83f102be1afc40b819f090213ac24d8a2b07420b2444888af015e1f9c01086e712d61a1c4f3822d0d0a25842bd82c30386239413b865505221cb439989f90ee61a441678431061625b412889810c09057e40b8513127a27ec247896b102e00344ab86c702be0fc458c83bb04da1ae20afc00d12ae144c49e8475091e25ac45783f102be00344ab8817033e1b1c136830b105a138c174860d09b212f412d448f8a2624f44b78817115e15f424782af119619e405780cf01ae1ecc26281e1102e22bc41682df09b22394029880703f222440dc8b2a898b205c289893d01ae033c2624679801a255c40b819f115e0abc46583f1105a045c08e80ed00a601343d9864d89b204222bec00d12ae205c0cf83f100ea) (ReplayFast.packedGroup 6 0x19f418a865f0cba18b4008801307cd198633e862d0cc10c5632f865d0c5a1aec008801300160c5433e85308d7f0abc48446bb8b662d5235aca6f114d036e09b80da8c9311a462a464388d21c1431e462788d2310a309c19100f518361db81a100091156226845507e918161dd87e68bb70cfc38f45d989c2024c26f4599876a137a2a5c6090d3115161da861c832711040f181928093012445144f380f61f8c283861a89e310f40cf84dc89df155c53044ed8c9e20e215cc65505710cce1b5833285e70bcc63243d588560f52275c6b30de1139e21b8920897f12fc3644443897e110a0d1c4bf0345124e25f8492892312fc24843bd897e0ef225dc4bf097512e625f84b8800b13bc00244e589da0012270c4eb0009137e273800489bb13c4002419d833a00120d0c1a10009063e0c780048323064400244a98952001223cc479000911de23b800488eb11d400244db89ba00120cfc19f0009107e20f8004884f109c0024425884a001221ec43d0009135e26f800489ab138400244b189ca00121ddc3bb00090ede1db8004876b0ed400244af89ae0012256c4d5000912ae2588004891312b4002448589560012241c4af00090ece1d9800488ff11fc0024481890a00121d6c3ad0009112e2418004887f1224002443b8d8e0012219c4db000910be219800487f312040024397887e00121cac6bb00090e4e362800487231ad40024199833200121b1c6bf00090d7e217800484b716cc2a54193867e096a024c1931256012415982af109205cc45f421b887600120c9c193143224ba0c9c6411502244c31d8193000a19ac2348b290d5e1e3c49989f90ec50126024892b008601244958645122e086c51b892e84370e541cb8393169a2f8400289330e0e1ff43c38a0917ca244a0c9c6c5125501be21b844a80db1e0c1854049809224cc0c984f5123e13cc15982af109222fc175810900da2ccc2fb8285163a1d12036c2b31092012449982af117e03ac493855b0326189430f86b50d520014497806d122e12544898469133501b61ca83930c7a2f8c2014049832613d448f861f009229243fc89f505660abc42488bf00da2ebc493406d84da2bb45668745050a03b44374049832613d448f84fd0c3e0acc1578849117e086c49787630ff61dc4036892704da2bb4566874501da29a4416830b05be0ba40248ab080db01bc0368395072e0e4c1c8855b17f629c42a2858d03ba095c38c872684370abc45f82b31092064c27a891f09fa187c31384f311de0d8c1af806f10320e541cb8393072219ac165886907f2249c2ad8bfb149229c43ff87fb13be1dc42a281dd0e361d3c2cc821b0522031c05b8c0287f32a9444885a7039a0f9e37a852883270e541cb83e7123e15640c987ab0ff2176449382b3055e212445f80eb12661d8c34682c307f10f9e1f389270bb3156c0c989b10fa62eba1fcc65511b10f9e1cb839305660abc42488bf04da03ac566893315da1d1444887630ff61dc42a381d7174d0d0e1368ba683270e4c1cb853e81d30d1c1a183f8811f0cb421b86e8809303b4066819300f60b9c34540058bb2023c1f380e90092098c002895503a215f4455887b111224e22bec82d03ca2d2453440058092098c1f380e9011e01642be895918e62aec52c88ab039e20b43e78005138a24e22bec3e701d215f4024808f0b0e18f43ea89b7133a0afc47043e7918e0f9c4ad82af11550f9653583e48bb30f9c4ad40e981d2214415988aa8afb15640b94461867e30ca103c24b03e106ae27a85930c9e11cc230864316f619d437387a906461fc43b08207037a06aa230c9b7135211cc23043a986f60c943b483a88af3187c5a145538c9e2cb2024c049115514362c6879f0ced0fbe0f18a5e850f066c5be4049911e023c1f788c70a1a154c4ad804912be15f41438955151e15c43f885db13be2adc26c88e1166202bc5204287911e0fbc463850d0aa6256c024895f0afa023c3258579031a0ba415581e913220164261803d0c0a04544a3870f10e202bc14389388af30fbc46385d90af118160ca8bf70229176644783ef0a1a154c4ad8049118e257c2be808f0c96003c02c8a69098628ec03d894712722cc41e080af17ee31e45bf457d811e03b407881730ae225542bcc783159a33043e745718ab213d4526417380b215f2024c55312b614341f788c7009205cc07680f10ae2255402c86128ae3023c2b8895903d2112427488e08ae301642ef417380920fbc46382eb0bb5012628683ef118e130c1f788c70a1a154c4ad808f111e01242bc87eb02e616342b8417387de231c175808f0cde267432488e114ee1a741408cb3036205ca2bcca050ae303ac4ac4049811e1acc4ac858d0ab62f541758109011e19dc4ce88e105020b042fb8571060e21c43e78473127210dc0244553948e143646580e889a707a41368bb709b21062225c32d00b221ac38781cd03a600f43f483cd019e0fe21f7c2ad055e2144523895a87d70cb45fe8a0f07f50fa601f863887cf209c523885087ab0cfc1ea43018b4e1522088c4210a19023e455895d09a6256c088890d111e023c32f847b079e0abc15988c710a20f9c4aa81c3060215742c58813063a29842904301911e070c23d865f104a23ec48d8959089609b4075868505960c04161895f0af621c447083e90eee1e6c3d2873d13be))))) (q (q (q (ReplayFast.packedGroup 6 0x239c1bd839c8ff31e3c0f283050ff11e3e18288170f1d1fe607882a1166601ea089c305155e044a3ddc2cb17bd044e14c830502260c2c3cbc0e109b1044e14c809d02e61e0c17d80f113220aac0eb81f718ea045408984370afb156c31e87d30faa26a42be8799128a1e5c45b457d89423082089c2990f0603c418282fb055607dc63a809d02e625ec2e4811285330a642be45f78f760c2a089c059022628d4185878301e21bbc4c8811512f22d7416188b310f21df41ce865518c50276182809d0bee0bac59947bb98ea1e0a3d6c82d19251ea655b877c802b1e64066864b0a5a00521bdc65504ee1dd41bd86d08c4f253431389528a5f18ec25f82cb0c7a1f4c3ea89a90a5e29744a989450f2f0e7443e452f936214bc4a68627836a2522297c4a1184224fc43b839d116110b622684b8881f18e435183cf0971027602c809d04010e666258940854728d43be894f172a25e204ec05905060a04142863104e618d40b98783102e063417480f103ae04541cc8be1035614bc04e41ab805a201a04ec0af04c609b420781ab01ae027415187b6881f02bc0698be7002a0a8e3cb86cb0f5906ae057825d04c609b412880df005a0a8c458889d101622b443f88a710be22cc2ab840f03561aa445a42a384ba098c1368251054620bc4738a3d127e21dc4b18973038613d4116829103561cb44ba89b10d521eea151c2a3127625942ad840f07221aa43138966881f156c20742a38d96155c44588950546103e414869b007a170c54f42a387221aa4151889687331e0c0c6805901e204540578c7504c609b4139863502e60e6406b80d3005a14bc2078977116e25a43658898881f205c0eb826304da09440b9842d116222b443f85c90aae06d42c5840e885b205c0eb826304da0a041398173085a239c51e893f12c619540e184f505221cb436883c109862532216c28102e617243d488e3127621cc32a87f90faa1fdc428842d072e2fc44a4485192ca156c64847f99352130c21e839d12911ea60b985c9050209cc60984f50f52293c4108883111619543b783c1098622321ccc81703ae09ac131826d05060a1431a8173100e1edc00a879710a214bc2e487ad0732304a3c7c1f90afa014c481418f833a063c03d431987a20c62387c48108ee2b1a36bc19d076e001204ec0cf01391ab61dd82e0897b0ed426e417986d60ecc272817909791a260cf8565887a2f02154c9f905520cf45f887510ca21b5a154c6890da20dec15443f7855e0032154c565067a0a563a986c4801b0aa445a864b052a0b4c44e84a10dde229c00688ad056220fc02c8b2f116209b463983f711560afc0158a4a87ef05f40ca882d10be097c4e1855913a10a6612e882c801b143c15488b50c960a5425083d90d5a00fc0068ae508b615ec336829905621f941fb8b3518291ab61ff803d05620fda006c00d0bf70ac441f453d855e2272040c08109950dee4fc8b3509421894201861f0a7a2fc2154c2af052a0b4c2634295855e0a54325837b11690a5614a83ff055200f415882af15ae1fe44fa863d0ab20fde453883f0e1e22b214ac2af06f622d43258ca317d20f0415484a115ae1fdc3fe878715ee2f9414a85390edd0dee15482b1055e20fc1bd87d313f230fc263437b852618f45d7855911622b14103c26d06861af430a80591576081a154c2af05620fdc41f837b116a0aa432a84c785862272154c2af056220fc1fb837b116a0f042508ad719461fdc3fe87750f1e1f4c3c3863d15ee2f9414a876f055211ac165885e86f70f04250864b176611a465187fd0eea1e3c3c383dd098e2f9402c8b1e85530f0415483df07ba131c288837b0d590fde15782b10526229c41f83f707fe016421b85fb01ae1edc0f1844105c607f41a1814710fe06e445888ad1762162c2ae87d30af22b4a1fbc2af056220fc25083d1019e21d445a82c3113a30fc3fe8795086e22ac65283f69157016421b811c90eb0abc158883f09422ecc3fb89b707a2003c34a898f10be116c21b88748103020426348a38876067c185488f815e17e2224c1e9089102260c8830a810f0224043835691130abc45b448789b22e5c24344b1887612c211fc23f03e117c61d085f1186d21c61da835c84bf079c12f454f83d2153a437c9a9149e2fb2435c26d18e5214642889308f33034c066879890d30fe4342485185060a143cc48498fc6186241cc58d0dbd1cde295861504961cda412c26f0a6909060dc8830836f09040db474184da1d0240cc4e107060012409c4810d091f9e57189fd11e11f3e10d864687930f2420247bd824604943a747ab82ee13822ddc36b06ea16ea3cfc42509bd1a360c881a100f501a6034868c8f130c54568476d8566229a3b4c3b506b51d8e30d861d0ad600ea258c3bb0962240a279c43b034206442794475879e11d44c145db879a176a022cbff00891d8654189d50bf50f8e2e18232809301241f1475d809227022c2c0490b091d3e02489a6806b012401a47458092308a393c04916cd1c7e02487bc8e1b0124386471b80921db2382c04913251bc60248a948dd3012461243c980920f22370c049142504b6024812c8db701244f040638092018a36ac0490da91b5e02487888d93012436d46c780922db2362c0490eb91aee02486d680670124019466195ea250218ac66106290f9e0f485ec862b) (q (ReplayFast.packedGroup 6 0x1cea074c2810efa18c44b989790b1a193c1b8897b026a1a8a031c19d01d6069c44a84490efa07a40bd894f0356193415585a3116618d41398637050a047c2f180e3068203fc00b80511892311c12885c302ee018c111896480c70ce442c81c300c619844a08c5f0521018e0e1833912160f64074834506ba116c1af806312f2099c1bc80bd0e020a4432a8cce80c7070c2c5864f142a19dc05e87f10ce6117c39283a70746018a0d5c2e909b21e0c3b341a784c607a42f181ff054a015c26c419d89a625ca0b9c39d01922ab20a5c7e3106a01ec0a58a4a829b18d458e811e82970ee401141358b862c6a095c48508ee1392013c19d00a6025c08e8027029a1372089c1e9068103d602c843d0ed103b637c802f106900c619a81d30061027619c89ec813315dc35187170cc60852024c04d1555005602c8015060a1e0c0ff401581d602740dc817303ca078400a80ed01e203d437a807b007a026437c80490f6e074c0e788b1115a21fc087cbaf0b16295204cc09d002a05cc07a803d03c203b437a8358809302740f981e5105a0054150830b02e603d401e80f100f6078407686f5053e026437c810f02260e441b18048822703ac1ec809d03e6078437a81e500f605cc01e86f9105a0c2c0eb8113009219ec40181d3045a14ba089c09d03e60794416830b03c203ac0b986a9022612e4099812b059a073c0d387cc82570afc40d81b10e2d044e1ba866506e6106c35181cf14360844166410f81320f6404e81f3002a03d415081e101da1bd40f280f100f605cc01e86f9021e20b418582c1059601241c88357010e0ec408983750cca106c3518457085a054a089c1350922054a024c30b01d618ec25f843c805300a4404401582560b7c17584d9059e02740f980eb02e60bfc00a88b7113a195429685351161005609582df03ca20b408d82dd015e03ac04c8173013a06e400a804903a20b244b388eb0ab2052a024c2dd013a02641ec81e103ca20b408d812b002a1eec34f80a505fe136403e829d05be0bac167802b015e07cc0eb80eb02e606e452582cd062a224431c85230a061a140898049071e1c3a089c97711da0a645d7404980920e3c473404984ee1954148852d0e5a1cd4417890710ee224c39e89f91372012457882b90d2228e41048320802b027416f82eb059e00ac05781e5105a078407581b902e619ac43d82cd0f3200540668469022504ae16e82a7013a07cc01580af03c202641ec81b90c6a0a1414081ab0d3e1edc51782c70f761f8415a8a4a819b192c095409994b220b41cc82a303ea1f6404c828501da229c16e811b15f602bc066886d0796101415543cb928a207c0b980eb013a06e416784d905be01f446e827715ba195439689950a5a1cf44fc87d5127e0aec0928121022623d434782b90c7a14dc1e586ba8227109c0894405813a07cc0eb8afb01d606e40b98293169e0c2c49b837b128a02bc40f857d094224fc35e894306521a542378b8d0fe214740c2817f13be2b7438f41f594b203ac04e817303a600bc01582dd01e203d403d803d0df207d21ccc09d035a205c55d430585d22052151c173092a00f44e28a59105a10dc3e58c750fd21e0c55d4299932e2b72112c2770d9507d601e802f0056073c0fa843709ce0544143835507060ef20fac93f1276229c445817989de2082013c02709b905460cf842f0239052e36e8adc81d7291c075819502960354455414b81d602740bc88b316f225940b984f50986253c4a083c102962d740d681cb068622544b988210f36054417582df12f61a9c3be415181d625040a5810916b9052e075819502e602740bc8b7912ca13d445981b90aca0b043be827702960b2c1638979112a11a432785931959052e07580590582065408e856509860b2c15140eb813a05e44598b7912ca05cc27a84c3129e01640dc887901d61df40a889410d3e0f0406482dd15ba1cb439a86a7137225ec1ce82eb0295054604e8179116609dc5bc896502e60f640a880af073206b40e58343112a1b2c4b94151886e22ac3d6828712520b9c60d815081d705e404e81f50f8e03ac015843705e21eb2075c09d02f207d43e381cf112a0b7c43c8b7912ca22cc261894f00b205cc4a0869f05ba089414c839d12f61dec07589ad104225ca16eca69105a045214cc4c3129e25041e088b301c60894250839d18221012112c0590297067c21e814a83eb0a0404e817916f225940dc8173035a0d0c65982c312e625ec16e897882f3130c4a78059013a06e44e280ed11662504534882d06f6045405780cd10f20e743bf89df15ba1ea20a8c11f02a1052e04e811d005603c43c180ed037205cc2fb88a306c60e441c9897312f225ec3e382dd039a2592089c4d904d60274534882d02260454015843b09622d14112814b02f1044e04e81f500a61364155409d85321fe4182811b02262884261809c871f156c3cb409d871e05cc435811305321fe41828115015e1e3c0f081d7013a25343da855b0b9224dc31e87d3136222a431388bd0a811ed606780d70f690e3e089809d0986254a089c2990ff2044c1bd417980d60e3c0bc47978b9214b431e861f13dd0c163c78299060a014c0fb890286f7016421e811a822705cc3fc878f03c20c1414c809d0226016408d8115086e1e5c185826d12ee24fc1e086ef12ea1eec16188771162) (ReplayFast.packedGroup 6 0x17c65e8831044e0754017814b00e20d74205803c80e307940e486b305f201ec40682eb06f21a745dd86650cce1f0416682150b6208aa02fcc8f0c3a08042d38523123a0b32014c0eb00c6005c0f9806b10b201c4014806b12820cb402f84d900ae0ee437c806186ba108401e405f83c233043e3806b12820cb40f28b01007a1be446d4029928222cc0f281d71066242c4b2802912f21af416582c9058621e444a877d017a070c56e872d0e6a1bcc38480c10a6a19e4044830b00f60ebc0c1816d02ce15543eb89b30f821a142b0845b028604fc02f8060805307940eb80c10052031621d80b38d1a0c2a014c0c112f602cc01488788183136417f8824805325ec65a894f0bde031441280e107722c041838028816713d4419890b05820b1c3be8895151e164c0e187e50fd61f8437981070d4e28c406080b30b3e04d428f871306c21142062c0bd196a1a544a787f11602121c4ef805104e6330c148407181d6018c00b81f300d607840f281d700e225e416480c4824318dc1e883cd19920a9a062c1d703ca0784035807112f225cc4bd89411166216444a80c5003e2162062c1e506c60fe404482cb05860a7426c88790efa02f4112805712ca0c543428a01079e18e4291820080e325cc4bd89410c9601c416f8c7f12ca0afc44a858d0cde1f944fc89af19820cb43e38b0107a2253c01e84a10d1a0d7c185898309ae0d4a038c97312f619ac4a088b310b21df463f896500e221e405e80c50fe2277c56e81b9003e0b341af85b7093211d446a8bfc818b25ec4b98c7f12ca192c4a0866f028a15ec44a81d118a101c64bd897318fe25944a085e919820cb43e383d107f6007c225406b916607840f281d710b201ac4bc812112e601c44bd81b1018a20cc4858463024a21e41638895178e163432580c5029a08940a282d70fc21f943f587ed038206ec4fc8ae9135e05a423881cf0d8a1d3c3a6832702c5073e27d836682d31e0405a878d094d049632580c508e6042c64180cd078225940dc8213129d01c6090806b12f2216445980c503ca05a41c8846911e601c40dc8ae680e301ac4bc885903ca22cc062812102d20e440f0807105821df4163864f112a2e4c52881cf129d01c64598859018a11a42b1879105d60f640f2887901ba060c622849b013204943be8281156e199c40d8717014e01c41ba841a824b11a43278a8917261fc43f5894f0e162ba40928b0082d30bac2ba830b093605f4406868d10f211a42b187911385048603589791166079409081c90d660be4406807b10f2024c41881b9173617ca090c06b12f221644598121087605a417482df0efa09041a5416980d625e4090843b08d221644bd88b3018a07840f286ef131e03344a787f10fd606e4580870b15d205a443c82c10efa0b1c44a8a51039f084c4b2416988d203141ec813703060374092c051139d0486035897910b222cc06281e5024a11a4090830b101a158c43c8791126a0e843b141258d1a0484185406b9166079442c806b02d20224175812482d31af4161877d059621e413b81e502d207241bc865b1022024c045861d040226cc0dc84b302d705cc4a74169818a1af4161877d05922254165887903ca25ec09286790616024c03d816902da073c4b285a70e6e2de4142816a839f09dc27a81c315ba05cc396894f0d4e0efc20e8347082d049635e8121904a1362035c06b012f0b0c3be406b87b2079403582eb0d52196c53b808905961ae420d836d06ea124c54b406b92e621640f2897b00d60b3c04b406b90b207940354097803e02261b181cf0c260c2a035c97b12e601ac26c807b003e0d8c044406b916603140fb8965198225ec32a827712e601f402b80e10372074444a801f052206841db872d0596025c39e887900d60aec578836b06da0494090820504121ac20f9c1f303560a920fbc97311660894118406180c21ef20f9c01703e507d6165867f061605a466481a3026212a422c41f38716047a0e7c1a106c60c2a0d8c97b003e25ca0cec2c710f105be21984db061505363d38144826b164c27a84a1149a2bf43f28b3513f2102429d870681f70aac1858cc902d2001c00781d5106103de1858199059903a60c186ff0d29005e128806304da098c3c1825d04d625cc44a801701d2075c0f081f703e622cc07d896501ee236c3e340fb920220844bd879b0d52196c4d88a770b86304a07bc2e90426053418a833117ba2c7401e83570b66280431983bd09120a9c23b816f08b103a603180170f060ba4131889504da25cc12882ab02ee0de44bd88b3120204d200bc78305d2098c44a826d12e6094407b897b002e0aac39d8177029a16a407440178f060ba4084826b04ba236c3e3801712f2098c44a826d12e609440f9819d12ca03ec496877d1166069e3278b6e81f725cc2ab858d05d220cc48580e301f605dc0b7894f013215d440d83910efa193c0a28b1b16ea10a43f285cb0b8a0e9c1d181bd166a19641e4419d85d2042446d87c700a2084c0a6833117ba00f4153835702ee0e142ba83bd072103de3c1826d04a203dc0d3819d12c9069e4bc8c6712e50676174814d054d03de4bc826d12e6172413188950b1a1e0c174825101ee03ec0b7803d033a07840f9829f0f8e08744b282c517ba0e8430087c3136e0e142df8669028a1df20cec97912e6319c09ac965029a))) (q (q (ReplayFast.packedGroup 6 0x9b403888df03922be440880e10242024c04581d5005600bc1a2835683eb268c018411386c620fc021885903ea215c11d8ab305960b0c41d836d0d0a044c42985b30b422dcc1c9885d070a049461c438590860e6421283848733213c1cb8baf0732049442643998fa60f0445e86a6872f02cc04c4393890a0de21c2c4a907a6323422c84e1032204c2089c04310b207d442b855d0a1e08ec1b68685059200c45598393070a16f42b5856d0c7a1f54527882102250e1611d836d059620ec54d83848727010c42c82c90062070c0fa88570aba08ec1b686850af60e3e0d8863c870b02bc61c835f07f90db60218859059200c4165883b047607d442b862f062a214c2ae858b038618f43ea81b1149e02bc61c8c53026508ee341843f10760db4164803107f230e4426845b008621640fa88570586210c13b823b109e1e043bf89a913be1f5414881b90386214c5d785488477010c42c8ab304ee07d442b823b0ab605ea11dc6dd052206e40e188530a0614c418e83e484370e843a141f583ea086c11d437f876a13ca0fac09504da0dfc1ca878910b220fc55981f50616030606080b283eb09b4161839506fe0b240c881a105fa0e1434586310c6e0a14342891103ea32221c2c26d03420bf4346848703ca03ea1bfc36d036f16741ca826d0a8902561ca837f06da16742eb87790c2a025425681b700f60bbc350437f86fe16b42ce8b73090a01fc2d6859d16e6121432d83950a950dfe1ca8a9686db11dc2408b7286d70d7c4c1434b8b5600c2034c0690c7907460e88c72866b0ed421e84f3064e113400242bf85a60afc3be4327876a13c2190c0130016004418b430588820c6a17fc1c302e50be6501839c85e7074401842df957607c216ec58d0bfd0b6e39185fc858b13ec2b442b587ce07a42f3837e85532fcc54742a7894630a2151c4a113f22cd45f882130d26188c31082a908050a8613e82d315e10a7e51980810d8d0a76234866c84d309a401842998b3a2faa133c48b1221091615f80308483284442f423d810228cc1d5423b8d86191a11cc01f107d08c6229820f048a0d02116c3930f9d08ae1648030845313d418f871a829b0b4c0a6422385660abc41d801510c10876159884e842b107c4ee4213893e3072108c45d07b907de11e8c8a83bb08e40ee41f38caa0aec13f87bc839f09541d441b18fbe1f544ef8a4f0eb506ae12a8afe8267157409941a78c5e197432f822907f506760e68504801b003444d40838b920cec3ab8753033a2b8c2ff808307461b2416d86e8833b15fc2c7808d183a1b120b4c58f0bf9059e49b83f71185058e3d785ae8297226c00688a8826b005c467413383861482073c49d01cd041e3c18ba68097079c5d3403180622204083804a824b0d7c23a411f87b61b42053c5ff014e17f2083c2af10fd03ae18a83e8816707a40d540ab88761512053c0830e0902660f485e7054902263268c9d054901fe35984eb0d1a1392038c6b30cc631f2035c1d715e607a2033c53f0a8608ec0ee4065893612841fc835f072a1662018c03110fd018e24f8653151a28cc04087590e1900c602582b30061012e025883d148e225202fc3970726191a025c827112900c600a883c80531af433c401783e607840f2801700c603ac42c88b300d6250401482eb00be25cc0258067011201fc04c8cb100ca00c40e880e080630de44bc88b3112a0b342f48031023e1f1c57d83d1014e2afc308891880cb03ac031801703e600a402f81e505d622cc035894110b2012c033808900fe0de44bc8099129e25cc0eb896500e22b6427a85570946019428a881b01561df2044c391016501fe03a82eb03c2079421684b906ea106c03f829f011102ae327899d08521fbc0e18795112a31140ce408981fe19941ba840f01560cb4039407f8cca07941ba841b14ee1aa44bc897315f624b408f877d042a193c66089650b7610a411584c080cf07cc0f081e50052236c3e3807b02aa018c0758859002e01ac4a0805f009600f41758cc100a20cbc033835500fe15d4038839080ff05dc2558afb077a18dc1c1871480cf03ac031801703e600a402f897312ca155c45984f502aa216403589410096253c17581d71066242c1af8071093605b40bb830b15f624b435482730efa25e456c864f133a10a43f287ed0fde070c4d886d10ee61e5460983c700cd01c60758063002e07cc014805f12e625942ab88b309ea216403589410096253c17581d71066242c1bc809912f22b6403280e30a2a10d440d877d04ee193c4ce84290fca1fb43f781c313621b443b9879518260f1c200806793ca172c03f870480cb0bac57d892d0c621df4351899d0b8627cc3f2404b83ca0f34025807b193e12dc210841680970bac580804b05920b1c15f806712f221e43be864f00ca28b4185849b090605f4589406587220c1c5ce818308de20242f287ee80970bac580804b00ea1c844b988b303c2079444a80710d520e444bc8031059a022414086670e2e026420d8375180d00c602585e905820194018877d034e2592044c89512f222cc43c82cd0b4a24b43f58413081a28c4410843880e322541758721160225cc4598a2d061612cc406813310f20bcc05e877d059a089432d896514ee074c19a8a01083615cc298405f85d601ac4a081e103ca0724359880d02420be403d80930116) (ReplayFast.packedGroup 6 0x70203fc5070c2900a604a8477072a0ed401484a90f3d00a619381130d561ebc1da8327012a0e5423b822b0f1201fc13684d3018200a40f280fa817b02fc05e88a686f303241d84327872a025423b832683ff0b341e441b78cbe1a1207ac3b501ea016430d850903fd063e0c78427105502560db8094825b0c7c191812c812b0e5435580950f82120419383c902260b3635582cd0f5d072627b85830a3504ae05f8446812b02541ca812b07661b8a0aec6310d0904ae43182b3055e044c00a8908812b025408985ad07cd02562d68863055e00540ae407f8d56025403f84ab090a1f8c4d982990566044c0cf81c9055e057203fc12b072a01fc30283da82571a0c04ac3cb0d5602541d986a5095a11dc1bc87c10d7e218a04ac095033e0f2c1ca812b07be120443186ab0f82005435f43df872a0f7c04a807f09561f8c03d86190d2e2cca04ac09507ca0fa403f84ab0fc602aa1f4c09507ca0e541ef868d02560f2c35584810f820f9e159886287cb0f2c35583b30d4a12b423b83790f820ac448443df84c22f421edc6a10c122a5a1e5c3950bae196c34c859d0bae1a942ce8395095612b442443c98d5622ca1e3c2af0f710f1608e8115081a316a074c3cd084217aa019c03301d10f0e57488a507b90ec60e1801505221cd44dc872f0ab20ec41e18327076a0cd619a874087870e7451c831d055e0ede2ea88c4876310f4215839d15b50b662c981c30be5093e00a88d084330864252824e84f712842e4839d013e06143ba8ae902fe27e43c98bf11606119416c874482cb014c047827a814f059405340d581aa088a1d4c3a90d5625ea108c21104450ea644483a8828f0cb40a380cf07a227fa0c9c42b03250eae416808e875322dc355897b16d20054469439b8896088a1ccc55707350dfe1af837f097906660cc822287270d8c43443898b2615642a943858a3614640e281bd08a104461e681108447088c42f4031848600c20c9c05903260f543f4436d8c96170c283868f059e03121b0c3050465039e073874e8683195c402433788760c9a111c6ab044621e2094c129147e1b1a197c06b10b50c0e00a88c485f30b7c0ff42e380ea32f437c80ed066d0b6e4008015101d0b361598043002d0b261f9802d18610afe197835f07f20fd205cc3c501720f7a114c9250f0107461918228806307440184231857e00c2024c0490061085e10b823081ef085c07b4027842e009a163caa1006103ee10b80fa841b083401842b58b6a00c214fc7bf00610a3e171803084c7085c5254257842e1702121c2630061083e10b820e83ab085c0ea423b842e0b32113c2270061072e0e5803084230b1c01841c78c962f2a0adc15b12e622c410881c7119908460ad87b312e507d641683030095071e00a87648383109c27041bf849a106a0ddc87b0061056e4138a4710ad017e4b9805f037e06ec3f58ae902b506fe55789728377332c34a8ca080bf017c4b9415b8376056c4ba41bb92e606ec42b8cbf16ee25320ddc473019206ec5ab8781129906ee42386451299056e50c8972824f26f40da409f88d6128417c4003837e071c001409b87aa0cfc02c81930f961fa2040c3c3093e194c1b080690c7a17343e987d50fba27e40ad89a90f2a1d6414f897f0422020426586bb0e9628fc00e813901361b4c5de8126813317242ad80688127194459b408f8236027c08e408b8c66306c047408389ea17243e987db136227e43b98c3b03b6084c19d80830eae1d4c395875d0bfa17fc1d38256811301ac31d878a80d71dac010c021109a01ac42b8099011618f43ef89df01120b0c049884281330224161884300d6215c010884d175e1f7c4ef8093859620fc41d80c915b902261618843022601ac42b8021100221140448baf0fa61f6c4fa89f90ee6024c4f586ed0b92084c115855b058a1c8c5e682da8127044c4268089175e1f743ca87d5135227d41618843107e2004422885d06f20b24165849b006220ec232828f038206ec162846b12fe21943a74089907e0b0c421808910ba0bac164809903e9022604586550111022e2ae839710a502260f481b90c7a1f4c4fc82b510a6070c018826303f501ae165883b0586210c035885300422134164883f006203240e18add132a1f5455384d280d71af4010884d0b4e0c541658789022601ac1988389100e124c227844d0c720de4292824304da0d3c100406b8d7a20fc2d382c3108609dc165883b022614a42998635037205cc427826d197a121a010c021062a0b0c4218113072e0cb403588570d022be40d282cb109e01c442e86a914ee0bac20d86c1061601dc03c81a280e3156c250865518ad01ae35e878916222be2010c2c31086044c429806b10ba195401084d9021201c42ac808b03ca236c3e48051065e022442b826d0d7a0c2c33c820102fa04841d0802b07f6116c4e884d08117195426c807102120a9414287c90116022442b408b84da0e2a038c1e909a605ec3268857109e18d42ae84a10682170c034402184d6015c010806b00e2215c161884310ba19540898853011317242ae863d0a5a01a43e982cf094226c4044884f0c6e108438140718d7a2094269406b907e214c164803103861aa432d8a770b860bac03888570aba162c31e87d30faa1f6c4d88a4f0ee601ac3bb85ff054a09442f1407185d6042416486a90cb6)) (q (ReplayFast.packedGroup 6 0x10d42008072847b0bdc15242178722067c02980f7061609b43c1825d085a10cc20d821587ca10e2107c7d313f21f743ca8759047907fe17584348047077c07b8023036d07be2168782836f077c1fa8434834f0bac1c8830a82eb0acc42d41718012312411f8aec82df0acc45a404b809620b20aec42101021172097c0650155009e451822305c20eec01340fd8c5e0f9c1f280110642042c20a841d084e10cc0ba82eb01f9044608583a881eb042c10a406581ba182c30380650d5623fc451824d01e9040602980f681eb0d0c02c82df01e903de17782ed00f503761da843b143d02b621e80590aca0b24438404d800e01340fc802b023a0454213810080eb234415788b480cb0194060807480ff07a40fd407584da10ec18581911061019621d826d00ca0bac18580c5095e10142194065844e0e34014806504ae149c1cb826d087600a401d816f061603dc0d084d506a60a04243803c80cb089c0dc80150d56005c014859b0a9e019415983b3055222d2032c85b0f42214a01dc4d905ce0bec1dd803b0c3501061758438804718b41f383e5064208ca009c00b0d7a2dac0ef843505de1f8c1768b2500f5002e35e82c30456004c48a802300160194513400b8a2e0104005832100220d82020c041042e0da2032c67d0b3a11b2011c0130d7a008c3f18b250c3601ec0f383f10692097a011c06502ea008a032c0750026019423e822b0d7a1aac03f86330466008c17d82fd09b2186c1a3834904c61ebc18480898112216203fc65f00ca05c4011c6bd0d56134c4e488fe8027019435e80230c120ebc2628013036e002a009c0650d7a008c304815d0a0e0ee403d860f075e131423e82cb045601fc06e8013002204bc32f83d708b205dc05640138d7a01942628023075e18240db86ab10c61f0400984d3078d037606e80df001e0754639407f8d0a197c0d3801106ee10dc06d4023804601fc33e85ad00ca0b2c161811103de10dc63841ef89a600a40f7842108b907be26986ab02c600a40a583c88223134c26283210a12123c1e78343068a18e405180db00120a2a011c6ab09a6008c284834311fd008e269807f0c1619f42d68507098a019423e822b058600a435e86ab06b604cc0888c7300b2008c131411188da01ec22183d3096a115c1b2407f8d7a1b8a032c6bd0d0601fc03286e280ff098403f4065874200a40f7847b0222122c22d822b058607fc1078369181626fc005832100221954032830507c628720ffc1ef08f6122c285801283df1af4341827105960b0c35581ff060215340dc831d06620bfc13988a705662134537880703dd09ce01486ab05860b2c0ff83010372153418e82ff06621af4341827104e609b437184850a2618541a6834f107e1edc28383aa84e703241598a390efe277c1488add04e632ec0f7884285ff116c4a0877d079203244eb8adc83ff0b2c01482ff067e1224215848303fe1daa241c2ff00520b2c19f848908560ccc1d982cb04560b0c246805b04ee120a246c2ff00520b2c19f84890856121441f4489930a2f2411d44858d56134c3d744838d7a0acc1bc808885ff1aac17f894f09a6120a17fc2cb04560b0c01486ab090a25944a0877d079209dc17f448580520b2c11582c307ee134c24243b3876622b2242c6bd0d56230c46488b9113609dc1bc81628907231415788a886b70d4c577835a88af327c2a841118222115c2ed448184da106223ec6bd0f1111e647b83c888eb10ac01e447181aa2a0a231c57b0b1a0bcc29543fd81aa0e6c1fe446186b20d4c02b83bc814f17243f287ed136227e43b981db135e029c443445d879a04442ed846102ee307c21f445782ee10fa069c5c30865013e02780d30239114e1e08885080d06fe1d481bf0871113e3f1861a8347101421a4137826e068a11dc1370925088e09b823a81bf04dc06f4131826e04c206ec13701b9054e0a98222889711e4111418b8316088a069c0d30445036606c8222829f053c1114197832e088a0cac19504450b06160822285970b2c11140d181a2088a220c48d044510fe34384ba80771a1c01d43a98d320ea221cc69d075110d634d83a888671a841d4442d89560ea21c8c3910751107e27183a8881f17841d442f585ea0ea2177c2ef07510bb617683a885ef0bdc1d4440d89660ea2205c4b70751102628083a885cb0b941d442eb85d60ea2202c5dd075110062eb83a883bf077c1d443f58d660ea21f9c6a907510fa635783a887cf19941d443e58cc60ea2171c667075109be2fa85f083db0a0c0f6413384de0b8a001c1c3000503b603a80ec81830bac06040458b1604ca00cc01900890d9e2bf8366815709b405543df887a1b5a1b4c59d06d108de35589b28153040405488f8828f00a40ad408b8116051a105c23704150f6e355883287971aac48540f387fe01645108c730f06063407943338eda21320a1c6ab128104fe0bb811a825304941af832d076a2d4c5888321066618cc07d410b89060ea204dc6ab12c9020621b809a806b11740404033857204a415d401b8c9611a433887ef0f2a1f944fc87590fe21c2c39e8a29021602fc0c18629027e050c15c8035003600ca1d9c3b3055e005446443b3859a214a1d8c27d0c5509c61dc827080c301841ab437f88760dfa1cac2bd0ef90c9e4a883f711a1070623e822281f711fc59340958952) (ReplayFast.packedGroup 6 0x28d4455813f846a1e0c02540bb82f203b41e4816b032a02ec096c2f7128102ee0ca80bb01970b043be40bb92f20014234813504ea026c2c988331216070c00c864f14a219d405780bb01961f943f58ae9195a189427b84f900b20f7436c811d025a1d5c510833d08bd04ce00c812183be09b401140ed87e619040b5809705960f2413b8019143201cc0768940821f001c06b87f481db28d404a40738136070c00c800507b205cc4a78a2100b201ca04acb6b07e60164040816501ee09cc21c882d027e01ea039c33f070203ca00cc095000a026c0d18559003201cc45a82fb07120b0444e407382ea070c08740198346026c04a8005059606cc405889f107e01cc00c815a80e702540d181b3107e2dac1f9863b04da1ebc17581ff008205041858109080205b403d8133114e099c090807310c60a142068373007a03b2099c1a30c7602540d9883f0f5e05041f9826d05d60c2c5b5804102da01ec1ec827102660a64206803c83670acc0358a84834702540b5817987d219020b5c01711fd05065b583f305da068a087c59316a1043607181a0812b026c002816b02b604340bc8557012a043c17d88b4821f005404d800502d6056c08681791136155c2c5809500b213d41f98b6b058603f413e821f114e10dc08781b9028200f45d787d50fb6293c3b98519063a0d541d085fd0b86059407b843482cb00540cd816482832dac02c83cd183608bc0a081b30f6e03bc51d422f96d60fcc135878301ee0922087c09b02d6056c087810c843f05e444f880b0aae162c27a846b175e2d443e987d513ea06f40e289b1135221bc16281d101720c7c366874e821b026c0b5815b000a0f2400a810d119e025402c81c3104209d43d28a3113be1fac14885a5015e03244bc8941146a0fcc5b588ab050e1d8441680f70d6e103c21a416b8136001404a8059002a13d413683f5068602c463981af05f2075c0be818d03721014227861508660e842bd849b02d615643bb879b0f4626c43ca85430672016413187cb099211ac35a416b802a043446783f5080a10cc136861518e606e402c80050792098c13a816b05ce088a0b5c683046e139c206816b1281025602c8015032a02c40ad82cb043e0bdc0bc88b5012a229a10fc2cb002a01640ca80b102b604344bc83c90b16070c4108a3107321fac0578c3511562502086c3e9155d02c613683f5035e0c2a033c0af08d6063c28d821f13121c9a00cc4f50aba162c0c18baf16a21f4c3ef87d50fba1f6c0de81c513621b944d48a4f0f2a1dcc28c898b035608bc1c28325003202c43a4810d0e8e1c641588066845f074447e421f82fa061409e81150442087c071822f08a50bee2c9899e850700541db424d87420c740f74249881610e20f7c35d08ea0d5a0d7c24905f1069e0f082830e7621520d0c1d7053503964c5845080cf019c072833a831f055c2518af6812b11a40a4404d8d56233a002c04d000a0b7c3e84005800a2dac0888095009904461c8804103de069a04aca190f5d01360028391022600540cf804d085e0fe417f84e0809b00140898391033e2dac02681a106150136002809b0226067c00a82cb16d60e4417782ed05f609341a380950216109c0d7818f0222206406f8863001201340f8841e868f001417783470225093617682ef0722044c16182cb01fa067c11580150052056c5b58347012a042c213818f02222064057824d08d90d1e0cf801506090bfe1bd8565085a042c6154273881210d2126c225083d03161e482ad119d01b617f809a800b0e4400282eb05be09ca002c00500ea0c22002c00505be069c121826d069a056a002c00500da056c1368347018901b6002806d0722026c1268349069a067c597864f18120ac4421434d813601b42ae800507220c2c1288783085a10cc2e18a9d05b90d2631d82430691093631d8391049a0d26185819f11fd0936171839103431e0c2168438800b0d2407b81a1072200141dd812f09c903f602d889c800b0d2407b81a105de0bac036863b0722026c0ad855d0b0e0934002842711fd00162ec8819000a116c1d086770fda1dcc2fe85c301fa0ea21a4c0f705de042c175806d049b068431d830511fd01b61a6834900da1aac1c88859033e0c2c121834f07220934111434f833e159421e814f09c10d2635580170f5e0d221a6c6ab002e1eba1a4c0f700da1aac1c883df10b101b6216878300da0b7c0d34347880a0372036c7d1085a0d1c1c882eb05be01b21a3c42d07220d24036819f068d0d26216810b01ee06841828347845a2162069c42d01a505461cd8199085e03541fe84dd069e05421a2c10b03320e44212860d000a138407b83ad089610e41f287c0866310b427043098d5625e2182c059087a30b41bd42c9876a0b242a243018d56005a17fc55d02b50bde06a88aa847b079411e42f58226216a173c2e305ea068a011c3f5164a2af401140ad815a0cda013c42f004d0b8616f81a704861e0c111842d05c6010216fc2eb072200540c8868d03ca29a415289e9050a010408580fe8593019426f428b872206641758273861609b43c1842d087210cc31883e50d82193211fc26d072208fa059c2cf11e202ca130c2e50869025623b819f0129097e60d805904c5095e32f89e281370ecc04d424d85c610e211fc1df0c362af41dd8022832f065c03d40738c72)))) (q (q (q (ReplayFast.packedGroup 6 0x26c0038023000a002c3358571151e1f940ad89f9087609b4111836d11461ab430d400b800e008c0ad802901d9001e00280230c76026c00588b1000e00ac41f87af0552134a015c09b000a2a3c3f58a310b26001404d801504da016444d8c7304c60fdc0dc802f11521ddc2ea4007801622c401180270c7622d4003883f11fe060c009826d0d7a00ac0dc81fb01c208040f081e500a2236c3db402b800a026c2ac863d0fba1e543ea8a4f0fa626c45a881c90af6165430e86150742170c03f84ce800f002c00288b1116a008c013801511360fdc454826d002a0b0c00986bd00b20d0c639842b035e098c17c824b1392001c015802f0c2a04c408c835905321a0c33e841108261162005c023000a009c04d863b001615c40ad82af05b2024426988fe8123039c05d400b804e008c31d82b302b6002c47f802102e9002e15780050122002c1274091802a026c0e18005012218f43ea8a4f14f60c3418e8b510b2a13d40e487dd0f2a1f7c4ef87d30e7a0abc15982db00ea1af4161826d01fa32ec32a8add0d4e0de405780c7016e0efc05d81f305120b3c1fd8ca506150246157800501361564005809111a1039e02c843704da01cc131802b18e5009e0028023013618ec01388b101ce164c0878afd0fd627d40a4816d91fe054608f863c8293001404d812d8b262bf43f589f50c7a026c2ac843d076a10ec19a8336821f008c00280e70136164c01388b10c76043c41f87af0dbe047e04d855909a5043e011802701ce026c2c988b1000a192c136801511360fdc454810914ae071c453845b08e1042604d8559032631cc01785d481cf009c16588b480ff02345b24027800a008c31d809b004e192c2b88a8f0fca27e40ad80e7021223fc13681e903da01fc1c581d482130abc21d810902a202ea084c001066d039e0028023004e026c15982af0ae2056c07384d31081039e002809b151e1fac4fa81c3055e1f942c981950c7a039c17b80ba81cf0014325809b08d2305c0668511051a047a04ac2b305e9009e01382cb059a216a013c027004502464508059034e07542ef80f10121009e00a82af05962342011c6ab002e23fc073809b0792008c04a80050c9604d413a80d7128225cc136866b004e001404d864b01ae250434a87f113be17e4057806681cf008c04a8135002e25cc0b5809b07920014325827501ae2504136866b01ce009e21d802681cf026c27a83c9000a192c13a80d7128209b42c981c30d2a11bc3f287f10fd61fbc39c89b113be28c43ca8a3500b20d0c17c85f90a3e098c0eb8079015e0c743e5810f0232018419c817d01c60e842a384cd0535035e2c980c9148626ec2fc40958d560c2404a8941002e23fc4b9826d0026097c02c83cd04c600f43e5409586121aac04d897300520f2401180c9038604d400b8275159e05cc396894f0e72039c13680050586288402c834301e61df413181d7005631aa011c0190332056c355801711fe159447f814f066d00661e482cb06120014355813504ea005c04d81c3151e23fc3f8819513be17e409680af000a192c04d859308d232b437784f5144201ca002c0190486042401180d70d560f2404a800501361ebc17584190ab20914606864f01f9035e01181030599014e06780d70f6d008e04a8019000a026c084846f00a605240ad80230c9e091407e402388de2fd4011405382120f243b58179003205b400c817f003209dc02983e912820c1c12188ab1896072c6394053955e025400c800508de026c2c386770fde1e543f58a310fca26c439c81351282065c4a0824300b228d4029817d033620b407b804b09ea32bc0dc81f903ae092c2a1854108660ce41378b5880a7090c455818b00a5065e00c82430136155c63980670317072c625416d8d5605b40ad41798ed600640bc817f848a1df20bcc095013600640bc815b0b0e03243f081b9021b090c639405386160b3c07b805303f2043408d41798d5605b61fa8269002e01646398023044e0be409fc4050c2904ce4a0819505ed042600c821081730bac0844095817222d4099885b056625e404a8640826703b418440ff889a06fa073c6ab01cb03143b540b9803208aa011c1df04d2008a04ac3e907e625e2039c059027e0472033c1f511550066002807301ca019c45a809b0266006409e806d05f5019e09980e500e618ec00c800501360fcc5b5801300da019c47f82eb03d2193402082ab050a05dc0bd80fe80cf18f43e987df0faa1f743928795058603f400a889b002622c42c58067114e10dc04a406780b2293c4d48b3504fa227c405846b017221bc18e8323063e175445483c10f020d0403381bd01cd04ce03980e5059622d404d813311620b04274889c82cb062c0cb413d87ea077c11182e304c10396072809b038601cc31d8019027a0acc47f885b05d6164c240806d0f3904f6072809b038601cc00c812100da056c2c58579165e03b600a807481cb01cc0d982cb00e60064009810300da026c0e1800502b6162c157863d05b61f7c3ea87dd0fb606c43928a4f0f2a1dcc06480c7016e0c4c022851b035613e436780e502fe04f43638253044102ee00a88c280e705e41e480ed017605ac0bc809b038600640028979026a09d4039894102da1df417182e5036e056c2d287f113be0594148416d928211bc2c981c30dfa0596057814180b2) (ReplayFast.packedGroup 6 0x1c13c8035079220cc485813500460324025877d00a6002c0ad4053800a0b4c13a809b0b0e31a427687e50fe21cf44fc89df05420ae404980028097001c1224035804600d401488a705660abc05d884c806b012c01a809b0c76001c029815b11fe091407e8a8b0fd627d40a8405388e6001404d855d0101012e0348035806a020c029808d0096056a046c005013602062c381c680a7012c0364035800e11cc040402b85aa17443c2400395ba048c0014029805200ac02c86ab000e001404d819f0aca014c13c80351895014e0cf856506be01640478007000a026c041808d00a600d601a8b9f051d023600a800704860abc14f8c72805708b40b5802b00d1020e0038081845603b2034c007012a20da015c0290056026a014c15b0052012e0cf80ac80531aac0b5815b0876001c13480050052192c04d835f0156037416480650b86126c1bf855900d100a60ad86ab001600a4024c8b502ea25e2022c019004e0114024815b0096001c134883f0102134c44d408188d20014325809b09ea156452b863d0af616042c887d30faa1f744d889a90f2a00e4590820f011a2d942e185d10c2e219c1d0815e80cf236c3e4404b8bf60126234800501360acc15788410dde125c427855902f50116013801902b6011400a800704d2001404d805906860b1c44d80491576075c1fb87b711520f54215810909ea11e404e8380808b001c1348469000a026c0dd84970ab2012a013c045004e22d2022c06700320114003801500ff08ac4684067855e006635583c900320b3442c4027800e08aa00cc6ab003225040138135000e090c0028049032608441188329129d009e09a8833004e026c27a80050c96001c2c38557014e0a72013c059000e0f2409a827508d2090c002809b02b60d0c63981ad0dde263c0248cc30f8e28843f8808f13be009c0ca403583c60a3a017cadd162a2d02011c00704210066003822b0611001e01180190136001c015c7c50009008e0028035116a00ac00380190bde01b404d858b0046229c161889d005e226c00a863d0fa627e4059806702f6193430185a30c6e0a1415f831680cf001400c809b000e17bc036863d0fb61dcc3ea8a4f0b16172427a8b510bfe02042fe402f916a0b0c44e83f906be0d8c01782b105e900be169829300b2067c278811b09c20e840bb87e7005a0c12011c035000a22d444f802b000e00642f7806d0136162c011889b0586005444e82f505962ec405f87d30faa1f6c59a89b113f226a452780670166111c1f0831f0d8a1d4c38e802f02f607a419e88a9187a0aaa017c007000a006404d858b16a223c40da81bd03b9008e01a88b50056006431d829311fe227c0038005003217bc0368059087a067c161811b113a038c1698023005a22a41e0863d005e1f4a01ac02b00320acc17a80150136001c00c85ef00da162c55981c3033e1594057838e805700ac0038005006a226c00a823880cf001c002809b09ee0d9a01ac007000a00642f7806d0136162c0e18b51006a01fc0338083012205ec4a8409185660082041c8d111860574462407f81360064003858b000a070c5a885ef00da12845d885790fa61f543ed8069166a27e452787730b9a2b5c28d81ab0c4a100c153888480cf02ec0e18b510c7a019c05781b0806b006401a804595660acc19740358136001c2f7801900da070c2c580050c7a1f545278045063a32643e98b3516a2040c16d80350db61d4419e8be5050500ae002801907ee0a4c00385ef00da026c31d858b0c7a1f545278c990056202c4548083006f23fc016c5d50856064c016807280570abc00c402781920a4200cc6ab0031008e04d8007000a0b4c0938037004d006600c83d9004600ac03f80050c96001c04d8b710fd628c42c585c909ea155c2148c6717de020628c81c5039d00ae09a8023000a192c003809b16e220cc485802b00ff008c09a801700320f64002864b000e026c5b887f113be0f2447f8275111e050200cc01900462504002864b013604d41e4827501ad008e0118017026a25e4003809b079201fc1b182c307f21df404882ad06be0bd40cf808106f61eac1824091844a23fc057868880ff0f2409a82ad121620cc09a83c900fe001413a809b03860f6442c80810282253c05782910e5a27e461f809680ff0014003809b11ae240441083a70746094c3cd89b113f206d414b86e8805f1ce439e8b3519020a8413f8407040a061a013c09b000e155c27a827d000a19542c588f1024e165c3fb87fb03b21dbc3b881d08047250400b813512f20064002809b0792070c13a80c905221cb439c802311fe067c21e8059058615941bd808f0efa037c071875f1891008e003809b0792006409a82750386250406482910e6626b4410800502e6253c00f80228033006411680050032066400380270c96026c5b887f113be0f2409a816b04ea223c2b2402b800a1fb43b987eb14621f944fc89b1000e192c04d858b0b9213d42ab8caf135e076c2ff85fd04260862013c027045a00aa013c005000e007c0138a4700570b2c4bc4023867e008c013cac310b1008e1ff8a2101e601641c0400b825e0cda003c0050136008c31d8007001622c401488b5151e1fac4fa816d01360014014812d1169002e013809b004618ec002800b005619ac2b888ff0892088a015c00b000e0254011400b804e)) (q (ReplayFast.packedGroup 6 0xae00282850c9e0cac3f787950fd62ba43f289f9166a1cf4405889f08d200ac37681051152121c390807d059e1b243638c8504fe00cc2c280c30dcd01161368095016e1edc0708831007f01e446d400d801a00de1998940804718b431a80350b11003647f8017001a00860b7885a801b043401380210566020400680230c9e0b044214023800a116c034899b01ae056a010c10d0482003422081c110c600d404d856f01160c643db82850119004e0868243024e02540fd809701c20c6c0f288da801b0434013810107f601b418c40058d56008c002800d033e0084009400d801a0392016c10900b6204a006c005001a0b2c47f819f0043008401f80fd087a01642b28025811e037a006c045006e009403a8021000a23fc157819f072208fc461800d02b603242398c550fd62ba44e5802d1189011603a864b006e00940108005008a056c47f82af000e00b421e88c30b1a23141328021015e01cc61c4045800a10ec136854500ca0cdc47f4037808a22d40128021114e11cc002823f02b623fc0038a65006d011601288b50042229c239889b000a263c3f58ae9056220fc01bc19f0042229c2b28a450089009600288ff0027066421e8059011e013c3f4807f07dd00160098005008e03140128858800b021c00988cf079209d40108941014a1df40028037129d001632a82d3078230fc3ff87f70ffa1cfc3b78787054209fc5f28209067a1d5400240a58586011a043c123008f0084009894112f2021c067812112e623fc41680070c9216343f287eb0fda2cd4574877300422504234803f005a01644a783c116b62e1c18e80af022a038c5e78339067a08cc1ab87470b860e843d880470bf9021e00988ff12f200844a086ef005a253a012c0870595004e0098025059623fc043c0cf105a008401f80fd005a0164043811501be028c05280ea810f0fcc08480a905de05dc21c40258042004c01288c311a2226c47f8037118a0f04067882d0376000423480590242056c324858d0fca1fac64d8b3515d217cc5ad8781063a02bc08a80e310462f3c0a98339010e0d5c1c383bc804b004c03a87af11fe0abc01b88a9000e00844538469019e20b401f8059004a04f40ad8c550b1a1f943f587ed0fde2cd457487730f2a2d6c3c0818f073e0342012c0590042229c1e08469019e20b401f82c1113a193c1958b7f0fca1fac3f687ef015e2cd457487730f2a04545ad818f01c60c745e78339067a08cc1ab87570b86077c1d0871102b62ae40c4858d0049034618e80af022a038c5e78339110a08cc1ab82530435033e20480ce8027050401088ff0292226c01688c51176230c00980d105860b2c45c839d0eea23a402c84a10782056c59a8be516120ce40a180e308ca119c3c8879313520f0c3c0884b077905261fb82af0089050e151833d0b8e0a520a0c021006e052c0b383270dde2b6a067c1e7019d008635580230041020e041837680430064010413b84460adc38f402182c61aac010400382e2000a09ccc5d000504c62318002825b11f400140fb81f6000a094c129000503a60748002824f0bcc00141258d02000a091c2b50005047e1b58002823717ac001410f96f2000a086c19d000503ae075800282130c540014103824a000a080c3eb000503f658e800281cf2bb400140d9917a000a037c06f0005035e588800281a3096c00140cf8bda000a01fc03f0005031e1b78002816f2b3400140b38c7e000a056c5d30005029e6268002813b0694001409b9446000a04bca7f0005025666080028127303c0014091921e000a002c00509fd023640e800281172c8c00140858b36000a041c5a1000501fe0e6800280db074c001405b8b66000a026c5290005012e2958002808f00142af40358a06000a018c34b000500a62d38002804f0cb400140218042008e1cb800280431ebc41f80198116000a006c00305e6090c10081010615001e0188002800b143c001c003001a0f2a001c003001a0c02001c00d00520064006804d0d56001c115800d0792008c4bc809b0052001434a87f113be0ab43f289f90e7a1fbc13a846f0c96008427a89db1066009c003804b00b60b4c15c82a111ea2d0444382bb190a173c09186f70df6000c37587290de21b5406381390276011c12c83a501090086010800d0099008600683c9004200d450c8308806b003401a8859001a009c00381410316043201ac00d0105008613a809b000a003401180270052001c32586950fca1fc439c873d13f2277c15683db0d562164010805b05a60ae41508c3f1682285c15d85670406253c24d81230006108c20b80c701c6082c0d4829a8043001c106800d004e312c0a0400d804e008400680bb001a0abc01388a6801b003400a8020801b00340108007055e01fc1578029000a008c003809b0c9630342ac8437021a01cc067829e801b0084003800d106e008c014846f0069003604d85590052001400680448043024404682b3004200a400280230136192c606855909a601b2048c007045600a4046883f0046001445a846f003e22c408f8496811b18ec47f4083855a0f22040c0d901a21f22034c44103822dca01ac4970009009e01483d9006a009a010c02110b5014e4218071109d011601688a8806b001432583d90052026c00c85b9008900a60298029006a050a029c6ab00a600d40b54053806a) (ReplayFast.packedGroup 6 0x2e0b58005002e004447f829300261284005855b175e01c404c87d30fba187c3288653166a26c44fc8a750f2a00e41888b0302c207dc38f8723161d002e000800b0022005c47f80130032215c426883f0d7a00a40968271013e13640be826d07d9006605e81830eda11ac114401785960002009c21d1151004647f801711fe0004035801f11fe000403582b302b609b406080b7012a1c843db4007804e001c000400b800a009c000800702b6002c0b582c3003e014a005c125004e0274210847b09160c84230400782121af40148267009a095c0114001800e08b40058001000a01bc005c00b0091003616f81108017002c000800500de002a000c015000a001c0cf843d0002000e02c856500060092005c00700160e4400082e111fd002e0b580050c96002c4cd800b0c96001c006815b076a263c3f289f9025e10ec26f84dd093606443f18bd30c350036003815b001a0d4447f801d14b21a32006c005000e109401e8001006223fc00e86f901ba088c17e81910d1a1a2c123824b050214544f482bc8017002c0008473006d002e002800b007a001c0008013001a001c23f839106be040c0138001021a029c1a9805700a212b407b83190866046c06d80110ad6026a009c005000e04a40ad800b007a000432585c9001a116c33887e513f2221c16780050fda1dcc094815b06be009c1a983a109aa135c0b5855b18320c2a006c35f023e031c31983d10019002e003835f0252040c00083cd01f6006404e845b01d2056c009800a80330d7c1e680fb02060e4407a810b0c1a0c8407b8214802705ac002864b131e1f944fc8887059e0acc5b988ff006a1c84006c0fd01b5002e00283c910c6156c01a813117ad001e355800712f203b400540078026002c000800d129e0f2409a8019000e09d44a08173073a06e45748c730fd609b42d2815a8027002c00a800b00320004237800d0016001c009889b118a230c0648b93003623cc311815b052209b40dc8c7280270004005800700b211bc0068021055e052a006c00b001a03b44bc400d801a0004005801912820f240648059000e03cc09a81b904ea0a4439887eb0d2a1694009805e801b0034005402b84e203dc124802a801b00042378059000e0034010c0130036056a009c005002a09b41fa822305ce0be2006c00500b20054237842b0c96263c3f587ef15d21e54019899b02b609b40738abb0fd203bc047811902fa02bc268824d1471002e02480050002002c01e816b001a0ccc22188ff002620fc4278c390dde190c5c980b90ab6193c0ad884304da3104178809500cd004e002846f03060acc05e88a90f0208a41e08ae9135230143c987d5113a31145d782e30936056c1fa8040801b00140868027000211bc005803d11fe0a4c009801b02b609b437c8095001a200442787c9050a008411e88da804311bc325898f065212843f28a070a3a27e40ac818502750036002803d056622a465a800c80371434002400d85d60434013826d07ea1be404a830b0f6e00fc09b400b8092001400588ff000211bc00b8333001a30e415986430ab6056c13680b7012a1f241428721090e0bac07081b901990036002829307fe20fc05f86430ab622c4022807f00da1edc14280f90e42121c55b82eb00fa006c44e400b91fe0004002842101d20274013800b01b6024c028809501660e34030826d0779002e3908c8d05d20bac22a843e80030004523804300030034010800112f2002c1c88345087a066400b8565060a053c198400b800e001409a800b12e605340654001800203b40104001801a008400a80050076056c003858d0ab610f40cc8033008e226c0008059011e02b463982510f060dc4216839109c1011e00280070076056c2ad843d0332011c1c882c1055e013c10b889d011e05143f487ed00fe2aec3b980e104a21e0c07b80d305b9011e00280070076056c0a682c10a7900ee21e8337076a10ec2258740804305ac010800d11fe08440028199051600740ad855b107100c601880aa803b0014055843b04da021401d830a801b003402389790792015400b88cf0266242c419819500b625cc160877d00c6001432487eb0c9e0f041d884fd17262ba42348b5b003a1fbc3ca87e5166a21940c780650da6095412986ba80c701644a78a2100c5019600286490fd6193c1e083b109fa2e4c574846916b600743f687730b1a219403285ff03561b4c2e586ba80cb001432786490fda1dcc3f58ae90fe21c943f28b350b1a11a41e08b5b17260ec464d801d09f614e429b8221176a1fcc3004063811e043c079405b800a016413680b118e61bbc0878a21011d011e0068015001a011c02a8075002a0014234805b0a1a056a02dc195000a016413680b104022aec07386ef00c60abc056805b0605018e45487b700b710ac0474055800e0032023c19500660a4c05d8027086e03544ff804f022e047431b831901e2015459e81eb09b20a92019c0190d6900ae3f1813f00f5003647f80170042001400688ff058211a401582b3108609dc195864f0fca1fac3f7899b0e7a27e4574879502b6219413680b7012a1f241428047050a193c40084690dda1bbc031884f090e1c8403e82cf006500ae002800d08d2084447f82c1107e2274195864f0fd6266c574815b016a09b405b80950f6e0a14015804785d60fd411e81650615))) (q (q (ReplayFast.packedGroup 4 0x46401781af086202840518394802300440034013800e0054003800d000a0004009801105960b0c00b803301922ebc15787df0faa22e44ef89a915ba0e740dc88c5045e31ca00bc0050002004c1f982c300b20044165855b0bde08ac08488a7113622742358baf0fa61f743ed89f50e721e543b982c50036005c342801904762a6c1c181ee803709f40aa82d102ae06840834019800a0dd407f4017800a202c44f857b012211144f2825104a606bc3918bad0615004e0028017002217242ad8033175e1f4c3ea89b113f226a400982af073a03241818a3901b210ac18e853f06722e2a009c0050b92000444d8b41098d00460ad8005000200a4103400d800a01bc003c16b0002001c08488ff001a001400080070226002c0a3855b059602f41b1822b021217243b68baf0fa61f7c3ea87db13ea26c44fc870b13521dcc187801105660b0c405889d02560b1447889eb05ae1b840c0825500ba2a8c2ff401186fa05a2005c00106c600b4084810306be0fe40418392800f05ac0008089000a001c000800b05960fcc084818311fe010424d801302b604b4008844d047600f42218bc8802700145d787dd0f2a132c23581b3114d004600083f3021200a40154007800a000400582cb000e0fcc08488ff05d607fc09286c108360c2c03b8079026d) (ReplayFast.packedGroup 2 0x1e0c12e80f703e204e40c6800f0012012c06f86b9078a10ca00cc00500b200041f98109045e2e9c0d782f9049610d200bc00500260f2400888cf001a250448588330002005c4a7827b0595005e002800700b200442e488cf001a2504000810907fe10ac07980630372043c0ca882d031a03bc064825d020e)) (q (ReplayFast.packedGroup 1 0x240cf843d0016000400182ca8013001c00a800500260f2400b8011001a25042f7800107e6233c13a800700b20b2c00c894f02e606e463980e103fa) (ReplayFast.packedGroup 0 0xd56001c00a8005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2401419 : (runProg 6 (evenMask 217) (s2401419,get4 s2401419 0) p2401419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h58 h59 h64 h84 h90 h92 h94 h96 h100 h116 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2401419 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3895,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R (R u84 Z1022 84) u92 92) u116 116),Z2181,(R Z2883 u64 64)⟩,⟨⟨(R u7 Z343 7),Z4000,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 Z1274 121),Z2367,(R u94 Z3200 94)⟩,⟨⟨Z545,Z4092,Z545,Z545⟩,(R u96 Z1641 96),(R u121 Z2516 121),Z3439⟩,⟨Z769,(R u101 Z1932 101),Z2758,Z3716⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3922,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1102 u30 30),(R u100 Z2251 100),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z418 65),(R Z4021 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1384,Z2388,(R Z3262 u123 123)⟩,⟨⟨Z602,Z4121,Z602,Z602⟩,Z1730,(R Z2567 u58 58),Z3519⟩,⟨(R u96 Z804 96),Z2011,Z2784,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3943,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1163 71),(R u100 Z2269 100),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨Z454,Z4040,Z454,Z454⟩,(R u96 (R u94 Z1529 94) 96),Z2437,Z3307⟩,⟨⟨(R Z677 u30 30),Z4137,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1817,(R Z2616 u59 59),Z3610⟩,⟨Z881,(R u57 Z2067 57),Z2804,Z3826⟩⟩,⟨⟨⟨Z267,Z3963,Z267,Z267⟩,(R u96 Z1217 96),Z2333,(R u121 Z3138 121)⟩,⟨⟨(R Z492 u90 90),Z4058,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u96 Z1581 96),Z2476,Z3335⟩,⟨⟨(R u7 Z722 7),Z4153,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u37 Z1875 37),Z2700,Z3668⟩,⟨(R u84 Z945 84),(R (R Z2141 u44 44) u58 58),Z2847,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3902,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1032,(R (R Z2195 u44 44) u59 59),Z2888⟩,⟨⟨(R u71 Z364 71),Z4007,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u121 Z1280 121),Z2371,Z3226⟩,⟨⟨(R u28 Z552 28),Z4096,(R u28 Z552 28),(R u28 Z552 28)⟩,(R u96 Z1652 96),(R u121 Z2529 121),Z3456⟩,⟨(R Z779 u32 32),(R u101 Z1936 101),Z2765,Z3733⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3928,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u94 Z1122 94),(R u100 Z2257 100),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z427 65),(R Z4026 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1391 u92 92) u123 123),Z2409,(R u96 Z3294 96)⟩,⟨⟨(R Z621 u5 5),Z4125,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u100 Z1749 100),(R (R Z2588 u116 116) u122 122),Z3546⟩,⟨(R u1 Z823 1),(R Z2033 u36 36),Z2791,Z3786⟩⟩,⟨⟨⟨Z178,Z3949,Z178,Z178⟩,(R u71 Z1172 71),(R u37 Z2291 37),Z3105⟩,⟨⟨Z459,Z4044,Z459,Z459⟩,(R u96 (R u94 Z1541 94) 96),(R Z2457 u44 44),Z3311⟩,⟨⟨(R u94 Z694 94),Z4141,(R u94 Z694 94),(R u94 Z694 94)⟩,(R u100 Z1851 100),Z2632,Z3632⟩,⟨(R Z887 u20 20),(R u57 Z2080 57),Z2811,Z3830⟩⟩,⟨⟨⟨Z287,Z3969,Z287,Z287⟩,(R u96 Z1223 96),Z2341,(R u121 Z3149 121)⟩,⟨⟨Z519,Z4062,Z519,Z519⟩,(R u96 Z1585 96),Z2483,Z3351⟩,⟨⟨(R u71 Z736 71),Z4157,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u101 Z1890 101),Z2722,Z3691⟩,⟨(R u84 Z952 84),Z2145,Z2856,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3906,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1072 u69 69),Z2211,Z2900⟩,⟨⟨(R u71 Z368 71),Z4012,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1313 u30 30) u58 58),Z2376,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z577,Z4102,Z577,Z577⟩,(R u37 (R u1 Z1677 1) 37),Z2544,Z3475⟩,⟨(R u96 Z794 96),(R u37 (R u7 Z1962 7) 37),Z2770,Z3759⟩⟩,⟨⟨⟨Z87,Z3932,Z87,Z87⟩,(R u7 Z1135 7),Z2261,(R u121 Z2941 121)⟩,⟨⟨Z441,(R Z4030 u90 90),Z441,Z441⟩,(R u28 Z1404 28),Z2418,Z3298⟩,⟨⟨(R Z646 u69 69),Z4129,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u100 Z1754 100),(R Z2592 u122 122),Z3566⟩,⟨(R u65 Z849 65),(R u100 Z2050 100),Z2795,Z3793⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3953,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,Z1182,(R u101 Z2310 101),(R u57 Z3116 57)⟩,⟨⟨Z473,Z4048,Z473,Z473⟩,Z1565,(R (R Z2461 u44 44) u64 64),Z3321⟩,⟨⟨(R u94 Z698 94),Z4145,(R u94 Z698 94),(R u94 Z698 94)⟩,(R u100 Z1859 100),(R (R Z2644 u116 116) u123 123),Z3644⟩,⟨(R u84 Z903 84),(R u121 Z2100 121),Z2824,Z3854⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3973,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u96 Z1228 96),Z2346,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z525,Z4083,Z525,Z525⟩,Z1590,Z2487,Z3384⟩,⟨⟨(R u71 Z745 71),Z4161,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u101 Z1896 101),(R u101 Z2736 101),Z3703⟩,⟨Z969,Z2156,Z2862,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3917,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1077,(R Z2220 u123 123),Z2909⟩,⟨⟨Z387,Z4016,Z387,Z387⟩,(R u28 Z1347 28),Z2381,(R Z3258 u123 123)⟩,⟨⟨(R Z596 u92 92),Z4117,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2562 u58 58),Z3498⟩,⟨(R u96 Z800 96),(R u101 (R u71 Z1988 71) 101),Z2778,Z3773⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3938,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1146 7),Z2265,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z447,Z4034,Z447,Z447⟩,(R Z1469 u30 30),Z2430,(R u96 Z3303 96)⟩,⟨⟨Z653,Z4133,Z653,Z653⟩,Z1765,Z2597,Z3572⟩,⟨Z864,(R u100 Z2056 100),Z2799,Z3811⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3957,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,(R (R Z1204 u20 20) u32 32),Z2325,(R u57 Z3124 57)⟩,⟨⟨Z484,Z4054,Z484,Z484⟩,Z1571,Z2472,Z3327⟩,⟨⟨(R u7 Z713 7),Z4149,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R u100 Z1868 100) u116 116),Z2649,Z3661⟩,⟨Z932,Z2117,Z2837,Z3861⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3977,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1244 57),Z2359,Z3186⟩,⟨⟨Z535,Z4088,Z535,Z535⟩,Z1598,(R u57 Z2497 57),Z3390⟩,⟨⟨(R u71 Z751 71),Z4165,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1905,Z2748,Z3710⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z2167 u122 122),Z2871,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3896,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1023,(R (R Z2191 u44 44) u59 59),(R Z2884 u64 64)⟩,⟨⟨(R u7 Z344 7),Z4001,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 Z1276 121),Z2368,(R u94 Z3204 94)⟩,⟨⟨Z546,Z4093,Z546,Z546⟩,(R u96 (R u94 Z1646 94) 96),(R u121 Z2519 121),Z3443⟩,⟨Z771,(R u101 Z1933 101),Z2760,Z3718⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3924,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u94 Z1111 94),Z2253,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z421 65),(R Z4023 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1388 u92 92),Z2389,(R Z3263 u123 123)⟩,⟨⟨Z605,Z4122,Z605,Z605⟩,Z1732,Z2574,Z3524⟩,⟨Z806,Z2025,Z2786,Z3782⟩⟩,⟨⟨⟨Z141,Z3944,Z141,Z141⟩,(R u71 Z1165 71),Z2272,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z455,Z4041,Z455,Z455⟩,(R u96 (R u94 Z1530 94) 96),Z2444,(R u96 Z3308 96)⟩,⟨⟨(R Z678 u30 30),Z4138,(R Z678 u30 30),(R Z678 u30 30)⟩,(R u100 Z1845 100),(R Z2618 u59 59),Z3611⟩,⟨Z882,(R u57 Z2070 57),Z2806,Z3827⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3964,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u96 (R u84 Z1219 84) 96),Z2335,(R u121 Z3142 121)⟩,⟨⟨Z493,Z4059,Z493,Z493⟩,(R u96 Z1582 96),Z2477,Z3337⟩,⟨⟨(R u7 Z723 7),Z4154,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u37 Z1880 37),(R u37 Z2706 37),Z3670⟩,⟨(R u84 Z947 84),(R Z2142 u58 58),Z2850,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3903 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1046 u5 5),Z2201,Z2889⟩,⟨⟨(R u71 Z365 71),Z4008,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1282 u90 90),Z2372,Z3231⟩,⟨⟨(R u28 Z558 28),Z4097,(R u28 Z558 28),(R u28 Z558 28)⟩,(R u96 (R Z1657 u92 92) 96),(R u121 Z2532 121),Z3458⟩,⟨(R u96 Z787 96),(R u101 Z1937 101),Z2766,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3929,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1125,(R u100 Z2258 100),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z428 65),(R Z4027 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1392 u92 92) u123 123),Z2411,Z3295⟩,⟨⟨(R Z625 u5 5),Z4126,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u100 Z1750 100),(R (R Z2589 u116 116) u122 122),Z3551⟩,⟨Z833,(R Z2034 u36 36),Z2792,Z3787⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3950,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u71 Z1174 71),Z2299,(R u57 Z3106 57)⟩,⟨⟨Z460,Z4045,Z460,Z460⟩,(R u96 (R u94 Z1542 94) 96),(R (R Z2458 u44 44) u64 64),Z3317⟩,⟨⟨(R u94 Z695 94),Z4142,(R u94 Z695 94),(R u94 Z695 94)⟩,(R u100 Z1853 100),Z2639,Z3633⟩,⟨(R u84 Z891 84),Z2086,Z2813,Z3833⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3970,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u96 (R u84 Z1225 84) 96),Z2342,Z3158⟩,⟨⟨Z520,Z4063,Z520,Z520⟩,(R u96 Z1586 96),Z2484,Z3352⟩,⟨⟨(R u71 Z739 71),Z4158,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u101 Z1891 101),(R u101 Z2729 101),Z3696⟩,⟨Z954,Z2148,Z2857,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3907,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1074 u69 69),Z2214,(R Z2906 u116 116)⟩,⟨⟨(R u71 Z369 71),Z4013,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1341,Z2377,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z579,Z4114,Z579,Z579⟩,(R u37 (R u1 Z1678 1) 37),Z2545,Z3477⟩,⟨Z795,(R u37 (R u7 Z1971 7) 37),Z2771,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3933,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1137 7),Z2262,(R u121 Z2942 121)⟩,⟨⟨Z443,(R Z4031 u90 90),Z443,Z443⟩,(R u28 Z1410 28),Z2420,(R u96 Z3299 96)⟩,⟨⟨(R Z647 u69 69),Z4130,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1755,(R (R Z2593 u116 116) u122 122),Z3568⟩,⟨(R u65 Z851 65),Z2051,Z2796,Z3801⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3954,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1186,(R u101 Z2311 101),(R u57 Z3117 57)⟩,⟨⟨Z477,Z4049,Z477,Z477⟩,Z1566,Z2462,Z3322⟩,⟨⟨Z700,Z4146,Z700,Z700⟩,(R (R u100 Z1865 100) u116 116),(R (R Z2645 u116 116) u123 123),Z3645⟩,⟨(R u84 Z906 84),(R u121 Z2102 121),Z2829,Z3858⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3974,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1235,Z2348,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z526,Z4084,Z526,Z526⟩,Z1592,Z2488,Z3385⟩,⟨⟨(R u71 Z746 71),Z4162,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u101 Z1898 101),(R u101 Z2738 101),Z3706⟩,⟨(R u84 Z997 84),Z2161,Z2863,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3919,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1089,(R Z2221 u123 123),(R Z2910 u116 116)⟩,⟨⟨(R u1 Z392 1),(R Z4017 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1367 u59 59),Z2382,(R Z3259 u123 123)⟩,⟨⟨(R Z597 u92 92),Z4118,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2563 u58 58),Z3500⟩,⟨(R u96 Z801 96),(R u101 (R u71 Z1997 71) 101),Z2780,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3939,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1148 7),(R u100 Z2266 100),Z3052⟩,⟨⟨Z450,Z4036,Z450,Z450⟩,(R Z1470 u30 30),Z2432,Z3304⟩,⟨⟨Z657,Z4134,Z657,Z657⟩,(R Z1787 u36 36),Z2600,Z3583⟩,⟨Z869,Z2057,Z2800,Z3820⟩⟩,⟨⟨⟨Z247,Z3958,Z247,Z247⟩,(R u84 Z1209 84),Z2329,(R u121 Z3132 121)⟩,⟨⟨(R Z487 u90 90),Z4055,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1572,Z2473,Z3328⟩,⟨⟨(R u7 Z714 7),Z4150,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R u100 Z1869 100) u116 116),Z2652,Z3663⟩,⟨Z935,Z2126,Z2839,Z3862⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3978,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1245 57),Z2361,(R u94 Z3188 94)⟩,⟨⟨Z538,Z4089,Z538,Z538⟩,(R u96 (R u94 Z1634 94) 96),(R u57 Z2499 57),Z3397⟩,⟨⟨Z754,Z4166,Z754,Z754⟩,(R u37 Z1906 37),Z2753,Z3712⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z2168 u122 122),Z2875,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3897,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1025,(R (R Z2193 u44 44) u59 59),(R Z2885 u64 64)⟩,⟨⟨Z360,Z4004,Z360,Z360⟩,(R u121 Z1277 121),Z2369,(R Z3205 u122 122)⟩,⟨⟨Z547,Z4094,Z547,Z547⟩,(R u96 (R u94 Z1647 94) 96),(R u121 Z2523 121),Z3445⟩,⟨Z773,(R u101 Z1934 101),Z2762,Z3719⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3925,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u94 Z1119 94),(R u100 Z2254 100),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z422 65),(R Z4024 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1389 u92 92) u123 123),Z2392,Z3292⟩,⟨⟨Z609,Z4123,Z609,Z609⟩,(R Z1734 u36 36),Z2577,Z3534⟩,⟨(R u1 Z814 1),Z2026,Z2788,Z3783⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3946,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u71 Z1167 71),Z2276,(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨Z456,Z4042,Z456,Z456⟩,(R u94 Z1536 94),Z2450,(R u96 Z3309 96)⟩,⟨⟨(R u94 Z688 94),Z4139,(R u94 Z688 94),(R u94 Z688 94)⟩,(R u100 Z1846 100),(R Z2619 u59 59),Z3613⟩,⟨Z883,(R u57 Z2074 57),Z2807,Z3828⟩⟩,⟨⟨⟨Z284,Z3966,Z284,Z284⟩,(R u84 Z1220 84),Z2336,(R u121 Z3143 121)⟩,⟨⟨Z497,Z4060,Z497,Z497⟩,(R u96 Z1583 96),Z2479,Z3339⟩,⟨⟨(R u7 Z725 7),Z4155,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u37 (R Z1888 u5 5) 37),(R u37 Z2712 37),Z3689⟩,⟨(R u84 Z948 84),(R (R Z2143 u44 44) u58 58),Z2853,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3904 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1054,Z2203,Z2894⟩,⟨⟨(R u71 Z366 71),Z4009,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u28 Z1291 28),Z2373,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z568 u44 44),Z4098,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u37 (R u1 Z1666 1) 37),Z2537,Z3469⟩,⟨(R u96 Z790 96),(R u101 Z1939 101),Z2768,Z3757⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3930,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1129,Z2259,(R u121 Z2939 121)⟩,⟨⟨Z436,(R Z4028 u90 90),Z436,Z436⟩,(R u28 Z1397 28),Z2412,Z3296⟩,⟨⟨Z637,Z4127,Z637,Z637⟩,(R u100 Z1752 100),(R Z2590 u116 116),Z3563⟩,⟨(R u65 Z840 65),(R u100 Z2048 100),Z2793,Z3789⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3951,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u71 Z1175 71),(R u101 Z2304 101),(R u57 Z3111 57)⟩,⟨⟨Z467,Z4046,Z467,Z467⟩,(R u94 (R Z1551 u90 90) 94),(R Z2459 u64 64),Z3318⟩,⟨⟨Z696,Z4143,Z696,Z696⟩,(R u100 Z1855 100),(R (R Z2641 u116 116) u123 123),Z3635⟩,⟨(R u84 Z894 84),(R u121 Z2093 121),Z2815,Z3835⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3971,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u96 (R u84 Z1226 84) 96),Z2344,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z522,Z4064,Z522,Z522⟩,(R u96 Z1588 96),Z2485,Z3372⟩,⟨⟨(R u71 Z740 71),Z4159,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u101 Z1892 101),(R u101 Z2732 101),Z3699⟩,⟨Z958,Z2150,Z2858,Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3908,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1075 u69 69),(R Z2217 u123 123),(R Z2907 u116 116)⟩,⟨⟨(R u71 Z370 71),Z4014,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u28 Z1344 28),Z2378,Z3246⟩,⟨⟨(R Z593 u92 92),Z4115,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u101 (R u65 Z1692 65) 101),Z2551,Z3486⟩,⟨(R u96 Z796 96),(R u37 (R u7 Z1973 7) 37),Z2772,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3934,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1139 7),(R u100 Z2263 100),(R u121 Z2943 121)⟩,⟨⟨Z444,(R Z4032 u90 90),Z444,Z444⟩,(R (R u28 (R Z1416 u20 20) 28) u32 32),Z2421,(R u96 Z3300 96)⟩,⟨⟨(R Z651 u69 69),Z4131,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1758,Z2594,Z3569⟩,⟨(R u65 Z853 65),(R u100 Z2054 100),Z2797,Z3805⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3955,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1198,(R u101 Z2313 101),(R u57 Z3118 57)⟩,⟨⟨Z479,Z4051,Z479,Z479⟩,Z1568,Z2463,Z3324⟩,⟨⟨Z705,Z4147,Z705,Z705⟩,(R u100 Z1866 100),(R Z2646 u123 123),Z3649⟩,⟨(R Z915 u90 90),(R u121 Z2106 121),Z2833,Z3859⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3975,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1239 57),Z2356,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z529,Z4086,Z529,Z529⟩,Z1594,(R u57 Z2490 57),Z3386⟩,⟨⟨(R u71 Z748 71),Z4163,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u101 Z1901 101),(R u101 Z2740 101),Z3707⟩,⟨(R u84 Z999 84),(R Z2164 u122 122),Z2865,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3920,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1098 u30 30),(R Z2222 u123 123),(R Z2911 u116 116)⟩,⟨⟨(R u1 Z398 1),(R Z4018 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1378,Z2383,(R Z3260 u123 123)⟩,⟨⟨(R Z598 u92 92),Z4119,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1712,(R Z2565 u58 58),Z3501⟩,⟨Z802,(R u101 (R u71 Z1999 71) 101),Z2781,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3941,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1149 7),(R u100 Z2267 100),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z452,Z4037,Z452,Z452⟩,Z1499,Z2434,(R u96 Z3305 96)⟩,⟨⟨Z663,Z4135,Z663,Z663⟩,(R Z1788 u36 36),Z2606,Z3589⟩,⟨Z871,Z2061,Z2802,Z3823⟩⟩,⟨⟨⟨Z261,Z3959,Z261,Z261⟩,(R u96 (R u84 Z1213 84) 96),Z2330,(R u121 Z3136 121)⟩,⟨⟨(R Z489 u90 90),Z4056,(R Z489 u90 90),(R Z489 u90 90)⟩,(R Z1574 u32 32),Z2474,Z3331⟩,⟨⟨(R u7 Z716 7),Z4151,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R u100 Z1870 100) u116 116),Z2658,Z3665⟩,⟨(R Z938 u20 20),(R (R Z2138 u44 44) u58 58),Z2841,Z3863⟩⟩,⟨⟨⟨Z334,Z3979,Z334,Z334⟩,(R u57 Z1248 57),Z2362,(R u94 Z3193 94)⟩,⟨⟨Z540,Z4090,Z540,Z540⟩,(R u96 (R u94 Z1635 94) 96),(R u57 Z2503 57),Z3427⟩,⟨⟨Z758,Z4167,Z758,Z758⟩,(R u37 Z1907 37),Z2754,Z3713⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z2169 u122 122),(R Z2880 u64 64),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3901,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1028,(R (R Z2194 u44 44) u59 59),Z2887⟩,⟨⟨(R u71 Z361 71),Z4006,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u121 Z1279 121),Z2370,Z3211⟩,⟨⟨(R u28 Z549 28),Z4095,(R u28 Z549 28),(R u28 Z549 28)⟩,(R u96 (R u94 Z1648 94) 96),(R u121 Z2525 121),Z3447⟩,⟨Z776,(R u101 Z1935 101),Z2764,Z3722⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3926,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u94 Z1120 94),Z2256,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z424 65),(R Z4025 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1390 u92 92) u123 123),Z2404,Z3293⟩,⟨⟨(R Z620 u5 5),Z4124,(R Z620 u5 5),(R Z620 u5 5)⟩,(R Z1735 u36 36),Z2586,Z3545⟩,⟨(R u1 Z821 1),Z2031,Z2790,Z3784⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3947,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,(R u71 Z1171 71),(R u37 Z2278 37),(R (R (R Z3104 u92 92) u116 116) u122 122)⟩,⟨⟨Z457,Z4043,Z457,Z457⟩,(R u96 (R u94 Z1540 94) 96),(R (R Z2456 u44 44) u64 64),(R u96 Z3310 96)⟩,⟨⟨(R u94 Z690 94),Z4140,(R u94 Z690 94),(R u94 Z690 94)⟩,(R u100 Z1849 100),(R Z2620 u59 59),Z3620⟩,⟨Z884,(R u57 Z2076 57),Z2808,Z3829⟩⟩,⟨⟨⟨Z285,Z3967,Z285,Z285⟩,(R u84 Z1221 84),Z2340,(R u121 Z3144 121)⟩,⟨⟨Z509,Z4061,Z509,Z509⟩,(R u96 Z1584 96),Z2482,Z3341⟩,⟨⟨(R u71 Z733 71),Z4156,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u101 Z1889 101),(R u37 Z2716 37),Z3690⟩,⟨(R u84 Z950 84),Z2144,Z2855,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3905,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1070 u69 69),Z2205,Z2895⟩,⟨⟨(R u71 Z367 71),Z4010,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u28 Z1302 28),Z2374,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z576,Z4100,Z576,Z576⟩,(R u37 (R u1 Z1672 1) 37),Z2541,Z3470⟩,⟨Z791,(R u101 Z1940 101),Z2769,Z3758⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3931,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1132 7),(R u100 Z2260 100),(R u121 Z2940 121)⟩,⟨⟨Z440,(R Z4029 u90 90),Z440,Z440⟩,(R u28 Z1398 28),Z2414,(R u96 Z3297 96)⟩,⟨⟨Z638,Z4128,Z638,Z638⟩,(R u100 Z1753 100),(R (R Z2591 u116 116) u122 122),Z3564⟩,⟨(R u65 Z845 65),(R u100 Z2049 100),Z2794,Z3791⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3952,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1177,(R u101 Z2307 101),(R u57 Z3112 57)⟩,⟨⟨Z470,Z4047,Z470,Z470⟩,Z1553,(R (R Z2460 u44 44) u64 64),Z3319⟩,⟨⟨(R u94 Z697 94),Z4144,(R u94 Z697 94),(R u94 Z697 94)⟩,(R u100 Z1857 100),(R (R Z2642 u116 116) u123 123),Z3642⟩,⟨(R u84 Z902 84),(R u121 Z2096 121),Z2817,Z3837⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3972,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u84 Z1227 84),Z2345,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z523,Z4081,Z523,Z523⟩,(R u96 Z1589 96),Z2486,Z3382⟩,⟨⟨(R u71 Z742 71),Z4160,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u101 Z1895 101),(R u101 Z2734 101),Z3701⟩,⟨Z961,Z2154,Z2859,Z3878⟩⟩⟩,⟨⟨⟨⟨Z35,Z3914,Z35,Z35⟩,Z1076,(R Z2219 u123 123),(R Z2908 u116 116)⟩,⟨⟨Z386,Z4015,Z386,Z386⟩,(R u28 Z1346 28),Z2380,Z3257⟩,⟨⟨(R Z595 u92 92),Z4116,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u101 (R u65 Z1698 65) 101),Z2557,Z3495⟩,⟨(R u96 Z798 96),(R u37 (R u7 Z1974 7) 37),Z2773,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3936,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1145 7),(R u100 Z2264 100),(R u121 Z2944 121)⟩,⟨⟨Z446,(R Z4033 u90 90),Z446,Z446⟩,Z1447,Z2427,Z3302⟩,⟨⟨Z652,Z4132,Z652,Z652⟩,Z1763,Z2595,Z3570⟩,⟨Z859,(R u100 Z2055 100),Z2798,Z3806⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3956,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R (R Z1203 u20 20) u32 32),(R u101 Z2317 101),(R u57 Z3123 57)⟩,⟨⟨Z481,Z4052,Z481,Z481⟩,Z1569,Z2465,Z3325⟩,⟨⟨(R u7 Z710 7),Z4148,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R u100 Z1867 100) u116 116),Z2648,Z3651⟩,⟨Z917,(R u121 Z2109 121),Z2834,Z3860⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3976,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1242 57),Z2358,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z531,Z4087,Z531,Z531⟩,Z1597,(R u57 Z2493 57),Z3388⟩,⟨⟨(R u71 Z749 71),Z4164,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u101 (R Z1904 u69 69) 101),(R u101 Z2742 101),Z3708⟩,⟨(R u84 Z1002 84),(R Z2166 u122 122),Z2869,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3921,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1101 u30 30),Z2250,(R u57 Z2923 57)⟩,⟨⟨(R u65 Z415 65),(R Z4020 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1381,Z2385,Z3261⟩,⟨⟨Z599,Z4120,Z599,Z599⟩,Z1729,(R Z2566 u58 58),Z3505⟩,⟨(R u96 Z803 96),(R u101 (R u71 Z2000 71) 101),Z2783,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3942 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1161 71),Z2268,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z453,Z4039,Z453,Z453⟩,(R u96 (R u94 Z1528 94) 96),Z2435,(R u96 Z3306 96)⟩,⟨⟨(R Z675 u30 30),Z4136,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u100 Z1799 100),(R Z2615 u59 59),Z3596⟩,⟨Z873,Z2064,Z2803,Z3825⟩⟩,⟨⟨⟨Z264,(R Z3962 u90 90),Z264,Z264⟩,(R u84 Z1215 84),Z2332,(R u121 Z3137 121)⟩,⟨⟨(R Z491 u90 90),Z4057,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u96 Z1580 96),Z2475,Z3333⟩,⟨⟨(R u7 Z720 7),Z4152,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u37 Z1873 37),(R (R Z2671 u20 20) u36 36),Z3666⟩,⟨(R Z940 u20 20),(R (R Z2140 u44 44) u58 58),Z2843,Z3864⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z3999 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1253 57),Z2366,(R u94 Z3199 94)⟩,⟨⟨Z541,Z4091,Z541,Z541⟩,(R u96 (R u94 Z1636 94) 96),Z2511,Z3437⟩,⟨Z762,(R u37 Z1912 37),Z2757,Z3715⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z2170,(R Z2881 u64 64),Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2401419 ok2401419)
