import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2262228 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 10470088732) (lf 548899) (lf 548899)) (lf 3020201989) (lf 12175328519692063703106) (lf 1974385)) (node (node (lf 1695889) (lf 11543543852) (lf 1695889) (lf 1695889)) (lf 4228259887) (lf 186923151409220) (lf 140203706269886)) (node (node (lf 118208171548823) (lf 14362001487) (lf 118208171548823) (lf 118208171548823)) (lf 12752183446) (lf 69825364418591) (lf 3195179)) (node (lf 2080595991) (lf 1441187619047604256) (lf 62129454243941) (lf 3539287))) (node (node (node (lf 4630814725) (lf 15033171975) (lf 4630814725) (lf 4630814725)) (lf 12282355879) (lf 5167947789) (lf 132507057856721)) (node (node (lf 14026940557) (lf 139650191573046) (lf 14026940557) (lf 14026940557)) (lf 16040583343) (lf 122060287959190) (lf 3252619)) (node (node (lf 1261025489527668744) (lf 139652339056726) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 105565801365676) (lf 53332690051153) (lf 3424567)) (node (lf 35736342749213) (lf 680003) (lf 7315742819) (lf 3424613))) (node (node (node (lf 1237127) (lf 13087473688) (lf 1237127) (lf 1237127)) (lf 1400875) (lf 1712335) (lf 2105577)) (node (node (lf 1220629) (lf 12885549120) (lf 1220629) (lf 1220629)) (lf 12953460909) (lf 14967087323) (lf 3195149)) (node (lf 50031738724379) (lf 69823216705591) (lf 9445746396616225063072) (lf 3522881)) (node (lf 88521357631641) (lf 1630279) (lf 62129722662957) (lf 3408241))) (node (node (node (lf 9887797112474236461060) (lf 109961632350236) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11068532859376786243596) (lf 132505178579089) (lf 25502367836)) (node (node (lf 85771907383428) (lf 819267) (lf 85771907383428) (lf 85771907383428)) (lf 3959840803) (lf 6241755165) (lf 3522841)) (node (lf 103914654638235) (lf 105015911309487) (lf 13134550210374361710628) (lf 3342667)) (node (lf 7084274890716363292816) (lf 12101532526851584983048) (lf 69826572574767) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 12482723847) (lf 1597573) (lf 1597573)) (lf 11611185315) (lf 1925325) (lf 62129856913457)) (node (node (lf 927837191354318982) (lf 102266795671606) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243495) (lf 186923151294484) (lf 141304358904033)) (node (node (lf 118209782210711) (lf 819279) (lf 118209782210711) (lf 118209782210711)) (lf 11585104751532957909034) (lf 140202833862875) (lf 3391789)) (node (lf 6375858207) (lf 141300197744829) (lf 16175145191) (lf 3277151))) (node (node (node (lf 11074117765) (lf 15435874311) (lf 11074117765) (lf 11074117765)) (lf 127005875364007) (lf 15906513101) (lf 9445818464107210014896)) (node (node (lf 11879587985) (lf 109963645616186) (lf 11879587985) (lf 11879587985)) (lf 35737416605713) (lf 123709622509721) (lf 3326211)) (node (node (lf 88520954929289) (lf 139653010145376) (lf 88520954929289) (lf 88520954929289)) (lf 1564735) (lf 1585320401457250336) (lf 3359035)) (node (lf 35736342732825) (lf 1613893) (lf 7449960491) (lf 3359079))) (node (node (node (lf 9739988966106397196292) (lf 117657945423896) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 10994736874783114616866) (lf 1712209) (lf 17181769944)) (node (node (lf 172051) (lf 12885721152) (lf 172051) (lf 172051)) (lf 132504104607917) (lf 1810525) (lf 3211535)) (node (lf 87421711769747) (lf 69823216672799) (lf 7181492323) (lf 3227975)) (node (lf 123705863954585) (lf 98531217821735768159698950) (lf 7315693613) (lf 3506545))) (node (node (node (lf 95118293082253) (lf 10469802012) (lf 95118293082253) (lf 95118293082253)) (lf 130303739125925) (lf 132506252353681) (lf 2089087)) (node (node (lf 30238650343447) (lf 16107044931) (lf 30238650343447) (lf 30238650343447)) (lf 169328146415636) (lf 123160135155868) (lf 3326235)) (node (lf 121508719730843) (lf 140200551866527) (lf 61029808365607) (lf 3342673)) (node (lf 2617548835) (lf 119310502125705) (lf 110621361578709332567638062) (lf 3506557)))) (node (node (node (node (lf 1597587) (lf 1105987) (lf 1597587) (lf 1597587)) (lf 30239724199971) (lf 1925339) (lf 13577312605488510992432)) (node (node (lf 2214731785) (lf 109963377180726) (lf 2214731785) (lf 2214731785)) (lf 11879702695) (lf 1540282755446358038) (lf 17248952513)) (node (node (lf 18143619768341) (lf 16107044943) (lf 18143619768341) (lf 18143619768341)) (lf 104466222637210) (lf 140202833862815) (lf 3375413)) (node (lf 14966595743) (lf 869299194305052832) (lf 1908967) (lf 3408225))) (node (node (node (lf 13221798021) (lf 17046683655) (lf 13221798021) (lf 13221798021)) (lf 11879637129) (lf 15906611405) (lf 9445818463007429755056)) (node (node (lf 1543675923) (lf 123157785346106) (lf 1543675923) (lf 1543675923)) (lf 11215908654132681342992) (lf 15101272265) (lf 3482023)) (node (node (lf 119307817394313) (lf 131956831289446) (lf 119307817394313) (lf 119307817394313)) (lf 69823350956091) (lf 123710025179297) (lf 3277119)) (node (lf 53330676293661) (lf 4899512325) (lf 16040943787) (lf 3506535))) (node (node (node (lf 10268778629) (lf 131951596797976) (lf 10268778629) (lf 10268778629)) (lf 129204227498147) (lf 62128917192777) (lf 1007675)) (node (node (lf 1677893637) (lf 13422362691) (lf 1677893637) (lf 1677893637)) (lf 16174686353) (lf 6241869853) (lf 3326223)) (node (lf 120409073868947) (lf 106115691405487) (lf 59930162520101) (lf 3424585)) (node (lf 123705863938201) (lf 8486466157489704943750) (lf 132507057627309) (lf 3473779))) (node (node (node (lf 112711552966797) (lf 100067101294636) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488486564) (lf 712787) (lf 1720444884026638398)) (node (node (lf 47832447049751) (lf 13422420040) (lf 47832447049751) (lf 47832447049751)) (lf 1396149973036711974) (lf 1826911) (lf 3244321)) (node (lf 8117414157133615939732) (lf 9371810785588751483038) (lf 13208364209366475784230) (lf 3473749)) (node (lf 6644129827) (lf 8560262142083443769540) (lf 140203907735783) (lf 3408255)))) (node (node (node (node (lf 2483101701) (lf 1105999) (lf 2483101701) (lf 2483101701)) (lf 10847144907794593103878) (lf 7315529805) (lf 132507192107241)) (node (node (lf 5436088337) (lf 123157516910646) (lf 5436088337) (lf 5436088337)) (lf 12819226795) (lf 122610110881943) (lf 3162371)) (node (node (lf 10330320810210796666888) (lf 123159664394326) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115557187757) (lf 8265145767599913156766) (lf 3506485)) (node (lf 12819095703) (lf 1153027620231053472) (lf 16175145161) (lf 3539297))) (node (node (node (lf 188423) (lf 100065759117336) (lf 188423) (lf 188423)) (lf 1044931881714614408) (lf 663631) (lf 811091)) (node (node (lf 82814444134824463330082835) (lf 139650460008506) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132503030849709) (lf 1008925627905540248) (lf 3178761)) (node (lf 972865490711134344) (lf 69823350956079) (lf 8302034753247350751392) (lf 3408193)) (node (lf 53330676293649) (lf 97926681079912863791333380) (lf 7315742821) (lf 3211631))) (node (node (node (lf 110511187435657) (lf 102265050841116) (lf 110511187435657) (lf 110511187435657)) (lf 1417261) (lf 101553310987325458780586000) (lf 8255266875)) (node (node (lf 172037) (lf 14362001475) (lf 172037) (lf 172037)) (lf 417827) (lf 6510321741) (lf 3375385)) (node (lf 51129505521685) (lf 106115691372703) (lf 57731139018789) (lf 3195211)) (node (lf 106113677861009) (lf 57729796874309) (lf 62129856929895) (lf 3449251))) (node (node (node (lf 385055) (lf 109962706092076) (lf 385055) (lf 385055)) (lf 8707709976289488437388) (lf 5839151123) (lf 140754603065566)) (node (node (lf 87421443301523) (lf 13422592072) (lf 87421443301523) (lf 87421443301523)) (lf 11437260579116744491030) (lf 69825498701911) (lf 3227943)) (node (lf 2214846491) (lf 35738356162593) (lf 127558852591782) (lf 3408215)) (node (lf 93469629776035) (lf 8560262142083443769480) (lf 140203773452463) (lf 3539327))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11543085063) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6778363941) (lf 1695949) (lf 62129856946281)) (node (node (lf 1302663) (lf 126455380754476) (lf 1302663) (lf 1302663)) (lf 7449485359) (lf 186923151409172) (lf 17249067249)) (node (node (lf 118209782161559) (lf 14362992726) (lf 118209782161559) (lf 118209782161559)) (lf 12282282134) (lf 105785658228184424664121374) (lf 3244331)) (node (lf 6375596059) (lf 1441187619047604256) (lf 57731273498697) (lf 3162463))) (node (node (node (lf 10000343173) (lf 15033491552) (lf 10000343173) (lf 10000343173)) (lf 15503581351) (lf 7315628109) (lf 132506789224625)) (node (node (lf 10805715081) (lf 105565599039546) (lf 10805715081) (lf 10805715081)) (lf 1450033) (lf 118761685827734) (lf 3260675)) (node (node (lf 88520954929301) (lf 15033204832) (lf 88520954929301) (lf 88520954929301)) (lf 105565801365660) (lf 53332690051105) (lf 3473719)) (node (lf 35736342749209) (lf 811075) (lf 8255283307) (lf 3457381))) (node (node (node (lf 1368199) (lf 109961363914776) (lf 1368199) (lf 1368199)) (lf 32438747504683) (lf 1695943) (lf 2105561)) (node (node (lf 1677893651) (lf 13893107776) (lf 1677893651) (lf 1677893651)) (lf 11879686289) (lf 14832853147) (lf 3244301)) (node (lf 10404368998033204142098) (lf 69823216705583) (lf 6913040483) (lf 3547567)) (node (lf 106113677910173) (lf 56630687899719) (lf 7584194637) (lf 3441009))) (node (node (node (lf 9887797121270329483268) (lf 13892812828) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318390292645) (lf 132506252353737) (lf 208915397443676)) (node (node (lf 1237015) (lf 1597540) (lf 1237015) (lf 1237015)) (lf 3422855189) (lf 123709890977949) (lf 3195163)) (node (lf 121506840682651) (lf 105015911309471) (lf 13134568224772871192612) (lf 3178833)) (node (lf 8264866511433774596240) (lf 12101532530700077023240) (lf 69826438324327) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 12483354682) (lf 1204359) (lf 1204359)) (lf 11611185285) (lf 1794255) (lf 62129722695729)) (node (node (lf 1187857) (lf 105565330604086) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 1761367) (lf 141304358904001)) (node (node (lf 7895918115861830975622) (lf 1695844) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11585104751532957909018) (lf 123710025195679) (lf 3457325)) (node (lf 10805829787) (lf 141300197744817) (lf 132506789404873) (lf 3318163))) (node (node (node (lf 13221601413) (lf 15436144742) (lf 13221601413) (lf 13221601413)) (lf 8486322024707295297670) (lf 14027432077) (lf 8892402629997261095088)) (node (node (lf 14027071633) (lf 12482895930) (lf 14027071633) (lf 14027071633)) (lf 62126769446957) (lf 14564384969) (lf 3350935)) (node (node (lf 119307817394327) (lf 15435874404) (lf 119307817394327) (lf 119307817394327)) (lf 35738356244535) (lf 1585320401323032608) (lf 3391803)) (node (lf 53328528777241) (lf 5167980613) (lf 7181459499) (lf 3408231))) (node (node (node (lf 9740205138888510980100) (lf 123155503644696) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 10994736881380318601250) (lf 53331750395977) (lf 1040507)) (node (node (lf 1946361877) (lf 126456722931776) (lf 1946361877) (lf 1946361877)) (lf 132503030833297) (lf 6510321755) (lf 3244303)) (node (lf 102815008792731) (lf 96114251527134608856825886) (lf 6913024035) (lf 3342663)) (node (lf 123708011454623) (lf 127008023060679) (lf 7315497005) (lf 3359091))) (node (node (node (lf 112710479126669) (lf 126454307012636) (lf 112710479126669) (lf 112710479126669)) (lf 103915460010125) (lf 8265082710607389065360) (lf 1720444884832075870)) (node (node (lf 47832447000599) (lf 16107724912) (lf 47832447000599) (lf 47832447000599)) (lf 169328146415636) (lf 1008927827197264028) (lf 3490077)) (node (lf 121508719730837) (lf 140200551833775) (lf 13208364209916567371846) (lf 3375445)) (node (lf 2885984291) (lf 128106595147913) (lf 110621361574202983892762670) (lf 3539325)))) (node (node (node (node (lf 1597603) (lf 13422362631) (lf 1597603) (lf 1597603)) (lf 56628540137507) (lf 1053962173398220994) (lf 13577312605488510795824)) (node (node (lf 3288473609) (lf 12214460470) (lf 3288473609) (lf 3288473609)) (lf 12819243183) (lf 1540278906820018198) (lf 17248821441)) (node (node (lf 13745439023113) (lf 16107823216) (lf 13745439023113) (lf 13745439023113)) (lf 855787295844155546) (lf 140202699612375) (lf 3391797)) (node (lf 10671579287) (lf 1153027620231151792) (lf 15638257865) (lf 3440993))) (node (node (node (lf 7231862348606289805445) (lf 17046757502) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15637815433) (lf 14832738445) (lf 1007715)) (node (node (lf 1812111379) (lf 12483067962) (lf 1812111379) (lf 1812111379)) (lf 11216124826914795126800) (lf 123709622395033) (lf 3514795)) (node (node (lf 720660063086346376) (lf 139653412798566) (lf 720660063086346376) (lf 720660063086346376)) (lf 35738356211759) (lf 123709622460577) (lf 3309887)) (node (lf 35736342700049) (lf 55530236715013) (lf 1941613) (lf 3539303))) (node (node (node (lf 110511187370117) (lf 139648178307096) (lf 110511187370117) (lf 110511187370117)) (lf 129205167038635) (lf 53331750363153) (lf 8523833451)) (node (node (lf 204821) (lf 13423370312) (lf 204821) (lf 204821)) (lf 132504104607889) (lf 6510321741) (lf 3358995)) (node (lf 981871590655615122) (lf 106115691405471) (lf 55531981545509) (lf 3457353)) (node (lf 106113677893777) (lf 1646665) (lf 131957302051020) (lf 3506547))) (node (node (node (lf 918828891648401540) (lf 102266124582956) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707655931444491223180) (lf 745555) (lf 141304358887615)) (node (node (lf 84022336846697872777953286) (lf 13893173320) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1396149973036711958) (lf 53332690034775) (lf 3277089)) (node (lf 8117414157133615939724) (lf 9371810785588483047582) (lf 131407277777095) (lf 3490133)) (node (lf 11208532131) (lf 7969930299079227113608) (lf 132507192058031) (lf 3441023)))) (node (node (node (node (lf 4630585349) (lf 1695879) (lf 4630585349) (lf 4630585349)) (lf 11745419427) (lf 5436448781) (lf 141303419363565)) (node (node (lf 5436219409) (lf 12214632502) (lf 5436219409) (lf 5436219409)) (lf 16040452267) (lf 119311441649815) (lf 3187075)) (node (node (lf 1261025489527685140) (lf 14362116182) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 106115557187741) (lf 9371954918371161129118) (lf 3522869)) (node (lf 14966579351) (lf 1153027620096835744) (lf 1908937) (lf 3228003))) (node (node (node (lf 319495) (lf 102264782405656) (lf 319495) (lf 319495)) (lf 127554490237064) (lf 647239) (lf 811059)) (node (node (lf 10134659219) (lf 12885450816) (lf 10134659219) (lf 10134659219)) (lf 12953460911) (lf 6376104027) (lf 3227913)) (node (lf 972865490711117960) (lf 69823350956063) (lf 9445746397716005191840) (lf 3440961)) (node (lf 87045020344130017658339344) (lf 112163609419970) (lf 7315742765) (lf 3285391))) (node (node (node (lf 13490069641) (lf 105563585773596) (lf 13490069641) (lf 13490069641)) (lf 59926672416805) (lf 101553901283135817486237712) (lf 8255283293)) (node (node (lf 86321931657363) (lf 14362894422) (lf 86321931657363) (lf 86321931657363)) (lf 417811) (lf 6510321693) (lf 3408153)) (node (lf 10478164982626875818004) (lf 140200686117047) (lf 59930162274341) (lf 3244363)) (node (lf 123705863905425) (lf 44535120437257) (lf 69826572574827) (lf 3187075))) (node (node (node (lf 9961593105864873607174) (lf 13892943916) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1433647) (lf 6241804309) (lf 140754603065534)) (node (node (lf 100615582834835) (lf 126457259802696) (lf 100615582834835) (lf 100615582834835)) (lf 105015642742935) (lf 53332690001951) (lf 3260711)) (node (lf 2214846487) (lf 1441187619047604256) (lf 1071984270166769830) (lf 3424599)) (node (lf 1351717) (lf 8560262142083443753096) (lf 8855513644349823500462) (lf 10200743943))))) (node (node (node (node (node (lf 1106053) (lf 12214255623) (lf 1106053) (lf 1106053)) (lf 6778298373) (lf 1679555) (lf 62129856946257)) (node (node (lf 1433759) (lf 131952938975276) (lf 1433759) (lf 1433759)) (lf 4228243499) (lf 186922480205844) (lf 17249067233)) (node (node (lf 100615985488019) (lf 15033172047) (lf 100615985488019) (lf 100615985488019)) (lf 104465886920854) (lf 105785658223678075989245982) (lf 3309867)) (node (lf 4228112407) (lf 175926222913568) (lf 62129454243913) (lf 3211615))) (node (node (node (lf 11074084997) (lf 819207) (lf 11074084997) (lf 11074084997)) (lf 15503646887) (lf 14027432133) (lf 141303419117745)) (node (node (lf 11879456905) (lf 12482797626) (lf 11879456905) (lf 11879456905)) (lf 35737416622125) (lf 122060220711062) (lf 3285391)) (node (node (lf 84122774184073) (lf 126458870415456) (lf 84122774184073) (lf 84122774184073)) (lf 103916332482716) (lf 1585320401457348688) (lf 3506487)) (node (lf 53328528793625) (lf 1614019) (lf 7315742763) (lf 3506533))) (node (node (node (lf 1630343) (lf 10201194520) (lf 1630343) (lf 1630343)) (lf 32438613270563) (lf 1827023) (lf 1908953)) (node (node (lf 1677893651) (lf 117660629778496) (lf 1677893651) (lf 1677893651)) (lf 16174686381) (lf 14967070875) (lf 3326221)) (node (lf 10404369013426501156891) (lf 69823216705567) (lf 7181475939) (lf 3178821)) (node (lf 123705863954589) (lf 98530627489893313900199942) (lf 7584194605) (lf 3457393))) (node (node (node (lf 86321394720901) (lf 117658213859356) (lf 86321394720901) (lf 86321394720901)) (lf 103915728511147) (lf 123709085524113) (lf 208915397443676)) (node (node (lf 30238247673875) (lf 15435874371) (lf 30238247673875) (lf 30238247673875)) (lf 20669939748) (lf 123709890863261) (lf 3244315)) (node (lf 103914386186389) (lf 140200551866551) (lf 13134568226422339960868) (lf 3211601)) (node (lf 8265006124671624773776) (lf 12101532530700077006856) (lf 69826438291503) (lf 3441021)))) (node (node (node (node (lf 1335431) (lf 12885426183) (lf 1335431) (lf 1335431)) (lf 94569074278532) (lf 1925327) (lf 62129722499121)) (node (node (lf 2214731789) (lf 12214362166) (lf 2214731789) (lf 2214731789)) (lf 7449600047) (lf 1540282755446358086) (lf 141304358772929)) (node (node (lf 7896026205551422750854) (lf 15435874383) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015911211163) (lf 140202833862871) (lf 3522861)) (node (lf 10805829783) (lf 141300197744801) (lf 16175145191) (lf 3342687))) (node (node (node (lf 11074183301) (lf 16107044871) (lf 11074183301) (lf 11074183301)) (lf 11208532105) (lf 14832738501) (lf 9445818464107209818288)) (node (node (lf 14027202705) (lf 13893058618) (lf 14027202705) (lf 14027202705)) (lf 62125695672337) (lf 119311441666201) (lf 3416479)) (node (node (lf 119307280507017) (lf 16107044964) (lf 119307280507017) (lf 119307280507017)) (lf 35738356244527) (lf 123710025212121) (lf 3440955)) (node (lf 35736342732817) (lf 55530505183301) (lf 109412288176133265261609002) (lf 3424615))) (node (node (node (lf 84122371432581) (lf 10201366552) (lf 84122371432581) (lf 84122371432581)) (lf 102816082665643) (lf 62127843418185) (lf 1007723)) (node (node (lf 1946361877) (lf 131954281152576) (lf 1946361877) (lf 1946361877)) (lf 12953460881) (lf 6510321755) (lf 3260687)) (node (lf 102814874558611) (lf 96114251522628260181950494) (lf 106993846205060452603936802) (lf 3375433)) (node (lf 88521223381137) (lf 7896134315035445444742) (lf 110016382146554406048989228) (lf 3391859))) (node (node (node (lf 112711552868493) (lf 131951865233436) (lf 112711552868493) (lf 112711552868493)) (lf 130304812884133) (lf 8855378520966094717072) (lf 1720444884832075838)) (node (node (lf 47830836371475) (lf 17046683715) (lf 47830836371475) (lf 47830836371475)) (lf 20669825044) (lf 121510666272924) (lf 3522845)) (node (lf 6936696433977169445004) (lf 140200551833759) (lf 13208364209916567371814) (lf 3391829)) (node (lf 6644080675) (lf 128107668906181) (lf 132507192090855) (lf 3359103)))) (node (node (node (node (lf 873787397950718084) (lf 13422878792) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628540203047) (lf 1679437) (lf 13577312605488242360368)) (node (node (lf 5435957257) (lf 13893025846) (lf 5435957257) (lf 5435957257)) (lf 16040468655) (lf 1540282755446259734) (lf 141303419248833)) (node (node (lf 18143619768329) (lf 17046683727) (lf 18143619768329) (lf 18143619768329)) (lf 103366643761306) (lf 140202699612319) (lf 3424565)) (node (lf 12819095707) (lf 1153027620231151776) (lf 16175145161) (lf 3490145))) (node (node (node (lf 1105927) (lf 85772107743256) (lf 1105927) (lf 1105927)) (lf 96768164659336) (lf 8707854109071898083468) (lf 1007699)) (node (node (lf 3422724115) (lf 126456320278586) (lf 3422724115) (lf 3422724115)) (lf 11879702701) (lf 15101272217) (lf 3547567)) (node (node (lf 972865490711134356) (lf 139654083887216) (lf 972865490711134356) (lf 972865490711134356)) (lf 35738356211743) (lf 141302345375905) (lf 3350935)) (node (lf 53328528744465) (lf 6778626117) (lf 62129722712165) (lf 3359083))) (node (node (node (lf 13490004101) (lf 94568469331996) (lf 13490004101) (lf 13490004101)) (lf 1053937981860438178) (lf 62127843385361) (lf 8523833435)) (node (node (lf 1946329093) (lf 1695811) (lf 1946329093) (lf 1946329093)) (lf 450611) (lf 794717) (lf 3211543)) (node (lf 1286173) (lf 140200686117051) (lf 59930430971973) (lf 3490121)) (node (lf 123705863938193) (lf 44535120453701) (lf 130307833036972) (lf 3539315))) (node (node (node (lf 253969) (lf 105564659515436) (lf 253969) (lf 253969)) (lf 8707709976289488486540) (lf 679955) (lf 141304358756543)) (node (node (lf 84023517438318590189256710) (lf 117661166649416) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1396146124410372118) (lf 69825498701915) (lf 3178789)) (node (lf 8117414157133615890572) (lf 9371806279240076607646) (lf 130857454854342) (lf 3539285)) (node (lf 11476967587) (lf 8560226109437932765320) (lf 140203907735727) (lf 3473791)))) (node (node (node (node (lf 2483134469) (lf 14362001415) (lf 2483134469) (lf 2483134469)) (lf 12282290339) (lf 6241755205) (lf 141303419363537)) (node (node (lf 9731940489) (lf 126456051843126) (lf 9731940489) (lf 9731940489)) (lf 12819226791) (lf 122060287959238) (lf 3195139)) (node (node (lf 1261021641035644936) (lf 126458199326806) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 103916399599773) (lf 9371950412022486253726) (lf 3359031)) (node (lf 14966841503) (lf 565315) (lf 1925227) (lf 3375461))) (node (node (node (lf 581639) (lf 105563317338136) (lf 581639) (lf 581639)) (lf 127555161342088) (lf 778319) (lf 679987)) (node (node (lf 10403111059) (lf 13087801408) (lf 10403111059) (lf 10403111059)) (lf 16174686383) (lf 6241869851) (lf 3293449)) (node (lf 1269787) (lf 34638576148527) (lf 9445746397716005126304) (lf 3473729)) (node (lf 87046200935750735069642768) (lf 109964384813188) (lf 7584194661) (lf 3309935))) (node (node (node (lf 13490135177) (lf 10469531676) (lf 13490135177) (lf 13490135177)) (lf 11068532859376786292772) (lf 132505178579145) (lf 208915397443676)) (node (node (lf 86321931657349) (lf 15033172035) (lf 86321931657349) (lf 86321931657349)) (lf 3959873587) (lf 761933) (lf 3424537)) (node (lf 10478164982626875768844) (lf 140200686117039) (lf 13134568226422340206660) (lf 3260747)) (node (lf 123708011454617) (lf 12101532530700077023300) (lf 69826572574823) (lf 3219847))) (node (node (node (lf 1302673) (lf 117659287601196) (lf 1302673) (lf 1302673)) (lf 3288719403) (lf 5570600981) (lf 140754602934462)) (node (node (lf 118207768879251) (lf 131954818023496) (lf 118207768879251) (lf 118207768879251)) (lf 104465886920854) (lf 69825498701855) (lf 3309863)) (node (lf 4228128799) (lf 175926223028272) (lf 130857387475110) (lf 3473751)) (node (lf 3020202019) (lf 630851) (lf 9372026984762365821102) (lf 10201653272))))) (node (node (node (node (node (lf 1204357) (lf 12214919222) (lf 1204357) (lf 1204357)) (lf 10773348923200854310916) (lf 1794253) (lf 62129856946225)) (node (node (lf 1695903) (lf 139649520484396) (lf 1695903) (lf 1695903)) (lf 7449468971) (lf 1531274456344330260) (lf 17249067201)) (node (node (lf 118209782145171) (lf 15034081376) (lf 118209782145171) (lf 118209782145171)) (lf 1531963) (lf 123710025195735) (lf 3375405)) (node (lf 6375596055) (lf 106115691421873) (lf 62129454227529) (lf 3244383))) (node (node (node (lf 10000375941) (lf 1106020) (lf 10000375941) (lf 10000375941)) (lf 127005875298467) (lf 14832771277) (lf 9445818464107210014928)) (node (node (lf 14026940553) (lf 13087752250) (lf 14026940553) (lf 14026940553)) (lf 62126769446959) (lf 15101272279) (lf 3293443)) (node (node (lf 119307280507029) (lf 131956428636256) (lf 119307280507029) (lf 119307280507029)) (lf 105565801250972) (lf 1585320401457348640) (lf 3522871)) (node (lf 53330676293663) (lf 1630403) (lf 7449960547) (lf 3539301))) (node (node (node (lf 1122313) (lf 13892780056) (lf 1122313) (lf 1122313)) (lf 10994520702001000833058) (lf 1958095) (lf 17248887001)) (node (node (lf 1946329107) (lf 123158187999296) (lf 1946329107) (lf 1946329107)) (lf 106114751766673) (lf 122060556427418) (lf 3162383)) (node (lf 10404369013426501148690) (lf 69823216672815) (lf 6778806307) (lf 3211591)) (node (lf 106113677910169) (lf 98531217785703672605851654) (lf 7315693645) (lf 3482023))) (node (node (node (lf 95117487743109) (lf 123155772080156) (lf 95117487743109) (lf 95117487743109)) (lf 103915460059301) (lf 132505178546321) (lf 25502253148)) (node (node (lf 47830433718291) (lf 15436636262) (lf 47830433718291) (lf 47830433718291)) (lf 20669939732) (lf 123160135155916) (lf 3277083)) (node (lf 121506572230797) (lf 140200551866543) (lf 1892455) (lf 3244369)) (node (lf 1335331) (lf 119311039013063) (lf 110620845065368920025317422) (lf 3473789)))) (node (node (node (node (lf 1335443) (lf 12886007872) (lf 1335443) (lf 1335443)) (lf 1368103) (lf 1794243) (lf 13577312605488510992464)) (node (node (lf 3288473613) (lf 13087719478) (lf 3288473613) (lf 3288473613)) (lf 11879702699) (lf 12617996332616565440534) (lf 17248952545)) (node (node (lf 1253401) (lf 15436734566) (lf 1253401) (lf 1253401)) (lf 104466222637226) (lf 123710025162911) (lf 3178801)) (node (lf 12819112095) (lf 141300197630113) (lf 15638257865) (lf 3375457))) (node (node (node (lf 13221666949) (lf 16107233392) (lf 13221666949) (lf 13221666949)) (lf 15637733541) (lf 15906480325) (lf 9445818464106941382832)) (node (node (lf 7674638256168252833928) (lf 117660227125306) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446929) (lf 14564384921) (lf 3449251)) (node (node (lf 119307280490633) (lf 17046683748) (lf 119307280490633) (lf 119307280490633)) (lf 35738356244511) (lf 123710025179345) (lf 3522875)) (node (lf 53328528777233) (lf 6778593349) (lf 16040960235) (lf 3457383))) (node (node (node (lf 9731907717) (lf 126454038577176) (lf 9731907717) (lf 9731907717)) (lf 102815948431523) (lf 62128917192781) (lf 1007707)) (node (node (lf 1677893637) (lf 139650862661696) (lf 1677893637) (lf 1677893637)) (lf 16174817457) (lf 761947) (lf 3293455)) (node (lf 120409073885339) (lf 106115691405495) (lf 57731139264581) (lf 3408201)) (node (lf 106113677893785) (lf 8486430125394151096454) (lf 132507057873069) (lf 3424627))) (node (node (node (lf 95118293049477) (lf 139648446742556) (lf 95118293049477) (lf 95118293049477)) (lf 6936768500368374268044) (lf 8855446076609906966672) (lf 1720444884831944766)) (node (node (lf 47832446984211) (lf 17047249022) (lf 47832446984211) (lf 47832446984211)) (lf 1499191) (lf 123160135041180) (lf 3178785)) (node (lf 8117288054694580748428) (lf 7084410014100092207262) (lf 13208337187768711561254) (lf 3424597)) (node (lf 2886000675) (lf 119311039013001) (lf 140203907735787) (lf 3383707)))) (node (node (node (node (lf 1089541) (lf 1695751) (lf 1089541) (lf 1089541)) (lf 10846928735012479320070) (lf 5436448837) (lf 13577312604388730732592)) (node (node (lf 3288604689) (lf 117659958689846) (lf 3288604689) (lf 3288604689)) (lf 11745452199) (lf 122610110881991) (lf 1157564758318907584)) (node (node (lf 10330320810210796666888) (lf 17047347326) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 104466155389082) (lf 140202699579551) (lf 3473717)) (node (lf 14966579355) (lf 9445602264933595480224) (lf 1974505) (lf 3514795))) (node (node (node (lf 73735) (lf 94568200896536) (lf 73735) (lf 73735)) (lf 127555161342116) (lf 1695823) (lf 1007667)) (node (node (lf 1812127763) (lf 131953878499386) (lf 1812127763) (lf 1812127763)) (lf 106114751783085) (lf 14564270233) (lf 3383707)) (node (lf 972861642219094152) (lf 69823350956087) (lf 9445746397716005191888) (lf 3375425)) (node (lf 53330676293657) (lf 6778560517) (lf 7584194667) (lf 3309933))) (node (node (node (lf 10268844169) (lf 100066027552796) (lf 10268844169) (lf 10268844169)) (lf 1053944579064422562) (lf 62128917192721) (lf 8523833403)) (node (node (lf 237589) (lf 1695939) (lf 237589) (lf 237589)) (lf 483379) (lf 6510321693) (lf 3277079)) (node (lf 51129237069845) (lf 106115691372719) (lf 59930430971941) (lf 3162443)) (node (lf 123708011454621) (lf 57729796874311) (lf 1957999) (lf 3252619))) (node (node (node (lf 385041) (lf 11543273516) (lf 385041) (lf 385041)) (lf 8707709974640019669132) (lf 6107619411) (lf 140203773386943)) (node (node (lf 84023517546408279781031942) (lf 123158724870216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1396149973036613654) (lf 53332690034719) (lf 3326245)) (node (lf 1302559) (lf 1581121) (lf 130857454854310) (lf 3359063)) (node (lf 11476983971) (lf 8560262138234951729288) (lf 140203773485231) (lf 3506559)))) (node (node (node (node (lf 2483200005) (lf 14362402902) (lf 2483200005) (lf 2483200005)) (lf 15503515811) (lf 7315497029) (lf 141303419363505)) (node (node (lf 10805715085) (lf 131953610063926) (lf 10805715085) (lf 10805715085)) (lf 16040452263) (lf 999917878962077846) (lf 3227907)) (node (node (lf 1261025489527685128) (lf 131955757547606) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 106115557073053) (lf 1843297) (lf 3408183)) (node (lf 1318945) (lf 581699) (lf 7449976939) (lf 3391845))) (node (node (node (lf 1122439) (lf 10201096216) (lf 1122439) (lf 1122439)) (lf 127555161325704) (lf 909391) (lf 1666398938913718322)) (node (node (lf 84672462880915) (lf 109964048269376) (lf 84672462880915) (lf 84672462880915)) (lf 132504104607919) (lf 6376087579) (lf 3178765)) (node (lf 32437539397651) (lf 34638576148511) (lf 9445746397715736690848) (lf 3506497)) (node (lf 87046201075363972919820304) (lf 112163408068740) (lf 62129722662989) (lf 3375473))) (node (node (node (lf 7379382255801213173892) (lf 13087506460) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11068532859376786292748) (lf 132506252353741) (lf 25502367852)) (node (node (lf 83572884127876) (lf 15033983072) (lf 83572884127876) (lf 83572884127876)) (lf 3691405331) (lf 761885) (lf 3490073)) (node (lf 88521223397517) (lf 140200686117023) (lf 13134568226422340206628) (lf 3293515)) (node (lf 123708011454609) (lf 12101424440460528091144) (lf 62129856897071) (lf 3375485))) (node (node (node (lf 1433745) (lf 123156845821996) (lf 1433745) (lf 1433745)) (lf 3288719399) (lf 6241689621) (lf 1153061708313116862)) (node (node (lf 100615985504407) (lf 139651399532616) (lf 100615985504407) (lf 100615985504407)) (lf 12752183462) (lf 69825364451415) (lf 3326247)) (node (lf 6375612447) (lf 175926223028256) (lf 1908841) (lf 3490135)) (node (lf 6778298403) (lf 876611) (lf 9372022478413690945710) (lf 10469212167))))))
set_option maxRecDepth 524288 in
private def p2262228 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ace3288341146a197a558c6510656197c4be837c955f00e401d82f4955b157c555c6330cbd2aa60db89cf0cbd2a9e06982ec8eef1fbc3bb4aa5869e0c42551c1d9059a0e62550c07b069a2a7e36687bb0e612a760c880a901112a6e08084a0953303fc0444a97833e0dfa54ac33706f9155e2ab87289527186453e47ed8fda1fbc3884a91857a0222547c5990c612a3616982bf01112a2e23380888eaf02a414a80888d371a6c3ab84009513177427c8670950f150c2af4a8585e60bc40778215042625aa541c7dd0d392a0615784570c2d29fe1e88593079929f6325865e94f70b5c1758a798c32197a53bc7d90fc929d60498091070529ce0f482168b4f167c2d3855c94e311c42484a6f87c202541ee4a6d81a60b9c31e848494d7150c2b64a698cae0c22533c06914a9299631986370ac2298e4b382e494c317d415e862e94b7135452d4a5f839e07444634a5d853e0a5411e4a5b8d660bac31b863d0cc2121c50dc7e50edf1f643b746b38e2a1c6435786b30fca1dcc50d41e5831a079252cc34105e5295e31b866094ab29240448a5382960d8c1884a49849a2922528c473099e121a527c5dd0c1d29360a680be8eb31d642004a4b85ba0cac1854a4986c20c3a375c6b30dd51ab6356876d0909291e1b3836901112916286867c94870d044674a0b86a2282a520c4f90cdd28fe0c58a2786220c540c78a26947b150c47d4a3b86ca0c0251cc22106c20bf251bc59b145528d633789bf0fbd28ce1ae835f011128c611e81f3047d276626a852a8f5327643d44a2f869e0c02516c9a3090928ae25b86489453268c1754a2785320222512c2c5047d288e1b68300938f0bb4389c9c70e2528861e584a2938f1ab44e34a1f8c96172432f497592ea15ba50ec6510cc1286e24385358c6a19820f2c53503c928663e387e6942f08741814a1583ba12d409c4a1386b619ea508c015141f0e941d383f6941b259c2b04a0b86a60222504c7a30f8e1dc2501c2211405281e3cb87e8940b0a4c0c7808894070d5c17e4a018576088411e46ed8d6a1bb24ffc7e70e171f1c38549fd857602224fdc7c10f3f1f8c3cf49f9847e08f40f9820c93ef1e7c35687c10c2d27d635687910a5527ce1fc83f7084a0efa4f8c6af0f2527be26d815c93db11c424249eb89be19924f4c3cb0af1279e36a86e38fba1b8a384c7e30e1127964f282c1058a23324f2c875059e22124f1c94f0e711c063ee87008f431f643d048a7914e202c00a49e19192077449149df8d5e1dbc24445698ad219b237dc7bb0df5277633589db937e1e3a4ecc7ef0f7d275e1a0866e93ab01ec20086c90fba1d624e9c41109d5274617f83030332042a4e7c97d0709273639f87958f2e1e524e5c52713931f843f18790938f1ce41c249c592f61f024e1c9bf0f7d26be4d787ec8f5b1f643d647278d6a1c9a4e0c4d70362149a4dfc7ef0fd926f6278866a93771fcc390c7d90e4126e61128578936f12444dac7f313671f643bd49b1832a131a4d7c7ef0e6d26b635a871a935704744d4c713134f1f8c36d49a58c7e19843e585578fde1f7a2aac5550fca1abc38a876f05ca156424045558cc2199c31b85570aaa0b9424089a3931a1c624d0c4df0cc1267e0fd823e933b076c04446b786b61ada4cdc7cb0c7d1ae623884df0905012e03d804b0d8e1f6c35c499982960c42368c06904f11aae03d86ab0da1264e10182e492af07dc115471d8396077c04446b786be0b3c38e808886f70dec44886790be223ec40a88f311a60f3c2fa86b70cf91c7602b89568d6f0ca44c9884305aa266435b871d05e6038c07584a511e92666388899781a60b9a4c9c597065220544798649095e12d447c88f511ee150c16a847109aa264c35b871d0f960bc431f820f0ca222a41b48089132b0b4402b823c93271c443b587df05ca12044bcc55b0ccd0dee33c85f111f6205447985ef0bea19f4194835b06ca0db445f88a9011219444bc837b11ee19843ef87e10d6e1ab43e58739130a210c2cb8649095e23e447a854305ae262e238863e931312bc47a4985836e0dfa1bdc8a90ca2205447984691312210c1bd89770a6e02a44a38861019a26143b786af0fca19942d9898286f711a44c4884311e6234c4c5841309c60dea4c8c2d70cca263e173861992aa1f921bdc861019a22fc0d488a90ca20dec2d986190cca19243f48985131b1acc3b9498b917e10c4272886103520dea4c4c1db096a14fa1bdc861115203341bd86ad0e26261e16b82e6930b129c241847111e90dee23488bf0e720dec15189838b2e18c20fac27904ea07d412b497f836e25fa4c0c97d06fd25fe1bf866112fb1ce44bdc7e30fc125e6264881511e6135426f88f710c2251c4bbc4690a7925d63ce89738fde1ea24b8c73712df1fbc38e496d8fb21cea4b5c00300f61a743ee86c88d43000c34fc6a10d3d25a62af89678e2e25963e387a292c70b5c172496185aa0b9a3a0c6b50e81257e3f1876c92bb01f403f836e92b7000c200869f0fae1d6a4acc41109d9255e11e823f03e608aa4aac6af0e29254e328865e92a311a4168862e8d53000c35586a8929f1f8c389494d858a18a24a5c07b0566252636387db0e1d251e0ea81c5011125162fa867a92871634112823c928322a449fc8b3127b0ebc240493b81d6124a49cc2150bbe15b249bc2ab06f9) (q (ReplayFast.packedGroup 6 0x1d0e3ed87828e1b1d0c38646cf8fb21b3a3a8c7d90ea11b2e3f186ca8e571f8c395477f8f2e1dfa3aac7970ea91ebe3e387c48f371f1c3d747538f8e1d4a2d6c7ef0b5902e63f780b88c7f1f4431f475f8fa618fa369c7d50c7d1b3e3e7863e8d971f3431f45ad8f6a16b22a6c79b0a9910063af840081731b4c05c407b8d9e01ea363c6c700f51a9e365807a80071a9c00146a38d46000a30dc6730b5e186c2fe4b4b863a2d2a5bec04117092c1e5b98b7c95f300e457c4a6787462c1a51fc31d14cd283e0438a3e93e7283c4f9404b806e012a5cec1c117392d562cc8b5497df12ac5104a73806e29ca53fc3a714fd079605581e494b30b7452c42178076085a079c03901e5086601d82188a9b0e8c2a645e9887e17a222dc43908b50ee61ce83b88bcf10fc2f345eb887e17aa282c43d0a09140e21e8502809300dc02443c9807a0f221e3c03d078d0f1601e83c488b310e422c40f7807203da07ac03901e917ce2c685f297db0d943404b018d1e2c023abc4470ead2a762228a9c80bf00fc02f446d888211b2235c44108d511be220846e82170104085410d808204324abc29712ad17ee22385fa8457010c115451b888a146a1ddc3a507750ef61d283bc8bfb111c2fe451d888a147228cc4450a310f461d383d0879b0e9c1e645ff888e17fa1e7c3a7079d2d6e14d8b5a97d711940444be986b61a2c1cc4be78bba29aa5f2cafd0cc12f8e23880eb09212c261e58b088d9b1b5c366807a9507000c54186d496c3137c5b04be181d622ba34ec69d00052f7e027823497bb09042d9827097b7287409e87eb06161cbe3a1872e8e531fbc3944a058152281234cc003040e1a643ed86f497b30534188499b8fde266a15cc2cb057202225ebc24d061d2f56127830e84a309440fc4bd385860222372c0d90d3f050c001869f0dc92f461508088979f0c341374bcd80a204e25e5c4f109392f260848300978f130433e4af395e60b9a5e2c431086609d25e1c6610c320bb25e0c20b04692efe2388aef95de198224fc103093d2ef60448bbb8082010c17e4a77863a2ec238aca770e292ee62f7867a94ab0c7452a4bb780ae04ca27fc50109fe2752377c6ef00f52ed629283d5091906ee03d81bb0ddf1b1c3ed86ee976701fc03e83749763094c1874b6181ae2d825d7c445088214fa54fc64b0cc10d2e1a58a9f00f51b363dd86cc975b13e45a64bab8862139a53bca7714392ea645888b909f222ba5d3c06902d92e4e06b886e96fb2df45c943bf874a0efa5d2c31906aa0e5a5d1c58b0be218ba5d0c0d716552e7e02d80ae8c5b17bc2e7862c973b036c07c81348e371d0c38d8960973703f42504b9988e2120a5cbc447088615ea5cac10302692d7e3258b5e972718bc31884310b5e104a5c8c02d01c12e3e0cc8088971b017409c4b8b81c612424dec5d713792e260608b8780ba04ea5c2c395073606644fe4b8381ba04ea5c0c35906ae02225bfc50d09392df61d283a707e12dee16689fc96f30dac1b6808896ef040c09c4b7580ae02ba4acc40912b12dce22384410c5d2dc6330863509012dbe1e08b6d88e2124a5b5c5c90b8a24b25b4c41109cd2d9e228861689df088c2fc857689d313bc20384e896cb0bfc110808901fe0c025b1c22506092d861738b5f8e2a29dc3304b5d81c613c42504b5b8b6209525acc209049e09ba5abc209043e093c0fc45f3844617cc2bb4b5585a22d4e02d823c96a30b5c1754b4f88ee13cc2464b4d8c9619ba5a4c06916912d2e52a8a67169307340ba4b478fb61a640014b4589aa199a5a1c2250aee19cc17f4b41833e14aa59fc61905d52cf602e823c9677038c2494b398c6e0ba235dc7d70d752cde25b859b00ba0fea59ac47109aa12043b9c7730f2e1fa433349f58be215d24f8c3dd091a1ddc3a6477b93e21dea3f0c9f50fc12cce25384a096630ebc52d4b2f81ae2cb62388b2b85ce2ca64d18482964f1a5c3244b258ca22c8e26d86608ec31d842004b2185ce2c7e4d48116963b04844d482e696370b5417a4b17962e08841814b1984420bfa58bc089031e0c0258ac4d508e21944589cb0514361982588c6370c761994587c7a30abd2c3623883af090a28242ae4b0b896e166c584c05d07ed2c1e2a4854b12b52c1626a8482960725c45744b018b2a12c43244aff879615d257ec63509052bee16a82e495f303a4072896a95ef083c181498b875e262a57ac2e915e718f42414af18cca2bbe50d848295db197c575c9c50c2d2ba607582f295cf0f0c2b74ae5843a27424a4c2c7056e0222158c2b1129201ea571c7a30ab9286632e87a394321e8a503c79315a91b7e50386de8dc316f432f46dd8fb21b7235ac6b50dc11b26364807a95c326a40904adf87862b762a1856a95b7259c1754ad986520e6256bc22505fd2b56228852a934f041c181475b8eb610023b6c9a70ed92b4e23884809317150c2ae47cb8a8611c4242898b0ed61fbc3e54ad18206128a291c52302352b3e1d785870ac92b360db811a9597035c5624ac98b3623fa563c3af13d92b1626b8ac3875e1222560c32905fd2afe0718300957b034c2424abb82060c02094c12904691d7610e82fe8d4b1004352875c957301c413c496d8f2e1b7a358c96d0db91abe38a87170d5e1ac43f287a30cca18cc2af499d8392267255bc10306052ad615585c51561) (ReplayFast.packedGroup 6 0x333e06988bc9997150c2388ccb075e13242ae8ccd94121202665c3c308e2150c1d78b0d0aba1e743d287770eaa124c24683dd07c213c422481130a6e12d441d4cc984060bb2663c59111691db60d484830eda046a662c99b0e21330e23889409983124436c811a938b327c33c46638cc627143094cbf8ca22222367c6cf0fc932f619a8cbb834e0dfa65cc9a305cd32de26a87e50fd21dbc3ca8b050a5603040cf813a996b1ebc39e46b186fe278c6234297853a0a7c33d40cf819e271c1c280190d6107de14b81f68037033c00d81210db6253c4af82e900422af2653c20505d1006e00c801b194d324e5748c9317c507de0fb825495230b445484cb3819a06a408d8ca90db532c616a833705e532be2538b7e995b0ebc2a183c3161a27b43b5877112e61d4c2b5860507b932ae60b855c9953253c4af8a6c994f28b41744ca592ce2a9a5f5c96d0f2a046c5ae85269533118c1fd47238f361c8a23cc53b0a8214445f5422997020bfc1808229153111de23b847912b503b64ea875b09f61a840768a70939f273c33349c38cd6270c3074ca394fa27143084ca189e21ddc4df8be3115e143445c864b066e19ba64fc5d70ad532764b287e70cbd326e27c866a9933197c4e2860e985b1ddc4df848d185a19aa64bc55d0c721202374c68f08c612c42a045a5861602dc0a1c309061616940a186e90ec1325623984cf19121982649c77f0e4927764ee85249923034c24149df89aa277c32e4c8f88ae06d44ec4109879615d42bc8109053e10442fe4c8d89aa114432e83e50ea21f92645cb81072925fe26a897e93bf277c3f242578532095a644c7e50ede1202636c90518d9321e47b83cb12311b4616386d0990b11d42424c8382f6061c2934c7f865e31fc1bf4c818ca2268263fc179061531f62f1856a867f0b74074833e98f718e42b74c798bde19e263bc20f05fd31d63ad85470d4131ce3ac8c53187a2752638c59f13a91ede1a0866c8b9b173420087b698df11cc2404c6d904223744ea4c6b83660e120d2c1a501d2047a0c0c181061531a626e85c30cb9319e21c843d0a4931961d0839d0901318e5578804989b00dc62689d498c306cc6184c5f8bb215aa62ec1b30d4d316e1e2856e867f0cfc1794c5986b60c0262bc0e315ed3156107856c98a70d241a386c88fdf217c3ad41af835e14aa3a2c1b106fd0ee63b0869b0d521d1417087ef0771314621c843d0a51313e3ac841d890610742424c4d87420e742424c4b8346061c08d4c4988e612ec2414c4781a6261a07bca8301ed31160be817f0cdd06fe37781be988710fc21e866a98830e841d1899a987f195c1a18c3d8bc219b261dc5d70aed30be0698c2e98270cc460947c98f92185261cc5dd0cd530de2da85450abd30d61cd839506b22522619c49b06052fd64618bf4985f261c1988c2e970b00245c24037807200dc08e4c318e26261a617c9e306fd042608484a2985b0f04615c5d70ae930a619c833b0d4d309e3cf874e984b1dc44b285609847195c1988a409843038c08e4c1f85fe0c0c0cc8c1d8176042a60dc1b70352219a60cc8950026002400887cc8db31ddc36c4c1793f61842084c1090a3612723e4c7950f91305632b8a409827195c6034c1181b2256a607c66b136a1232606c3af0ac1302e26584d30ec126be32b833106fa26bc603444b88a6112c5fc4c098956163c5934c078bba19b2602c6a70e920f1a291c0eb08e21c4438c877712da26342914c038ea21f0a600c5430add148e5f1852309052ffe3a887f297fb112430b4bfb8b1e15da5fcc4f509fa27525fbc47509052fd6009801100121f1a5f9c9bb0cd92fc62e08ace8bcf01ec3de85e68e0b16a4124c0030e0a09225dec5890aed279e05b814313ce03d25c2c01300221ed25a3cae917c60ca4278867c94ff122429583a908920fea53dc2ab0c2d1ac63588120941f064c05e810c92af0c74034826e91df0a9c2db89d491d711a4344863091cf083c17a80e30269238e18e86d091bf1aac3c648db85860ad45de48d785820e42469cbb1002122f616a87dd05ce253c38f488f86ca0c5a42fc2d905b61a82420c04f015d20062a2899a8fdf151c4cd47e389860c523eec2d505e51f6e16a82f082a3054420747d9849a093c20980888deb2d1c35086f50eb6171c10347d79186094c00488c3049e094c00887c68d6f0d7435b47d58ca229ea041c083141d005641780148fa3208c3e847cf8ffa1f3a3e6c8070f991f1e40787c68f8b207c3e247bb90561eea3dac8010f691e5e41387968f1720cc3c54783902a1e0a3e9c44314fd0e9e02283a68c370a8430d47358086255a1e8c44307a10f3622183cc879f110c1e7441390361cd21e4c43b07910f1e21d83c6878b10ec1e243c9873e0f221e3c39f078d0f161cf83c48027004c20940098012104a008c0110825005647580148fa3237c00a47cf908200523e6c88f00291f1e45e80148f8b236c00a47bb91ce00523dac85f00291e5e47180148f1723bc00a478391a6005239ac8d70029103e2078014874f0e9c00a4405880a00521d2c3a500291bfe39a86fe8def1cd437b46e98e6a1ba2362c7350d8910063c5840080f71e2c03d40038f16000a35ec78b0d791a8e3dd86a28a9b1f5c2a646f98fae1be23a4c7d70e911d663ee87588d3b1f7434e46c18fba1b02363c7db0d8d))) (q (q (ReplayFast.packedGroup 6 0x257c1e982070def22cc62a86f70c91315625784b5115e315445846f78afe16442cb88b5116e16f44c542078212222416a8739114a22ac37b88a30d0e1a4434988b9116e22c4325897b129e0b941738a7d1a52198400f81e9099a081a37bc10911120b5439c897b129e202445288ab05ca0b9c00f81e91a5e0ccc19b833511721a1434188b1116e1bdc266873d8c9e198237bc73912f634a40f4873d0f5e081c33384d90eb6275437c8a810b0a0862103c5bd0b8a170c10386f70ec134be39c897b0e6e25bc08488891012229445582f301621a843548d2f11721a1434188b1116e34a4698864f0ec234d626c8d338b86199a698c6610cbe108c266875a9a5f1ce44bd8737137e192c5a6866d14fa198425d859f08461d8268cc329033e0e42689c37d070a32f419981b913a9330e45983d31016122c1e684b5116211c426a8cc312821dac45b89bf0b1215d44fa85d71172192c64d4d0f83360432684c97b0ef11dee3bd85249a0b13ec27989d49a071e6c3b849c589e2271262ac4d519852c7e58f82ec95c32b8417640c38d921a9c34e885f01860b9a594c18d06012bae0e981c31702340a084c10911650dc6575866682132ca445b8c550b7a042445484ab096e12c4457883b1162349426a877282132ca445b85bd18aa0ebc08484af094e20ec45880d3128218d44ef4109965222dc1e985bd0212202c45783cd08e22504458837119e716444dc4941875e161c1e985bd09aa25043b8876f12ca1f942ae8cb78c661972594cc551016202445288ab165220ec25b84af096a22a445783cd116211c426a88b312821dac3b8877712e61d4c4b280ed116a16244dc40ed875e160c2a183c3131615845a78a6f0ad615bc2e385b9040a07fc14580ec965331540848af3196e22ca579c0d316521fac3f289ad0ede2bca594c0d314ae19844cb8635165132de2cb80d31012229445584cf09ba32dc45483af19961dd43b789ad0fca0bb417382050c6e217c32f85b90eb533b61d788af095622a2665c9ed091222bc26a84a71161331e33e8499060132de26484d509be22c442c8d051a11315608486490b2204243248597116e042445985bd116a19242bf880b0b3622a41e7898b0f421f945a28a7d116222e42ed8b7f96fe22ba615c5970c912fae4df8973116a192c2ee866b19e62f2a5cac5d718a91c0e060813a8bb7166c6634371999622d2084c6430c8222cc1b888a30d0e1a4434988b7116216f426a86670fbe1f943f389730ede1ebc2ed810908e222ba084c8b711721c0c2448ac3075222a408488b515ba160452783c108920fc2381c0c101ae034c42c883b039e2e522edc37111461a4c45884d511661a4445b85bd0cce1f943b7864309021c0c4a043718bb622dc34788b109aa1a0c45c864b0cc21f943b788b30c8630ac4548371115e11c4240870387521c0a1b8c8b90c960ddc1b8883b036e2faa1b8c05d02060c041818139053a063c1b84c2b9162135445c864b0cc21f943b7880b07a6346456180d31076040c6768ad08bb70ddc45986410b7a176c454858718561f945a28a7d11621a1445c4c2b875e1dbc3d0898b0aba22d431c822516862af4689883a8bb722cc2de860106ee190432183d30bb6147c5a28b270fca1e843f589ad116616f43208643168622d42c085430aba0ea4381863d08fa0b9a381c7e50ede135424180d31076017459b8449196d176e459864111621a142de88b914fa1f7c4b983771012229445585db185620ea2edc5bd14fa1f9c3d787e50ede1fac4d687410fbe192c0698aa7132e08140ff82030c7618f416d885f157a2bc420e86a90e061d9c2ac84cf1a1e1d8415385db048e16b2696c33906762752694c5b71a5134ae15388ef13aa34a6326865e9a4f17842ed89d4962711c426a8b129a4b11c40698b049397272c3304d23804600b411d457b8b2215ea690c67305420dc25f5c4d501a619845f587e899c7338c3c84d1f8b7a11444c589d90f2a1e9268ec5bd1a0d346e05880f29a3322bc23888b109aa22e45d4864b0cc21f7c3f287e90eee1dbc68bc795176a120268ac65d13932724292477b8ef61232615cc2b07822b7445a82251a2715dc18182ff054203fc1b84add8b02177456e4c2b8b7a29f43ef89bf12e6192c615832905fe083c4dc88b517cf16045f34c2b980e19b461588b495bf177456f4d118b7a22ca687c3850c2e06cc22c4d0d8f46199a685ca7d066e2602684c4c90962118c3748537032213c468484df10b13426456880b128e3424548862e9a13175c2fa88b90c9619ac683c7f112f629f2682c80b0b6616f445b84630b2a1ba43138631038a1d5a681c949072533b61818225079d339e6738984936f1c94390877f0fe633b2294c9cd0a5119c617f83030652038c4db86709a030f4425583ce99ff04e409d80bb021933e63298cf899fb11c42464cfb87ba15ac4b9874c99f319544ea4cf7854608d267ac6390ad533ce45a857f078215ac2a188b299e30ebc55e8cef8c72158a676c4910c6a2902675c4f10cf133a60d880d7070a339e4f182e699cb17043084ce392be120a3d4c7a90ad533862b587b10f5a1dfc3f9848d19bf18d464d4c8b93462b0a4feccdd19162e040e189fd072533760e98cdb859a0e6a66cc4d719af11c42418cd5891a334e4af877899a31dfc38c4cc79152331c665c5831995) (ReplayFast.packedGroup 6 0xf6c16782c1116e21cc2e2898f14fa1f7c3f5896f135a0b9c172811303f60bd4107823a87b7042444482d5023e011c076880b10e60f6c1cd8399063e0ca442c80cb05ce1c4438b896f12ca1f6c10785349017047c023898f047a083c405498f8212222416a81a50c9632344598a791325202e084888905aa047c02380ed0c9208fc0fd8afb0e2225bc17a80eb115e129c6a043db8212222416a81a50c960f6c5b088588a6b08f411a857f0b22323445981fb150e22d21edc1d71a81069645c810911120b540d288a30d0e03b406989970e221c6438b896f0eee26344b28ca10c92332c5a38ced11650696405810911120b5445588a51012042444481a5023e024c1ed8535131e23ba29ac0ed036e0dfc29a873891df0ccc19a86ab0d8e1c3c47784cd09b234ac3b082b312bb19342dd865e91df1b1c38786610cce193432788ef13aa172c15943db81a603b20d2c11f01da042444488ab12ba1cdc39c873f12de257c4bd8795034a22c40db84d50a6a198452b852b01a2044c31a82f3012a1204199833507b6012a4aec0ed0bb6202e0d288b08bb706dc1c241a586ee1a140768109111222b440582d5132e1c444b78777168e22bc25381a4823f03b40848889115a202c59085db1146047c69d88af094e0b544cb89550e762a5445c8685034b143433e8679094225740cc8bd0823f176c4518b2101da042444488b1036e0e1439d86dd023e176c45188b101da2c840848889114a22ac24581b7070a1cfc3ca873b0dba1ce44bd84d5184e069429589cf0cc21064325864d0c9e1a943c485048bb7202c5f588b90d0e35045f08591191a166c1e788b3195e176c4574beb97d632345f08d419a8222c25f0c0ed021222245f08d0897d7192c32f87df1a8222c46a388b71a9222bc2538d090b222faa6a4c64b0cbe1fac35a80ed0212222407580d30239351e34980ed021222242cb864917c3129c4d588ae823f2f8408f4d43859a0aec3438a33072a2a7433e4ca19a8622ca590c8b31a7622bc6a088b1094e03b4084888905aa265c38b89650e2225bc6a18d091146328425080e316420de41794d458b7a29f26a1c57f0b2232342cd88b5131622a26a0c0ed1a7f13545794d3d8f4629f229ac97b12be135429a8b049a7703b40848889135703ac16a80d31356265a69cc5e313a934be0ff82e49a230abc477c5c311dd2c86076810911120b540698b209a131a4c3244cc38f0a140a655c46b0c6131560db8c2789aa149a601c63d0925276e33789db0a4d2fce07583c316d925063f8879f0ab924fe2de8caa914f0314068869c9077133c4ea44bb98060f92103c5790aea083c2eb8bf30fb503b625d8207116203b4454883b146e01742cd84b70212222416a893f114e22e434388a3168a1fac4d682e505ce07ec060823f02760a8c0cf89ce914f24fc25d80ed115220ec25b864b0cba1fac3a089ad114e042444482d5107603b4454805d0b3612dc4a0813b01820bac0fd823f058222cc1018872928303b4454883b146e042444482d500ba166c1c781cf047e21640fd80d705d524fe25d80ed115220ec51b893f1172192c330883b01da22a425b8a37127e22e43f587411a22229e45388a2927f1a0c49f44bb840e1354458420781da22a441d8a37096e04244448809114a22ac34286931172228c3258337114e0b5439b873912de26fc4a7897b05ca0b9c33084bb0cbd03b641d820701d9086e2ae8c2707b903b610d80ed0d0622dc34288b1128222ca5bfc64f169e342433040ed87a6202445288ab11662dfc45b85970c9212bc25a8c55115e22c43b5877119861ddc4b9875312ca03b445a4b7f87a6202c2de8941116212d432485910bb60f3c5bf49418b0e16f41d784d512823476333863915c5179e2cb86910c91086e45c85e7114e228c10d876f0fca29f4688cc710c9232362cb893e98e31a4449fcd11116d12ee211801f0c961f6c3ee8b4d0cda07a405884bb0b3e256a453c1091112192c40488a511560cdc1be837f114e165c5d488b71166347433648a7833e025c15182d50c96229c3308a7d084624fc38882e505ce07ec060823711ce1c843f98b4d0cda311425d828318e124fe211864b12de26fc3ed8b4d0cda311414584bb18e1229e16a87df0fd625bc4d687db05ca1bde10781fb046d086e084888905aa22e42f3864b16c221640e7821b0992135445886930a82192429d84490afe165c5d484f1116e22cc2de89c28437179c49f8471115e22e4325821b11621a4c32486610b22165c3ef8beb116d086e45c864b0212222416a8b6110b2073c2f3893f08e222bc45983af115a202c56180c1026a04ec08080fd008e015c0288089114e0aec10d86f70afe165c45b85bd19191bde08488890c9208dc34881fb116e16f42c386af15f5179e1e98c55095e22bc23884b51162135445c86f702122224325880911561dac3b78777137e1f943c98a71091a2d34335865d1a5e320c1e183470c0a167c22985e6975316442cb88b50bba22da37bc4af096a2ea2103c10911120b5439f87950e7225ec39b896f1076202445288ab040e1f6c17a81850dee34e44518333066e22e43428683116222dc2288d2909aa276433086670372193c2e189d49a731a1c34988b91162192c39c897b1a6f13543304d2f916212bc5d484d50a491bde3cf895f07a61bda103c7390f3e)) (q (ReplayFast.packedGroup 6 0x99e2fd83cf08ca14fc29b81d512b1098e2a185830abd058e033800700620094133826304d20c44057843502c6054a6e0c099012e184a67ac77712e633d424942cd859a186a45bc0d3116d36fe1a782fe97bf082c5ef49e9844a164c4f44dbd9402088415d8dbd004a08da3ccc9ad0f3127466c889d0879b01141e64dbd80fe017c5004dbb97022f240444db984420d8417f4db7840617046aa4db587260e5415d81c29b6716f432e4ce18b0a17746704db1843e15da600c58318012b960078ae4981b160c2a18c0c88a7114c0dc852a95cf160c2a18ae69b5f0c0c0cc82fe986733cc112804518660f326d6c5830a86086a6d5c64b0cd536a64af8ac49b4f18a43178429015611aa6d2cd410c5d368e1d78c969b430d9433d475f8efe1d7a6cfc39b07260d740e14d9d88e2137c0668af09b371dfc3d24ceb8bae33aa56dc5c104062b6c6aa4d99865219f264bc6650fca1dbc3d08c969b2f080c1754d9590ca0c7c43e4d9393ea17c41e684970cf11ea63d4860e9a1b1354686898a8227136c0d8811296e3257c4bd8b709b23010402183029b1f08841b582fe9b1b16f464e8d5a9b1708dc012823c9b130b0c0278d87841608fa63dcc7b0925361625886850c91126e0fe86a0817b02f424d4d83844a15dc17f8303033234823d8c34f06360c0417f82210f620b3404481931549360617f8973041e2cc24dec3cb15fe26f424e45718a8625cc32589d50d4e16e42f185ad0df215c40f782168bcb0ce42f2866c99c706c426b8ce29afb166c6be4d7f8b0235ea6bec4b11a1135ee2de8ca29af3033426f87738ee6120a6bbc0cd09be2bba6bac42f077d1eb646282ab10f919c623884f90f5a177410786709ae7232c15588829a7b23241558880951316f469e8d5a8f630c6c0e183908f5b177459887b10f5a038c3f9830106522a226b8cd4d119e1a0c4664d6f8d1e1a4c4664d6d84ea0baa6b5c8c50d22247a6b4c7c70d2200526b3c7e5143d359613a8b509ac70d3c1c94d6188e2033426f85c915e1357e1ad82ff073208840e14d5d86ba25125c5c4f11715356e2de8d5498a7314c3648d5989fa19ba6abc65d0fca1e842b1847d134935562a185810abd338e67185269aa708f46a8ca310455353e2d9863099bf16f43258cde9a9b1a1c34889349a97231c348892699bf337c32e4b2597022c940444d49888e111433c4d47811228cc1cc81910cf935062d785fe9a7713542404cdf8bba2f963ef897316611ec627c85dd16621ec43d6877f0fe6337c2484b4385ba0d0417c4b318a8616042b64b25820a0c0258fc59b0c3f017411f461b80b608fa13ec1b906f20c240f5827d12d5126e0c9810a87d3142433e42758e3225544c687e517c904262c88225172e26e42bb830305fe01141508199011204640fd810901f6040c02b83cd047a12dc5028b910275046611b80a5047504262c8822513720bfc2bb82a1172e0114181819901120e243248b43065209d4084834f02320b0c5ab8237047a009402d83a7020e0f3208cc0e3064e0fa42fe868f0c3e2d5411e8047023220d4433885b10de192c4bf411981ae126c08c88431662213224dc84b118e06a458f43e9882216c418a80bd02a50e26022830309360fa44e8823b047a001c00782c3041909d6183822505fe16442bb82a1172e26e40228303033202245a1861b1a421a4c3488389071617f411e85b1013a09d46a08d3b05ae035c17589550fca2c926a0c83510da215406985c50fa934ee425887f1246249c06585c10fa933b60d884f919d9342e0d88ced8c96272e26d89ca823306ac06581190db61b744bd873b03560dfc4678b238c962c8a5c2c2250b2215da1f4c3e90799218e4318b8499c30f0c27c8ce10c6618e460741f985320a740fc4ccb95fa1972650c68b06b60e4a646c64d0b72197a63ac48518e318e42ae4c27841e08d25f5c0fb06052f86228852497a3151463a4ba9859a0aec5c08089060b03fc182473d961e287a268c4d10e792c8610185c905ca2ae631b865e951726b417645f98bf20d7433d4a8781fe04e253ac13b031a04da4c7c2810a56149c04d81890d4d2536141827f0ad922de1d784848b1b16344fa40c783fe081442f869d018e0b9a455c2e50c761582452c1ff0d41070e0e981c28bdb17b42bb480b858a2ae20e1c1c3011120260a4807382e205b421980728fc32e8c0d28a8a812b024c04a86168a6b073c1cd43db8a1a1a2433c41a58be219e40ce867a823f016c1fa41138fc2199a076c1130c82044c1ed80ed18e2228a076c3db02260694325811f01da04244448809114a22ac19b85350e6e1f7c54a898514ea0dfc33088b10346108c267868f1a5622da29ac1a50212222419b811f008e25bc29a82a3152a1ce44a7880b041e08ec0fd8afa901704243ed88888a6b0424444811f008e08f410787da87b7047c02383db054608fc0fd81a50c96197c3f589ad154e03b21edc113034a192c32f87eb0e8203b40848889152a228c3498d3f1161044e0848889034a192c08f804701da044c451833707b625bc4df866d175214d4685865f022a1fac17b8741041e2a54151823c8a6b069432581091112044c451833707b626fc3368ba90bae16cc45985c90b7a21cc4a688b687b7069408488890226228c19b811f01da1cdc1bf8115199d044e0848889034a047c02380ed05aa) (ReplayFast.packedGroup 6 0x1f7c39482d70fd61d0463f87e70f5e26b46c681ff040a160446a8817086e2a0420588470bb60a9c061440b8c56160404088ad0ca216f432f85430fca1e842ae83a908822cdc50c88f282b30204456891706620562040c081122e102c1948337112a245c201890f0c56177448585bd14fa36043ef440b81020562201c2250b222e5a0acc159112a245c31584030c9618ac221844714fa1f7c4df8c07121e08942bd4159922e192c31581590806197a0acc64b0c561f7c3f5896f137e1d044d687db0cda2a5457d896105160abc69a40878882111429f853d096a13245798846810318ac223844517da2254698808706fe38cc46a8817086e02044b088bd12aa05ec3f2840b1a921a1448384d9099a349a040c62b088e11145f688951a620204043837f1c660aac43d82a7055e056420587df0fd625bc4d68d3515f5102e3158667080716f448541598182067c205840d080613240ac8863029a0c740b840818c56111c2228bed1a6238cc155887b0546020269ac01f11aa205c21b837f0fba1f6c058817b082707a44b54081880619a43158601081a38ec0438685120e174c201840b081a0dfc0d88863063a104c10580809a63225439b873912de253c4bd8afb12c23524043801f0c5634a446a8817086e1f743ed80b103d21a8434289071a62193c69a875a9c67021c1be4349869231ca270c5c309c2199a712c5c50cbd2aa60e7839081ab0354176497d85ba0bc2489c3af0b7a1204481ca1b0cb9206e257849c8c57244c2238441120618ac46186910b2e189a315c90b1206244c22084470b2e18ac31382a3058a1a3c341887b120e245c2e48e250c9625f41948aa9112a211c18081031c791f660718494810f11142238e348103206c205808701021034201837d06fe0a8c0d8827104f2218c03787d89a5f34bc3504e0983721aaa6fcc20b1bf1104e40d80870102104c3ec820904e1346616e8e0896e713e45208d190a4d25d62a183c312ea262a50cc4d51432262a481c9131c660b142cb8b730d1e1a0c48389170886111420b89030c86127271ec417120538ee6a489169c730aa44ea4e3785aa0cdc1784e3586521a02719c40d08061752718c759054a0aa436443738cd20dca4beca9512fa29f216fc2df01ca0bd24fbc58708a227da3d6c5dd0f5a21fc1558c168f5b17743d68c171c6221f23d6c37705561eb4718cce110f110d64958435124538be16a8a639b6e080c5314c178b8236dc2c08c169c5b0c6c66e8a0b1b6938ae6d78db9011138a625884a70799389e68d82369c4b0df44be8a1e95ff163c57f4e23830a046a710c0d31099387e4288d3f124d38764f18960955b1c5c4aa89650fca2ab270bc7f10cd92bd606984d50cba1fac3f289ad0ede2bd24d4c9a9023524ee238893a95bb25cc4df8add18720f045e54d7b92de26fc6588b5d96ba19ba68dc2950bf92f5606c8a8381922a0c68d4bd3863a2f4c5ea43fb8bba35ea1f9c3fb07e6163c1e84bd3801a385c1498e1d032a2f4a70ec24f063a0c5270dc88b1c330b545744e17849e003418e820912ae0c540fc81950111385646388cd117e233c67088ca8acb16f42b24e13895e12dc1e64e118d0a221a707c8310d0a2082706c8cf0d0a231a705c8a10d0a2262704c34105e12da62048b6894af253c4bd8a5705cd274e20489d281ab035442f46058caa13d433586050a490c4e1a883129c0f18bc21486289bdf1a446f74e058402217a701c9551acd380626a8dec9bff13542444dfd8b92080c549ca9305d937ee16b8d969bf301bc13c4df78cde0a343354df580f61ef26f9c4b50c91368e2e48da29be3257c4bd8cca9bdf0b3c1cd4ded8b92080c6f5c65116a218643324de9849a09ba6f3c14f06212e3e01f839b072a0a4c0528b8e9bcb081437a4de3925e0cdc44d4ddd89b2199a619cc330c912efe26f8bbe8ddf1bbc0de4d47866e333a695cddd062930ee1078c3a965f135c5974c9b896a37223b6c14f098d099e03f826688b703343b6441789aa192c33087df137e326c3bb847109f212343f2876f09021fa43ca8bb514820a345388185087e00e4293852501321a9c3a483c7082e1b1c3b185dd08b50ee61ce83b89a4f0abc6954c73988631ca133c04504cd31466a48d46931f31444c74d1f8b0a347a225c43d089534362c18d0c95d70c7c5754d05887e349a5d7c43d1a0913fe21e84fe88f32ebc23c4bf9887a2fe2592c00b164911de1d08476995b16146564b179b222c5a572c00d15c92b7e2c08ade9bc30db4594480b8ba2202a64ac64f19292f7e1618bde9317160c4c54d5d8d163572368c31f0da1020e03e80829a9735bc6a54d01808a34023e9c0450fa50f4602283d0879f01141e74c5f863a05d40b8806f029a1e2a3a5c37d070a0cb40dc86a68abf245c004855e878b11cc23a86a90e961d841e28c5e9bbf2ba439386d28edb137c3b64ddd85320dca6edc0bb0271340e2a1847107860ebc2b78d03090937661e184710a86160c1d785610f3a1e943bb8755131a124c1f0848501c6011c06081369baf266c3ce4dd5926a35c46154dd394ea04326e8c2530629373e19588bc83cb017409d83f903ca04da6e6c1b115a9372e228858507b937262cb868f0c91371e30c86669b8b08cc1cc4dc380fa015c086813887670ecc10285608abf245c00980110f1510d647c8ce11235)))) (q (q (q (ReplayFast.packedGroup 6 0x3a7467684f90ce2276c4364ced896e12bc47a8865123e281e26b8a071595308e25b84af03f6105c40e88d911ea21944ed80d709ae308c2448483075618f431a82eb0fda3aba611c76b0eea1dbc4df89ad0dda1e4c175815d0a5618dc20d8eae94730c0c110800b1d6a134e0448149829202fa265ca17095e39c426587b500a2134c3fbc91d19da21aa3dac7c519da1ed2269c133099636441808a0509a51b2e27c89da89a7134c322823e89a707ec20b84b7095e23d4432891b0b060ebc56585431849132e50b84af1ce228e4076865706621fdc41488e5121a24743dd82d708e226d427c8c23002e3ab43fc87f109a6132c39786cb06160c242d581f1016e256a3fbca3901da285c25b84af0b4a01443e2878318460f0c3fb877f1d4d3afe6708014886b10d449647ad92361eb448f4ebd844208d251cceb514720c041b18d9101113aee1bf837d012e0a943774eb981ba3ae261ac9bf18693ae606d87d0986b1ddc4b9848d0c6a18e43378c350add3ace02880dd1d653ade19483009d6b015c0e681328b4b16940994eb38266397e0e08e5e9d6307ec11d4eaf8cda17942f18bf893b7135c0d889db0c6a338a756c8b50f76014432b83310266067c4ed4ccd8a860ebc66685609c2f15242f186cb1c2d3a5626f8e949d5733144b14b2f81ae2cbc31b8b129d5337dc2938525188a02640dd4e4d838205b25d3c03f1c99272e005814d174e0222206c1b11395051626b840c8173051405c4ea789f233f2602c43b18093a9601c803d16da2072751c2db01e5035606a82e4982b069c29349b589f230544da8a70940f1dbc5034ea18c962efa74fc8f519da218274ec91b19da21a268bc4710fe21fdc4af877f1a2d3a6e06c827c9d33036c06e87c49d2f11c46714e9581ae192c5b0863d15dd02d632584d50cc21fac4d687df137e0b9417680b505b2036434e86a10d9230a427e8b4c8b4b0734505418183021692749c02500620fd2113c00f044d3a460ff869c949b03f45264e8f87c229bc0244e839d0619f2746c0510469338e06b8ce29d170a345504e8988920f72743c5c506e13a1602b8a329d07145c0444e8183b22a341804e7f844a2de411e4b0f961e197a73ec5d70546198a73dc42d09cd39e602b81389cef07640e380889ceb073c4334e7388920f92738ce1319e539be0818a2e9cdb016409d44978cf2125c2ba4e6b81fa04da734c3af04351db6289876c97fb07ec2ae8b1f07520a8c5fe8b369ccf12bc3244ae38b7a2b8a732c13502760404731c0570111398619982a706f9397e0e680889cbb1a0c34289269cb7002400880130f2d39662eb857c8c4f189c05686289caf016c161823e9cab022452a8bc89ca7364452a8a269ca30f3c5684e4f8652175c278867e939b27341c24aff80b22bfa13ec1a704f9393602c808895ff073409d4ae38b0e2b8a30ec591095e19241e5805d15fe18741fc4e4b80a22f3409b8a05005a08d25c6cab715a208841e78969171939261128ab69c8f10241df8b369c8b16442cd83ce9c8708942c88cf3164e17cc02283cd1b5e2d540444e418d1e1624324457d8afa1f4c2bb47b18f62010c6df4e3f808e0f8271ec24104dd38ee4b385629c6b002400880130f8938ce008800900261f42716c011002600243dd43db8be20f6a715caad05c9383622483e2844f089c4e8458b8b1627d26ddc6830c91225626a88949b6b010402284a29b3f295433e867b0a2e36062fa808888f3242c23c4d5f95d62a5a6a4c98b141222da6a1c9231316249269ace0d1a631a4c3438928986b083c19482fc97a7144c2524ba98a3219f2294c1b70a520dfa040c0811c592e5e0408e2a971f02045c74b7b81022dea5c0c0811b3d2df60408bd296f302045d44b65810236d23d8c0810f612c960408b2496bf02046dd49fd810227f25a5c0811abd2bae0408aea962f02046a147e181021f820e1c08103852a5e0408c34845302041144a9181022a42004c08100110046040801091a7020446949498102252246dc08111b5004e0408012951b02045c04a058102281252ac08116f1291e0408a46946702045194a3f81022df2513c08116c90ae604082b89417020458b49b781022d2a4cec081151925ae0408a3e92d302044ce471d81021c724a3c081144d245e0408a54921f020450546b781021ada044c0810111242e0408946920f25a41724903991a23ce0ff86f491ab034c56648c3934622da456c9650ab922564818b0490f7029c056823c90c72d7c172438d871a0c02423c9a3132d205e2ca86488c570cc41bf45db8b2e24c2223c4f9136d11164c589fb0c1d110e37c8c28888306e421bc2af070906be22b81ae881b11c406b84828817073c46b440388e2244a040c443088e0204201890e8103020448543fb81d6333a040c08111860fec48b8447088a1a1c33c43fb8c5616042a185bd0102205c21b864b14fa177454483fb0fbe32641018973137e026c4a68c39180e062415844038b2215d2043c2ab0b8a328a040c087121e02042018894810318ac04088ad0ca2242c2de865f0fd626b43a087df0e520b5c46a8817086e0cac558896115f631fc18582af054e007c0ff80b312d5021e043890a82b30f0c24640878c56020445686510b7a197c3f5874102b21114223840b120e1a1433f808706522a5a205c62b010222b432885bd0cbe) (ReplayFast.packedGroup 6 0xebc43c4147866e0cc4444404980ca01241b18933125e23b441882ef028e011c02e88ff079e12145688920828f01240328363106610d41e8814711fe2b245858b2713e60af40188b1e828f01940248363086a24842388929126624bc2a1891511da20c417784850b060f0c6ec83af03f6080c44383e5164e24d40a384510e9a1d3c10d8cfb12e6257c2da85df15ce120460586ff14e50fae1f583ce8d5b3764497462b8ca2241a312c1fb12c512ee0608ac687ab03ec09b42bd95220b4407f8a0b150d019602482ef06c6019446588bb101a232415e804700ba0f3c45f8ad1090a231215ec363086a0f4415e8363086a231446488cb0f9222fc6ec81fb04060f9443a406580920d8c177806511ba2084491892507aa246425d804700ba23dc242c3c30b06043c23883af1bb20f840ff82050e9a1d3c3bb895f16da12342428187150512ee024836300ca0d8c1ea83d109760af447b44bb86c60f5448c8923124a37640fd820310fe0f9459386cb0d5a1ecc06087410c56035c43343e58b2e28921eacad1086a01741e743639b22269c72142bd946e166c5858b2713e60fe40188625163d0196024806500ba0f3c568805700a20f946c88e9d06c6038c07d80ff0f6a02243ae8db9057a0ca407689b50f590d8e02e80570606282c1808221026a0224060836301da195c58983d480cb0f94024843507a2019451b81e58b362c2c0f2844b805e27ca032c04907ca10d474e8d91097603ec07f8065164e112c3d6c86511ea247c35dc1b1140d01962cb8c231522087411f87b5082e019448e44bb80920f9421a81370182105c1eac865103a236448e83d511e9112e27c86bb1d2e21aa21ac10315a204e472283cf1416128403e80a90156146c11f8b37080e00c41df43e58896011c028805700ba01244ed8d910976038c07d80ff011236e40768331057a2c9c21a857f136a247447a891f075e11446098bff07c90af66dc80ed0662195c1108597057a08dc4da891d123623d43e282091432172443e44bb942e12ec50581348977036c74c84bb0f75112e02489db07a236445b187ad0b36112c59347ad809236444ed8b6301fe038c4d987ad0112073409d841714711eb61108db901da0cc461189b5123a1eb430a82b517821f12611c597184528e607f891d1d3208743ae86151472165c3d64b6393660f4409b8a1701ba3a643dd83a5161612ea315c82314ea04ec0cf81cd0c5602246dc88b0934f08940818ad1134e2d8c50b8e4b074d112e22589f293b703cc06d89da98472a4411e4adf807e04da36ac5990da9276e08180f315a2285c06e83a6936703ec06d8136920f0b5c75547f78c6e18cc48347d98eee1f6461a47c9879e385456888c48dc721ac4368ce110c11b5623383f88b4b21f443c8ce1110913ce0c2849089a7052c72640f3820604dc09a80a3141501267388049125224cc2578921119e12dc47f83c305de043c079886f0f9212dc47f83c309a6038c0968b6d0ef21df43cf87530f36051c49785430b060ebc5738561041e3ac20a3c597125e24d41d78dca81e711c40d880d709ae338c24184f309f61dac3ba876f0eee1bb43f28b6d02b602dc07986d50dc628740a344d3942e20cc75a85a500a2134c3c547c9824e037406d8a170f1518561048235056a0b0c044444b81fe0174548823d047e0bec7498467144d01260248e71124a231c30a8a17095e246422580c11d723a84433444b809239c449288c70c2a12bc48c844b10ce035c75046ad88e21b2c49187ab075e1ab230ac4af123212dc47b83c31046208446e80e301fe04b45b6877d13661e6c3d787f30d961f241518a91124e16142ee856b0c2a18cc2a48455089a179427f8c388f9308f41078ae712451b2e2cb892315be249a225c04910463ad422584d386060884269444b942e01243e880510b49012625b84af1ce201240938a170896232c46288bf09f212ec1e186cb10b5112e257844b123a11c427c8ce310d60374265c0db0f75112e20b844a897713e406080dd01b61e0c1e184d519ad112e06084b7095e207446c88f51d3221941eac4d70362192c6858a9f15de1f7c3f287e90c7225cc4df876f0f2a1794244852b08960f641ea8c7c809312dc2578e710996038c02080ff025a012446588c5117e385427c83c30b2e2a44538823d0efa083c3cd89da8093132c2578e7100921fdc20b84ba8d77165c27c84711d3e338c670886c897704b407f80fb008212dc25788f510ca06c426b84bb14721d743e28065047e0a8c548891f0b0a11442ee87c915a912ee25788650362165c6768e9c809312bc7388049082e2472024c4cb082e04b407f80fb008212dc257864514721d7402487c480cb082c66c4049802e23d440e8901021e0bfc513820f011636240328cd9047e00cc1518a9118460ea448f8c290b0a11442ee86bb0c2a012425d4cd990fa23d40fd891b0a86160c1d785610f42359a611c2a31522247c2c284510bba18543df8973137e15b43198c069473010417d823d05262a4404482c30f59132e25b84af1ce2132c46588c5117e0f0c753877d0f360c0c10789db98022322365c0d719b1132e2578e7109960c041948a3913b62474365886a93b7105c2578a3906020ca400588650362308c0998a0b140a022c4ed4c2386020c0c110800b00ae02240ca80be93b712bc611823f0b2e)) (q (ReplayFast.packedGroup 6 0x13c4cf80b48567135454f87e90f2a1f943b787eb0e821f7c4df864b0ff620fc4228b4d0cda13f41be89db0d460a0c05a86c90d8e1c3c22382b281ef01241c480ed0cae0cc44bc8c2f188e03dc0d981a30e22255448288dd104226fc3f28a1d187e31a42678a068713181c194833714821804024882311320e2449182ff124a16f410785dd17ca29f23f7c94f14ae0b9c26787ee9077192c0698aa7138e25540d987e5153e31a4694883a9483181c19483371a7e180434b8049109620e420b84d510921804520884d05fe213c1078cde8c0f01244bc80f7009225e4069864b14ca22644b0871112aa26fc39d87e50cda0df43038a7c94cb192c41186010712248c49285bd1a0e301a1c4c2250b2233cc5f08389172d2906604898f8b2230ca4bcc845107e1fec425864b09aa2a7c3ef87eb12de26fc3a089ad0cda19bc60385d709fa213c5c288390dbb258404b8afa8aab265c7028aa681ef06dc069837f19ce1cdc39c873b0c6e18f416a82d905b626fc4a7895f0dba29043378abd154e23542aa8acd09fa008407b48f38b22089411b40f585b603d232ac84f108627a442444f58caa13d433748d587420e7455e883e8aab00e446a87fa80eb32f4479404980ea24a426a88cf0092228459385550e72253c4bd8b7112f22bea2aac2d509aa084407a891511da20c465e85550fbe1fac3f4896f135a1e5457d896103fe025c35083330d4e06e44c783848aab0b5426a821101ea24544768831191a198433386350c9e171c59585550ec2030435481ff15f6299438c83a9075e1e5447f84b7166e01742248b4102752c9e03a892e91e738c46894727932617246e34097803e1f7405880968da7032465c80788827283457d409786fa0dfc3ed809704fe104a03ac07500922264463864b066e208446e8905021e1b4c3938569124a1644491820711e60f344d787110e6e2bec54a8a7f83f626ee1518b1e935f0cdc4b789bf1c6e19b41078e5891e70b54325882111ba24142458a25190e1c443b587df075e2bec4c9865314fa323403c8c9511e51c9e16a864b066e208446e890508e211cc23a89191472248c38887df143e32343298afb11e629f2369c64b066e208446e8905021e12bc709891908e215a44928591040d15a632582d516c20cdc70b85690e221cdc3ef8afb12c226bc53e8a9f003e032426784dd0dea299c0f486d30e4e38da2b4c2d5066e25bc4df899b0ad238da4d7c33706fe3aec0bd8c45137632c2397c1a1018d08e6104821f04711b8e32b8c13135e1fe415782a70e8226b4397837f05ce31fc37149078a86266a371c0d70ddd1b3670189928c3b1b8c43240d5913e225c6708890818f1b2435380c701a9111e10081fd0d3901d62238075082e231425788c909aa192c024888b021e0b543668a3700ba1a5c30e88cb0a86180425788c914fe0f940fd8209041635b46b480c11cd51b3620b88c51192135454f87e90f2a1f943b787df137e25bc325880d118222fc1d78acb0d9a216c754831d09e2128424e88a301c639141e78341168630ec336444780ea302c03a804911160b5426a88c9088e035c13a8b231ada365c3f281fb10ea1dbc56588bf146e01741f28696888f01d4024888b088e232416a84d50c96216c48388bf146e01742cd86970c3a232c2a18a7f058a0f94518820b164e1f1a53fc875040617246ab8d6c920f01d442d80491116111c46484d5075e1b3453f8c3511460d0450e87df0fca1dbc4838480986b1ed45be87c694ff014406e820b086a0f940cf88cd17c2347c46546cd90ea080c2e48a1f0ae330d43f24447895e302a03ac049088e15c4087864b09aa01d454f8a250fbd15c602484d5153e1f943f4876f0f2a15c442b81b101ae226c565889100ba166c53f45718092305426a8a9f0fbe1f943f487950ae221c43668a3700ba1a5c1f28b5d164f036c73546cd8092135454f87df0fca1fa43ca857110e21dbc4ed87eb135a26fc44d8893111a201444883af1586114c24080d90c7a1b342788b4d1a5e30a2366c8071736128424e8b5d020239141e78b270be6398c1f2457189aa1b344df889b0c96224c44688050406172461a83a9076a0ebc448859b166e2c2c58484490782227468a852b0bca13d40dc8570986b1e843b78cef0901111e257810f182a01d626a833705aa105c22380f51202236454f87df0fd61fa44b789bf0e8226b43ca8cb11c6e1a8c65e896101b201d260ac417112d302e20b88c497ff0b545b04bf792aa2bea53dc5870b82114453d4be18b222c9a5e0c1e9043128b606c83b7145a194a483c63514711b3627e8c14842303641db86b30ca503d6064890680eb01d407a82110d991a8e0dc8383013614aa329c0d9194d01e60648c8480eb1aa4351869d0dae03d403c80751906314c3298c0a96c726b457d49f78406170415589f717e12d7610582090f992a0e15a8de894e7217c0fe82e4949b13e45f04a3992de26fc5ae87dc82a70c3c0a98314944b0cdc6bd4a1983f63552503cd0519f219b24edc0c917ed26d63b5848082a706540a94447888e20724d3c14d1ba20042483c475165522b606b8e1d06fd1f264f9803107ed1ed606d8a4c8f67035c4b047ad834e382237fc981153d0bde01c803b05ed111e01c8447155d1b2e04c86ee8b6b1dc431988ac886b01bc0ba816d0066130c73d43639102) (ReplayFast.packedGroup 6 0x2134325890911c22094351851f0cd21b8c07680871136378c60440878bba159c25a8d910df636e41e889690fb223e42c280871d2a22044348b7d122e015c4d9813b01ba1e5a068c443028e192c2de8a7d086e1f7c3f589bf0e8226b46218aa703f60344336837d06fe178415181a311e61cba068c32906720cec17f82250e5d03161d7858718ea157406280d117a1159651289ae828f110c351851f0c9616f453e87df137e310c65c8ce30b22336425a86090aca051a304c64b0b7a29f43ef89bf18861f943d087eb0e8225bc336837d0bae18242bb8be5041e1f6c4028bc28acb16f453e87e50f421dbc3f589ad0c960cdc19c833b100a223467288571016014402e88910b0e15946538203112e21c43da8b570f99202e0e8813b01820374176880b1d6133962de84df018e0abc0d689ce994f11c42de8ca699b3192c2de8a7d0fbe26fc62187eb0ff620fc66c883899c7192c2de8a7d0fbe26fc62187eb1052239444e8cd9866e2f0e2f18bc29973192c2de8a7d0fbe26fc62187e50f421dbc351851f0cd20ddc6c88cb914ca042411287fb02aa0bfc1948bc2997316f4427882911ca1bec48e83d108e21f6447d8ca7875e161c2b28c950902157403c820509ba2f42536cc8714da01e438b895512ca1f94481c98b0766240c2b04ca38d46214425a864b11d22444416851f0ad211c448f8a25193b1c443ef896108f62a7a123c0d30c96177460387f90fe21d044bd8a5706fa091c1bf46ff83461bfa21bc5bd0c9629f43ef87eb0fca26fc3a089ad0f42310c21b866d06fa0dfc2f08609055e068c5f280d3154e258410281ff100a030a21bc33706720cec402888d086d238e16a89968e5f20a44728437954e265c10281ff10be030c61784368bc71d044d6837d06fe0abc153872e888716042ee85bd0c9629f454488e319321f7c15782a7087225cc4df8be70cda00ec0f48337088513fe3ef87eb0eee26fc3a08a070bca19b41bf85e3036613fa643c7750ede26b43f28997154e29f450f8c8d05b20b6c6f24c858366252a25dc76b03a212ec09d4c35921630d2638c90108e231c263eca390e21081e19b820698e310ec21f843d181d31a61bf8b07033e138c3744b0788c612c42ca868f06fa0dfc151819f160e1ba262ec30d02d930ee0d480cd0dbe268261ac4c90dd130be0d18c5c985326b462380ec983707bc10c4be5873a0e8c2ae4bc38c961f7c3f589bf0e8219b45a6837d06fe17840bf82af0ddd29460a68be502e1091e63484cf054e068c12347698bba192c198833906761da41578c2914a220ec123cd11055e1b2438082ab1a4e1d643ef87eb0a9216b44d6824705b2265a528c0d3099e29445e147698ed220ee26e8af28ed3034c3b481b3019f0e1439c80cf0fdd1da619d8339107617743258c290d561da45288d2d0b6e34a465187e70b0a1ebc609c4590c25294606984cf0cc21fac3f289ad0ede265c5288c0b8042217a604c569180e1fe43f889ad12f6258423d866097cb138c27289a697c32bcc26e80d319520ec43f746df8dbe046a3f7c97b1a521fba223c1a9088d1b8e16b83310dc5110e22182169707014c5c141498b322a4430d8221046d041608281488c371664548861b01112f262c38564974f16f41d7865f0fca1dbc3d08c74971b112459b4b4198e2121a593ca1f0b921f943d0898a95ef015c09d4acd85563392532cd91044a12d464d8e4919e604242c883cd03a228ac02e8bfb0276360c11e8d1b1a462e5c0568e468fb312d42cd805d16161f244f98b1f047600bc1488a648df712d40818b8c8daf150c1e1847105de25cc4df899b0fb230042f282d90dae1bec10b4abf92e62bdc60047d988e20bbc3bb87d913362db42808ea294cb12cc4b48135027603fc5d34a41925a21b41d784df191226822b2c3af0b7a32742b24a0788e205624cfc4cf0cc125e62c18d0291c717746bf480b900e088c10f89691bb61f32387cbbb144e015c0ed813a816b0a9405a46ff83661b22351c66906ee013a2cfc241061d15c61d785710cb9108e6d78a9104690e261d1839d0ac62382027c049009e20f469f88c6822f170c68240f7851215b205ac95d1c71013e07b804f01a602d448288dd1042249c1c48329066e0cc419d8339113203b42cf81fb0602038c08b887f03fa080457984dd0c0e1b6c08d81b30846030a303c97b12ba1fba08bc30101c6034c1f280470c0e219c60d84df022e295c36d4607863a29dc4058de71c65167e19b88990652034c553871912da108c0d989c701262afc08b442392aa1f9454f84cf14fa108c19c833b18da323449143898c96249c411882111ba241406986070b3e311c553896101da07ec44c86a310fe0b1447989250d8e0dfc1be81b30346252c2f287f112f629f42d983888d8f192c39b8739137e25ec52b866d14fa133c26e85e30b9a08143f746a381a6167c4cb82d9154e192c41088dd120a15541008af3099e13743ad895d0fbe1fac4df87410d6a2d34336837f06fa312c14181b30185167e325871112aa26fc39d87e50cda0dfc1be8a7d153e0a0c0d981a30846167c2678c6c8c0f219c60d844789be1bfa1c4c9170596238a159c4cf0eb102d607b8d3f009f0124425885105660ca419b83391072165c6c8804f066203b2027c75d082e21243fd883f108a36e41808bc9020e022454887cf0116))) (q (q (ReplayFast.packedGroup 6 0x294646e8a5111d929b6536889694e7172c3334a6d9cba2912532c87f10fa38445224a53933e32344ea84dd0b8e199a528c8d914831a145224a39906220847078a451039107e4bd899f12be19843338b7118ca193420f86a4944b1374699499f8c9e267a4f1cc0b154d272e3258c4293670b5c6628986935f2df43dd49a79342268e06c820105d9268653986a092eb133c637496b81ae0bb24b4c00b000a1f3a109c2f105e608541098af88da7080c36949418c76158a481c37f06fa068c0d982a5016a1a9c3f589ad0aa905765be80ec811f023c0ae48c391062df422387ba840f1604103480b88e2230c62347f9899a16ee2e585bb0ec11fb6267847315dd1bd610186f48fb301a462e89568f972f3c0b647698a9215aa37dc0eb12de1ddc37d473d8ba218c2397cad712491bee6018ae88deb172439e46e3841e25bc3ed46d78b322a4451846d580620e92369c93713c62bea365c4b5009100f601e803b0add1b1e2ca8e5081bf053418680df005a255a351cbd90f7503162de891309ba031230ac6090c2d16fe1da85bf16810f1623883c482c7101c0b1460d8b063332242c5930909058e03e816285ef0bdc542460b899a2dfa211cd91084511162c284448c1310e4365460787462f422f2c31d139517866c88b968ad3160c4ba456596fa317a28ec31d14a10b6e16d86d289ff001475944bb801a1852242c4ad161111fe01e8c0488c7016c36a4447863a269a221c1d9176d10de3498df28707015c11a433b81920b6c17341ad835a0e1219cc2b501110cde0d982af0705081e6038543128107860718b6c82a32eec51340d192c2268c56340878d4619a40438c9b01a2213432580d302a224ac12381e082a31a8c0438c9b01a22134069864b0cd205440f0c89b1bc625841fd87111236129c51c415181a2192c35180871936213448488e1104a165c34786010cd236445808dc911f2129c74a8af312362b9443484c909ba133c23883c303c213fc53e8207110217340a88e1706630b5c07642078c9625743ac875b0aaa1c444aa89bf0e76179437f837e83c3034435180871b92129c48d84711936213457984dd09923a544348ae5160223e434786691b22034c48488e1104a165c1948331060203b40718151092622043bc8607076232a2068c0870d461a3c32580d101a6078419c8207094e36d42218e9515e6132444e88570be6242c2a0853b08d2143c04442078d46034419c80d30c961804103833b086e0cdc4b0844707f62554432873b18d110de403889d112e11c42f98d7715e630d442b433b912210dc47a42078c9631c40698dfd075e32a439c871f0ef21fc47528207066e2a54658837f0cda0a0c0748c84840f2bcc267864b18e2034c4468207112d0ce6069824716023724486882911ca23ec25383af192a2474103cc8713d9078606880d31bfa192c2cb86a319361a3c33483770ace0ce410384a70676118c0f08443866e31f44b041e190e20b14318862f0ba2173c2ff8c1900fe0214283853f0a6e138c0f0433b8ace0f3c24e84a309e2038c19d8d4711210cee069864b075e2bcc64a8ca909ba1c7c36d87f11962046c01b8c430bca19ac44681a3036634e2103c33901a21a8c580864b18e2081c19d8891086f0cdc1fd433b95e6133c069864b075e25e456387cb0076321c16a888c8673150c06880d31bfa192c2cb86a319361a3c3348d91160237242538e9515e62b94264820708e20acc430887902a203b416b8cc5188d05466dc831d12d6245c4858a5312ee36240b981510a390ace2388ac7028e1daa103caf3099e192c638854301a637f447a881d11b2160c1d78a6c828f0f0c3bb8b3b157d034632585970d46326c3fd883f108a0344427824710720b541038e29028d091e2cb868f160230ca068c6a31936211441f87fb0c96147c0688839066e15a42388849094e28e464e40d18a861a8c64d8845107e1fec3258b011b92210c2538583075e2c9c4248c950dae1dac3ce87df00f2240a043c6a3010e24b432580d101a60cec19c889f048e0acc498433981a60cdc1fd896118fa247a159c64b11d224444168339086e1c444aa89bf0e761f942f2837f14fa2a7c64686ff0b8e0aca21bc339088e21b46c880d30c9623a4488882d188e265c55380ed05b20b6c0fd8203040a1b1c350888506fa0dfc4b5831d054630bc13c85e50b66341a19dc0d311d2244441684b1094e2bcc47e891f099e321c56343399b22192c4748911105a0ca4198833906760c0407680e3086e25543f289a1143e29f454f8c8d10da22142e384cf122e022c696443791d224444168997154e0b641018205110a030c0458917187621b2068c64b125a23a4488882d0d4619a41bb8851096a03444988a65113e0b540a3c5650e221f7c4b08afb1326194c53e8a9f191a03240ff84cf0de9034642886a3096a192c49688e9105a159c651889f1b221bec48f83d108e21f6447e8583090a011c36b84bb1481021e351851f01a2209447089090c96021c069814712561644123889b040e258471485650e21091e2c88d91044a0bfc6d7857706520a8404485d70cda04643fc81fb1515051e3b4864b048e301c3f68c46810f192c351866906ee213425a808712561644532889b040e15941e087110e6e1d343ef896115f62a5453e8a9f08fe07ec151860b0c1a2c7c1ee88f8810f) (ReplayFast.packedGroup 6 0x122c1948e5d0cf61b16087875d1476038c05e845b111e0c44433831d16b510a616c83d7065234fc48288dd104210a4196832f188e25543f287630aab34fc39e891888530b640768d3f12322bcc26484df10ce1554214876d1c6510a616c8d3f11aa2bcc26f886709ba208446e89050eca0f5c07689191046034c1778329010e28e434085170d8a21fc48b8b7d063a2f643e880170fde1b6c3748aa10502033c0cf806d11b637e421488408d8b0b6469f882111ba24143b283d705de0ca404382ab019e068c550828d0e5e305c491455585b234fc46a8af309be219c26e84cf10422374482876501da0ca4043859d14ee1d6c3b0875914ca155436282ab0b8a1c5c067870b0dfe0a1454a4a3985b234fc57984df10ce18041eb80ed10460ca42048a4510fe245c03f8a38948b0b6469f882111ba24143b2860107ae0bbc19480870556033c0d18aa104f628e62fd85670e5d235616c83d71a7e2464194873d821e387c72e873285971184165873c8e67165c384ccc70c910a5e14b80888db319ec33e8a4507d2043c48f85ef0b2e38d43248d85123614b447a830100d60ebc0718cb310c9118e21e8708873f311c4aa87e5133e1c644c6896d01a631342e681b3016a30c216cc3d705de0ca408784631472122c23886850cfa19ec278839f05b209ec19680ed14a2180408785fb0b62223c05e8a3a873f0e7c66a88d485b3034c2478471030a122c04380610e121e043bc89ad12be0cec5538997188e27b416c834d0042000c399448f89163a9436c803680c32bcc2678765091d00762e2801d1a5201820c2c189030929b65f08779140d123e0438aa1091e25546234a3988c60f5c1948a4114722946342852f131d28e648e89e381a614bc48d88f50b7a1fb62c38d490c6a2e9a3b1c99f091f1cec3f2848e8dd305f4711446381a60f5c19484630d0a290433e891f09e21a14496852f131e23f4498869b958e16b66698a068a5f166c6c2446387ae0ca4087846315e6132426f86890cf617bc33e851109e229141f485970c922eec29788eb0602038c0858a7100221e043bc806b0ba226b44bd886916422152231c6890cf617bc33e8a4507d2043c71a85970c9214b4579806b09be2192035c6890cfa144452285970c922eec2988707060201ac05e8c1d02dd11662588462882b267c4ad43d786520f5c196832f0656311c4aa87e505ae034c69f865b100a22344498a1d133e137420a8d291a4e31844ea4415913e29b42388aee87af0f5c32d833506660ca42d6864f0c9a18dc08784151c3e34fc471890511ba20844aa873b0fca289422c44158d0619f433d85ef0bea34fc47188230e2225bc3bb8b471232144c28b8e33011210540458c6c8b5b0f5c32d8335066616b469f88e3120a237441089550e761f946948a25133e349c6358c6c8b5b0f5c2d6865b9a7e22622d6c3d70652043c70f8d3f05aa238c411871112aa39744b787770fca19f433d8b470cbe17bc2fa89190b66144c28b8e330112118447543d78dd20f5c327864d0c6a18dc28f8329010e1fb4449888d100a382c0698997148219f438887190e2e255444b84f10eee25b44c687af0fca27b45cc8a25030a196c2d6869b1a4e1d8c1ec47ed8c6e0ca4199833511c61c4438c895512de1ddc4b6898d0fca318c51285ac88b3193c32684588b5b16b421e8a410e1116b608788d501a6193c326876518990f5e374851f0652021c1eb8893111a201470580d3148219f433d889709e2175c2388af30fda13743b2818515420a142d6875b10761b8444d483b81a61fac3f289ad0ede265c4f189ec8b5b34a42db87df0fd616b44d6863b132d033e57984dd01a6033a0c2c17d030a33023b2caf309ba034c0d982af019d0f5e1948333066a1a141eb46bf8e761f9435f47139a52034c57987ed09ba11621ebc51f148a19f427887651a5228944cf865f15ca021c51c8a5112020f5c68888e303661c4a374c6e90c6e18d4326864f157e0ca4577883b14e52bbe3448a450cf617c41e885ef0cfa13c41f4851f14da306444e899708be1c4438c8777131a281c55e8891075212c42ca83f094e71a24194867d09e22914199833515f229cc57283d792020f5a4d4c0d31307238c07589a891d72a444c146e98a3e0ca404388eb05120ccc44f880714da034c705870708e22bbc33d8d77099217c442b889d03aa1ba44488979113523ae28f8329157e1a2433e84f111d60cd40be818514da034c2388cc091d723ac55fc329113e290434280d31b32247c4b084f10e221ddc5f148eb86521a2452280870cfa13c455f865f0b6623ac4038af98016001400687c515cb034c5f18cd112c123ae344867d0a221c1c548859711d52afe1948689148a19f427887df0eee3a943848765100e2a84539c08b0e0d1d963f58743935a238a384c43b19fa2402383c6890cfa19ec2888d808d7f267c247cd29144a11664ea8d2718d5106e5488b9e87af236440e89d4822313745394061850a0a343b0869b0d4a1b143b18789152a140c38387090eee1f0424686130c220f5c22c401d850a0a3423885c50fbe1fac3f287e70eee1c343b787af04be09743098611003a106c03086bf0d821d0c3b283d908b232544f683d70a0604442474a9584be097400e806095172d6c33d445980ee0a3460943d980ee0a34309861107b21162542c4f114e1)) (q (ReplayFast.packedGroup 6 0x27d205ac06b111234fc0d4891908e21a0c00d86b901a619ec2f889250a8614f436280ec80d7034c0d480b503e2117c1e8829708e201ac1b280ed101614f42a1882b11f611643bf406b835207c4344867b0bde19f428884f107d211c4069810f1b9214bc180852d01c6042c22d8a7100221de4035895f158e218214bc45f0d12180440f86d90efe0db41b2846901da1e2414b445f8b1a38a47204297923a207c34488eb0a5e16cc4c588f483e31a2406981a90036246c4708909104e11c43bf829706ca03b43288c4705ae14f41eb87110992133c26f84dd0e521ddc434830903aa07c42d5818512ee1d6c47c84f1140e153214bc1a9123611c434483e90cf617bc72d867d021e3724180852d01c601ac22d8868816b1a240d4801b0ae6117c05a847107f6201c31685f10b1206942bb8951052d18b6403868901a60f4429485430a7a03b41b48a4708d2201c47585b31a92116444840b58352006c44b88e30e2225bc3ed820f016a17c45de40b58352225c00d85290352006c300890111b2207405a88e288bf1a24069867d0cf613c42f883d10a52117c1fd869b100e224422c870688bf1a2433d85f10a52150c1f485ef0e9e117c33e8511112e240440f88d911c60b5438387110e2e022c4b7896511d6084c2d98205076e158a2b9c91b07f6226a2aaccb506f9125e0a3879c84cf022452389448353043c0d482671c3e222424b8d3f11ba241441088230b42363c72a84a5170a27a456b8673131d12962de89251a86356c6db88f703f621fc2cd8e56892f006c32d8d3f11c6333c07488dd120a20844aa83db8d7e1cec7304267835214345208caf0d0a129c5998199008a19e4150808904ce15cc32441a987b606a20dbc4a11a0212920d4c6830c5a19f424b88890c02122c00d81b71a7e15541b288dd120a2494069837f01da150c3b681a90346194462382d70a7a171c388847308ea1ca40a1462d892e18b23b6c6830b2e1ccc3248365095603b441d88f6892f1a0c2c485f1092e1922316c5130a2e22243418601091606dc69f8823124a367c2aa862d15e5155639c894f188e1db42aa462d89be219c26e84cf0116208448288dd0d06180400d837f06fa240c0cf81a3054621fc03488a711aa165423382cb0c5a38ca46ac5431042241447b83af129632a43d5894c914f208c2c188f708ce106a0dbc01b0cb606dc69f88e311ba241441080b58e2225544b7873b0fca1f6c10a80b4911334fc49143db87b632bc58083ce818b0ebc2c38c950aba18cc31c86e1143603122d0c01b0f4e1e843a087e50b411db61b280ec8d731db444c45298a5224720dbc925036e2272066c0cd0d7120ee4c5878992ce311a3c3c467151d1dfe52a87068edb0fec48c476590fe23dc491876384062b3a3a7cc1907f638d239fc89f07f6247a39ec2d505ae2222358c01b0d6203b229ec651136504561e18471033e1de43a78a07092613c408a8e0d0a791c964f1891e8dff0f3c00d80870a3e32bc37f888d100a224c448889d113e225c0698be114da2bcc39c86db1896133c26e837d0a06349c41d87868dff006c37f8ccf11c60fec01c80e912aa240446c891f083f398435f41b7836e107a37fc739129e238a294c3fb1139107e00d841f087210f429443a386ca0bfa0d9c65108e2122c07582dd05e6324c6ef871f0e4a10f41d1872b12be1dfc184830b1d4a1bfa05ac01b06fe0df40d181b3016a252a389c9810cbd1bfe25f81830b5607c42818785114e313a2d0c37f06fa068c2a441b7803606dc4bf837f0c6e2c0a20fc01b010e06dc26a897f06fe18dc32787370e721cfc4b7841f0f2a0bcc3c48c5501d214122a4ca25133e349a05ac111133e02d21ebc2d716550e7e1018922853725e447e4185896211942a0410791620cac44c40cf88ae14aa049c5b1053617ea030c4730905007626b815a8037021c00d8831122a23b469f80d312520074328832d065e311c38c8955131a1afc49a8429124211c44d9841d188e255435f87e50e760b5c32880930cbe16841cf401d810e006c19488b91a7e24a406988ed10662454418810f020e122c238818507ae22842a489350eca2bcc03084c9099e137426f827b050221bc067890b003a221c48b856500fa3074180401d850211c400e4549810e006c1eb88a1065234fc49480d3048e2c0417f8933125e23fc107897887af021c00d80d308e2061469f891510620ccc16a88e301d62cac3888719099e1ddc4b68be30236140c0d988de820f006c0438921010e006c69f892911da245441883d7085224d43b28af309ba0bbc06988ed122a20c4194875d15ae0c0417f892f1266041c10785810a861e2c00b87ef0f561b6c2b686e91d1510a62538dc887af021c00d88ed122a20c44508333066a0b5447189550e761f94049892e85b3117c31885b30ba210bc4438a99040633c447f409381a6294c0d9838501262c7200dc2d9065210a42388d3f01a6241446e8821030a0f5c328832d188e0b5c4d987110e3225545958777131a1cec3f284cf09ba27b438989271cba19f433d84f10be229c467e892501ce0f0c2a483b918da06cc00d43d785b20f5c214847101a6061469f882111ba241424582ef065222c437f806115e609ec26f886704ab043c362875d14761a0405e819b111e0c4428c831d0822095237fc2d91a7e22c41eb842908e2) (ReplayFast.packedGroup 6 0x24aa3dbc883121a2394414879f0fd61f943a0876f126e24c434185f3123a11c4582833b01b226823cfc6610ff2197a2c9ca5d1b4d10561678a31047a08ac52e829d1b4e0e6208ec97b0f3e257c2c883cd0af2010c32184b50902122431c847101ae23d4432811d0b1a247c17ac5bd0b0e157208ec04901022874076411b86761052088c05d0b2608ea085c587056501ee4ae8111133e1d6a025c5450a86042a00cc0eb01a60b543b5877512de1ddc4d686b51c320bd45b682e9023a046c374828900320244025807b07861bf45e0478985ae195c4cd477f81fa128a3b6c35b01f60c023b4c39b07260764487474f97761a443248301025603fc4ce83988e9b16545154743923a24944358bad0fe216a64bd8b228493381c6d3862f07322ecc23540b3850e007c534830b0cda16a40f580b3049102c6143801f0682296468c8a690cda02c40f48704835b34a426884e113aa349c0d6473f85aa194455886e10fbe1fac39487410bc631fc2af837e8e4b36dc383c96709751bee71587f70c762c3a377c6570f6d17b60818a3a856717b415946bf88e216f41d78acf0f3a1e9c3d28c97133626b44c684dd099e15142a382eb00f2304235cc65113351a262f88da08567233440785970c920acc37784af094e22fc41e88c71192034c1d784d5009e2b0c6c9877111961d4c4b285830a86262c2b085b30b921bfc4f280470df50ace46286bf117e0f3435c883d0d1233cc46488cb01a60aca35cc6bf117e23342cb8649096a1ae446388cb08e20f0c46484d5075e160c240860d0ee21bfc3a98e3e8d13231444586bf119a165c324810f0972034c34488c88d7f23342cb8b01145620f4463804f01a634943b587750d7e1ddc4d684f1130e29c45f188a301c628ec44546ff83f6080c4f2823e8ddf23342ca84ab0ddd1bee73986308ddf17b432442658622099418b46d9863a1b1c0e68b49059601a4273814f02d91b1e52382670cfa065c18846bf8bda1dac3ba896f135a1afc33e832906ca386a362cc25158d1afe4c388a2892b03ac3bb86fb19ea393c24a46b98b2e01243248e130b191ac650682ea8d1312c425388bf01a22312027c04f119d196e3a187748c5b1dd44d687b28be712bc32485890d8d17b64668d710d0635bc02745d98c9a16e432e45d5861e024c33d45b188ce18ba2d5c23b047a0b1410645a186a22f5a2b9c3450616060c337455f855e0a9c377454d8b9215c2296c5d90ed1141e268837d06fe068469344bb85ae264a189c31d03860934189448f83620e121a1c0870036214a143c34306120a1c336447f8b7a36345568b38880f101c20885d488f32824563445f89221234078847e88b7087425d44599ba604da214c04115bd107e0c387dc87d3076c73b804887c31a04342851887b710fc6fa85e887af0ccc152837c86732a2c447433789b62b52061c20b0185046608c8339046d0b6652b8790852f287430c898684ab166c43c424784062bea113c1e90d3106a62e481a38406098a0c2c2ab0b8a184208ac37f12e21f72062c2051149030e044890b05861f62035c9990111006e043806b11da24544188377021e045449a8d3f125e24a40c285a11142031447f8ac9003612c43248933044a27a4084822715ae360c60f8daf13a217841b0800703aa04642f2820c803701ac0438115126a23b441889150b4224bc2de80d3003635542a1858103fe08142ae83b50fde1ce41bf837d066e068c15386bf12aa030a062c5bd0189061647189550e76006c66780e900d6021c49a88ed122a20c420f411580d6021c08a8d3f1251045608a806b010e10a4490892f01a6091c5808933056623fa08ac08700d6006c45088e312aa1cec08a8985125104560358087003622841fd8921199e038c599850f0a0e129c497868f11c61c444b787db041e1c5c4b28719131a165c08a8833152217cc2f680890abe11a416c8631014610c42a04115810e01ac00d88a107f6248466780e31666141c25384a311c6255439d8b07079d02f62e48d0c816b1d341f0406b81a606a400d810f1a7e01ac05a86b91c3e246446e89051042208c4448af303e216842de84df11ee219c2cd8d8f017a2b5c112836514aa046407681fb0fa902f669f8889123211c441180d3124a12942a18a550a7a095407640b580d602d452880bc8217181c3ad80e781ce1d241e38b6c817b04540d4810b08e21a14069852f017a0d94076880b147a14f205ecd8f021e19f433d830109e217ec07180bd0b6229c44478c290f0104560d4810b125a0454528892a822b2bcc26f88690992209c342829706d60d9452a890b01da1ac40c28c4711f2253c2c28114852f2bcc26f88690992209c48488e101a6123c342867d09e229b447c84b11b1e11e2085c72514a2247205ac68500d6034c0d4801b0e7e15cc2de80b508e20fec6bc8af3100e215c26481f1112212c42cd847909de14a408585430bae14f433d836701d907c62de8587161a18cc5d3410b803606a439f80b507f62234069848f1126168457984dd0ae616f41e885290dfe150c2c08d5b0962166c2ae820507521fbc1f887c10892183a05ac01b112e207448088d911c6333c4aa80e907b501ae69f80d30352006c03586b9123224144108471111202d41b280ed188e0b5c405853d07ae1c4451688f70a86133c26e87770c0e165449280e716de))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15c729451b9106229c18e81748997232c02480870cce1fac4d684d912c62bec45a85ed1139112e1058a8287df1a9c1f789d4866f06c419b412b9cee04ac501441582e20e440c98b7a882324344728829063e0cec44189a100f5101e41581030886285c5018e77164a04cc02887ba87df031461b4359818a1d6a169c4ad16ed0b1e1cd8395058e243a136c0c1043209b425b859b00ba0b4c1e8844b07ed0b4e02e859b09aa01d4498851f125616f433387eb135a0b4c45a83591cde22741f782d51b2e220a1f7c319058216846a943599196012404385ed09b22bec44e42d380ea24c42de8e010faa220c0fd8b1f0582232c04384d884db1354060826d0c6e18d459542bf8b7a24aa136c4d511f601d4498845114ae1e4429284f1079e2c4c40d891c8493036c06e89ae843334fc42741b782d21222035c31f121e1684035418f8636063c0e981c3121e0afa0c7c39507360b4c4874131859e165c3248def072609b40c78a33121e022414e82a1184618bc1f7824880eb1b7410c807511960b3c300851f1056176c0988399036e399c35b891d082e24ca0dbc6dd00ea232c167851f043218042ed813107320ca4324884f036e12ac29441b7909e086444e82d5125623ec26a80d3108e2b0a098c649113a0b3c415819f04da06dc098884f06b210546d3805f053e362a1acc4ab13522472098c649146e04c420a41b7833e20ac0e18e77011221ac4278191031a032c4c181b7123909b603f807d01463544611426b94663a0a10cc07511961a4430085db00ea232c167821907320d5c5f4826b0996147c1ac8da50a3e01d449584cb04d6232c167821917d20e641cd8359069e22d44158a8d109e029c11f826d1106034c700435991960d641ab882b151a0b3c318862910f617fc17d84110a3619240db84b88433132c135807511960b3c300851f1056101c41d82191b4e1a2c0448de10bfe10242d78caa8d17232c1678da70c02101c41d80ab0c6216bc2ff835b0c921ccc25c44079056070c2ed8dbc84d701d446582cf105609ac499868b1696147c03a88cb099609ac49982cf17d232841ad868b1bc220ac0a481e30f0e09b42038733175109ae03a88cb059e19a413586d70d8e1b7603a869111951b5e03a88cb0d220e62363c4cb0cd21b1c135851f0dae2ca40f146d780ea232c495882b01022bac45a888305ae1b32363c07511960b3c348841b88ce01fc2cc841a84d7166403a88cb059e20ac546835716aa119c17d826b071a106e3178d410f0d09ae03a88cb10562a3402d83590dae119c2cc82cd083609ac6f744cb80ea232c28f882b09961b1c194835b151a0d5c49983e900ae1b7447d8b5505f604e425687428dbb18042ed84cb10d601d446586c7069e22d416b882b151a015c1ad835707d20b3c49586010dfe08f417d813301820bac38c898d15951b1e03a88cb0c02176c3a7426b84d600a410644cb8c02176c03a88cb059e20ac3638a01146208f436e8a8d05f6110c27f84ca8dbb01d43a788ca8d8f01d4465882b00ae2a343a7448f86360d3c554416f80d201bc48786a280eb24ac00d884f00ea21ac04389330d062434472882902de135c06b8acb14ae1dd439c8791135a123c3a289c108a60a040c480c680eb01d445a84d5143a1f943b787eb135a086400d884f05ae021c499868305ca136473388fb123a24ac238893c843318042ed4075810e24cc34186010036213c26a8075043223ec2ed8e67125624741d7847109021dbc3f286670b66172431882c51105086649981f78d0628da03ac01b109e021c499868300ea05be51b88fa80eb01d40b4c3af125501d6224808712661a0c03a84d5105605bc5b884f10f2219f463c852b06ca291c0cf889d08c2028416a81691c5905be26a852516e21e420b4c14f02de030426a827505cd01d628f808712661a0c03a831d110605a421384e7178e0d9444e82d5043105a603a831d02d2147c04389330d061b745b486c7010e24cc37c82d5062e22740fb83a28df3220c10cc52f125501d628f808712661a0c36e807509ce109c10c46c78d0620ac1b488ea843320ac04389330d06086403e86c68433021c4998683105623aa03ac08712661a0c36e84c90036213c486882b1052130c5e3832906ca0d9c5238369113a397c04588c30e2225544b7873b0fca1f6c65e837d0cc209fc35386ab04321be403a48c38d0620ac4b080c102da028447546dd8992147c48688e5105216cc5d58667178e1f7c3f5832906ca25bc3a089ad113a32f436e48a791060c74415806f00d201c44618a471bcd22966948a25133e344a447c025015d222632b89d6907701fc04281e288f311e45f848338ca2192c45a83551265208e15d8392857f0afc1c9480b87360e541ac8b7a8ff324cc04388ca8fef03ec75a8e528aaf0c2c2ab865e8fdf1a1c33e47b7863a0c4c0b9452f89aa1c9a26cc93303f61364297892b124a135458f820311061c6e41582c3058a0ad4498808904b603042de8e530cce227438d87ea89b3006c427425b896e017453a42199052243432688e50c9e275426c825912aa1cec3f2837d0cce170c4a54075921a2394441807512aa1f944ae879f0c9e1d842dd8ddc80eb220c48688e510521edc44e8afb05aa07f410c82f10e3e25bc4bd873712ba1e7c1be864f04b6377403a47b791061edc31b87d99326) (ReplayFast.packedGroup 6 0x188c7438930804706dc03a89250186232c21b816f049207742a0853f099213c419b80231b8a030c465832910660d543308a351265008e19b816f00ea24940db80c31196077412485410a7e130427884c905b220ac45a8a1d0fbe1fac4df89ad004604d40cd82ed07320ca45a68e851265008e45a81b70186232c0b78075124a0774060802302d62d44070895909da0c940fd800f086210cc160839904ae09ca19bc16f00ea24940db80c31196077412485410a7e130416c882b142a04ec0cd80bb02d60384276802d004e10c419b832512920e6405782730532022219bc075124a06dc06188cb03ba09240b7853f142a066c41582ed073202bc48742ed8186232c4158b7a85b306dc06188cb02de01d449281dd10560e6c5bd81dd072a0e6c21b819904662852124c1b700ea12d449240c3925606dc0438933018622d432882d700ea2494486882904920f3c47d83af193624c465786e1179224743ef87e5040a11c43b7899b122601e44ba825389ba181a124c16f146e06da061c1b700ea249464d89310186220c043816f1266092433d85d700ea24940db84b502de171451b88fb0c9215fc495818513f61d8a124c0871266030c441893106520d9444e86d31255030e03a8925036e0b640e8831d04922df428e87bb00de05d427184e50012094c18782d900ea24940db81d1063a09245be851d0f7601bc043893309a620ac1b380c285b30bb416c889d06ca021c49942ed836e01d44928c9b12620b6444e81b700ea249455d891d02de12d451b892b0e1e23ec06081f085b321ac26f833684db19447124269854217fa0dbc84f00ea2494415816f0036232c6be88fb04da21ac13484df116a06dc3ba876f135a1f944cb88e3154e18dc44e8665069e36e4495871d0b7a080c4f2839884db213c00d88cb02de20ac04088b504d3213c00d88cb00ea24946be88fb01a6311c38c8717131a259449583af116e2b1c31c891d05ea129c6e48930836f034c0db416f80ea249434986850ff1031e02e81031d020b4a059c6570161025e32b80b280eb025c26480751262031c45a86511a7e213c495816f096e12bc47d8403123905be03a8931012e132406388b5143a1f9449587eb135a0b5c4c988830b7a258c0fd87a1052e03043288d3f109e147c415816f11f6161c1348553192d09a603a8931012e13244d2847d05e905be02e8b1f02760ad472f84e8818f34fc4278097099201d4498882b018e220c2e286670fd626b40b7826900ba12dc495899304060b54176889d018236e472f813a84d323ec03a8931018e025c26488830b8a199c3f287a10ec624aa0b7c0970a3e13a2063c2691a7e213c28f816f0092232c03a8931012e132448688e5105620a4294805100ae017444e8a4711f6114449585bd0b0e199c1b887eb04da0abc1538741135a21ac65e80c684db0c745be86a284d305bc1348d3f109e147c0248669119601d44988097099224ac2de86670fd61f9c3f48741135a1ebc3ca844104da136410288fb08a2161c1b8860f05460a9c2eb823f05b20b9c060852b0a4a067c278813b0c8e19e216cc90d11ca20a416a885f113a1a9c1b285ed1b422fb40bb84c107c109b603a8931012e13242de8d3f109e1bec2bf8587047e1c6c47d426980ea24c469f884f012e132428f81fb125616f437d857f0b0e23ec25b84cb00ba0b620b7c075126234fc4278097099209a40b781fb0416082449587bb0b7a1bec33385870fd623ec4d684b700ba0b9417682d501820f5444e416f85820c6404b851f105609e40b78271086613ac12684c31cee2a9446b87350706243a134c3191a7e213c04b80750a3e10c4134816f13a6174a0b7c2c10632073c205824902de1f2a134c097086201d428f8269041608242e987e30f76111c4e942198b36192204bc097043105be5be882b02dd05a627c8777137e12445d680e31d6d025e0b4889d04da025c4158407123a105c499868706b62a8c513416985aa135403a8931012e09b419b868b10d603640e7816906f2105c48e871f039e12bc09a80e3105629643ee88b506520c6c20a4379905624cc34383791106171433387eb135a1f621bcc1cf063e2d24519839482d3135403a893104da253c4bd8411153e176c3338175126622d42e288a6812f01d4498851f121a239441488cb0092021c0b4889d09aa03d419b886b0d1603642a489550e422bec1bc80970e7225ec5b886670ab624aa04bc075126209b448688e51052110465e8e61012e0e14353832b033e268428d88b486f320a4472890d00ea24c42a4895515f61c8406c84d509b223ec36387eb0fd21d043ca8cbd012e0de456a46c7855e15244aa8afb0e4234a451288ef023607a43ed45498e761f9465e854911491a2e13a8960866f035c13a87b282d31b1c4658075126209b426a816911f612dc2cd86d7026e0a8c0818b1f05b30f443e441699196135403a893102d221ac06b82d9066d05a603a893102d235cc22888cb09aa03d4136890d11ca20ac414868b136e1f7c3f587e9116a1ca44d6879505ae194414b89631d3627620b4c0751262232c26a86c704da1b740cf81b1027621ac257891d08e21a2c3f2876f02d21202345c4d500ea24c4136882b0bb6199c45a85c50d151b764e68ad48daf12dc09d819f057e273a363c51f0a520122345c9b71105176e26a8a1c8a53)) (q (ReplayFast.packedGroup 6 0xc343e8820b12ad037e06f84c910ce0d54494811f01160d3c44c832916d2189c34882e90da210c42e942e985aa030432588dd104207ec17487110e3225544b789bf131a1f941798b4d0cda19740c38c49022d037e433811f00d22df40e9831b02ea1b5c75c80de8c531abc17546279a96397404389288bff0f2c3bf435785da19e204ec21d0eba17fc1ab85891462188c04e80a716e90dbe3118138852719ec33c86290c4e06741f5829308360dba141c22505060c0c0238c208f97156c02b85888f7f16241cc47bb87160c1402147b7844a0c0c17f81030ce6146a3d1c225022113fe27f876981fe01123b2c7890f3a36da3abc84b1b6e080c12c85bd0eca0f5439a871112aa25bc3bb87e514fa1d0e00d88c71a6224a432484ab123211c43a1889905aa2d1a3a1c35b06022e2c3f742298dc21fac4d68db7040609642de87650e6a08a402c851c8e6b2a9c425473385aa2e246cb471d937e12ac56e871b87aa136203cc07901b2181a387c3c316da366c4c547058eee25cc63d46b7960a352a0a9c2c70d6e071c2c6400f801e093c5be81528df3010c1c84083823e01140418390800b001440540c7800a031a095c00502550b1e00282c68db300146af406b800a01aa0c7c005031d04c6002813084d7001413546d7800a1eda1f4c00507d10c4e00283128dab001436c46d3800a397a363c0050da91ade002876884cf00141334119800a0462351c00511d5186e002861a829300140a442bd800a0af2344c0051845188e0028e768c430014732451d800a1472040c005010118760028b808bff00145bc45fb800a2d92261c005098517e60028b5e8be3001462845d5800a27f22dac005169516ae0028b16892b001424a41c3800a070a2c8c005152d08a600282288b1f0014548458d800a25221d2c0050749103e002840e8b1700145084405800a10122c4c0051519159e0028a048837001452a43eb800a291a15cc0051465095e00282b8849300143ab4245800a26720f5c005153905be0028946823f00144874089800a0faa022c0050111010e0028b7a8083137c333403f81ae137c59640359ae2358a013c4fd188a149a011c59908ce047a006c4df01ae0034175871912aa26343f28cca801b18dc31e8af0801713542c383af0b7a347401a40058016001400681eb0fa2095c02180230b361e0c01387cf00361f1c01f82451b6a1f1201fc6450045009e0068005001607ac3e882570046166c3c1845100861e5c2a1857f007e12bc32387c519c20f0c1d78471004e1e2a01fc00d000a002c011859b0f061e5c021825703d61f4401f80410272067c68f4023849205bc0068005001607ac01187d08087011402183e106f109a62b382688263159c098411d8ace106a001c11d0005024e2b380928afb1a24001457b8ace1752088c111000512962b384a48af336c4001457791e6000a11cc239000515d62b3861c8ab72b5c00145538ace350a2a4c58b0005121624280028a3b39fc001451b8afa000a277cbfb000513b64c7800289d72ef400144e996ae000a26cc9bd0005134e6c18002899717e400144c39b26000a084c109000513062b38d00892b1f8400144918af6000a223ccf3000506960d28002886f16340014433985a000a114c229000510ae277800288532e8c00144159372000a208c9f50005101e5f780028807288400142238446000a10fc21f00050f2e1e58002844b089400143eb8ace1ada1f0c59100050f562c7800287a3159c2fd422b8ace08aa1e7c57700050de62bc8002866f15d400142ed8be2000a16cc56707a10afe2b383ce8507250c00142738b12000a122c8270b0e11440068005001633841e1878b0d0e091212bc16f105d00d61d784d5122616d42404023801a002c00287c7105e008c021803f1022206401a823b03f62fdc2a44249808600fc11e82c104760034002820c848b209c2de82450006008c021803f092a1e743df8d5b03f633dc30b4245808a010c2c8857883d707ac2538db483d705bc417881f0046206401a800d03d612c425a881512d2034c00c8ac7104d07ae006803f008207ac4078a151afa34244b488150b22000c41380d3195907ae0058005007e010400d87fd027210a40e880e0836f0d5433d416f808600fc00680050b2e16aa061c2d517410186267806080eb10ac236402793e233ac67d40239b22201a00bc7a30dc1000e06188cb036e01d449284370afe008c2248257116a194400b80030546188c49882bf15d9005e32882d90186232c32f8c8110d60c7c44185c91255000e06188cb00ea24940db81dd02de0e641948257116a194416b844905b210dc2bf824911ca20a43ef87eb12de1ca44d6830b061209040018883063e21ac06b813f16a207ec0f58245142a04ec05d80e1002e009c13985b30c4224c464c8aed05061c12122c2d90186232c1248257116a1f7c4b787eb135a194416b83290e520c240018883063e21ac06b89bf036e01d449284371056029c1f58a8d146622744998bbf11122f2c48e400386520b5c0db80c3119601d449281dd11ca20ac4148243048a0bb406080d9019204d409d800301c6029c37e8a8d113a306c17c42ed9bf624aa12bc2d9036e01d449280c3119610dc0b781dd06360c64435888309be035c12b839910660d3c330889d0fd60b544d68d971255095e224857f0546) (ReplayFast.packedGroup 6 0x12c18c82c11132051c42580cb12c225543f281870116037c1c983551252094e3258bfe81bf25844aa87e50e2226fc46e88210c4e34d426884e11a52037c3258348830f02fc463804b06320b0408f83930c4e34d40afcd451245051e05f88c70c46012c05f88c702630c642d04117817e231c025831900be219c160839b072234d41a7864b17fe226206fc64b12c222f43888955137e1f94337866d09a2197c0c3811680bf012c05f88c70582055418f805f116204c41cd80df072104c60258b7d063e070c189814d02be112c3e8405f809602fc463831f04e217ec05f88c700960c7c13885d511320b74160832900be07ec4b189230e2225544b787e505e2083c30e839b1252070c15081311a8a249a098c13109d5017e0a380bf118e012c18f827104a60b04137806f00d20e6c0e1829d046e08d42cd805e828f0ca405f88c700960c7c13885d511320b7432882c104820a640e183090e5a25544c380c1028d09c616b8253109609c44a987eb135a265a138c9230b7a189a129c04b017e231c18f81550582297c20585350652037c458865105ae051c0608eb9130e082438889550e521f941848bdd12a5051e16b86510652012c18f825911ba20840a38069057216244948899016213240b8813d032a155c18580450b661cb414c89550c4a09c2058c2d70ca2287414b88630fbe25bc39489bf0161051e16b865102ea05b42648bda820f0d942bd40bf86ee006c4258049020e249c05f8411028e219c02087eb0fca26b43d087b311320e8c1128e53094a248a0a3c3770036212c02480bf00962df418e8eb9073e23dc12989190f6a1f441058146873f0c7425b825b15fe01141f58bd684a7248c238841106ee006c4258049020e249c05f8905104207c42c383af01b2032437d8c9503f60e7c3f2876f0f42120412982f48823041c49385bd12450e7e0258667008213244338b7d063a3ae45a483eb17b21f440a3c05100de10d454186d2820f041c491412f81f628ea083c3770036212c02486830b2e1d343248e6711ee130c48c83af08e2150c2c1810703f61584209879d028e2262083c01b10960ddc02485970d06192405f804b07ca166409788990daa0b5420e40bf8036212c02580bf010e24a41cf810707ca0b14341859700ba08dc3248e6711ee083c4918e131232104424b872315cd041e1cf8107113222c400d890511ba20844938577124505e63288ab10aae1c4c0bc855e8aef16f439f439f8036021c494884b017e22c4328804b0b32249c729892305860e7c2bb87e50f4212922ccc52907c9125e4588899020e25f224ac5990c3d02fe45886510036212c1bb81fb1246012416b896312aa1f941cf80bf083b219c34185971cce00fc48c40bf8036212c4588651009607ec4b187110e5225bc16b83770092082c10487d101b61fdc44c810705e60c2c071813d017d0e7e370892686a30b7435c426383b22bda03cc2450929019602b823e80c30d6c55181508097012c03c889910fe018449386270be60e7c3a6892312320f3447b85c908e201944948437092e098a032c39f124617242f989190e9a23dc006886708e219a43258065031e22c416b84ed0453150c6eb826280c3248c43f85c5009601e444c820300c223dc1148929179219444588365147617b439780e30e1e2462114c87f00f22264025806111ee080c3258bc880c312dc10185c500c2012451b87b71ca6356c2c08d8d0f422ab431b87e51b2e01040608aff10cd01861bb80611a6a28da030c2030b8a192c5448a7d07aa1f943d08228809721fc03c804b124e248c101875712ce1cd2025c89910960d442cb86010c4e0e7c48288dd1042248c2e485d307a612ac48c80d30036003439a8471118e219c3888719031e25bc3bb898d11621d0c03089ed083a1e241db804a8ba7248c2e486010c4e0e7c42588f709da329413143518c02189c615430d839e0e6203cc87f061a01e41a8459389160b622a9c543086d0d4e06b84df165501e61a986010c4e165c7338919146e23dc03c80d1124501e61a986010c4e165c733891908e228dc47b82d5120a208449185c90406264c1d787190e2e26344b2848112ea158c26e807886a7212c19489230b92080c30086270036165c46382cf0c920e640cf89a901a6003448c8ae110ce12ac023859303850d4616a887f124e0d4449189930e2e25943ab435190fe249c2e2830d05aa241446e882106a20aac19a83331246080c4c9871712aa1c2c39d87e504c20e140468a5286a321fc4918203124e171446382d506a2150c6ad8a890f4e1e844b28d31135a1f946cb80d710ce020445886510c7e11ec3324351924e171446382d507c20d443248d35143e192c3f58bc9135a23dc6cb873301ae39d21a8c90511ba208432184af096e003448c88f710ce161c04086bf0ca222c2186c2d510fe0c3438b895512ca1cec1a88087126e24a449386270036165c425874d1246192447b85c90aa6130a1a8c87f05aa0d44186871712ca248c2e4820306a6355413189270c4e23dc2cb8649146e12ac4258e1912310d4e49182030b920b5417987db061a1c5c4b28719131a083c07183e106a6212c70c8919080e33c447b4353918e1b3469886491c260de21a8c2d510fe1c7c4a7830d9326248a174c2ed0cf5037e433811f03a60d4c1a8831b16fa01a406f816d0bca))) (q (q (ReplayFast.packedGroup 6 0x87411087a90c4612d43d6864b0ec203041bb84710d6e05a43b5476187161e7c107821d04421ea431184b50f5a13e428e860119c230e43fa879b0ec2017458f87b5950e010a3d6c51d06ee3a643438d6b08722194490891b09b6337a25ac1031cf212d23d4c62304c61da409a479f8f7608d43bdc05702a316240a8438b8f3e16241c580570ef51e7e18080ff025a010c3bdc647047d1d8e48f892117ce246a3b0c8fd11f22f9c47f451d8f960f8428e475b916622045b587d488f3035c23c4759844a146a3abc8b311022dac4a9474b846a045c02b87be8e87076c0e480448d9325ec364807a8553258c19781fd0d420a9631482a9054a155a2f2c31d01b62f641f5836706d207342f2473f841e1cd60718b1a88bf12cc5c342bb8576188a04cc09908e212045da845e8133149c04c85248e6731dc5f3472f87aa107231dc8cf0a8618e4319863b07c21c4c26a872f096e384c47f8379075e002c1118481126a188c3ba876f1bde26b43f286650b92154444382eb063e2e4a397c8cf0a860f8438984d50c76375400585bd11fe199c02e87eb135a1c0c1608043110e096c391c0c11b2d1c0e11e823f044607ec311870305d51c4e69a870b8876192236fc1350c42040411181188dab172436a46d9844a36fa36bc439058d18de26a80d315ea18dc5148afc8dab080c37d45f98fca254a25ac589163217e221fc43f09691b460058ac887d30b4c08183e91415041607d80db1d6a041402246c98676269a35fc9a100f51ae606e80db0f151abe1fc842507ed1aae23186a788221272352cda1172a36fa275c4f1089213aa34bc6e9069516ee2dd8ddc80cb019402241418b36013c324413f827e0504342469586be010a197c32f19751a4e1628a8e8397072c0ef80448d1f12ac32444b588d212d43df456d863e1b62291c6511321120e231867c867f2bec38b895512ca1f945558562858f0c64163839303be047a19ec04f08220f32026c04d006509be2eb8336837f0b5c173871112de0cfc2918ae9135226ac19e8091037d035616b80d705d61c4438c8973137e26340a28483123e18e42ee856d0dde301c1078ac101a9000e001826e82f3000c0bc468d80061e7a1f7c00307dd046e001811a8033000c00c455f8006157a03dc00300f506b600181ac8a0f000c28345bb800616ea342c00312b5190e0018a528427000c10945e38006178a303c0030c0d18fe00187ac8377000c0dd43c580060f12158c003056118a6001874a84fb000c13e46278006314a312c0031a25187e00188ee8303000c0c04477800611da0a1c00302850d2e001834a837f000c0df45ff800627521dcc0030771173600185cc8803000c20045d380061a922d0c0030eb1166600187608af7000c355457780061b222b9c0030eb5155e00186a68a83000c688453f8006299a17bc00305ed14ee4cb88348a73142405584ea86b3087c1ac43d985020f6229bc587174d14ce3288556850f195c14345318cae15ca28fc5c10ec50ce61b283388a3312b42ff45118d221d321f4c07f07d1143e28f869683c7147c0f144e78a3e139a25cc51f097111ae28f846a88df147c237450d8a3e1462025c53f0095142e29c804a8a1314ec02544eb8a6e012a272c5410095076e0ed804a83bf077c02541c5838a012a0e4c1c90095072e0e5804a89c7138c02541dd83ba012a268c531009512a6254804a896712cc02544b58a66012a234c46900951196232804a8963143c02544a78a22012a252c50b0095125e284804a88c71434025444b89ca012a0e8c1d1009507560ea804a887f1a54025443d8d1e012a21dc4b5009510e6349804a886b1a340254411894e012a0ebc1d700950e36342804a86b30f2c1bc404f8962012a024c2730d0610dc70986488007013c1f08003108a2424024864901a60d6402584b1094e23c4480846319a62b1a1acc01b1182034c324804f087a10fc26a843511e2002c56189110ed6130c4df8dab122901261c6804b003613544608c670d0e1e3c48a89bf1395000e484804f07c2012451b86491cce23c425a83af08c6012c3bc84d5000501261c6804b09aa0d6448a80490c96272c34887f1122225ec6d94359809e0e3402584d5087e10e434189110b7a002c33388f10fd61f9c3db89ad0f5e224c57d8a7f0c25013e484843f087610e42a1804f122216f42c087a8809f0d6464d85970822013c2258dba88231a443a68410889710f421d8439095e12d4480804b09aa11c43bd441d8d0e28aa1acc84506b2006c4604359883a2114025844b06b223c421ac43d087e10ec21c84d501a6335c48084ab0c921a1c21a444b887e10ec21c857f0b2e244448485bd0a861ea21acc359121110d648a864b13b910764228909003623046be841186b223c21c6c6850d26245404388c086b310fc21d84390a86160c1d78cfa869329e4172431380860e62027c0490686013a138c6e91ab109be1ac85cc82a70c640a9418784e6130c324415f962218a20a3c68706b60e62094c2c3056a011208bc623044204a450140df8ee218cc4b282f480bf0ebc243863905e9012e02f8867009622c405fc65105ae2d82025c0bf118e017c08b80df069e012c594815103c5012e05f88c700be219c0ec884b019602fc463804b06320b041a78393033e189c69a838d01c61b7c0af40df822e017c43380bf118e) (ReplayFast.packedGroup 6 0x1d62079c5c11aaa27ec56640e18b42330a05ec0230062186a04ecc890bb500a601484af00db00a45688029020601b40798ab7044a0afc50580ab018200ac2b3807b163e2cdc0fd83a914b501b60158029020604e402e8057156e0884112806d008901ee0158029020612a455b8221044a00cc5058045070e01b60ce82bf093d00ce02b81db027100ae55d8029825600cc014821d0a520e8c6d788af00560ea448d8689002e247a015c029043a04ac1d18daf0eba018428d8d21146e13b2014c033123604ac03088c5005600a45f585290d8e08d411d82a30afe108c48f806d020e0bfa036c12b00522fac29480330d8e108c48f83a5005e08ec015806100da363c04e406d806604ac0148beb074a00bc29486c7047608d41f6813b0ace0bfa014c03300da0e94017812b0a520894110802b04b2018403d8029013a165c48f409d91ea096448d88c50c02041443280bd0da610ec09d407b8256394c03e803300da1b1c48d82250a86083c01583a911b20f4c0a4891f0b0217042ae879d0f4225cc3f2807b0e92316a036c22500560964019812b000e03ec097812d144601b41de8149013a247a036c00700560964106402b806604ac030887d005604bc0968e531b1e0b0c0708409085e01b419181f481c3001c1df402b90fa00cc09585290d8e0e94015823517be04a420d8304805721f40958529006600ac01780e1028e219436984ff02760b0c6c483ed015e10941dd4147923621f4095852907ca247c11285810a86083c01983a9028e16f42ae879d0f4225cc3f28b310cce175c26d838d1b41051e11280330752246c45780178b02150c2de8651002e1572083c3290a36175c2aa8acc806704ac0198e52817b29ec4fd8db6806702f42cb891f0fa62c2c47a83e1123604ac03088c500ae00cc43e85c1020a21940e681a30f4e1e844d687e50f8629ec21d813b01822ae46cb410582aa247c3208327020e0272019c05700fa165c48f87d3161623d41f0891b02560184462845b0586051c5ef820b00ce00cc74c88650d7604141c681db05f6210433d84490bae16f4222414780ae165c48f88f512361f1407d8104825b04b409541058c8a04e400581da817b246c095814711ea394c6c7807d00ae05a42a185830052116c1618d89047e1f140fd812f115e0b5c1d786b101ae0414432402982d204ac729887d005204ac729807d123602f448f858f00ae27e205ec8f502d604aa014c05700fa23d448d812b02d6247c2c7823f017a00a20b5c00b08760e343244169879a10520a3c12b1ca6051c112887b166d051e16c8b0a825b3a643fb412b80c223140438920822f19dc1bd40e1856a3af204bc963012e261a014c2d103b611a401440d580a2361a04ec8af10ca246c43e80d7013900a60148840818f219420b886e813b0b5c56d40618ef6018408184af14060dba030c0c701aa23e406380d511ea11c4030851d0a86045c070878303e6082450b875d013a36fc43c812b06b62b24454876511f9038628e854308e2031c06a80fb0eda280c51780e111fe188c45480db02721e24430843b0ed6051208bc0c701aa0184016820b01c203fc021812b022e23f2095c0ff0d12165c17d874e822f031c06a88790a3a150c03081fb0b0236dc544879d11fe25cc1ad8687061a0e4c3528324818f018428e805d018e166c25b82d90f91038650186230265035606a81031406045c31184b281ab035407f80e1025604b40b5851d0086051c21d80e300c207ec0b4815107862db46cd8c0c82d7010c348868905f60e620b4c0e101aa03fc021843b00c207ec28e891b075e150c2c185610f4a1e844c687e51596219424785db01d905464978ce1125903863bd80e103b20542070c16b0bce018409d802d0182035407f804301f607ec28e8147045a08bc6df80e102d2082411886ad124108c63ad8a89046213e448f40e180c200b406a80fb01c108b6518816901c105ae09d80d501fe010c116835b069e0bec11e859700c200b406080d501f607ec28e8439000a03842b6816b0a1213c411889210d3624ba118c75b15121a6c48f422d88720e2a06aca030c46045c09c811701aa10ea08bc061045a015c2c482fc81ab0184501862318b228bc0768a1703f6147409980c1005a035434882cf0b2e083411e856d041e045c20b886509ae359206acc590606083c0608a2f01da285c28e80d5022f24844bc892e81ab14741e98061005a05a408b84d70182195c06a83c309f2335a0b4c6b91d32036c75f41178aea21ba06ac4d700c20f4c0fd851d123e24842c280d480c3147403081170d6e083c10e867102d204e409980c104620aec221874b1d32219421d8763123636a43d5474b8ce2045c0b484b3895e04e2221c4b713110aee0b482cf0b2e08fa118c1170ce205a409c82bb087505a635b811702d2015c11887be870f01742598138857705a451b82bb0ce21adc1078169022e001428e874b0b120e1c02b8443047e03042cb829b853624b23a5c3010ce31adc11081690ce11ade0b48117000a1d2c0218387060919c607f82fb1546011215dc06102d2147451b82bb11fe12d6005892e8577338433888f8822f0aec08b438b8f6a0e62030c06102d31a1c1c5879f041e087411087a90c4612d43d6837702d2375469a86b910de24bc26d85bd0cce1f943b7814482d310e41c5879f041e)) (q (ReplayFast.packedGroup 6 0x21c159448f925e11ae04388c8869317141a4444d86aa1fba222c71512c510ce35082fc885f006c426442b92ba1a3432785bb0c4910961e984430847006c424440389560f2c1ea84030e7e0de220dc3991632070a207c62f1c0e01fe235887b00fe029c1fbca31045502c626a864b016219843f589ad07ee20d418f831b03b603b416b8993109902c61fb80b110690fde26a864b01ae105c33088490fbe1f943b7884d1586210c25582cd0e3a2142058c0b310a6213405887b10baa03b43488851082e002c01086548163213405988530c96135441c82d5016221442de800b0cba210c3ef87e9137e1e5439381db05822dcc38e884881630b5441f87fb0d22063c39380ed03b602c418f80b310a50d8e202840f09cd076621a81d906c619f21f1c4fb09e50f265b38614812311442d085ff0e8e0f241f1809113b10fb616e834114d10f9626a865c87b70ebc32585bd1226197431c8ae2877b0f0c3bb8973138a281a1ddc3e10c9101e634182731aba069403c84c285930b240ed438b8632076a1b8c64b0fca1f0c3f9865d0c1e19ac26484ea86df1fcc3f28341169a197427884c90a110d8e253804281bf11c41d7848101be244a1acc5971ccd0c1e26d8306805f0fe44f983f7015600ba1a7c471090214ac1d48b8c868f0d9c18743458cce1f943d08d5b0aba07ec1d4823f166e0a8c2248370860f06c44e742cb8596076a166c691102d0aee1a3862306ba208a010c5bd0ca20ddc2a185810e4a1b843ef87e712e626fc3d780210bba19b461f803d068a026a010c6511b1a16042de85430dc21f943d0855d00422f943ef897310620b5c0ff835913350a1e21c82ba81671a1c2d5861c813f21a416b8307013e0c9412c82c1016621bc34382870b0e0d3c430895502821f942ed428790de1a1c04f8377050e215c1b183e10c9210ac2f882cd10c2002c389841103b220d46ca832907f50b361f085bd059a07ec37d43638ca216f416b885d0ffe150c4a98d8d0fbe1f940ff820512e6266c3d0855d06b3150c1d783b507890a1e2de82d7050e25542fc428780c214ea059c2c104b216f416b885d0ffe0ddc6a287df0fd61f9c4b78729137e26b43d782870a620d3c04d896305ce1774059810910ad0d3e2bf85870b022184084885711c620d402e84b70e05027e32885bd12a6027c3ef87eb0b0e16044d688610212215c4718835146e1cbc21c886f0e3a031a04fc5bd12a61f9c3d787eb135a1f7c4df872912de194416b885d0ffe0ddc36a896305ce076c0fd809f10de14c461f80b30136215c2ee8108813f0b04343834707260ca415c8309013e38f21a3c3950d2a0e6a10bc7530f36085a0dcc1a7037215da193c47508e61a1207bc28d01ed085e10b8e8f0d7a1bf2191c543007a30042b5828b17f217a41ed87b909ee1682075c0eb06f2083c58d430d868e30f20cbc4c5032e1432182c4e50cea142a181c33505e5033e0dc80ce82372894694811a85fb193432785728137184404d860e8577075c1cd42698c22183c140809b81360ac212ac7330ab508b61078a6b0449085e2b5856f0516085a0fac3d506b1076e0fa8d3f03b5081e00c8d2483eb07d421c822d0c92095410381f5087208b432488810b7a0f8472281db01a635244c58cad0c6a1e7443e86ab15ba221a116c41110fa11c40278879040e076c40188810b7a08b44388231803222da116c41110fa11c40278879067a076c6a48446840f07d421c8885040e21f4106c4111855081e44281f50872076c40182cf0b2e050443c8471040e0834276887106c6006455e420d83ea10e432481db07862db45f980e310e20c0421f835b0259081e0fa843903b61e043bc89ad12be033442a8081188e21ca0fac1db003621d20edc83703b6081c443864103e9081e10681db1102150c2cd8597110a39142bf80870bba21d411681dd08720d8c2de864b127e081c1518ad8845b22142ee887908a2169425785bd0c962f2c4e141db83b60834440822d10ea08c444384d504d22214288869110f20d8c733887d08e213e42d6848084d31354325800b0b7a337c43c865d041e01743f2823b0f422862118c68703e908b6440820d0a86076c043888703ea1a0c442800b0b7a160426a88790cce1f943f387a10f5e2ff46aa420d91020f840ed84d510ee200c1068879146e08b44438049083a1edc442887510e216f4117c66705aa1fac3a089ad1cc232f42208afb0676194c7488576845b1354043864b10ea1a4444285bd0cba1f7c38e887d043711c427c8432841b0f840ed84d5001622140248887010e21d434886491cce384c43e833709f2175c68b8daa83b710ec324838d0872076a0faca3710f222040fa83e100921924442800b087507d64408a3710f20afc0fa887d0d56399c0058597110907d64408a3710f2160c2a183630cd221dc40183c308e207cc44285970c9210ec26a84810ed61dc43b7877712e61d4c4b2879309262b9c2b58a6f19060a2c2d383da83e70f0c2c18543001616f417a843b161a15a410d879d0f4e1e846ec80d903d211344b989ad0fca14b408d41db910e021c43a41d9886a072c1cc41a383f608bc6a7800c82d726b4623416984061ac20a4c5b9028f171c001412d8c5e18c42d7826882570e641c981d70649041e38c8717131a259463a402f805e04ea082cdd912f207ec61340fb8bae) (ReplayFast.packedGroup 6 0x99613281da825304a40ed42398472076a205c4e903b501ae03581da826304c40ed43ed88b6076a128c25103b50f4654181da8673096419c41198232076a1d9cb5d03b50e7e5be81da86eb15940ed416382c6076a193cd8903b50c9612c8d3c864716440ed43218fae076a18fc8d303b50c7646b81da860b16340ed42c5978a076a161cb5903b50b065d281da84af095c0ed42b79762076a15aca4903b50a8612c89f880d301a40ed406780ce076a14ec2b703b50a6e15a81da80df01bc0ed424f849e076a13cc2c103b509de13b81da80e301c40ed422984f2076a10cc2590649082e2e781da841317440ed41ef8416076a0f4c20903b5079616181da832b0b140ed4169863e076a0a3c31d03b5049e12c8320824710d426581d8822b172c4d082fc820b137c57940b585420f42056cb6b14f9023e18f840a80e701cc466849f00362144496808f10da02b405a84d5020a12dc02e8aff027604dc729819f01c6227c08a82d506561c9c076839f03b5041605a84d500e62334056849f011e21b4496801b10a223a441688fd075e2dc439c879108a6041448f8029095e227c65e80f5024609ec32185570fd603145b141238da61882082c8fd016a24b4474848b08e202cc1e683e1028e105444f40b5815a01cc24f808f10da24b4466801b10a210ec1c681d10282192409d88fd0afe39141f08047075e1aac2a1891f077a0f0c05a40ad80e6127c047886d125a233400d88510182036c06e8015032a227c0148a170eba05a472981270246049426484d5060a0e340a080ad11fa0414276419580e6233424f801b10a2023c43680db01ba0054060892d05aa0b9c4aa87e5032a10ec1c681410c9223f472280d10ab9065629785db02bb05740ed41698182087450b8daf07460494076845b1bda076a0a3c4d511d220b449683af09021dd43b789ad0fca176457d8247192a199c16d81468293150c1d784d505aa03d46868c95082614bc0a440b3878611c426a83af0b0612043b587710ede1ddc4b9875312ca1f945038a6f07ba262c2ec8419064501ce1bb80b310a201cc0f2886c816724b40b4810f016607a40698195019a2b1448f88fd0b361a3a0cac0b3125a0554069837711d220b43ba89ad11c6227c084854319922a9c4f2803482d305a4076810f016607a40a088fd01a60ebc26f84890eea1dc43b789ad12ca1f944718555113e076c0d486d882d3043c05981e9028223f406988e9105a24b41d7811f8ca2137c24487750ede26b43f2829b16a102ce0698377105a21b469f84390282020447e80ed05ae047c44f8169037e247c20880b282d30ddc0ed89e5063e0a1a08fc08101da23f4276856d125a076c2a183af0b0605a2039c073063603b44288061113e05541bb811f1a9a065421c411f80e60c6c0768651063e076c4288061113e0b5451b88fd016610ec26a892d16d6080c2b840b38ca219244968b6b0afe0f8410183af0a8608a40b4847b1b4501ce42880b3039e10ec21c8cdd0bf628fc5e68072816702cc49a864b04322144030889f05aa073c0aa837709aa065407681ef082e198448f87eb095e26b44968d97018214ec1318043023e0e420f7c08106ee076c4f28b7d0816005408f80dd01aa191c131419589aa192c16a885111d220b41a085db082e1f7c3f587e512de1ca44df89ad0ede0c2c1f6853109ea24b44f38b4303de065414e82eb158627940fd8b1f11f9065606486e480e7073c1bb808119ba14d451b80ed0582010c4f28195033a01cc060829d063310ec0258509084e11b214ece0112590866003821919ba0a744288535039e036c160880900850a7610c80b3126a24b42ea80810e7a0ddc3668d3f13ca0a1a10cc439016624d420b891f1a7e21440fcc1cf01b612bc07e813483d3214400d88cd1d2a35320f2c8cd01ae07940f4889f05aa08640fc87eb0fca26b43b782eb03f624b45658d9711fa279458f421984321dbc3f2829c843324b40f281451596110c10c88fc853b24b416a80d711d220b43ba89ad05d6080c0ed815301da194414dc3270aa227aa0fccb231a9907a603088cc83cb01844968439087619242bf81dd01ae0f842a18a3711fa0ebc0f2891f158e1a6c1e1877109e21d4c744804a83cb10e421d86491c8a227c16a857f03ba1dfc35584a302021ac402181fb04060e6c1cc81db06320dd40fc829d1d1a0052047c8cd0036214449680d702aa023c3ba8771135a1ecc44f80290212122c16c81e9146e12dc02e81e483d324b42a1896511fa0a6c1d78c0d0b060f0c1d981e9042d023e00d885101ae023c51b88fd0ac22b141f0870a811f006c42884df01ae23a4416838d028a06c4014889f05aa1ecc456871912aa33a437587e5011e187a2b0c8fd057e2b14563855d8d56247a2aac37705820c6436b8b231ae224d41aa8392806b080c0ed876f0fca0c9c07683190dae2c8c01a43278ede1f943b581ff040a194416b89eb133616e42e383268a7702140e38620849b09340ed428b85160a343ed441f8312107a294c0291115149e1958a42817704e405d813a8a3f188c1cc451d8ebe1232285c629054e155a27fc35b1b1e0762275c54309d513de383851e89e7259c66444eb93160ef43ce416985ae05a2206c597010e18c4341885282b3136c0d8840d0a4e18d43c7877702b1130e04582f689670f0464f449f926a)))) (q (q (q (ReplayFast.packedGroup 6 0x8c23880790012122c1e68553013b0b5c32884d51349008e0448023013a02ae0148896813b022434183588047000c300802305660bbc16b865109aa176c26587df014625bc63140798112002400186010d0623e441288e1013a165c733804912360f0c26a860b08e202ac44d868b01ea036403c87110ed61f7c24086670cc20eac08a85a30b9902ae0978a3b07460d9472980ff043a19f416887970a1a131419c80d4813b022405584af123611c407682d70006002447c88250d06061c1e1865109aa182c4d28b13013a036406483ab0a7d02ae3008023056603b4001800911f223844128089021e1a0c0c386510bb61f7c3bb80a3113617cc324891b0afe11c41e18a07077a2c4c24984fb0a962f52051c4d50bb61f943b789db0fd626b43a087df0e52194416b832b15f61a2c1be837f01b209f2044c00901020afc30080230566000c03f868300361fec41f84d501ea04740448c79022e19f4194836907d60d942c784a30d16030406b80d9106a02ac051840c81570b5423080ab014200440a78bd302da038c0a382f30e3e253c4bd86be822f180401182b30036002403f800309aa03d441f87fb010203b432882d70bb60a5c3ef87eb0fd203643948741135a1e54197896305520654051840d089214ac13e8629018a10ba044c60100460acc00d811d0006135427885170112163c07685db0fd21e542928449022e103208ec83f0102180401182b30006002403f8423016610ba044c0890bde045c300802305661a0c28985170022099c23086a2822f180401182b30102000c004807f014716cc686842e8113180401182b300061354004807f0d06165c0408da10526128c2d9868b1a1a3882040c02300061a0c1768273052606941ab85b309e2163c31784d5089227243334009810207dc004845d08ce180401182b30d0603b41f580888103180401182b300120204255842507ce0b5c0fb80230ca2000c2a4842f0a86135423889a481132ee433d867d002217d428a804480131a0c51b80090c02008c15980a301da02242ca80030d06194400d8a610ff620fc02284d51a6e05dc14b87eb01b203243a089ad13420a92051c68301120fac133867d03ee008c0cd8009000628ec21784a305aa14ba004c0890b2a180401182b30d06028c1058209022e0fac13382e90cfa145428b801100120b6425b8d7507e1045e07682d7014616cc04485950c02008c15986830e9a192421784ab0ca229842128953008a1f7c0d2854308e2266a051c68308690226040802300b6180415984ab084a01f42ca80030d06022412b84290c6213042d983f507522cd2044c60100460acc0018081096e10bc02d84ab084a165434182030b921b5459a84710a5e0ea42a7862b05aa0fd407684a305b215f2040c683102d000e3418003009e205a03fc01b108501e616a896f0eee281c278841f0cfa366426183ea80071a0c615860100460acc00d833d086e1a0c011843b085e150c2088601107e1fec42188490b060ebc16d84eb093e0ef42e385c90b72133c388879d000622aa011c2cf1aba01fc3418669004602244218c2b00f2076427f841106520d5444888f5036603b203cc07f00460224421868301a635742f8859700f20bb409684d50102029c0518631073216cc1aa852301d9008e03c82ed1aba1a0c0d185f105b2008a044c07900fe1a0c08b811c80f31a0c33d835f0572091403c84690b2e18ba03cc6830cf60ae41af82450112284c2cb840f00f102262ca85b080ff01fc167818c80ff01fc04440bd981a1e943aa879d0eee0ebc1e18dd908e2281c21d83dd0a42183203fc683059e30ac2cb80791aba09ac2578411017a160c03e83af00fe034c04080a701461a8c1cc85b306aa041c39e899681030fdc11e407f859e20e403f80ed010220d43168aca80ff13541d7807d0b06165c1e986511b46325c16585b300fe1a8a044c3d30d060b3c615859700f235742f88583075e070c0f180890239078e03e858307a61a0c25c884908d213ac2d986a283871a0c6ae82cf0be201f4615810f01a612e40ec846906aa1a8c07685b3020e311a0d4c4710461068e25582cc80f31a0c13980790c9106360c686830b2e0e646ae85f10386028c0558869047e068c11e418d831a2134470868306520d5415c835b06ba03b4045889b05ba30ac03c84c10046388462383fb11f21c4438c891b12de26342088213076237fa0c6c11d0092165c044411d8d06357428f40bd86b61c2201ac2b3017a018416784d5025a214c41888ed125e034c52b86db0506150c0c6811d11fe2b0c3ba8771135a259455381a9006a104c437418d80c21624180841b073206340f1412d98560b3c030835b00f22fa46ae8cc70b6a13046f081e3004612e205ec2b31142226c1678c2b0b2e01e46ae84c10be2135401188910b06127c44b84af025a20e2011c07d0f0e008c05e8d74825b034c26a8ac30eea1dc44d68965154e261c0d486ff01da028c160402b8ff600ac4024013825a0e62008c0130021132e620876b18c9128e445801b10710046008800900361f3a24fc4710a860ebc1de89b4885f10bc4644259809e0b320edc3af0d89023e04781da81ab03540ed412b84b204aa236c2590ead116e2f281da88a71b5c0ed42c7858e076a21ac69303b5106636f81da882715b40ed415382a6076a007c00f03b5) (ReplayFast.packedGroup 6 0x16f44a98651002e1f7c1d68973133614b423b41318b0211fa097c07b091610ec0308003044a111c08483e105fe146c1e681d10c92134c1b0845f0bc217f406e84651c8d016e450807b091610ec0308003025e19240988225088e134c08485e10a360f346dc805b08ca2bfc2fe83f301ba10241df41319142000c039892f0b7a04b403d843b0b02150c36a86fb0a7a2c340fd88b911fe36e458f805d0e862a1c094412f800601cc450892f0b7a01ec2bf83e11592150c5864123821e048c1a188ce825b18f431a8a7905cd048e0018073114210e40a0892f11fe13b42de80d30fd9047e16b86510691047626f80d702bd045e0eb802281cf0e2c18840c78516184413f82810fb5030e2bd878c80f30f5402e81f50a32162a01ac6591001008e434800310da21743ff802310b601e401a810910ae028e2de84d5045d027e0628556806b000c43688690b02150c011885b00f2006c41a803510c2166c02e85bd09aa0d1203cc02310b6021c437801b106a21a4001886d10ba1ffc1c681410876218432483af1c8a0f840f986ab10c9008e434800310da027c42c802308720504430808300f20f84324843b022a20d203cc869000621b404f88590046020c03c843902822c9c430408384f2114a03cc869000621b40118439028221842c3809f10b221bc1aa81d90246120c0db829510ca114c2e084ea8047008c4308869006b000c005886c804721a42cd80350212215c26a800310da16f403c886f0c96197401187de80f31ffc343841d0c9220d4255820710c900d6001859b10da027c42c886909aa00d4437841d1a7e20d201ac5810a861bd466f8279071604c41078b530105008e38e821b10c9007e281848c8027034c26f865b0911000e30080a305661a44001820d0046007c30080a3056602c401a4003803e008c42480c307a60f3401a860101460acc3488597059e02c423880c7106a063c0eb811d01da0e64194800309da213441c837900f212ea001c60101460acc011801f006a02c43488471018e20d416781d7023a165c06180030786004c224884d075e17246d640c78c02028c1598023003e00d4058869118560b3c2cb864b09be035c1a98af105aa16cc08b88388047008c01a80c70186034c26a8ac30ede1f9454f4023806a031c30080a305661a4426a80d31d2a0a5c01140c78186031c07381158b920ebc0698203022a22dc31e86391c76365a08ac2030b921dd43b889ad12ca25046cb40e78186031c1d7860101460acc34885970c921044164811d08a6034c07680e7158e05ac3ba40e7903a236408f8864818f031c30080a305661a442cb86490822000c412891b10d2063c0eb80ed019a226c06989870e3225b41678283087e004a066c0d3037d031e30080a305661a442cb8649082200d43258825123603346ce80190b66226c1678116806b165c30080a305661a4401a8003125e007c429883101860f4c3248411124206a406988a1059e031c27640358006180405182b3125e007c42980c30d22135401a80d31916238a061c60101460acc348801f0006039c0d180c3022a20c44298921040e00d208ac0e7018634fc30080a30566030c0d1801f082e2122073c0e7003e34fc42140e78c02028c1598691041a23e447a847101ce150c08a811d0c02028c1598691031e03b400188ff0c96007c42180d305ae33146fd40e7822a047430080a305661a440c780ed11ea000c468881311fe007c421847101a60b5c6cb8ded0e221c6426e84cf0eee1e244c685450a8e27b42cc8573076e039c354411d8c02028c15982c902d20a1a08ac8f5000623fc3258813003e210c30080a305661a4443088f901a611c426f80cd022a3584578801904e60b242d988910c92045e21f8630822b03343b584710a86266c6b0860101460acc34882c9058e0cc2063c5830a8625e437b81da8187180405182590565028e0018343003f165c0018601003e021c15986910a2230ac1678e670876135432584170cc2246c47a87e50ede2b2c063853502d2080c2a6401f803e0b542cb80030c0224bc05182b31ae218ec38985111cce135447f8921075e11c4240876b0eea266c4d6865101da063c0a980c701ae365a051c0030b2e24bc4768831003e0b5417783770d96192421e84d50a5e065406a80a30d1603b406b886f073e051c3c58b9d029a34ac5ec40b38b8e0ed426e8cb70ac502260788302810318fc21540798dc61c42011c869031e03b200fc01f087a10ec615401f8006180400f80230566021c450800304e6012411284d3132a1782024c6cb0c91008e00f82730d221924257806100063054450401f821e000c01180ed00921a4428880611142226c44886570a86160c61584af112e0ebc23884f9078602f4503869b0a3a007c3be82e1042d012601180ed00061804159848f010e150c450802908e20272011c0030c02008c159848f010e23b4450859700521b2c24582d9016623fc02e87c9057a1252011c0030d2214440a980611142226c59388908013105c49740038c02000c3418089004601e400485970052012473388f5112e207446c85830291008e01180ed00f2022400480030d0602042cb8471091613540618583093d030e26a837b022a224416a80c30a5e21840ca80d508b60e7c3c14115825e28ec1d18e5301fe08742868783098a0ce419340238006)) (q (ReplayFast.packedGroup 6 0x301c527861109fa03dc22b82b0804f007c00480210c96002c2de83e50fbe00b426a8777137e1f943b787e90f2a009c001801f07c20124365850f0c9101261f0806104f2035402484b700ba2cf411c822300b6162a024c8f5112213e46fb8098805b009c00f8021001216f432583e50fd626b43ef89bf0016000c24584af00520f84324850f0e3609e444880d505aa00b401180d705d61c0c0fd8057046e088c10f8623008a1e0c5cd84f1033a2acc18e8031871603b2016c3e104f20354257871b011e07e419487830cda175c2bc4027803e002401080270016105c22185bd0c960f943f287a104060e243f589ad0fbe26fc26a800300520f84324850f09b2204c44882d51b2e030406c80c91aae098c29d8547008a1a7413d82230c4e0f3c15684570bae198a013c00b082e110c2de864b07ca1fac4d6808711ea23141ea864900c201740038897071e0b54024400780ba12dc1f082a1163e001c0168031090a1162010c0270876002403e84390c92054c076802107c101f600f8009004e021c4068d450fbe1f9c3d7807d111626fc00485bd003e192c043812f005216042ee8c39180e1404134407d8012007c6a287eb135a10ec16a807d0b36017405381fb03d207bc175858b01ae01ac05d40a78b3601746a287df12de021c58f823b0252083c0e4838701c606640c98b4304ca228a03ec01f010e00246a287e50f421dbc3ef896f0b7a192c45f8bc903f601f401180d709be017a03ec43b00121e8400f8087117e262c1f0800303a201f406d80dd0f8e15e410f82511c4d01f63d088bf13160b5420c83cd11ce0de2013c009003e35143f589ad04062a243258bc90876021c01388bf025e017444582d505d6030406b813b00d70744011402784062a240354009804e12bc21d80091235009e247802700fa024621c814080fb007c01380470012246c048802316461f7c3f589bf135a01f4278805d1736008c0138103038e0fa406b889b05aa0bac0fd80a6820704ec09c8b910202029e0218b1e8123011c32581f9039e2e0c3cb80910fbe26fc02e82d30272226c08080a70bba301c377832901da0c6c37c40a787aa0f2c4f9409189aa0f9450e85c502b901f63258c391b560f541e5826e808f000c4964027800601cc2478047004e01ae21c83ba808f007c013864b010e0afc2ee88c913c210e402580871192000c21c806113c223e448d84710786303c278804680a3015c05d8dc28097192c24e84f1096230e402187f1073625ec32f8a9f0b8a137c0bb40478632012c03e80a719fd009e24784d50006007c32581490c8224b447c845102a20444013865d1a2a1fac3f287e70fd213c427e84f9135a1d443b787af0f2a246c4ed89d909422e6c24e83c10206226c16a810111c220940218703008e049402883df0c421e5c1d8827b03ce15e435085d71b82155a013c8f9000624b4228815111c2209432084d50c9617142e185b700c209e406a889b00d61f7c3f489bf0f2a024401386050c0631cc33681af0652023c011406b943a2c8c076802300d6102c02b80bb0f2d02462db864b0fbe02444df830c8123170c32587df0fca1fa44df87510f2a29340138605012105460cf81cf13b2008c2d487908293192426a8003003e192c1f08111925a23e4228801f057e05442ee891b17962772083ca0f0629026e0c4809a8167000c03940498e4604ea00fc003126a041c2bf892f0b0e23fc0598107000624d40a4892f0b0e23fc00f8049146e2c7c0888291041e05ac1bb850f030e1d0c38f8735070d05ae0838003126a0524497858711fe007c58f857f00920b5446787130a5e09e20a4c107000624d42c0892e803f041c2bf8003126a24bc2c388ff003e02ce42983431a7e013c69a8648803f041c0018935125e161c47f804905aa07ec17289550fca1c5c4b280b30b7a1c443bb896f0afe23b451b84b700ba1f24694865f0cce267c1e083cb0c6a13542d089211a6a1e14044801e82431cec3f28e6109c206b419a8506820f05240838853024205ac4678d3503ba1c4c49783af119e000c49a804905aa18ec1f082f514c61e9c13c89ad07361ecc0bbc169004505ae0908107000624d402488ed1062061c39c81771cc205ac0d083351159061e001893500920b544768831129e25ec4b082e5067628944cf8d2901b21a140ff892e82ef008c42980490e721c7c0c38177066a05ec3ee418783a20ddc21d8003126a01241c2837f05560ca429388b9073e051c35c83750276112c2718051063e1e2a0bbc003126a012439c8e610f8220c42af86090c2e16f44974149829224ba0b5c7b30c3206b20a4c8ff020e214c0908003126a01242de8ac900ba1c4c37d86d503f608fc11d82a3052204a4558874311720e1c0c9819904c904860838853000624d409088ff125e16f436a86fb03f628dc58f82790a1d048600184b51269041e69f801b1a6a034c00189350092238c0a0892f11fe16f41d78106812b06d404a812082470e7c0114079895a01e2042ccbd0aad016e31180ba80930214467801b10a6016c00180730a1e0124368892e810b016c45080611a7e214a03dc0c90189016e450800300e6048c429843b00f624bc097805b0182057c0428db9044222e43288d8d0406000c039883103f608140ff82e302320524564415f8e8604ec09a80570ed105261e185430b02) (ReplayFast.packedGroup 6 0x1fac3f28777135a1e846cb8d5501820f2c09b81e11189016e02a84b700ba003c040812904b6030405781990202016c04b40af853604e42b381eb00b6128404bc8a3162a2312040c055009e00bc25b805d05aa0acc46485bd0b362c7c51880d5047a07ec3e380bb010204dc06081f5167e0102040c0f901fa0b64111800d00e30734022405b825209940c9818b0271015616a82b3119216f400784d5009e22ec406883d01a6081c14b8df10422231438f87ab0db61e44647805500b61f74071840680b7034c26a85bd1be21e4464787c10db61c7c31b81ff05aa084414b86e906960a0414680c70512184c2ac82df089e10cc4ef40558b02150c10989390d2d013e007800303ce28dc01ecd3f1079003e46482b30b7a003c44581411a6a192c01e87df14f900f64b989bf0e3a0954194866d180e03ea007c2ef11920acc45d880d007a015400788a3009e0d046a287df0fd626b4040404f85de00f402a800f11460acc46485bd009e000c4068d35146e20f406988e3019a148c38888c5099225bc201816b016a05bc0e181da80ab0acc46485bd01ae08244b084df146e1c444aa883d12de25cc3f2805b14fa27ac462816b0c66100c0fc81db0b0212ca01ec2d5056623242de859b04060b94531871112aa25bc3bb87e5080629f44628d35146e20f40fb80ea801f051c0078311062a0a6401e832100e207bc0b68172807b07b4263810306e6025a007c147029605340a78129001e1f1c02a806f007a01140ea8465015d08261298d34816b076c05a81d883f305ac35341f787820f2c49d88c483eb037406d87c6805f017400184b7146e166c35783f91a6a00bc23741f3836a07620e2c14702960c420b7c5090a720714022416d83aa05ba0aac1550431008e0b6802282e705cc011417182e2008a0e2c1c5004507560ea802283df112c01141ed89c6008a0e0c1c1004501a6034802280df01bc01140dd81ba008a0e9c1d3004507360e68022839f073c01141e98636008a06dc0db004501c60388022829f053c011416182c2008a0b3c1670045052e0a58022829b0534011416582ca008a0f3c6690a1d078e33485fc803f1a0400f41db8cf2007a0ecc67d003d075e33d801e83a3129c00f41c9871a007a0e1c5f7003d06fe1b3801e837b0da400f41bb86be007a0dcc35d003d06de1b5801e836b0db400f41af86aa007a0d6c35b003d069e339801e834b19dc00f41a386ca007a0d0c687003d066e328836e831f18e41e240cd803606fa05ec5830179016600d80cc805f016401740f38b0203ca0bdc003063100863978020814317b40104075814201d2084c93700fa1ce205bc2d500360cac32880b70e6e04241bf8c7f02f61cb439082f2816f194419582d512de1ca40c782f3016e292a0cacafb12aa1f94388872912de0b541958651088a292c4a982f3097a170c0c0418f831e2ad4113412189be035c3d989550d660e74090400185aa2abc00040c389aa176c3f4879515aa069c3f2876f13b6114429287eb0e821f7c0bf87290ca20b5c14b844501b209f434c837d03da0cb4061809c810b398404240cf89ae1ecc3cc8dcc812f125c00f4081937e1ca416b80968003020439c800100f902060408003126e01ca040c00300e60aac000838506660b5419a84410aae033c4aa87e50101033e4d1833b09360b92000c00311d2033c39c893706560002067c39d0742257c69d400185aa000c47482ab19d20ffc1fe80011cc211041c281b90d821c0412584d50b8a199c4ff8a94807300e401d8b1b1009030e239847108f6141406780c2831f0cac1784187830e007a0a3c147004506362e2873b0f8604841c283d70c12184a0c3c24d068d05fe32882d7188105f6367865e82d7118c00f41098ca21cdc3ef837f06fa19844a9855f099a1502036c8c9036210bc26d8a5704ea1e444ec844902aa1ecc44d84b70b3601b4084805d0b260fe2004c92d02ea018444d82d5021e20941bb8b6b00121a1c51b88f909aa114433387df0fd21ca43ca89d90a4a05fc278844d11660864328815502d60ca415c83090116090c0dd417582ea19a40104175803e1a1c15d416b8a4a14ac278819f0cfe39f41cc4169828a2b2c221415d9bce008a0a8c175004505262e28a92825f008c0b48170824b0b54195895302f2178c3f541119632072a081c4a5136103de25484b11535029e1d783b5076e0ee204cc5430b0639a203bc077011b000c42840778b8a0aac41f87fb00fa1ce43e0837d070a05f403b87eb135a1c344d1833b13421b0c04683070882023e2ab8285051a2a542278612811b01dc3f589ad134620fc3fd833b13421d9c37887e50ede1c34155807d0e720df41c2817d0f82171404681bd0aae137c06b8285025a121c12f842107b1023603b87eb107e1fec38682ab00fa1ce41c285c5011a0984101842e80ef0aac3fd883f00fa1ce41be838502fa1f042e280871a52199c1368a25133e01042e9840109aa1bcc39887bd037a01dc6e0834d0bd638bc217407d929e1b2202dc0d308e21dca00ac087003e0e941d38003071a10ec35580150f2e1f142de8b0b0c921e0c2bf84eb07c1012609d81330932343a01ec1ef07a100b61e187048043000c0108072804f0a0430840218012007c04380210c9616f41f287df0fca1f9c4b989bf0f421ebc01385430b0217746db803d1872))) (q (q (ReplayFast.packedGroup 6 0x1600c80d900960014004864b00c22ffc44d400980960064004889b00c20362004c04b0032068406c800300320024023404b8032001402580d700d9012e00c80b311f21144464801b109a00140d884db11c22094025889b0052122c1e681130dba016c2e185b7055e0a9c5d78158809723e40598019019e001200cc01908d6001402581051099012e00c80b308720ddc325800513c210ec32480d7177e0f84722804b123501360d68110803f068c17f40198032001405981c9028223e427684df01ae007c026891b0786335c2788098803f161400280d709be10bc0148b99177e007c3b540199136001441281c900b2050426f80d711f200bc48d8019173221343b589e108761c4c3bb83e1140e0f0c2788b6d02f6038c0194059816600144128120809b34c40b58098808f00140a988b30ca22ffa00fc651005a22ca002c059009a011c00f808700062324056811700c210e43f5884d000a26b40f48c47116500b60d180cd05fe038c107802c809b013402cc047003e238441284d500fa34fc39c87790f8221340308029000602cc464847116d60c943338937088203d43f583e3135a1c344d189a10d86023a026c047009a34c408b81ad015d0136464842f008e00a400d801f11c2209400181c9016610ec5b58a370556192447c84ed00fa15fc1e187390ef21f040c28cfd126e0e142ef81890791011e026884d003e011c44d82d5132e25543f2800301590136023846b02ea011c23581e91166000c44d804706820b5400f88e1104a24b45b5811f14fa2acc299820103fa1fac25f8183135a0cec34f40479136011c4268d3f109a007c16a899712aa1f9438c898d1c42006c46481171a6220940018b6b1996132402688b300b2246c2088096809b045c69881af03d20e52023c10f1136007c0238067009a03044b089550e7623844128003039224b4155893706520cd40eb85d70319019e44d88e1104a01f438f8000809b011c44d806b021e007c47088250006072421d892d16d60aac03e87390f82117c084838507ae192447c83350afe0f22023c89b009a011c00f80c112c225543f288c90c0211b40f48174809b232400f8003001223240d081cf003e10ec389813b026a2e3c0f482630466026c0954049828e068c04981c50a19007e0728087009222cc00f819f000624b4072801b109a020441284d50186176c22288f90fd607ec3a089bb07090126072801b109a007c012c1cd038201140a381868047068c15b401f800624b4072801b109a020441284d5003e22cc061829711f2030425b8b86803f039400d884d0246007c06e80db0f2d007e09181470102039400d884d01d201bc034814f029a052c0b384e70f2e10b4213801f056a0c3c02281630099007e034814f09ce10c40b3814b029a051c0118067008a0a54147801f04ee00940244069828e0c42033c147029e052c2738045049a0b12011c14700d2019c01180a5027604cc2578a0e81d3051c04081bd037e01140f2806780d20544011814f029a139c1628067049e0d8a072c081119203640bb817481b334fc42640b7834205dc0e7839b072a06ec182406f828e05c40a8814d00dd020604081c9087211aa040c08111660394464808700362134001892d11c2209406c80b711360c0417f81d701fe0a7c00a40b7865602da06cc01b109a000c49688e1104a0ca405b889b036a06dc00ac0450876057c02b80dd01b60fb400a40b78036194416b819502f202dc2e180d9130e373c14b8711099e1ca40c040e5916605dc07b8177022e0c8c44d865105ae2384412832901f605d44268e2100b2238c667829712361c444aa80e501d2133c26e84110e52050c0cd40fb82ee045c0dd83050735020607d808701f6006c426814701fa075c21d80030c9202041f040fd8036213421d806b028e06f40df804500d204a402b82c3027602ec06e801481f7020c46440f9835e075a037c06f0f2d03de1c98395053a072a075c1df19b503360d18300818f06dc17f40b5837a0712057c399008607440ec406780ce10c4213888f0451027e0d68d310731006623880191921026e0dd81b9008900460088bf4813306b40ec409782d61422049c1a300aa0206049830e80f717743ef87e712e626fc3d789391872026c6034065832e0c4202dc00309da08942ad81e7034e124202ac1a3003d014e2eb81d6807b014c06e813a801f003c45f88c90566002c464800f117e0ebc01e805500b6104415f854302160acc32081f90bba16f417a87a106e1016e20885430566192469a82f50c962b743ce4055807a232400788bf05660f8400584110c9234d43258055107a034c29b4055801603dc5e4804f83f6080c08c81290446019201ec03d001e22fc46482b3000622ec40688c5079a06a441e800b0b7a013c1f0871306f20cdc32583db0446137426781e30b3a15cc0f8807b1791013e05e83c30e1e15a404c80ef01e2085422a809e807b003c45f88c90566222c01e883d0a52122c1e685bd088e1c3c62b8568807b232400788bf0566034c01e88c5079a32b4223403d801e22fc46482b3007a034c3258536807b003c45f88c90566002c017c41102d634d43248e450939003e007804f00aa00f4445859b146e14a4017848b05b2134c0d1855a80ab0acc46485bd001e135402782d500aa017425b802f0782016c10186670fbe) (ReplayFast.packedGroup 6 0x80c007801b00ee001c09380130052068c180855b01c636dc079879d0bae1ddc54280548027004400d8077000a00244fb8203055617044488b4509aa017425b87eb0fca1fa43a0870d0ede1e843ca825d1b6e0904009819f027600f409c80bb02ca01e408681bd062d004e25b8381069e0ca444b831700f2058401e400780120044000800f003601dc00289f7002a03b40038029002611c42a1809c800f001410185c1112232fc3ea805d096e3634060800704b604ec054804504920a4427740158022006c03b8005001227dc10182ab0b82180400a8891003e2d1402e859b096e067c3f587e5007a04e438687a113e609746db83cb0482041a00fc00504060aac2e08b450fd61d04386838104ba0ca42cf40158142068c00a855a8003001400782470e2225bc000401580ca024a008c00f00360042009c02909160f8420a84d3146e0f32008c0b3001e002400280110b02004c3fd883f0b7a13545a287eb0e8226b4220833b014620e4112801f01da00542224013800a00442c085870afe003c00485bd0026136c183866705461fac3f289ad0ede05143d9896b005200660fd80168027180400c8013004603b200cc5bd168a1fac4d6833b0e8211043ef896f05aa2bec557808512c2013c06280c104b62342008c0050012003c2de84d5168a1fac3f287e70e8226b4376876f0f421ebc5f28a81002206c406b811d028a16fc4f7820500c61b0c3d9874506760ca401580c48023004400c80ec8047194416b85bd168a1f943b787df0eee13540118029091611c456989db1d4a027401a80a70a862d3c1f083c10829008e2de8b450fca1e84005889100ba12dc01181290382096c09c80c102022c4c0554023912212dc2cd805d002e08f40fd83b31aaa036c05d822304b601c200cc5bd168a1f9c3d78a810fca1e845f287eb135a1d043ef896f00161bec19d804703f6005401c88130f461fea00ac32f018a142a009c147004a048c44884b70026037406d87cc8023051c09185bd168a1f9c3d78a810fca1e845f287eb135a1d043ef896f00161bec19d80190ff601fc062859b010a20e40d18023002a0c440258011029a0c9c2024019828e180400c80258346005405080490ab500660fd8039018a021400b80b50251005e58f8890802b068c0ae4013804a39b40254009800a002400a8d31013234c40ec81af1a62026c075801902aa005c04d8377005e004a00cc0171a62026c0758377005e02440bb803f022a23d200bc1af01da34c404d80eb03be0ddc01780910032005c06b88491086034441c4019812202cc0bb872507c21c2c0194015801207440218015009a027a00ac0050012005400c81d11a6202cc189811709a219241f080cb005a03b404184f31b6d00b62de84df0a45006600481af01da00640028015005a00fe0d780ed065202cc04881b309ee2242016c16b0166024427b88f48033002404d801502d60014009c013035e03b4328809b1a6202cc2de80eb1b3a05da009cd31112e024407588f5075e004c0bb401582d607440048d31000a006400a802d00820c4c0ee8117011a024402d8842805b00240b581d10032026c0d780ed002a0014016808d012200ce27b8842805b077c00b40199a6206b40268312802f10ec0284015800600240e8804302d634c400a801700820c4c0ee883905aa00fa00ac00500e616f40b58009065206bc04d81a501da1cf40ef8019005a1c7c631801501161cf40b580050fb61f7410780e301e2146c019883f05ee11c45164033887600ca020c84903ba0c4a00ac839111a0052016c651129e1cac4bd898706161994060813d02ae132409740199092236440e8015802a02da00bc11702ee0e5a00ac0d709be000c0398d3106ee054c38980ed0afe19446f589eb03fe08143ef87e512e61dbc3d0805f0b7e0f840c789068013003c00d800900ee002400b8005002a02cc0e4843b146e13b402c820302be030409840158166001410181c9146e1c2c1f08e2f112e02f44484009801e001400481c908220054324401783921c2c00ace4503f100260e480150846002400d808d0b7a050403f84ed0b0e0ebc4c580170f3a00b407640098846006c41c87fb107e02342de82d5024a048400c858700121bea00ac0670876016403480450066015c094815f01821c2c2bf8a3709da02cc2de813103f6005402087df046a0bec4b98053045901a60e881f28097051c0254067800602cc51b870b0afe0f8403384df0b7a199c3f587e5135a1e843d9898b1121019e039806b003616f40338471087628dc32483e10a8601a4264850909ca074403a806d01da1cf4328817c80db01ac0a3818702e60114507803280d311c42de866701be1f7c409889111a20d4400c40678b7a225c46c881d024a10ec37d80ed0c9207ec0a38123016a0f840c3812904560e0c022405b840611e202cc221018d012e0c380b50089011e32882d70a8616f400b817d08fa04b200cc2d508e200640ff8205008e1c444aa896f0fca02244cf8a251a52174c34286e7019203bc05c4047840a07fc2de82d50676031408d87df0fd61f9c4b787410f5e02247308557055e0e141be8dc10652014a00cc4710b7a0b5457d86fb067e1c442c083b50a9e25bc3bb899b0112193c32682fd01c21d241e38cfc801308141d785bd08e2037c16d8c9509ba181c06282fd02f9)) (q (ReplayFast.packedGroup 4 0x21c00285810a8616f40078061000609e4000864b09aa002c1f28cdf0fca00ec3d0807b0032356a001c0070002021c0078005016617043258a7d0fd626b4001843904063634123800909da2242001c0b30002001c043800f000a000c00685870da9003644880611a7e02c2004c2031791001e05980010c96001410186e11b1a1fac4d68087001e008408f8afb029203b436c80d31071000e00082d50d9a0012000c003001a00040048005002a032c0d584db016616f433387eb0dda056c09e852301da06bc0734003802a00040048005000602340d0800b1086166c3248b2f09562122001c00d0002000c07681a102a5000e0048005001a0004001807304f2068406b85bd0faa07ec030800b002e2d143f287a10ede1fac37687df02fe25cc4b786511626110c0ff820505ae136c003819f038e007400d85bf0022204c32483e1027e063c01a401b8afe1604027400787320ca404d8057046a001c09c40158002003413c81a102ee006a006c015000a02cc2e082030019005600280010012068400a80ed04061354222401b87260e6c0e9809a802b06bc0f480f903b20e541c981910491004e0058890800f038c0034011834228da000c00f00220014004800101660aac10181b101ae271a000c0010165001e10782f8800300240088001000a) (ReplayFast.packedGroup 3 0xa0004043800f0006001c0bb8117087209e41cd40078002021c0078003010602fc0764005800e0004043800f016600142de80010c9602c41f280d30fbe1fac3f287e70c6e277c44a89bf0d6a1e843d78559073a0ed42398475006e09c404a8d0507de009c33640078002021c007800500c202cc00380210026000c16a83e1004200142de82790002192c26a800b07ca1f7c3f587e50fd226fc4d6876f0f2a002406b814502d20bac47a804f038e040425084f1033a222401883908013000c13c83e101aa00840008177039e0c745b98329088623d4337866d09e2175c24e8b9b0af20e9a003c0b30002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2262228 : (runProg 6 (evenMask 217) (s2262228,get4 s2262228 0) p2262228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h28 h30 h42 h44 h58 h59 h60 h62 h64 h84 h92 h122 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2262228 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3898,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u26 Z881 26),(R u37 (R Z1888 u5 5) 37),Z2859⟩,⟨⟨(R u71 Z322 71),(R Z4011 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1137 7),(R (R (R u42 Z2138 42) u44 44) u58 58),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z526,Z4116,Z526,Z526⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2401,Z3519⟩,⟨(R u7 Z716 7),(R (R Z1630 u30 30) u64 64),Z2648,Z3724⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3925,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z948 84),(R u37 Z1912 37),Z2897⟩,⟨⟨(R u71 Z364 71),Z4049,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1175 71),(R (R Z2219 u105 105) u123 123),Z3322⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4146,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R (R Z1548 u90 90) u126 126),Z2437,Z3575⟩,⟨Z761,(R u37 (R u1 Z1677 1) 37),(R u37 Z2706 37),Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3947,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1023,(R u101 (R u71 Z1988 71) 101),(R u124 (R u122 Z3089 122) 124)⟩,⟨⟨Z440,Z4068,Z440,Z440⟩,(R u84 Z1219 84),(R u101 Z2304 101),Z3373⟩,⟨Z609,Z1566,Z2487,Z3619⟩,⟨Z785,Z1765,Z2766,Z3827⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3968,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1102 u30 30),Z2053,(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4091 u114 114),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,(R u57 Z1253 57),(R u62 Z2349 62),Z3439⟩,⟨Z681,Z1590,(R Z2565 u58 58),Z3670⟩,⟨Z805,(R Z1842 u44 44),Z2815,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3907,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z891 84),(R u101 Z1892 101),Z2866⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4034,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1146 7),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3298⟩,⟨⟨Z538,(R Z4120 u114 114),Z538,Z538⟩,(R Z1469 u30 30),Z2411,Z3528⟩,⟨(R u7 Z725 7),Z1636,(R u124 Z2678 124),Z3754⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3929,(R u65 Z67 65),(R u65 Z67 65)⟩,Z961,(R u101 Z1934 101),Z2907⟩,⟨⟨(R u71 Z368 71),Z4053,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1196,Z2256,Z3327⟩,⟨⟨Z577,Z4152,Z577,Z577⟩,Z1553,(R (R Z2460 u44 44) u64 64),Z3589⟩,⟨Z770,Z1712,(R u37 Z2716 37),Z3784⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3952,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1046 u5 5),Z2011,(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨(R u42 (R u26 Z450 26) 42),(R Z4073 u114 114),(R u42 (R u26 Z450 26) 42),(R u42 (R u26 Z450 26) 42)⟩,Z1223,Z2329,Z3384⟩,⟨Z626,Z1572,(R u57 Z2499 57),Z3645⟩,⟨Z791,Z1791,(R u62 Z2771 62),Z3831⟩⟩,⟨⟨⟨Z287,(R Z3974 u114 114),Z287,Z287⟩,Z1109,Z2057,Z3211⟩,⟨⟨Z499,Z4095,Z499,Z499⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z2378 u106 106) u126 126),Z3449⟩,⟨Z688,Z1595,Z2607,Z3696⟩,⟨(R u1 Z814 1),Z1853,Z2830,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3913,(R u65 Z32 65),(R u65 Z32 65)⟩,Z928,(R u101 Z1901 101),(R Z2881 u64 64)⟩,⟨⟨(R u7 Z339 7),Z4038,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1161 71),(R (R Z2193 u44 44) u59 59),(R u124 Z3308 124)⟩,⟨⟨Z547,Z4124,Z547,Z547⟩,(R (R Z1496 u89 89) u125 125),Z2418,Z3563⟩,⟨(R u71 Z740 71),(R Z1653 u92 92),(R u124 (R u84 Z2682 84) 124),Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3937,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1002 84),(R u101 Z1939 101),Z2911⟩,⟨⟨(R u1 Z389 1),Z4058,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1203 u20 20),(R u124 Z2266 124),Z3335⟩,⟨⟨Z590,Z4158,Z590,Z590⟩,Z1557,Z2468,Z3610⟩,⟨Z774,(R u42 Z1727 42),(R u101 Z2742 101),Z3791⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3956,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1056,Z2028,(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R u42 Z455 42),Z4079,(R u42 Z455 42),(R u42 Z455 42)⟩,(R u84 Z1227 84),(R u62 Z2339 62),Z3390⟩,⟨Z644,Z1581,Z2548,Z3654⟩,⟨Z797,Z1817,Z2795,Z3839⟩⟩,⟨⟨⟨Z293,Z4000,Z293,Z293⟩,Z1124,(R u57 (R u42 Z2067 42) 57),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z512,Z4103,Z512,Z512⟩,(R (R Z1363 u28 28) u59 59),Z2382,Z3471⟩,⟨Z701,Z1603,(R Z2620 u59 59),Z3712⟩,⟨(R u1 Z830 1),Z1865,Z2837,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3919,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z940 u20 20),(R u37 Z1908 37),Z2886⟩,⟨⟨(R u7 Z343 7),Z4043,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1169 71),Z2203,Z3317⟩,⟨⟨(R Z568 u44 44),Z4140,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1528,Z2430,Z3569⟩,⟨(R u71 Z748 71),(R Z1657 u92 92),(R u84 Z2692 84),Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3943,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z1019 84),(R u37 (R u7 Z1962 7) 37),(R u57 Z2926 57)⟩,⟨⟨Z410,Z4064,Z410,Z410⟩,Z1212,(R Z2271 u106 106),Z3351⟩,⟨(R Z597 u92 92),Z1562,Z2483,Z3615⟩,⟨Z778,Z1735,(R u62 Z2758 62),Z3820⟩⟩,⟨⟨⟨Z185,Z3964,Z185,Z185⟩,Z1076,Z2033,(R u57 Z3123 57)⟩,⟨⟨(R u42 (R u26 Z460 26) 42),Z4087,(R u42 (R u26 Z460 26) 42),(R u42 (R u26 Z460 26) 42)⟩,(R u57 (R u26 Z1244 26) 57),(R u62 Z2343 62),Z3432⟩,⟨Z665,Z1585,Z2557,Z3663⟩,⟨Z801,Z1830,Z2807,Z3861⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4005,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1128,(R u57 Z2080 57),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z520,(R Z4108 u114 114),Z520,Z520⟩,(R Z1367 u59 59),Z2388,Z3501⟩,⟨(R u7 Z707 7),Z1614,(R (R Z2644 u113 113) u123 123),Z3718⟩,⟨(R (R Z859 u89 89) u113 113),Z1869,Z2850,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3901,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u26 Z882 26),(R u101 Z1889 101),Z2860⟩,⟨⟨(R u71 Z327 71),Z4012,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1139 7),(R (R (R u42 Z2140 42) u44 44) u58 58),(R u124 Z3295 124)⟩,⟨⟨Z529,Z4117,Z529,Z529⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2406,Z3521⟩,⟨(R u7 Z720 7),(R (R Z1631 u28 28) u64 64),Z2650,Z3750⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3926,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z950 84),(R u37 Z1913 37),Z2904⟩,⟨⟨(R u71 Z365 71),Z4050,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1182,(R (R Z2220 u105 105) u123 123),Z3323⟩,⟨⟨Z573,(R Z4147 u114 114),Z573,Z573⟩,(R (R Z1549 u90 90) u126 126),Z2439,Z3577⟩,⟨Z764,(R u37 (R u1 Z1678 1) 37),(R u37 Z2708 37),Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3948,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1025,(R u101 (R u71 Z1997 71) 101),(R u124 (R u122 Z3090 122) 124)⟩,⟨⟨(R u26 Z443 26),Z4069,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u84 Z1220 84),(R u101 Z2311 101),Z3375⟩,⟨(R Z621 u5 5),Z1568,(R u57 Z2490 57),Z3620⟩,⟨Z787,Z1773,(R u62 Z2767 62),Z3828⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3970,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1103,Z2054,(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩,⟨⟨Z493,(R Z4092 u114 114),Z493,Z493⟩,(R u26 Z1296 26),Z2359,Z3443⟩,⟨Z682,Z1591,(R Z2566 u58 58),Z3689⟩,⟨Z806,(R Z1843 u44 44),Z2817,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3908,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z902 84),(R u101 Z1895 101),Z2872⟩,⟨⟨Z334,Z4035,Z334,Z334⟩,(R u7 Z1148 7),Z2170,Z3299⟩,⟨⟨Z541,(R Z4121 u114 114),Z541,Z541⟩,(R Z1470 u30 30),Z2412,Z3531⟩,⟨(R u71 Z733 71),Z1641,Z2679,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3930,(R u65 Z68 65),(R u65 Z68 65)⟩,Z969,(R u101 Z1935 101),Z2908⟩,⟨⟨(R u71 Z369 71),Z4054,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1197,(R u124 Z2257 124),Z3328⟩,⟨⟨Z579,(R Z4153 u114 114),Z579,Z579⟩,Z1554,(R (R Z2461 u44 44) u64 64),Z3591⟩,⟨Z771,(R u42 Z1723 42),(R u37 Z2719 37),Z3786⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3953,(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1049 u5 5),Z2022,(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R u26 Z452 26),Z4074,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1224,(R u42 Z2330 42),Z3385⟩,⟨Z628,Z1577,(R u57 Z2503 57),Z3651⟩,⟨Z794,Z1799,(R u62 Z2773 62),Z3833⟩⟩,⟨⟨⟨Z288,Z3975,Z288,Z288⟩,Z1119,Z2059,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z503,Z4096,Z503,Z503⟩,(R (R (R u26 Z1313 26) u30 30) u58 58),(R Z2379 u126 126),Z3456⟩,⟨Z697,Z1597,(R Z2615 u59 59),Z3707⟩,⟨(R u1 Z817 1),Z1854,Z2832,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3915,(R u65 Z33 65),(R u65 Z33 65)⟩,Z932,(R u101 (R Z1904 u69 69) 101),(R Z2883 u64 64)⟩,⟨⟨(R u7 Z340 7),Z4039,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1163 71),(R (R Z2194 u44 44) u59 59),(R u124 Z3309 124)⟩,⟨⟨Z548,Z4125,Z548,Z548⟩,(R Z1497 u125 125),Z2420,Z3564⟩,⟨(R u71 Z742 71),(R Z1654 u92 92),(R u84 Z2683 84),Z3760⟩⟩,⟨⟨⟨Z87,Z3938,Z87,Z87⟩,(R u84 Z1015 84),(R u101 Z1940 101),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z392 1),(R Z4059 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1205 u20 20),Z2267,Z3337⟩,⟨⟨(R Z593 u92 92),Z4161,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1558,Z2479,Z3611⟩,⟨Z775,Z1728,Z2753,Z3792⟩⟩,⟨⟨⟨Z182,Z3959,Z182,Z182⟩,Z1058,Z2029,(R u57 Z3116 57)⟩,⟨⟨(R u42 (R u26 Z456 26) 42),Z4080,(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,Z1228,(R u42 Z2340 42),Z3401⟩,⟨(R Z647 u69 69),Z1582,Z2551,Z3656⟩,⟨Z798,Z1818,(R (R Z2800 u114 114) u126 126),Z3840⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4001,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1125,(R u57 (R u42 Z2070 42) 57),Z3246⟩,⟨⟨Z514,Z4104,Z514,Z514⟩,(R (R Z1364 u28 28) u59 59),Z2383,Z3472⟩,⟨Z702,Z1604,Z2626,Z3713⟩,⟨(R u65 Z840 65),Z1866,Z2839,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3920,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z944 84),(R u37 Z1909 37),Z2887⟩,⟨⟨(R u7 Z344 7),(R Z4044 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1171 71),Z2205,Z3318⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4141 u114 114),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1529,Z2432,Z3570⟩,⟨(R u71 Z749 71),(R Z1658 u92 92),(R u124 (R u84 Z2693 84) 124),Z3769⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3944,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R u84 Z1020 84) u92 92),(R u37 (R u7 Z1971 7) 37),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z415 65),Z4065,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u84 Z1213 84),(R u37 Z2278 37),Z3353⟩,⟨(R Z598 u92 92),Z1563,Z2484,Z3616⟩,⟨Z779,(R (R Z1759 u106 106) u114 114),(R u62 Z2762 62),Z3823⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3965,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1089,Z2034,(R u62 Z3166 62)⟩,⟨⟨Z467,Z4088,Z467,Z467⟩,(R u57 (R u26 Z1245 26) 57),(R u62 Z2345 62),Z3433⟩,⟨(R Z675 u30 30),Z1586,Z2560,Z3665⟩,⟨Z802,Z1831,Z2808,Z3866⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4007,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1129,(R u42 Z2124 42),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z522,Z4109,Z522,Z522⟩,Z1384,Z2389,Z3503⟩,⟨(R u7 Z710 7),(R (R Z1627 u28 28) u30 30),(R Z2645 u123 123),Z3719⟩,⟨Z864,Z1870,Z2855,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3905,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u26 Z884 26),(R u101 Z1890 101),Z2862⟩,⟨⟨(R u71 Z330 71),Z4013,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1143 7),(R (R (R u42 Z2141 42) u44 44) u58 58),(R u124 Z3296 124)⟩,⟨⟨Z531,Z4118,Z531,Z531⟩,(R (R Z1392 u92 92) u123 123),Z2408,Z3524⟩,⟨(R u7 Z722 7),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2653,Z3752⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3927 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z952 84),(R u101 Z1932 101),Z2905⟩,⟨⟨(R u71 Z366 71),Z4051,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1184,(R (R Z2222 u105 105) u123 123),Z3324⟩,⟨⟨Z574,Z4148,Z574,Z574⟩,(R (R Z1551 u90 90) u126 126),(R (R Z2456 u44 44) u64 64),Z3578⟩,⟨Z765,(R u101 (R u65 Z1692 65) 101),(R u37 Z2710 37),Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3949,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1028,(R u101 (R u71 Z1999 71) 101),(R u124 (R u122 Z3092 122) 124)⟩,⟨⟨(R u42 Z444 42),Z4071,(R u42 Z444 42),(R u42 Z444 42)⟩,(R u84 Z1221 84),(R u101 Z2317 101),Z3380⟩,⟨(R Z623 u5 5),Z1569,(R u57 Z2493 57),Z3632⟩,⟨Z788,Z1787,(R u62 Z2768 62),Z3829⟩⟩,⟨⟨⟨Z284,Z3972,Z284,Z284⟩,Z1104,Z2055,(R u62 (R (R Z3183 u30 30) u58 58) 62)⟩,⟨⟨Z496,Z4093,Z496,Z496⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2370,Z3445⟩,⟨Z684,Z1592,(R Z2567 u58 58),Z3690⟩,⟨Z808,(R Z1844 u44 44),Z2824,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3909,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z915 u90 90) u114 114),(R u101 Z1896 101),Z2875⟩,⟨⟨(R u7 Z336 7),Z4036,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1149 7),(R (R Z2191 u44 44) u59 59),Z3300⟩,⟨⟨Z545,Z4122,Z545,Z545⟩,Z1487,Z2414,Z3534⟩,⟨(R u71 Z736 71),Z1642,(R u84 Z2680 84),Z3757⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3931,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z999 84),(R u101 Z1936 101),Z2909⟩,⟨⟨(R u71 Z370 71),Z4055,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1198,Z2258,Z3331⟩,⟨⟨Z581,(R Z4154 u114 114),Z581,Z581⟩,Z1555,Z2462,Z3593⟩,⟨Z772,Z1724,Z2722,Z3787⟩⟩,⟨⟨⟨Z178,(R Z3954 u114 114),Z178,Z178⟩,Z1051,Z2023,(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨(R u42 Z453 42),Z4075,(R u42 Z453 42),(R u42 Z453 42)⟩,(R u84 Z1225 84),(R u62 Z2332 62),Z3386⟩,⟨Z631,Z1579,Z2511,Z3652⟩,⟨Z795,Z1813,Z2776,Z3835⟩⟩,⟨⟨⟨Z289,Z3976,Z289,Z289⟩,Z1120,Z2060,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z506,Z4101,Z506,Z506⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z2380 u106 106) u126 126),Z3458⟩,⟨Z699,Z1598,(R Z2616 u59 59),Z3708⟩,⟨(R u1 Z821 1),Z1858,Z2833,Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3916,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z935,Z1905,(R Z2884 u64 64)⟩,⟨⟨(R u7 Z341 7),Z4040,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1165 71),(R (R Z2195 u44 44) u59 59),Z3310⟩,⟨⟨Z551,Z4130,Z551,Z551⟩,(R (R Z1498 u89 89) u125 125),Z2424,Z3566⟩,⟨(R u71 Z745 71),(R Z1655 u92 92),(R u124 Z2690 124),Z3762⟩⟩,⟨⟨⟨Z88,Z3939,Z88,Z88⟩,(R (R u84 Z1017 84) u92 92),Z1957,(R u57 Z2924 57)⟩,⟨⟨(R u1 Z395 1),Z4060,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u84 Z1209 84),(R u124 Z2268 124),Z3339⟩,⟨⟨(R Z595 u92 92),Z4164,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1559,Z2481,Z3613⟩,⟨Z776,(R u42 Z1729 42),Z2754,Z3801⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3961,(R u84 Z183 84),(R u84 Z183 84)⟩,(R Z1072 u69 69),Z2030,(R u57 Z3117 57)⟩,⟨⟨(R u26 Z457 26),Z4082,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u57 (R u26 Z1239 26) 57),(R u62 (R u42 Z2341 42) 62),Z3424⟩,⟨Z652,Z1583,Z2553,Z3658⟩,⟨Z799,Z1819,(R (R Z2804 u114 114) u126 126),Z3841⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4002,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1126,(R u57 (R u42 Z2074 42) 57),Z3247⟩,⟨⟨Z515,Z4106,Z515,Z515⟩,(R (R Z1365 u28 28) u59 59),Z2385,Z3488⟩,⟨Z704,Z1605,(R (R Z2641 u113 113) u123 123),Z3715⟩,⟨(R u65 Z843 65),Z1867,Z2841,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3923,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z945 84),(R u37 Z1910 37),Z2893⟩,⟨⟨(R u71 Z361 71),Z4045,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1172 71),(R (R Z2217 u105 105) u123 123),Z3319⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4142,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1534,Z2434,Z3572⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1666 1) 37),Z2700,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3945,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R u84 Z1021 84) u92 92),(R u37 (R u7 Z1973 7) 37),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z424 65),Z4066,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u84 Z1215 84),(R u37 Z2285 37),Z3357⟩,⟨Z599,Z1564,Z2485,Z3617⟩,⟨Z780,(R (R Z1762 u106 106) u114 114),(R u62 Z2764 62),Z3824⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3966,(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1098 u30 30),Z2049,(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨⟨Z477,Z4089,Z477,Z477⟩,(R u57 Z1248 57),(R u62 (R u42 Z2346 42) 62),Z3434⟩,⟨(R Z678 u30 30),Z1588,(R Z2562 u58 58),Z3666⟩,⟨Z803,(R Z1839 u44 44),Z2811,Z3868⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4009,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1132 7),(R u42 Z2126 42),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z523,Z4110,Z523,Z523⟩,(R (R Z1388 u89 89) u92 92),Z2392,Z3505⟩,⟨(R u7 Z713 7),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z2646 u113 113) u123 123),Z3721⟩,⟨(R u26 Z869 26),(R u37 Z1874 37),Z2856,Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3906,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z887 u20 20),(R u101 Z1891 101),Z2863⟩,⟨⟨(R u71 Z331 71),Z4016,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1145 7),(R (R u42 Z2142 42) u58 58),(R u124 Z3297 124)⟩,⟨⟨Z535,Z4119,Z535,Z535⟩,Z1447,Z2409,Z3527⟩,⟨(R u7 Z723 7),Z1634,Z2659,Z3753⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3928 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,Z958,(R u101 Z1933 101),Z2906⟩,⟨⟨(R u71 Z367 71),Z4052,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1191,(R u124 Z2255 124),Z3325⟩,⟨⟨Z576,Z4149,Z576,Z576⟩,(R (R Z1552 u90 90) u126 126),(R (R Z2458 u44 44) u64 64),Z3579⟩,⟨Z768,(R u101 (R u65 Z1698 65) 101),(R u37 Z2712 37),Z3783⟩⟩,⟨⟨⟨Z141,Z3950,Z141,Z141⟩,(R Z1044 u5 5),(R u101 (R u71 Z2000 71) 101),(R u124 Z3095 124)⟩,⟨⟨(R u26 Z446 26),Z4072,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1222,(R (R Z2325 u105 105) u125 125),Z3382⟩,⟨(R Z625 u5 5),Z1571,(R u57 Z2497 57),Z3644⟩,⟨Z790,Z1788,(R u62 Z2770 62),Z3830⟩⟩,⟨⟨⟨Z285,Z3973,Z285,Z285⟩,Z1107,Z2056,(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z497,Z4094,Z497,Z497⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z2376 u106 106) u126 126),Z3446⟩,⟨Z687,Z1594,Z2594,Z3691⟩,⟨Z811,Z1849,Z2829,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3910,(R u65 Z31 65),(R u65 Z31 65)⟩,Z917,(R u101 Z1898 101),(R Z2880 u64 64)⟩,⟨⟨(R u7 Z337 7),Z4037,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z1158 71),(R Z2192 u44 44),(R u124 Z3307 124)⟩,⟨⟨Z546,Z4123,Z546,Z546⟩,(R (R Z1495 u89 89) u125 125),Z2415,Z3545⟩,⟨(R u71 Z739 71),Z1652,(R u124 Z2681 124),Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3932,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z1000 84),(R u101 Z1937 101),Z2910⟩,⟨⟨Z386,Z4057,Z386,Z386⟩,Z1202,(R u124 Z2259 124),Z3333⟩,⟨⟨Z587,(R Z4157 u114 114),Z587,Z587⟩,Z1556,Z2466,Z3596⟩,⟨Z773,(R u42 Z1726 42),(R u101 Z2729 101),Z3789⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3955,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1054,Z2025,(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R u26 Z454 26),Z4078,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u84 Z1226 84),(R u62 (R u42 Z2335 42) 62),Z3388⟩,⟨Z635,Z1580,Z2544,Z3653⟩,⟨Z796,Z1814,Z2783,Z3837⟩⟩,⟨⟨⟨Z290,Z3979,Z290,Z290⟩,Z1123,Z2061,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z509,Z4102,Z509,Z509⟩,Z1341,(R (R Z2381 u106 106) u126 126),Z3469⟩,⟨Z700,Z1600,(R Z2618 u59 59),Z3710⟩,⟨(R u1 Z823 1),Z1862,Z2834,Z3881⟩⟩⟩,⟨⟨⟨⟨Z35,Z3918,Z35,Z35⟩,(R Z938 u20 20),(R u37 Z1906 37),(R Z2885 u64 64)⟩,⟨⟨(R u7 Z342 7),Z4042,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1167 71),Z2201,(R Z3314 u126 126)⟩,⟨⟨(R Z567 u28 28),Z4131,(R Z567 u28 28),(R Z567 u28 28)⟩,(R (R Z1499 u89 89) u125 125),Z2427,Z3568⟩,⟨(R u71 Z746 71),Z1656,(R u124 (R u84 Z2691 84) 124),Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3941,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R u84 Z1018 84) u92 92),Z1958,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z398 1),Z4061,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1210,(R u124 Z2269 124),Z3341⟩,⟨(R Z596 u92 92),Z1560,Z2482,Z3614⟩,⟨Z777,(R u42 Z1732 42),(R u62 Z2755 62),Z3816⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3963,(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z1075 u69 69),Z2031,(R u57 Z3118 57)⟩,⟨⟨(R u42 (R u26 Z459 26) 42),Z4084,(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,(R u57 (R u26 Z1242 26) 57),(R u42 Z2342 42),Z3427⟩,⟨Z659,Z1584,Z2554,Z3661⟩,⟨Z800,Z1824,Z2806,Z3854⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4003,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1127,(R u57 Z2076 57),Z3257⟩,⟨⟨Z519,Z4107,Z519,Z519⟩,(R (R Z1366 u28 28) u59 59),Z2386,Z3496⟩,⟨Z705,Z1606,(R (R Z2642 u113 113) u123 123),Z3716⟩,⟨(R u65 Z849 65),Z1868,Z2847,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3924,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z947 84),(R u37 Z1911 37),Z2894⟩,⟨⟨(R u71 Z362 71),Z4046,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1174 71),(R Z2218 u105 105),Z3321⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4143,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1540,Z2435,Z3574⟩,⟨Z758,(R u37 (R u1 Z1672 1) 37),(R u37 Z2703 37),Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3946,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R u84 Z1022 84) u92 92),(R u37 (R u7 Z1974 7) 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4067,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1217,(R u37 Z2291 37),Z3372⟩,⟨Z605,Z1565,Z2486,Z3618⟩,⟨Z782,(R (R Z1763 u106 106) u114 114),Z2765,Z3826⟩⟩,⟨⟨⟨Z189,Z3967,Z189,Z189⟩,(R Z1100 u30 30),Z2051,(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4090,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,(R u57 Z1251 57),(R u62 (R u42 Z2348 42) 62),Z3437⟩,⟨Z680,Z1589,(R Z2563 u58 58),Z3668⟩,⟨Z804,(R Z1840 u44 44),Z2813,Z3873⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4010,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1135 7),(R u42 Z2135 42),(R Z3262 u123 123)⟩,⟨⟨Z525,Z4113,Z525,Z525⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2394,Z3506⟩,⟨(R u7 Z714 7),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2647,Z3722⟩,⟨(R u26 Z873 26),(R u37 Z1883 37),Z2858,Z3897⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2262228 ok2262228)
