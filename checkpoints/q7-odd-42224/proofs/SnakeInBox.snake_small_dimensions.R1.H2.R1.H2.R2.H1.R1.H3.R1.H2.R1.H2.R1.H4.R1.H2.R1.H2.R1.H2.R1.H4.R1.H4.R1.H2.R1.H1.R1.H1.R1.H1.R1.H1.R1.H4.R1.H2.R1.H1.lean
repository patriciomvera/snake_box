import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2327664 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 116561118134336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044931881915957384) (lf 990910679573217476) (lf 1974497)) (node (node (lf 3288473609) (lf 126458870415456) (lf 3288473609) (lf 3288473609)) (lf 8855301943827497320592) (lf 139103053652125) (lf 3244363)) (node (lf 84122774184073) (lf 35738356244535) (lf 57731273498697) (lf 11274616839)) (node (lf 88521357631641) (lf 99135754527527676485861384) (lf 16175194349) (lf 100066832859176))) (node (node (node (lf 13221568645) (lf 15302418532) (lf 13221568645) (lf 13221568645)) (lf 103915460059301) (lf 999917878962077846) (lf 3227913)) (node (lf 10403111059) (lf 105015642841255) (lf 53332690051105) (lf 3195229)) (node (lf 50031738724379) (lf 105015911309471) (lf 109412288176133265261609002) (lf 14362001415)) (node (lf 11208532131) (lf 7315496973) (lf 1859795) (lf 102266124582956))) (node (node (node (lf 40133852209157) (lf 16107044936) (lf 40133852209157) (lf 40133852209157)) (lf 16040468655) (lf 14564384921) (lf 3227943)) (node (lf 117108257235091) (lf 94905178124558541550665770) (lf 15772475619) (lf 3408231)) (node (lf 121506572230805) (lf 565315) (lf 132507057823917) (lf 100065759117336)) (node (lf 125905424130211) (lf 1827023) (lf 8255266875) (lf 12214362166))) (node (node (node (lf 112710479126669) (lf 17046683727) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446929) (lf 9224371956933029675162) (lf 3408193)) (node (lf 84023517546408279781031942) (lf 9224227823600260169882) (lf 1892455) (lf 3473779)) (node (lf 14966595743) (lf 125908377182341) (lf 69826438324327) (lf 92369446043676)) (node (lf 127005875298467) (lf 14698586323) (lf 69827243663423) (lf 12482838586)))) (node (node (node (node (lf 1597573) (lf 126456722931776) (lf 1597573) (lf 1597573)) (lf 32438613270563) (lf 990910679573102740) (lf 3187075)) (node (node (lf 10805715085) (lf 126459138850916) (lf 10805715085) (lf 10805715085)) (lf 483379) (lf 69825498701915) (lf 3391829)) (node (lf 119307280507017) (lf 69823350956063) (lf 57731139051561) (lf 12214255623)) (node (lf 88521223381137) (lf 1794253) (lf 974947) (lf 11274879016))) (node (node (node (lf 13221666949) (lf 16107724912) (lf 13221666949) (lf 13221666949)) (lf 6936768500368374268044) (lf 48934106603593) (lf 3244303)) (node (lf 7748434236364146507923) (lf 104465887019174) (lf 12986944728738332016672) (lf 3408225)) (node (lf 120409073885339) (lf 140200551833775) (lf 16040943787) (lf 15301927012)) (node (lf 15235113123) (lf 14832738501) (lf 8523800679) (lf 11543314476))) (node (node (node (lf 84122371432581) (lf 14228774996) (lf 84122371432581) (lf 84122371432581)) (lf 12819226791) (lf 1008925627905638552) (lf 3309873)) (node (lf 117108257235077) (lf 138001528627387) (lf 1876069) (lf 3539303)) (node (lf 8117288054694580748428) (lf 1630403) (lf 130307497500845) (lf 13087473688)) (node (lf 125905424130181) (lf 62128917192781) (lf 16980598971) (lf 13893025846))) (node (node (node (lf 918828891648401540) (lf 125358553464916) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030849709) (lf 53332555767885) (lf 3522881)) (node (lf 100615985504407) (lf 4094124061) (lf 108203214782563847118569510) (lf 3219847)) (node (lf 12819095703) (lf 1630279) (lf 131407411994799) (lf 105563585773596)) (node (lf 1384489) (lf 8043744303020015894674) (lf 14093884496544365527102) (lf 117660227125306)))) (node (node (node (node (lf 1597587) (lf 1597512) (lf 1597587) (lf 1597587)) (lf 129205167038635) (lf 103367511405016791359471638) (lf 3326211)) (node (node (lf 11879587985) (lf 131956831289446) (lf 11879587985) (lf 11879587985)) (lf 12550856883) (lf 69825364451415) (lf 3539285)) (node (lf 720660063086346376) (lf 69823216672799) (lf 16175145191) (lf 12885426183)) (node (lf 106113677861009) (lf 1794243) (lf 1007667) (lf 117659019165736))) (node (node (node (lf 188423) (lf 17047249022) (lf 188423) (lf 188423)) (lf 8707709976289488437388) (lf 53332287332425) (lf 3277079)) (node (lf 5704425491) (lf 532535) (lf 1859683) (lf 3514795)) (node (lf 981886983952621714) (lf 1581121) (lf 62129722712109) (lf 16107233392)) (node (lf 6778298403) (lf 14832738445) (lf 7986798647) (lf 123156845821996))) (node (node (node (lf 684626317392527492) (lf 15034081376) (lf 684626317392527492) (lf 684626317392527492)) (lf 1450033) (lf 14967087323) (lf 3473717)) (node (lf 954846693886673028) (lf 138001528610971) (lf 13134550210374361710628) (lf 3408241)) (node (lf 8117414157133615890572) (lf 46734412161093) (lf 9298240007368015970476) (lf 116558433779736)) (node (lf 56628540203047) (lf 62128917192721) (lf 16846119099) (lf 125356540198966))) (node (node (node (lf 1695889) (lf 139652204838996) (lf 1695889) (lf 1695889)) (lf 97318390276241) (lf 139103053766869) (lf 3342663)) (node (lf 118209782145171) (lf 106115557187757) (lf 131407143526599) (lf 3408255)) (node (lf 53328528793629) (lf 963883583311200390) (lf 9372026984762365821102) (lf 117658213859356)) (node (lf 97318121824393) (lf 12544200349672429731860) (lf 1148555359906676926) (lf 131953878499386)))) (node (node (node (node (lf 2483101701) (lf 14362001475) (lf 2483101701) (lf 2483101701)) (lf 1053937981860438178) (lf 119311441649815) (lf 3514795)) (node (node (lf 1543675923) (lf 139654083887216) (lf 1543675923) (lf 1543675923)) (lf 12550824083) (lf 9371954918370892693662) (lf 3473751)) (node (lf 972865490711117960) (lf 140200686117051) (lf 16175145129) (lf 1105992)) (node (lf 1335331) (lf 1679437) (lf 13651140118577370775602) (lf 131952670539816))) (node (node (node (lf 1237127) (lf 14362001480) (lf 1237127) (lf 1237127)) (lf 4228259887) (lf 14564384981) (lf 3522845)) (node (lf 1946329093) (lf 532521) (lf 7181492323) (lf 3424613)) (node (lf 51129505521677) (lf 11806208975238779502624) (lf 132507057873069) (lf 17046757502)) (node (lf 3020201989) (lf 778319) (lf 2056315) (lf 16912842796))) (node (node (node (lf 9887797112474236461060) (lf 16107044943) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 62126769446957) (lf 14967070931) (lf 3473723)) (node (lf 47832447000599) (lf 9224227824150620029098) (lf 1062977070778040484) (lf 3506545)) (node (lf 6375596055) (lf 97926681079912863791333380) (lf 69826572574827) (lf 126454038577176)) (node (lf 127004935774371) (lf 6107603027) (lf 16980484285) (lf 139650191573046))) (node (node (node (lf 1695919) (lf 131955757547606) (lf 1695919) (lf 1695919)) (lf 106114751733905) (lf 139103322218653) (lf 3457353)) (node (lf 1253401) (lf 139100906021021) (lf 1071984270166769830) (lf 3539327)) (node (lf 53330676293661) (lf 40136939708425) (lf 13577312605488510992464) (lf 131951865233436)) (node (lf 792726454291169416) (lf 119311307530437) (lf 2089153) (lf 13087801408))))) (node (node (node (node (node (lf 1106053) (lf 117660629778496) (lf 1106053) (lf 1106053)) (lf 1044931881915941000) (lf 990910679573217428) (lf 1974465)) (node (node (lf 5435957257) (lf 131956428636256) (lf 5435957257) (lf 5435957257)) (lf 8855301943827363070096) (lf 9298167940976811344076) (lf 3293515)) (node (lf 119307280507029) (lf 69823350956091) (lf 62129454243913) (lf 11275395112)) (node (lf 106113677910173) (lf 12175328519692063703106) (lf 16175194289) (lf 102265856147496))) (node (node (node (lf 11074117765) (lf 15435874371) (lf 11074117765) (lf 11074117765)) (lf 130303739125925) (lf 999917328870719638) (lf 3178765)) (node (lf 12013723795) (lf 100617327796375) (lf 12986944728738600517712) (lf 3211615)) (node (lf 87421711769747) (lf 140200551866551) (lf 16040960235) (lf 14362402902)) (node (lf 15235063971) (lf 14027432133) (lf 1859763) (lf 105564659515436))) (node (node (node (lf 40133852274697) (lf 2064456) (lf 40133852274697) (lf 40133852274697)) (lf 11745452199) (lf 15101272277) (lf 3326247)) (node (lf 117108525670547) (lf 94905178124558541550665754) (lf 15504007331) (lf 3424615)) (node (lf 121506572230797) (lf 581699) (lf 132507057627309) (lf 102264782405656)) (node (lf 125905692565667) (lf 1958095) (lf 17114833147) (lf 13087719478))) (node (node (node (lf 95118293049477) (lf 17047347326) (lf 95118293049477) (lf 95118293049477)) (lf 91882494582086001678942224) (lf 1810525) (lf 3440961)) (node (lf 87421443301523) (lf 1548349) (lf 108203214782563847118798918) (lf 3252619)) (node (lf 10671579287) (lf 1026937276964839618) (lf 69826438291503) (lf 94568469331996)) (node (lf 127005875364007) (lf 14295916691) (lf 14093884496544902529118) (lf 12482895930)))) (node (node (node (node (lf 1204359) (lf 131954281152576) (lf 1204359) (lf 1204359)) (lf 58827831877675) (lf 1761367) (lf 3195139)) (node (node (lf 11879456909) (lf 131956697071716) (lf 11879456909) (lf 11879456909)) (lf 417827) (lf 69825498701911) (lf 3424597)) (node (lf 88520954912905) (lf 69823216705591) (lf 62129453998121) (lf 12214919222)) (node (lf 106113677893785) (lf 1925325) (lf 974899) (lf 11274936360))) (node (node (node (lf 13221798021) (lf 2064451) (lf 13221798021) (lf 13221798021)) (lf 8707709976289488486564) (lf 48934106603545) (lf 3260687)) (node (lf 1220629) (lf 104465887019158) (lf 12986944727638820388896) (lf 3440993)) (node (lf 102815008776339) (lf 140200551833759) (lf 9224444023324234498218) (lf 15435874311)) (node (lf 8338730055520019054755) (lf 15906480325) (lf 8523800663) (lf 13892943916))) (node (node (node (lf 92918464454789) (lf 14362001487) (lf 92918464454789) (lf 92918464454789)) (lf 16040452263) (lf 1794139) (lf 3375413)) (node (lf 117108525670533) (lf 103916399648923) (lf 59930162274341) (lf 3441003)) (node (lf 8117414157133615939732) (lf 1728707) (lf 139104127393965) (lf 10201137176)) (node (lf 125905692565637) (lf 62128917192777) (lf 17114816747) (lf 116560447045686))) (node (node (node (lf 9961593105864873607174) (lf 126458065109076) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751783081) (lf 53332555767837) (lf 3547567)) (node (lf 118208171548823) (lf 4362575917) (lf 108203214782563297027211302) (lf 3416479)) (node (lf 14966579351) (lf 56630687899719) (lf 140203773485231) (lf 13087506460)) (node (lf 22542605918217) (lf 1744981) (lf 14093884494345342271550) (lf 123157785346106)))) (node (node (node (node (lf 1597603) (lf 1695939) (lf 1597603) (lf 1597603)) (lf 102816082649251) (lf 103367511432038939215052822) (lf 3350935)) (node (node (lf 14027202705) (lf 16913317990) (lf 14027202705) (lf 14027202705)) (lf 12282388643) (lf 69825364418591) (lf 3359063)) (node (lf 972865490711134356) (lf 106115691405495) (lf 132506789404841) (lf 12886007872)) (node (lf 123705863905425) (lf 1925315) (lf 811091) (lf 123156577386536))) (node (node (node (lf 319495) (lf 647240) (lf 319495) (lf 319495)) (lf 1433647) (lf 53332287332377) (lf 3326231)) (node (lf 1946361877) (lf 450601) (lf 6913040483) (lf 3539297)) (node (lf 1286173) (lf 4362592305) (lf 62129722662989) (lf 2064391)) (node (lf 3020234789) (lf 8707854109071898083468) (lf 7986667575) (lf 125355869110316))) (node (node (node (lf 756683911430455428) (lf 15302516836) (lf 756683911430455428) (lf 756683911430455428)) (lf 62125695688749) (lf 14832853203) (lf 3506485)) (node (lf 954848892909928580) (lf 102816351084699) (lf 13134568226422339960868) (lf 3441009)) (node (lf 1302559) (lf 55530505183301) (lf 9298240007367613317292) (lf 117657945423896)) (node (lf 88858040197222780681601030) (lf 1080987069898670284) (lf 16980599021) (lf 126456051843126))) (node (node (node (lf 1302663) (lf 123159664394326) (lf 1302663) (lf 1302663)) (lf 132503030833321) (lf 121510733455517) (lf 3375433)) (node (lf 118209782210711) (lf 106115557187741) (lf 1071984270166999238) (lf 3441023)) (node (lf 53330676293663) (lf 1035941177349128326) (lf 9372026984762097385646) (lf 123155772080156)) (node (lf 128104984289447) (lf 12544182333624451366932) (lf 2089213) (lf 16912957498)))) (node (node (node (node (lf 9463472261) (lf 14362894422) (lf 9463472261) (lf 9463472261)) (lf 1417261) (lf 999917878962176198) (lf 3547567)) (node (node (lf 1812127763) (lf 17047715966) (lf 1812127763) (lf 1812127763)) (lf 303125) (lf 9371950412022486253726) (lf 3490135)) (node (lf 1269787) (lf 106115691372719) (lf 1080992019110461608) (lf 1695879)) (node (lf 2617548835) (lf 6241787981) (lf 2056419) (lf 16912810024))) (node (node (node (lf 1368199) (lf 15033172040) (lf 1368199) (lf 1368199)) (lf 7449468967) (lf 119311441764505) (lf 3522847)) (node (lf 5704491029) (lf 532505) (lf 15504023779) (lf 3457381)) (node (lf 85837127663781805736230924) (lf 12953575601) (lf 139104127639781) (lf 85772107743256)) (node (lf 6778363941) (lf 909391) (lf 8523833451) (lf 139649520484396))) (node (node (node (lf 86321394720901) (lf 16107823216) (lf 86321394720901) (lf 86321394720901)) (lf 62125695672337) (lf 16846151899) (lf 3522875)) (node (lf 47830836371475) (lf 9224227824150620029082) (lf 1044961022799544484) (lf 3539313)) (node (lf 86441664369572614550798358) (lf 125908377247941) (lf 69826572574823) (lf 131951596797976)) (node (lf 100617059377319) (lf 5704933395) (lf 16980353213) (lf 105565599039546))) (node (node (node (lf 927837191354318982) (lf 16913186902) (lf 927837191354318982) (lf 927837191354318982)) (lf 132504104607913) (lf 139103053717709) (lf 3490121)) (node (lf 1677893641) (lf 106115557073053) (lf 1071983720075411622) (lf 10200743943)) (node (lf 53330676293657) (lf 99135754527527676485877828) (lf 13577312605488510992432) (lf 16912711708)) (node (lf 1044931881915957412) (lf 121510599237829) (lf 2072817) (lf 12885491776))))) (node (node (node (node (node (lf 1204357) (lf 123158187999296) (lf 1204357) (lf 1204357)) (lf 1400875) (lf 972894631594852500) (lf 1843393)) (node (node (lf 3288604689) (lf 16913268832) (lf 3288604689) (lf 3288604689)) (lf 1466419) (lf 1826911) (lf 3342667)) (node (lf 88520954929289) (lf 69823350956087) (lf 62129454227529) (lf 11543085063)) (node (lf 106113677910169) (lf 1695949) (lf 16175177905) (lf 105564391079976))) (node (node (node (lf 13221601413) (lf 15436636262) (lf 13221601413) (lf 13221601413)) (lf 130303739125901) (lf 1777753) (lf 3162383)) (node (lf 14161207443) (lf 105015642742935) (lf 12986944728738600517664) (lf 3318163)) (node (lf 102815008792731) (lf 140200551866543) (lf 15906726059) (lf 15033171975)) (node (lf 11476983971) (lf 14832771277) (lf 1728691) (lf 11543273516))) (node (node (node (lf 40134926016521) (lf 17046683720) (lf 40134926016521) (lf 40134926016521)) (lf 12819226795) (lf 14564368537) (lf 3457325)) (node (lf 86321931657349) (lf 94905178115550791936065562) (lf 15772442787) (lf 3457383)) (node (lf 121508719730829) (lf 680003) (lf 139104127590605) (lf 105563317338136)) (node (lf 95119098552453) (lf 53331750395977) (lf 16980599019) (lf 12214403126))) (node (node (node (lf 112710479093893) (lf 117661971955796) (lf 112710479093893) (lf 112710479093893)) (lf 97318524526761) (lf 53332555817045) (lf 3473729)) (node (lf 100615582834835) (lf 4362575931) (lf 108203214782563847118798886) (lf 3449251)) (node (lf 12819095707) (lf 954875284410613892) (lf 132507192058031) (lf 100066027552796)) (node (lf 8486322021408760414342) (lf 14698602707) (lf 14093884496544902529086) (lf 13893058618)))) (node (node (node (node (lf 1335431) (lf 16913006656) (lf 1335431) (lf 1335431)) (lf 102816082665643) (lf 103367511432038939215151174) (lf 3227907)) (node (node (lf 10805715081) (lf 16913301604) (lf 10805715081) (lf 10805715081)) (lf 417811) (lf 53332690001951) (lf 3473749)) (node (lf 119307280490633) (lf 69823216705583) (lf 15638257893) (lf 12482723847)) (node (lf 123705863938201) (lf 1794255) (lf 1007715) (lf 13892911144))) (node (node (node (lf 7231862348606289805445) (lf 2064579) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8707709976289488486540) (lf 53332287348809) (lf 3326223)) (node (lf 46730922074131) (lf 100617260679318) (lf 15101321377) (lf 3473761)) (node (lf 120409073868947) (lf 9371810785588751483038) (lf 1941613) (lf 15436144742)) (node (lf 1351717) (lf 13758931085) (lf 8523800631) (lf 116559775957036))) (node (node (node (lf 92919001325701) (lf 14362992726) (lf 92919001325701) (lf 92919001325701)) (lf 16040583343) (lf 6241869851) (lf 3391797)) (node (lf 702645114753925252) (lf 105015911276699) (lf 13134568226422340206660) (lf 3285391)) (node (lf 8117414157133615939724) (lf 1859779) (lf 9298240007368016167084) (lf 10201194520)) (node (lf 1026913085091496068) (lf 53331750363153) (lf 17114816699) (lf 117659958689846))) (node (node (node (lf 1302673) (lf 131955623329876) (lf 1302673) (lf 1302673)) (lf 132503030849705) (lf 53332555702301) (lf 3227973)) (node (lf 118209782161559) (lf 4362575901) (lf 128108608643239) (lf 3359103)) (node (lf 14966841503) (lf 98530627489893313900199942) (lf 140203773452463) (lf 10469572636)) (node (lf 92919941079177) (lf 46734814781461) (lf 17114718399) (lf 125356808634426)))) (node (node (node (node (lf 873787397950718084) (lf 14227767363) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167055019) (lf 119311441748167) (lf 3416479)) (node (node (lf 7674638256168252833928) (lf 139653412798566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282388627) (lf 105785658223678075989245982) (lf 3408215)) (node (lf 972861642219094152) (lf 106115691405487) (lf 15638257833) (lf 1597575)) (node (lf 8265006124671624773776) (lf 1925339) (lf 811059) (lf 125355600674856))) (node (node (node (lf 581639) (lf 1695816) (lf 581639) (lf 581639)) (lf 3288719403) (lf 48933972287513) (lf 3473689)) (node (lf 46731190542357) (lf 450585) (lf 7181475939) (lf 3375461)) (node (lf 51129237069845) (lf 4362592289) (lf 62129722662957) (lf 2064519)) (node (lf 55528357437477) (lf 663631) (lf 1908953) (lf 126455380754476))) (node (node (node (lf 756688309476966532) (lf 15435874383) (lf 756688309476966532) (lf 756688309476966532)) (lf 62126769446959) (lf 16846135515) (lf 3522869)) (node (lf 954848893111279748) (lf 138001260044443) (lf 130307766132901) (lf 3457393)) (node (lf 2214846491) (lf 55531042054213) (lf 1957999) (lf 123155503644696)) (node (lf 96218610196643) (lf 1728595) (lf 16980599005) (lf 131953610063926))) (node (node (node (lf 1433735) (lf 125358687682646) (lf 1433735) (lf 1433735)) (lf 106114751766673) (lf 139103053766813) (lf 3408201)) (node (lf 7895918115861830975622) (lf 103916399599773) (lf 1071984270166999206) (lf 3473791)) (node (lf 53328528777241) (lf 8486466157489704943750) (lf 1974385) (lf 125354795368476)) (node (lf 128104447402121) (lf 12544200348022960848916) (lf 2089201) (lf 139650460008506)))) (node (node (node (node (lf 10000343173) (lf 15033172035) (lf 10000343173) (lf 10000343173)) (lf 90673421238059478307602444) (lf 999917878962176150) (lf 3383707)) (node (lf 10134659219) (lf 1387141673934684180) (lf 1843297) (lf 3539287)) (node (lf 17044376608787) (lf 106115691372703) (lf 1925227) (lf 14227767303)) (node (lf 6644129827) (lf 5436448781) (lf 2056403) (lf 139649252048936))) (node (node (node (lf 1630343) (lf 15301640264) (lf 1630343) (lf 1630343)) (lf 11879702695) (lf 15101272279) (lf 3178785)) (node (lf 5704425477) (lf 335897) (lf 15772459235) (lf 3506533)) (node (lf 88521223397525) (lf 12953575585) (lf 130307900350637) (lf 92369177608216)) (node (lf 6778298373) (lf 1712335) (lf 8523833435) (lf 102266795671606))) (node (node (node (lf 95117487743109) (lf 2064463) (lf 95117487743109) (lf 95117487743109)) (lf 62126769446953) (lf 14967070875) (lf 3350935)) (node (lf 47832447049751) (lf 9224227824150619963546) (lf 1062975421309026468) (lf 3359091)) (node (lf 10805829783) (lf 117111747289221) (lf 62129856897071) (lf 16912678936)) (node (lf 127005338443943) (lf 6107619411) (lf 1139548160517701820) (lf 12482797626))) (node (node (node (lf 1187857) (lf 139652339056726) (lf 1187857) (lf 1187857)) (lf 132503030800529) (lf 121510330736797) (lf 3162443)) (node (lf 84628054144109948558278664) (lf 139100905906333) (lf 1908841) (lf 10201653272)) (node (lf 53330676293649) (lf 99135754527523827993837576) (lf 13577312605488242360368) (lf 139648446742556)) (node (lf 8560081976655523119240) (lf 119311307415701) (lf 2072801) (lf 12885549120))))) (node (node (node (node (node (lf 1335429) (lf 125357211287616) (lf 1335429) (lf 1335429)) (lf 32438747504683) (lf 990909030104334484) (lf 1144052859925168320)) (node (node (lf 9731940489) (lf 139653010145376) (lf 9731940489) (lf 9731940489)) (lf 450611) (lf 53332690034775) (lf 3375445)) (node (lf 119307817394327) (lf 69823350956079) (lf 62129454227497) (lf 11543830572)) (node (lf 123705863954585) (lf 1679555) (lf 1007735) (lf 11274838056))) (node (node (node (lf 11074183301) (lf 16107044931) (lf 11074183301) (lf 11074183301)) (lf 130303739076749) (lf 53332287348821) (lf 3211535)) (node (lf 14161240211) (lf 855784546461073558) (lf 12986944728738600452128) (lf 3375457)) (node (lf 102814874558611) (lf 140200551866527) (lf 16846282987) (lf 15033491552)) (node (lf 15235080355) (lf 15906513101) (lf 137454121795762) (lf 13087637548))) (node (node (node (lf 79790579942186610048679940) (lf 14227767375) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040452267) (lf 15101272217) (lf 3522861)) (node (lf 117108525703317) (lf 105016045559987) (lf 8634112179769926238370) (lf 3506535)) (node (lf 6936696433977169445004) (lf 1614019) (lf 139104127590573) (lf 10201096216)) (node (lf 125905692598437) (lf 62127843418185) (lf 16980599003) (lf 12214460470))) (node (node (node (lf 112711552966797) (lf 123159530176596) (lf 112711552966797) (lf 112711552966797)) (lf 106114751783085) (lf 53332555816989) (lf 3506497)) (node (lf 118207768879251) (lf 4094124077) (lf 108203214755541699262988326) (lf 3187075)) (node (lf 14966579355) (lf 1026932878448541828) (lf 140203773485287) (lf 102265050841116)) (node (lf 8486322024707295297670) (lf 14430134419) (lf 14093884496544902398014) (lf 116560715481146)))) (node (node (node (node (lf 1335443) (lf 139650862661696) (lf 1335443) (lf 1335443)) (lf 102815948431523) (lf 103367511432038939215151126) (lf 3252619)) (node (node (lf 11879456905) (lf 139653278580836) (lf 11879456905) (lf 11879456905)) (lf 3959840787) (lf 69825498701855) (lf 3490133)) (node (lf 119307817394313) (lf 69823216705567) (lf 128108608659625) (lf 12483354682)) (node (lf 106113677893777) (lf 1925327) (lf 1007699) (lf 116559507521576))) (node (node (node (lf 73735) (lf 17046683715) (lf 73735) (lf 73735)) (lf 8707709974640019669132) (lf 48934106505241) (lf 3211543)) (node (lf 1946329107) (lf 104465886920854) (lf 8302034753247350751392) (lf 3490145)) (node (lf 981871590655615122) (lf 9371810785588483047582) (lf 62129722712165) (lf 16107044871)) (node (lf 3020202019) (lf 15906611405) (lf 7986798679) (lf 117659287601196))) (node (node (node (lf 92919001391241) (lf 15033172047) (lf 92919001391241) (lf 92919001391241)) (lf 8781505959783715651750) (lf 8255168603) (lf 3424565)) (node (lf 954848893111279762) (lf 105015911211163) (lf 13134568226422340206628) (lf 3375473)) (node (lf 8117414155484147122316) (lf 1613893) (lf 8855504637150434525356) (lf 13892780056)) (node (lf 1368103) (lf 62127843385361) (lf 16846250171) (lf 123157516910646))) (node (node (node (lf 1433745) (lf 16913170516) (lf 1433745) (lf 1433745)) (lf 106114751766697) (lf 12839352759550854397980) (lf 3227975)) (node (lf 100615985488019) (lf 4094009373) (lf 128108608413863) (lf 3383707)) (node (lf 1318945) (lf 98531217821735768159698950) (lf 9372026984762366017742) (lf 116558702215196)) (node (lf 128104447402149) (lf 12544200349672429731908) (lf 17114587327) (lf 126456320278586)))) (node (node (node (node (lf 1089541) (lf 14228676692) (lf 1089541) (lf 1089541)) (lf 129205167022243) (lf 119311441748119) (lf 3449251)) (node (node (lf 1204243) (lf 16913399920) (lf 1204243) (lf 1204243)) (lf 12550824099) (lf 9371954918371161129118) (lf 3424599)) (node (lf 972865490711134344) (lf 106115691405471) (lf 15638241449) (lf 589831)) (node (lf 8265006124671624741008) (lf 1053962173398220994) (lf 679987) (lf 126455112319016))) (node (node (node (lf 1122439) (lf 14227767368) (lf 1122439) (lf 1122439)) (lf 3288719399) (lf 53332287234073) (lf 3522841)) (node (lf 5704458261) (lf 4362526745) (lf 6778806307) (lf 3391845)) (node (lf 51129505521685) (lf 4362575921) (lf 62129722466349) (lf 17046683655)) (node (lf 6778331173) (lf 647239) (lf 1900760) (lf 131952938975276))) (node (node (node (lf 1155085) (lf 15436734566) (lf 1155085) (lf 1155085)) (lf 62125695672361) (lf 14832853147) (lf 3359035)) (node (lf 1237015) (lf 7010609527555859234970) (lf 1062977070778040516) (lf 3482023)) (node (lf 2214846487) (lf 55530236715013) (lf 62129856929895) (lf 125354526933016)) (node (lf 100616656707747) (lf 5839167571) (lf 16980484317) (lf 16912924726))) (node (node (node (lf 1695903) (lf 126458199326806) (lf 1695903) (lf 1695903)) (lf 132503030833297) (lf 123709890928797) (lf 3424585)) (node (lf 7896026205551422750854) (lf 139100906021037) (lf 1044962122311188646) (lf 3506559)) (node (lf 53328528777233) (lf 44535120453701) (lf 62129856946225) (lf 126454307012636)) (node (lf 128104447385737) (lf 12544200349672429617172) (lf 2089185) (lf 12885450816)))) (node (node (node (node (lf 11074084997) (lf 15033983072) (lf 11074084997) (lf 11074084997)) (lf 97318390292645) (lf 972895731106496662) (lf 3211529)) (node (lf 10403094675) (lf 1499191) (lf 53332690051153) (lf 3178845)) (node (lf 32437673631771) (lf 105015911309487) (lf 7181459499) (lf 14228185172)) (node (lf 87650737709102135901454371) (lf 6241755205) (lf 2056371) (lf 100067101294636))) (node (node (node (lf 1122313) (lf 15435874376) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 123709622509721) (lf 3359011)) (node (lf 86321931657363) (lf 4362412057) (lf 15369789603) (lf 3359079)) (node (lf 121506840682651) (lf 869299194305052832) (lf 139104127639725) (lf 94568200896536)) (node (lf 95119098552483) (lf 1695943) (lf 8523833403) (lf 105565330604086))) (node (node (node (lf 95118293082253) (lf 2064591) (lf 95118293082253) (lf 95118293082253)) (lf 62125695639569) (lf 14698569883) (lf 3375425)) (node (lf 84022336846697872777953286) (lf 9224218816401005428890) (lf 1062977070777794724) (lf 3391859)) (node (lf 12819112095) (lf 125907840311429) (lf 69826572574767) (lf 139648178307096)) (node (lf 127005875314855) (lf 14430150867) (lf 2089087) (lf 13087752250))) (node (node (node (lf 3288473613) (lf 125359358771296) (lf 3288473613) (lf 3288473613)) (lf 8855301943827497320616) (lf 139103053717661) (lf 3195211)) (node (lf 88520954929301) (lf 1564735) (lf 62129454243941) (lf 10470088732)) (node (lf 87045020344130017658339344) (lf 99135754527527676485877768) (lf 13577312604388730732592) (lf 94569274638376)) (node (lf 1044928033423917192) (lf 121510330671253) (lf 2072769) (lf 13893107776))))))
set_option maxRecDepth 524288 in
private def p2327664 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x100c2d282ab05621f624a6c8450e7220c443184fd0a32145c28a8899111e22541b983cb09561aac372867706fe0e041b5835510fa22e4438494788c6043c0ae816102de00fc4a388450e7220c44318899079612ac35586e50cee16dc27e851506fe22541b9836b084221f24a3c5190b6d1a16342838292731e7415c880e923311fc20148ff855a0aac12488fe914b173c4a646b7807e06b40fc468987ae10a41aa83f30d76133231bc58f07e118561aa86888b87075c46d43fd86d6139a1d1c27504ce01ea07fc5c3060221c4452884507fa17fc2fe880f110e03fc21b842d0ebe21f4431873910620ae415885b70f3a1f6428a837312f103fe2e18637111e0c04438883110c6246445288450bf6226428285fd110e0f2c2ff880f07fa0e8c1d6835d069e1ce42cf82b905760ac42db879d0ebe1f6428a80c1112a0dcc00a897903ae257443e82ad06d603fc080837b012a19d449c86150d6e254a452c5c310c61714418830110e222942ce84010bfe111440788bd85761d7a31bc5c310c61714418830110e2229445e85b5128d186e30d86368c4f189c035497d86d625ee25984e292d30ae43ce48a991520a724b3c067045d2586334833892b3152c4ac495d8b92170c2cf81d7055a0aa4074823f065923ae2fe88868dbb0f2c255469381e20ab2340c68107051a3e475896a8d1312cc26643018b860c043af861d8576259a180c97b0b8620c4431873908820dc418088950c2f16d42dcc5c50b86166c27984f70bf62582180c5c312f6110443e83d7088e221c21288450b921fd44b482890b72166c1b585af0dba174c2ff85fb12ba203c44c82b90796140c3ce837b0d1e19cc33a8677111e187430a861709b21a4c3448663038e104420683ef0f76035c250825906020ce236ec5b512f51a3e2d7836b07ae0d54259868f0dba1b7c30e86150ce61a1c34a837b07de127c206497b8b8621142e487f50512218c39c88310b7216dc2ff85fb0bfa13f44078899110e0ae415d82b1079610c43ce875f0fb2145c28a888f112a0dcc1aa84b312f221f41b585af06f61a3c33986ef0db925e62ce897781da107a4bac3550a0a134a180c59f05fe0c0415587d8826302840984973888216da4b8c0bb12df11ac4b549538f7606ec27e895309a214d425988990a2222524b6c4d10b260fca4b5c43112d523be1aa88ee92d70d541fb496985ca259e2ff880e92cb03b4155496385fe0aa24b0c24b0ae125762cd834f06aa25724afc50f09b1041608281f892bb135c447495b83ae0aa24acc067046104c60b1813092af0bdc108822e928b25140e481ff09b2136c1d5802106c922de0c388b692ab03b4156495389fa133426984b3037606dc3da85150efd25462d7855b091615f420686cf129f1bbc349494d85220c4c16d409f813e252e22b812e9293145c0e481fe928f167420085c50b8e0d6c1cb494583920d8426d494381d201ea376c6ed0dde192a4a0c5270b4d09b6136807a8cfb032420246098c1219f41c1493f8ab6122c2f4445d8dd2182a0f5c5230ae2093412382d8833707ac0cd81d282cf059c22e84968bd70f5c207408386fa020c1bd45e98bd6161c2f4493d8b1616442f3493b84960904100468b8dca1a2a495c26f125524e601c80e501d2005403d81d7037e09940fc4931926201ec49bc12506420b6a498c20d126124d62ad8578926723dc2bf467f8cfe0e0a498c31f05b124be30a868907e524b6192832700f524ae0df81f89253083c16f49278b92173444d46138c660e0c3098684924b084c16c49058ab615f218ac3151209248e24585e692230b6c16f815f12212486132807a923f0c8c15542a783b60c7c153491d8b42100a48dc2ff067124662e285c7072d245e17582e50f41237e10081a104051afe46f86be922b0c4c155491383b601ea488c24500f5243e0e081fe921b17fc3cd490b8a8e1362139c27304050b862e682e0921306fc13281d503f9241e0eb82930559241618b807a8d771aec36b868c9207076c18d82ae920308fc47fc15f00f523f613581db040118e630d86388c8b1b5c32248fb84d601ea47cc57f09a623de36888f58dd61ada479c3e1080523c630b86aa91df0f5c1f948ed884a16da475c4ab11ab235434448ad915a1ada474c8e904de09cc40548e98f4609ec3db48e78182045240bc8170029239638f884900f51ae637286b88fbf1f7c387801491c7178c470c8cb0d4d237e37786ce91bb01ac1c186270dd219fa46dc2a9055a05a407a48d98cce1abe35886ae91af11142db48d58dd61aa2469c3df083d234646586ce8d871b9436148cf8a2e1362466c46b02f21292465c6ef0dd9232625d850f09e9231e30e8693081d22f62cd85c50b8e22f2462c3df083922f62e988bd072d230e20788c18de622fe3728696917b0d6c26b48bb87c2169a32ac61b0ca922e61ef841a916f064c03d48b58dba1662338c6710c5b01ac309862c9167017c03d48b1834a079a457c34f07e51a3e1eb85988c33186434748ad8dd61982455c6ef0d7d183e000806b0c161ba4313460d8002183c30648a98ca2229e36b86ba8cd3186c33448a588e211ec1cb48a38dd61a22450c0010706183437186808c9f185c327464d8dd61932167c2f5059e08b2289c51303be08021c9c393002907460e8855d09c9227e1e4846d0955227623384870949) (ReplayFast.packedGroup 6 0xfc41cf83f293c30d141a083f293bf151c2ee430f8b7e123c187430d8b7e0c342af85e493bb14cc34049db8606179a4ecc2bb0e79275e18189b2934b05d423583cb134926ee4dd857c93ab0f2c34749d38ab616a42f149d187b211941f8430f861e179a230c11b090a11824e7c8d10af5273612685709397171429d85dc905b1ffc41640f381e6107a4e4c307061218424e3c8f50ce9271634688a709a1270e2df83031245027604e80f493831f24009800900221b5a4dfc8f70af503ce07989bd892e106a4d2c9a50af926ee35786d8937310cc05a846b07e126de2df8922936b12ec28684d8936716fc4d149b192461f32125c4f309ee092c2b849af816202f445049ad8bc6230420649ab84ae14d41e588f893530d5426849a788ca11a434249a58db21abc25549238b56248a4d1c5a90ab617924d0c6770da5263625984e6930314241aa896c928b19dc37949318912123c46e48b18bfe20c62f9880e905b004c00880090da920a629a89748c6b18a431a48258026004436f4821896209da307c5ff0bfa2012104c209040e183a40fc2570afd206e1db867106dd205e12c857e902712ec408c4db09b20eac1b247f982c6028407b47c385ea017c11447a78b3a100a3b5c291037e075c15682a901d20c7c03d804f04e207e2071c0c101ca038c08882a7009e01ea3a4c31305e20cfc1d180e912ad1cc6107899d00250c5e18c8317092d1cb62e884608e4712f42d342e185220c8c170428d85320a5c1c8428b85160a34306471f8e3e0ec411683ad080d1c7e1d783ab080d1bae2e886eb05b51c66092832105ad09d6148832304cf173416c412b85e2099c13a871481c70a641f180e3025602a238ac31500f6049416b4707852e0b7a37fc59d08091bbe14c82de8dd704b41c84541841a083c32e807a839b08b411485390a82004c00481cc8dd31ffc10880090ffe083c10880110da90f0e17a83c281b316cc06c40158e620052371c7270dc51b8639a86e08dbf1bf436f46d78e161b5a36ac7130da91b9e38f88168d971c8c36546c58e5a1b12358c6ff0d611a9639486a48d431ce4350469b8e0e1a6a341c7190d050e5e38d8396869300f41a44581849a1602372c03b11610dd61df837486e30efc1b84373877e0dca32ec71b0cb90dbe1db836e86db0edc1b6436f86860dba1b6c34306d90e5e38a83968027004c1cb400980120e5a008c011072d005641480148dc7207c00a46e1905a005236fc74900291b5e3e180148dab1fe400a46cb90360052362c82500291ac63b580148d4b208400a46a19062005234dc7a700291a0e40880148cbb204c00a4391872200521a4c34900290d2e1a58014870f0e1c00a4347868e00521a6c34d0029000632e80008c87197432146338cba18ca1c1c6a50705190637186408cdf1b8c337467f8dd219fa305c6e90c1519ae37486a080d71b9c035415b8cd6056a323c66b0c8d19de37286768c4b1bac312467b8d621a6a33cc6b10cf518fe36b86d48c771b5c36246298dae19e20cfc6ef033d166637085988c4b1b7c2cc45218d9614821c1c6830705067e31f819e82b718ec0ad406b8c4a01aa308c62900d5000630880008b0317b429185810ae10dde2168376886b16bc21a442b801225121e1c291126107ae1e181ea81b310ac06c495785220aaa0e8c5b103a1066e0c0898c805f00bc0cd44958a7e255a153c291054d074e01981d281bf00c406f435986820d621e9c3b90929011e017804686df00d41b7436d806a0db2070c03101c10d961a3836480a700dc0294051806e01421dec3bd07a503d601c80f481ef00e407b48b1848622c20f3c03b03cd125e1e0849687d30d2c1f44363868e0d8a1b3c34706cd15be1e1856e8ae30f0c2b84573878615ca263c34d098d126e1e0849a89330f0424c437586920dd21b8c34906e1079601d81e486e70d241b94055806e0152123c2471301027e0a0809e82cf0f040b340d987ae036420742dd85ba01aa22ec00108ba18ba305c60b0001240602581f884bf15e42bf855904be237232dc66b0cb5195e3778656916b024448042778dde22d2134c27704d201ea4cfc20f05b126762e782d893370d3c1f7499981e60aaa1d8c3af076208b24cbc1c503f1265607684208d9b0a4417a86cc93270a44366c5cf04220b6231ec3d9114118ae249849111b90fb61f683ee86ef128c1bb840c82ff01ac0bf86250dce18f216ec6cd0c550b5e16e859f05ad115622a845705b526463f587f509161fa24c7c05f028d263605f80e30225262e03181c5045d0fb62c983ed09a126261eb83f0930f0f0c1df84f892270aac15480e912250c760ed82a886370c7418d807a836706ec0d9879491f700ec01e84f8865709e447d432986520cac03d4985809e02524c1c3d708212606294821892ff072426c4979837e083c1144947841e06aa478c3dd090e1032462c05f03120542336c6e30cd91a5e06b84108c431b8c31044358a060dac1bd840d085f253c339418791e21a5a0b0c41f08420f9424b410f82c20574422810f118a221c0c3875f085e10d443e887107be251a462c425086210b443888c510f9257644a85b10fb1043e087894c92a721f42d987d8929b203c2ff889a821f043c44381871179251e21e841c821f22f44b481810efa042c087815f02ba05840b7803f128e16dc4a6846b10e2)) (q (ReplayFast.packedGroup 6 0x10940ef8987006e299420c82ad055e168c14982ff09ea0d242aa85810bda0934215801f0096006c0fd831b04a2160c2b882810a5208bc1718a67134a1cec534c2bb0ed1299e3aa82bb100926964d281790672198445182bb0ea21d2c4b88756934b202c40387450ff6200428289a494cb00dc0ef8515130e273427b859b0b46130c15682a913ce05a4126804b00f5185e30b85dc94c728dc25149ad8d861bcc363867b0b5610342c785e282eb0dac2d5842d091605d42c68593135929862e485d113d5092612282490355297e1f9859309990006265800107b20fca52ec4670912129252dc3cb094527be25a89ee94b309e4135831b00f603a41574a5781da10ec4694a5581560a72529c4670912128a528c0e9022d057608c815d0229063e0d8860c8307063c0c1807a949f10e42db4a4d87be10e42014a4b840207ec00f805091c3179c47084a4939f273c2f249a193420e02524c9a30ab6273a523c0c70811291628a89729487111451a4a41899a271e4e3837a947f1fe40a54a358a2e16da516c5150b6d288e0c580c70225286e45183ee942f14342db4187830e128a243c48d090e237250ac63b0d19284e06b82ac942315544fc449187ba12442d5855b06d626b21fcc3f913fa169a502c55f0ab223724f9c01d004e07fa456c8ad0671273628a84f8932317b4126832c92fb27cc1c0497b94221aa24a8c43d0b6d1fce281836b0aba28523f6c09901bd1f9e281836b06fd0dde357837707dd1f8e0768977084216942f782aa830f061c20647e189fe16a42ad897a80d701ac3f947dd8b56156c4be470f8bba166c26c470d897e136c26c854506c9129e1e584a880d717fc3ed8a3f0bfa17fc3ed85f30bf61fc403587ef0e1a13f43f084a70e1e0dcc2da87e50a3a03b4509451d8842107c0b085a502da2662253c7e90fea16a43f584a7085a1472386c5f30fea01ac3f785a90bf61fc42ff87db0bfa16dc21287e10a060aec3a184411446147619a85030fd60f2c3fa85a90ab61fa4511836b140a0ccc2c9895081bb0aa415682ff01ae230c2f4406b8fc203742f987f50bf61fc42ff87db0bfa1fac3f2870d0fba1f8c1e5806b084a16d450d85b9142e1fb428282bb0e86110422287e913221f9c2d583d713ea28e44e684f30496155428e8a2d11ba16f423288e2939b17fc3ed85fb0be601ac2da8a1b0b46130415882b90f7a1e0c0ef84f9139a0aa250bc4bb0b6a17cc2fd85ff0fb613dc279824b0a46285c4da84d7088a0d840d083f90e861f7c2d382b7052a1ef250dc70f06e211045094a1789760e2c29d8623936a097650b84d680d717fc50d87da80b301ac311805881bb17cc3fa85fb0fe217fc3ed85fd0fd60c24247825d0d4e1aac4a788cb0cee17a42ad87ef0fc2037450dca450b6d03761e587f5091e1f6c18485e90ab61fbc2aa84250b6a037451a84f50a0a12ec3f640dd884a1fd424787db061217a42ad87ef0aaa286c3f485ab1246163c06e4a1b88821d0c15f82b70f06077c3de40dd82a61c3c3f48371081e13cc06b80dd0b461ef40f1832d055509762f985ff0fb617ec3f885fd1486290412e44a78fd21fac2168a2284bb1fac0b987f5091e16dc52287ef0ab6286c3f083cb09521fac3fa848f061217a437a863f02e6054c253857d08c609743c185170fc210b421887e90fce0f7c45c84030802125c014838906cd291628a82b90f0529062ff87db0bfa1fac0b985f30fea123c2fd8a410fe1290e2ff87db0bfa1fac0b985f30fea123c2fd87f109fa16dc520c42509520f2c3f04a3f85621ef251ec5a3055528ee20c84f693eb0c1c2af825513ea17a251cc46906a2278c51bc8d507dd289e2dd8a26946b1c3c27a84f909760da43f687e106e20dec21c83550fcd28ce1eb840c94630dec2718a2f915619ca337c66f13bb14bc4ee4a2d87a205f413089bb095128ae2ad89a30bd216ec4984a29879612cc2998353126a23dc2664a278b7a2372512c6f10dee1bd447a86790c7e13441c0857d035a00fc12881f894471fd42ad87eb0fd2264449f836b0dee1bd433d863b081a164c2714a218982169a50fc0c9080a008408a4a1d8b7a178a50dc70f06e52866128857c935f119423489ae942f00ac1b24a158d1e15f2509c2bb0e85284645183f08d1f1afc271417589c61b1c361867b0de6103406ac58f13f102d605a817508d61a3a067c0cf000a0352507c46b07ae0fc420688a30d291aee35d83ee941b069c505c1fb03fe023c0284a098b4a100a332c3390afe18fc33248b9887222e213ec24304f9267e14b899e940f0a6409382da84fb069410c426d84fa09b2502c5a906d6122c27184a90d5e1b1a48ac2bb101919c6148891486db19c41b64a038802100c500c02906cd028e05180f68dff1bfc1d487a692870c6c15482ab03c6250a4ffc217035527f61498295068d27ee2f188d191a215e24fcc5ab0916178a4fbc43107ee27441a888dc93eb23442be48e391c6128a4f9c6290d1927c61ed83f2851f0a3c1ed862493df1a0425b860c93db130c0f084f48d0b1cbc41388dc876b0ed41dd8578815b253c20840018a6614bc265868500020f6c05683f293d7217c009800900221b824f4c4850bcd20962e385c50e9e0024412425784ae09743d148258e9e17142e3882493cf0d2c1a685a693cb0ed41dc84a893c70f2423484a2873f) (ReplayFast.packedGroup 6 0xad413585df093a00ec56c80f31526077c1b985ff10be03ba135c2bb04d6116e311880684d703d415a8ab70076073c13584238a0a0f2c21b849d0bbe16a42ad8add0d461b0436388ab114623d433c86cf126a01040798a90808312cc28280b706aa2784518838112da00d41db804084d72adc28282b503be00ec0e782bb079610dc24e85df0fee1c443fe88a50b52156c56c86a301e61b043638801114623d433c80b706aa18541c0896d008301040d8800081df03e415a851701f62b642ff80f50ab616a4293826b039e03bc2c6858f0b7e139403586c102c6228c4dc877a81df0ad455b8ad901f2145c07d826b03ae073c2ff80f50ab616a429383cb093a177c21180ef0dc201b414a8acd07ce121424b85e308b61bd42d3863b09621392211c1c914022b542d185a505461364211852d090a27ea135c5170bfe1a4c1a486e104d625221a4c95b03820cec0fd426b8856012c2d18ad481f723f40ed826b15ae007c0fd40f595a62b6429382bb156e0ad42ba85df09c214540ef898714d6204c2db80a501ea13dc532893b14d903d62aa803d08320ab41578293052209341a480fb01ea012c18d40fb949e102c1e5843701f22ad4400832d01f601b43698a1914952b6615a857501f22b7c5388ad895bf0aec55b8adf10060d0c4524ae38bfe21ea570c535149a23dc49a4adf8bfe224c56ec5ff15b70d0c43d4ad98a2a077c486c4f709f2168c05288db957e236a293cab70a0a149c55a86238bfe2232293c2bd01f22b641fcc90d13b1092e25d84f304960e2c291862286e312ec224837109e6092c293852309ae0d841fc4ad9956e140c27e82b50aea204c56c81df097629ca56ccab70a062b4a56bc06f00a223f2409c81303be2b4a56ac31b133201ea409c81315a722942ff88929027293c25d8a6b08560294533881295a30a440ed831f05512aee0108202956f2aec52fc5ff108529360dd85351515289619d82ae940309e4025820281e7293c1ef84390a2e14541b988b901e60e24228866f949a280420042b581f218442ff82b486df12cc37a8a250c762ada1a1c5030ab605d207dc3550796141433b868b0d720e041bd80fb06860edc1b78a5f13a219ba4c6c5011319170e00785c2959f16a44524acd87ce03c42114acb8a0212cc4d44a6b94d616da1e6c3cd09510ff628084b307f92b061a9835711412a26156816905511bf656086fc95072a0c3a746118c222a2215ac75d056a1f5a290c557041614824bec355079625f44b5466582f60f2c33248a98a6a06ec4548a8a959300e401d82ae958b14141aa868b0d722b1452f4ac780b6051a562c29b12e91a3e347857895132a243a048b1916217cc3ae447388fa11cc0044ac3880a100c1d483669583002c001800d15012afe01c803b05592af60fd8a6f05012aee15d87fa916317e42ef82bb11612ae60fd801f040115b627c84f7014a15b427845c38526170a4c8c27100960714101495b8526256a35fc6bf0af503d6150833b0401028605080f4914b0aec404471583be13d415482ad02d226420b1c29106260bcc15582a903b6075c54f826f04f201ec38a8163114a086255bc1cf0d452ad615d8806956716a418385630bc92ac60e4820292f705e4235897a955f0c2c4db4aad912e17cc44c4aab90de17ec4364aa9900609643d740dd87ae0372553ca9d04b222c6458880c953b1ee42f987ba81bb16bc2458a9d0ab6073c06e4aa5900209643d64aa3901209643da4aa1900e09643d94a9f85e6060c19f4a9d8ab616ac35180d50d86035c37982ab05fe24fa54dca971533180c2ff8896952f202c2fd880c952b200c30188789427284c07e4a9390022a462ff886e8c1f183c4424a8f848a086201bc03700760802546c2bb10012a2e25984ff099d2a26158874492f725ec2524a879002180c4364a858576202a077c03b10be0ad43eb81d703b61b8414a831b01dd2a0e15d87fe8c230aec3084a8185761b52077c0ef00f5184630887be81ab122c2ad86a30d8e1b0c33d86f301aa103a351c4b309fe1392308c2b50e8903be07782aa87eb0d141a083f487a70ee4305860d0d460f4c18182c1067208d403f861081eb058c07a4703921a1c0a476c053022d1c0e21287030f0227640768a7711da2a0c1568a8114fe1f8a541c0ed084a1694149829512ee10741a48a1f0f1e10c43c984ad003b044c00e811695031e044ec80ed0e061e341568a7f0a3a17f43cd4a7f89de0dca4ecca7d13b21e1253ec2b914f70af43a2478194f61e14158878094f70ae453cc2b30f7d29de3c482b90ff529d6149834894df07ec04781fe91f700f4156841906e116060ef85150b0229bc47d82a9055e168c01c837109ed02ce05d80b30ea123ee28a88fb03be09342788a7389ee29c601e837089e3077c28a84f114da29942c1820091f7077c28a89cd11f60dc2537c58103be002c5378371139929be0ef8295055a039405289158c0617ec48a875c92830bb440640a5852a0aa412685ed055a029453689410ae116060ef85810d270a5434945818a2a16dc53581df0b0207fc100893b0b06077c53684f708320ab4157829305220cec1a48991038a01b41404a6d8b46130415485ed0ae129ae0ef8515139a13d420c85a30559299e25d81c903820d2427b49a586aa14142be86d1114623d44b645818a2a16dc21e84410872))) (q (q (ReplayFast.packedGroup 6 0x1bfe107800d000e0a3417a8297037e25e43e180670026131438382490dfd0ef6107800d000e0a3417a83bd037e25e43e1806700a2004c48487070dff059403d43bd8a86083c0068007051a0bd41de82750e320c4c18f807b00be073430345d1900a202c3fd880f068620222a1c00d000e0a3417a85c908fe177429cc54b0a7e004a1dec00700aa083c00685390c220bd419e831500be025411683a7077914e6107800d000e0a3417a86030bea07340338013098a1c1c2e7853902ca14ac126832e839b08b42a181cc8a93152400944dd8f261e243c885d10f2d0eb64d887ce86b708fc095832e8283083c0068007051a0bd414b86ff0282070c25f8249075a0d6c009853d0e0e08bc0b288b2875b12fc0e1840109ba11f429e801282831bfc107800d000e0a3417a8ac3075a100423e81410e0e004a1d6c20f05ea0a5c006800706ce0eac1d483ad12ce08b40d188b5029a0b442d346ff841e0034003828d05ea267c22d82d70dfe11f40338125018e10041d58967045a06fc1d189d88ed71dac283850b10791dae445850910811cc62208a708ba31e641a1879c851b0bd409485d1051a24a2133c31904cd1cb61aa81b48e0f173c3834729841a08a2386c12905b51496292899c8dfb016c0a846eb911e0c143e845138a2615d42888a8703c2068c27b82930dd61d4415680ed14e11bae15f878e8a2714444f685830aea2a1c2b281e10526144c54488e5009e0aec3a8424595120aa40d5824506591ade14b84c3037e251a239c40308e62b0a342c2f505b518d62a1853913d518ae094872c81bb109c06e4553800e18d20dac1b50c55121e218848681c7002c071454d801a1daa1dac51514d5033e00580ce86f313141bc42838a9a0e2c2a9427f84fe01bc141425f876a097a1fac3f513ed03562d780d48c6b068c506462b8a1626aa135c5af04d50d061a08ac0890f14144be43bb877628121dcc3b9090d186e2d787f28c2b10c451c45c7877218aa2e1c3b91261149e003870c892316f4248450f90b21a1222dc2970e61116655f88fe821f023408744378a1e299a1fcc00d0b850ede27f87dc819f1744067404184e201021d9c5010c290de614b89fe86eb00d440d4373807629fa1b6c5cf14c100f601e8374869b00f41b943498c5a269a15aca1507e509ae214836b07ae12cc280835509a21ad435e894f0cf21864208837d07e6035c01f80ab0229088624f83ee843f01344a48203047a079a10cca1b0ce904b610882de821f043c0ca40fd8796140c1bd40f586ae06f426840f388860d92077c83d068621d202ec4b30a02133a00fc05d000a00ac00f8221043e088c16d8095076604fc09740e182da116424b40cf825a0a640078005072a1bac54782de816b0c4c14882a8808723442f44041838a2402019c55b09fe293457086b50d720f4445586d30fc20db429a82530af5000615e800101f20fe2000c0f5019e2adc15a849d0bbe03bc10c800115ba00cc21c80f300721c6c01e807302c100ce15d8a9300660d0c281855b0b520f2c21b829f016e02d44f08623096628a41aa804112d60dbc1f98a31126a15f42c783db076e14bc11b85e3134e24c424784a10c66010c07083810c6a03f205ac5030ab60f2c21b868d0c52229c31f857d04a2188c25983550691000610c80ef00662adc1a185030ab616a406782bb079610dc15a849d0bbe03e437e87f70ffa2ad440184b315c220343d180f3100202dc1aa80b506de29a417e800104a2010449a852d04d61a3431488a706930e0435b84d084d70d544b583f308c6163c2ee89a30b3e258a020c6d10da6228c47a867700822b12000c0b70afa269436886d3037a06c445180011589086655b85030ab6033c15d83cb056a145c56c8a4f0d2600dc1358801016e0d24128857d04320bfc4ad82a91502168c215434983f62ae40e08a808433140c2ad85a9086e1b3c36d86d11156232c30d88a30bca17a44d9858d0b1e01ac27183f107e60a441bc84a1142500de01c80370e2503be55b80cf056a03bc10c851715b21a4c1a4826b007200de512803686930ad40678ab701de086456c86930a2e293c28182bb079610dc24e85750bbe181c40080b710262a040e0870c84d7145c2ff834904d6168c1a682a908470cec55c426b8a2e10ac3704219857608642ad85a900721c4c39482af0ce21a8c17f806b0d861bcc4d9421988b60d0c281855b0b520aec1e58437093a177c21186a310061b0436380f311ea19e440080410c2903be55b85030ab616a406783cb056a1a1c34688ab119618fc35184e909ca24d42be83690962163429682510bc6179424282ff12b60aa415785a5052a00e456c841b01de1a942da8ab881df145c215834709ad033e55b83cb056a073c01d81df03ae0dcc07a85a90ab6140c135851715b203bc06786870d1a22ac465863f09ca24d4258858d0a5a178c4bf8485159a2a02067c2bb01de203407c8a83056a09ac2ef849d156e00ec56c80f3152602dc28b80f50a06077c1b981d703b6073c1e584370a4e204c540829501e22b341f382ab090a059c0b68497095202a403d832d072a171c228816f019e0be416f814d00be0862409c55b0b52072440984e511561b3c49a857d0a5a094455d84de902712c42c988af09b5149e2ad85a90d4e1ab4455863f09ca24d425885930a5a22bc26b40ef8576) (ReplayFast.packedGroup 6 0x1b6c36886d9129e191c47a86af081e087426984a702ae0d5c0be80588427156c10987b104d309640b142138ab609a40b182130f5d09a619882591552084e1a187a881df2224077887e834b024c17c85c9052e004c094847505be17740d2821304cf03442a740f380c2172414b81a7012603cc2f9888f097e070428b84d90a8a14ec00988bb0a4d069e2f9886281e7018404e80f3030717cc44a40f380c203cc158818281e7075c07941838be61f62079c4ff052e0aa419187bb04b2293429a86b90da621142fe857f0796221a030c09d052e217c44980930f72060c179880d04ce223403080f3034e0ac415487d684cf217c04981830aea12fc0e0851709b2136c1d5855105e620340e0837903ae07ae15887d682c714d40b1418390be024c3dc809d112620ac3998297001a0184258859b097e06a4262888d05b20b7c52684ff05fe04a435a80131156232c1cc80f3101a099c189831511361f5c03e86050ab6268c2f481d1110a16ec2e140f38a6a096415887d70646226c2ad816280c303cc030880c81e70274449885f01261ee414b833105621f5c0eb82a90646203412c82690aea001c44d855b02c622340e08517146a136426d8607075603ca0b1ca4d09fe26fa068c1c10a2e2af2030c85f01261ee4134809d112620ac42e87330aea003417981630fae16c430285f9110a226c2ad828d03d6094412d8253056e0bfc18a833d00c203440c18a2b0bca1b3c1e4858d11562b84272888d039e070428b8a6e81a31bd431f89350796210a030c007001e0db41688061029a051c23e83a5130a034215bc2f3052e003454f81d504260b6412785cf0add0a36281884283d7156c3dc826910be0a5c2ba800d0af61b4447a8a4d111a070428b84db09b218141d58551110a0e54292831705fe0c5403e81ea84d314b429a888d0483070446741eb8ab616c4415885d0e66001c2bd89cf0d9e1b442c688ab119623d427181d1127e28ac526836910f60e6444688b90382145c1b284da83070bcc42f80930f720a5c006825104b618144428183124a2a7a0c1c82b10ba1ccc17f8319113624d405ac3c9145502762ba80b50986076428a84f709ea261c14b800f0306172417c85b70b4e1cc420a85f311b607ac04e422d949e29c2113ca8915a201ea0e6c43d14e1060e2ba80b5052e060a0d0c0011135060e0ec84c30a2a13dc40685b70e6223ec3ae82b70fad05064ba85050d721b4c1e58578816b130c0ec851509ee13d414b85f90b6e1cc405a84150b4e173c11381a300de292a05ac4c303b229ca04ec4c3052e16742ee84530902004c10b87070a5615a416c8125065d024e0a0820f001a001c14682f501260734117822d037e09a404e87190b921f5c159879a81270bd40068007051a083c0a081830a72024c4bc82290f36068412080b506b70acc3eb4241801a001c14681830a720bd40a0809312f20afa049c00705ea0034146820f0282060c29c8297025609043cd8093024a0b5c16f88b506da0ebc0a6418385ea00341078141045e08b40df812b03060afe3cd824185722032113c5cf0b9a15c20d1c2410ae1060e107800d02820bd4116812b045e06fc0d181a100aa001c1468297001e172416c82df047e059411381830f0a17cc19785a707d2255453d4227841e050417a822d001a04ac11781bf052e172416c823f05be05940d181a100aa001c146800f0f3217cc19785a707d2255415e875a83070bd42e485dd05ea083c0068141045a04ac2e4822f037e0a5c16c823f05be059412881a3034206b402a8007051a060c00784790902004c29585550bda0cbc2d383e912aa089c3ab82bf0f29089e53e873d0f121e3c3c98431079602dc4d241cd8a7218d20e1c45d0fd905060068007051a0bd4033822708b502860ec86b6812700344bc82711241015610782f5052e003402a8443028216842ce82d905be089c0b28093037e25e4138824900f5024e17a800d000e0a34107829700aa110c0a0859d05b2089c0c1809d0b4211dc20385f7012602820c1c1c3030608ba049c297041e0b6416f8165001a126c0e688b5047e12bc049807a839b083c14b822d045206843ce40a188860e9a02ac4070a860a5c107800d000e0a3417a8055018e11140a085a10b3a0b6416f822702ca027405081cd045a08a40c181a106b61fe426a892d0312044a26ac4450f3a0e9e28d85b686b709d41898606839b059445a823f00f6023c08c40a1844e083c17a800d12f21534138892d06b5027614b820f05ea0b6416f8165044e0034003828d04d21bfc0e6405585ea0034003828d00aa116c4cf8297080e083c16b80a10b3a049404e82ab0c2102761d1871f027a0cfa02ac055001a089c45a83a702ca09a4107812b0a860bd404e82750c0d101e1ef843902810ef62ba876b0a0a1e521d3c20f001a001c14682f5029a1c1c23e8012830714f42a4409d841e003402a812b0c2101561138297041e0034003828d05ea0ef437f8055045a08a40e684d50342068c28d8523002611f41d587c3074e01bc0368095030602743ce83230c21027614b859d0b9a0504203832f0872027415647c3862a24b43ce82d1029a057c0cb479d8b4e07ac3ce45238b9e148c2d3879d89f60f7c5384227841e0034003828d05ea0a5c033805f00260c5449684c50e0e173c0b283c3065e092412682270a55)) (q (ReplayFast.packedGroup 6 0x105422ec44108b703b41a683a6882b10542d485ab10ed11663af85a90eb11156398824a82c7285c2228162839b073417682e50ecd114e17287de887b11d424089c0886f168c0ef84f71572106a219c5cb0e4510ae0ed807a88470be416d441b852a29d2065c47d01951066148891e882f0b943c14415882a225201bc0f9116200dc30e889a882b16bc43e4407879223ac44d43c98be617dc44243c390e217cc4374301912616c43eb422790f616bc44940ff860203fc2ea87a710e1016602c822687830164239432b80b20caa049c0590125015602c8054877f016452c43b380b22b521d8c0590c2d0e9e02c851c874701644a1426d80b209b2004c0590011004602c801081c70164071439b80b20e8a1c9c0590a9904ae02c812a80270164009438f80b21d2218dc05906350e3602c88b486530164194438580b224b21bcc05912250dc602c85b886df016422c416180b205821aec059116d0cfe02c8910867b01641e1431580b20c5203dc05900f50c6603382290762009c0a842bd8fae16cc43d423380d60b9440640cb81960d74204422d92821dea10bc05908aa0044004839713cd07363b482e900d503ee2008029080500de2d680370fae08cc01bc5a9006e224c2d480370bfe229201bc217057a16ac07c8037087a07343c8851503be18044864037845a0cf40ef85150632085c2ef80f9067e0ed415d8037122a077c349860701f629b42b884f70286106414982af08460e4a19fc3eb042e03e4224422d867a077c28a8319042e03e4116833f08720ed4349886d0b0607ec55c85130dcd0cfe07c821706320cf411685ab05762a52116c1df0a2a15d4116886e867b0c6415e879a86330c6415d8a9a863317fc15d800110090c460ef8693076a14541488ad109e2050a133c4bb086e10ac505422d887208b4486423381f217fc3084217842e08cc3028ace846716a410b80f90466245444842338b52085c0008880842f085c15e80f9145a1e6430189d8842f03e451682170c0a276210bca2d057a00043c941ab8a2a14343ca41a78a2a1e220b1c4bb0a1a285c527822d06e200ec27b414394760ab2097c507099d022e045815081e712941cd84a880f317242ee407785220ab2038c5191121016602c81a70b5216b410b885680b3217c02c85fd10a1018628a88d680b3099c030885703560162030c0610466069a030c1a700c2099c3ff85df10be03cc1df838d00f201dc1e08385109a22e4424831102c611041978a350b6e108420d88350bfa214c1b184fd0a2a039c2d2859d10a20d5442b83cb0862156c1b789d70fca0c5c29685350f560bdc4cf82db0bba1974097814300e20714026802c862f0ecc47b85788623099c54142b785ee08c2133c5ff10bd096e47a8a4c834f069c42f424986d603f2120c441146908ce15b806081e703cc3c6421783561f22107c36b081907062ba8606835703cc3c681df0a2a261a0d2c18b067d067e1ea840e81e703cc42f4163877e0f04220899481e717fc15c87fe816b15fc56286d2813f12dc0cf40718e3601dc03880c5017e027c2a082de813b05f4316405980b21f22030c85b0bf6217a02cc2b10ffd00ce04e806101e600cc2ff87fe806717fc418800d0bfe1fdc3fe871101261e8c40485fd100a0a5c2ba855b0066075c568822712b6034403e82ff100e13fc526816315c21ad412980b4806717fc404855b0b920be42fe88050fee1ff438880930f4615d43df81ab081601640d28399090217742a2880709fe29340b18ae10d6a096c12983cb119600cc1888a2a80b320242ad85df0fee1ff438882f90b920a5c2ba84c5042e1c1c16c812505fe0164197852b04660924296853b035a201c54584ff02c61ad4570825b016b232c05a41ab8bfe177c2fe857502f7174440140f380c20274079800f8bbe0cc42e482f90bfa0a5c2ba800f0bba118c23f848108ea06a40bd81a5098a085c295805905b105ee14b838f10ae214442488530356075c0bd41a9897e09020bdc0dd109a25543a7883502f610cc05b89d4801f17f400788570bfa21441c6838f070a0cc40d481ab856227020d4c575070a0e3c0d483bf00f20f0414b800703ae070410781ab0b42099c42682b7868620d2133c41b12aa16d450541c183ae099a0d4c1c1037e153a02cc24d0ae5003e14b85c905f215d419881a9034a085c16c82ff098a169c1ca8093001e14b429d805907d20c5c15b82b10fa10c5e19881d7055a255420b82b70b6e13f43d98aa110fe20f43ab82eb0cc901662ba83310352069429d82970b9213142d3852d01260f7c198805901de084c3da8aa3110220fc0dd83c90a0a0d4c47c41a98126177c17c85c9052e0e6424085fd0bba14b42a283ab00b2169c0d482d905be059c18b84010b6a11142a9431785fe0cc41a682b70f662a84444887f107a03bc17585030cca106c220875680b30a5c09983d50bbe0cc402c83df056e1ecc550888910fe20f4175855b0b52140c2bd86cf11560c5c52486650b1a1d5c15884e50fa2073c4aa431785fe256c37542b786620adc27f855b062e096455287a907661ae436987b1079624d218bc4ff0af61b4447a81630f5a0b461d987a8856f1ed4551886b110220fc0dd8975051b14141e5893280b30cc4077821310aa1cac3da8aa3110221dc41f82eb037616ac2458505079610b42bf89f50d9e) (ReplayFast.packedGroup 6 0x16e44078805101211042e2c8030ff60d0c54d45b989a6055c15c84410bf613722d9c42505da1ddc22087710b6314341a185ad8bf61de22d5c44510c900d60c08146806300c401a841284870c7c157824305b1162e0058127131e01ea2c4c47502950f3623580bb1311022e14880770af62afc02c8103011505de0bb83cc896f122c51944b586aa23d445181b709a20fb44c084b5096e26ba1f6c35511ea228c1f6896a8b0f122c1eb877b108622340bc846b06aa28dc2524583891626dc46085ea8a3b122c4e186f70cf617ac4374157849a055a27cc68b0d561b720d1c4f709f213040d1424d83be1cc428a824c82af11040ab8445084a14744078803100a20043fd85718ed2122c1eb80bb08d60fc434586ab14b62a5a28ec9690ae21472294c87b0a5221ba2b8c425088a0ae41de452986ee1dea286c83906ee1db2285c87506ee1dd21dec7910f1e1d841bbc48b0add055e222873102ae0ddc3c2880510021fec40682fd0bf61e8c405824b0e5a201a1bbc9690a3a0ae40d9c7910f121e3c3cd82fd05f217ec3bf806b0f32092c0d989c30f2a1bc447a882882af24e40ab83498f260ae44024157888a1cc41a488030f0a055c406425f87ae1bc437b88a30cf60dda0abc80107ae122c3fd87110fee10942fd880b0796142c30a824b100e06dc1aa8a6308c611941d8852d028225d42af86b50d7a1ae44a786af0da617ac253815704bd092e286824a86931114398842505721e6c0aac7910f1e0f5c24587890e021e1c3c585fb0f320f2c1de89f50a5201ac2df828905ca0c0c4e186f90de21bdc32d86250d5e0b04161851f094e128c0aa817d069114a63c8848b079627d43c783d70c2a1c043c3878b0522172455f8937067a1dfc2b882eb04b20bfc18f807b00fa14a419c81730c5a289c49186f70dea1abc31f84a30afa15644d343bd89fa092c1de45298916197c33388cb0d5e248c2f484a70b7616f42af85288af7041c2b2452982e6237219ec5c90522024c19e857b017e14a22bdc05f0312024c2e488c5028e11d4240812707d2279c2a980088af302fc06286e08ae702fc06286ca8ae317241488a0708460aa416c812904fa0fa42a9456f87ae11da2b6c35f005915a60a8802d09020d8a2b2c18906dd03c61f380f10152059c56645538b8a2882288c03f022111de05d897a88e7152c118445d8f720bec3bd44598012004c2a9445588c6266a20ac1df055d0d861b0867c8603077c1df416383be0efc10041438322061403d4037828600dc30285f902c6116420a845d0a21058e01b81430bf217fc0b1830108a9058e0a185ff0c06225c23981630bf217fc302847689eb10140108ac289df03b433844778b6e145427e803711361e6c3ae888d110a210c2d681b707961f5c25f80ed10de0e9c277843106aa0da44e344738bf217fc22ac89b0b5621ea0b1c0370bf217fc3018605142e058c180c4410eb9058e50b850d09ea11dc0b18454844f071c4854143844e050c23985f30601154e00886de8a9f044c08c80eb009e01ea2a6c18900f511ce2398515044e050c01b854d0be625cc3ae454d8be60af22a4c47f148d126e2e682f5093514a606289e6844f050c23982271162110411a8526844f14a42f982268a872afc19483788a83075c48745398392016c01645299162077c28a85f5145a1cc42b6452788821f8a291c06f0329147615c879288e7050c23985f31019146e28d8427086220e228dc865085a20da289c0c500920462239c1430be6134a0a1c1430a2213d401b8473088228b43c0451192ba16a42d687d289eb254c2d685ab0f9911ce3af85ad0e81050e0a1847289e3013400e8115071a009c0fc4143806e050c3a2880f0b5216ac4048a451005050e0a184f109ea12b62238a2d01da16dc1a6897708421694256895503ea045a27ac447145a1052278c143006e116423b851512a1050e01b84f502861104133c0ed074e08d62db822f8a2a0d320a1c03709ea1d7c22c851503be0ed43498511062201ac1728303045e15942c184f1086e050a117c03708b213d42888515062201ac0ef869304ce1d5c3a58425149e1d441da85550b021d7c3aa86fb0e8e181c3ad8235035a06ec0fd8a0b0e7e068c03182fd0a7e14a41174235879614141aa85890b0e162c0a084d10a6614bc35a86bd0d72195c46586790da60b042f483810afa08d4040c0810b85144601b8a2d08b113d620a851503be11dc5168731049b13dc27c85a3055a0aa4072824d09e113be2c48509135111ce239880d08e6134e15c879a897f03b425f8a4e88e717f423944778ebe16ac3a94473806e11cc49c84770c0e14444ec89730b5615d454a82b90f2111de23b84d30b5224e2269c79705722022262c80905da0bac17287770f6a01ac0c485c9067911de23b85fb13b2131422080ed0b6e0e9c27e836909de255415780770b4a106c20e8a1f02ce05b4196849700de114400e8195018a045400d814f05fa134c26ac7851526183c54d87fb100e1cb43d144d3818a045400d814f05fa162453b82b90f261e643c787950efe1c0c1e583550a6a2902262c4c50b5624e2262c7910572200a25fc3df14ae287c277841b12a903fe1718739101e03fc17682eb05ca1df43dd87f5095f031c23f849b918a0cf223cc291157e0cf223bc5fb006e11cc50b850d02c611544ec447388b2)))) (q (q (q (ReplayFast.packedGroup 6 0xf2c2ad89bb0db9005e220877102f2111421285170a320d44229400f8062041c07480e50072035c22284410b72055c212801710d620fc43b83d71126122c207894f117e1a9c37989c300d62b4417c807b0bf6224452d800f08c61bf436240178062042407480e50072035c22285b902ae10940ce848b002e20dc1a1836b10da104c28c826d0d32237c10082030c761b9c0e781c907fa21a200bc48b0212041c07480e50072035c220842507ae17ac34a8699129e22fc451863b0d4e1bcc4e1806b05222b4403d807d0116256c15481cf030e08fc0ff871710661a0c42189c9002e016c17c85fb0cda0544420846301ba278c1ac83ee83ff0f5c1a183fd03fd08fe49f823f07fa21042fd8842847f0f5c0ffc1ff112e005407782f900b614e422a815083ff09b410185fb0dc20724446418789fa145c28c80ef09660374273836b1081022e0748039084a035c24585eb117e1bcc4e1806b15a201ec03e869d0cd20f5c08482ff054a248c49f85e90b7616f42b185b5040209441368271112e21043db82f906d60bac045833908c605cc0c383c50a1d067608480e901ca00e422084250b6a03444ad86cb033a0a8c0ff8221838a08820cec01710721c8442581e901f20aa41bc81cf00fa264402d8221040600b4128826d033a0d3c43c89c90a060f2c2ad86210afa011c4d0422183920b742fd887a833b094413688790a060f2c0b2c55b0afa1b3c45588cb09ca16344d140d180720a94100823f04da01ec13882dd01a2252436540318882055c01885c51011047e05d8a0e813704443328565030218742154031888a11042dc8157084a00c414a82ab05fe088404d886b10ee12943bb409b84420a5415582ff055a002c2228441084a026c08f811102de059208fc2ff03b60a7c07c804f00f60b241908837108e1c7440a876f023e01aa04dc44104420a5415582ff00161dc40bc809b022205961b7838d00fa067204dc441052a0aac17f82ad03b6002c0028445007e013c0f681f500f60c840b2806b015216fc14485a107aa204404d419d888a1104212819d0406145c28c845306a20ddc1cec837068621b21bbc48b01ba185c3bc4351888210942d588390ee221e41a2c46b09f225c20cec445088210940d6819d059220dc1a18aaa8593122c30b85b10a5108b6176822d0b661dba0cec4250b561c8440c88390ee2067430b80bb08d60b241fb83f106a2165c2c7829d0dda170a164c6870d221a2c46586550c721aac14e813b095616441ce85c284430a5415582ff055a076c04b800b000a11142208425053e03e4332813500f604440a98321024600fc0f681f500d602a42df85a107aa2044110882310aa21ac41f887705120b942c1848b1386037c37c86f104be18cc32d8625134e147c160422180d6110414485bf084a026c24589c30de21bdc312867b096610341b5883c813710942d5883910ea12cc28083550c4a09dc33a86f10d0e0e0411085e6806316e448384450882055c212809b035e013401882a790d621dc1bb8776835f1b2c37383770d6100c604d85b9120e11142208425053e0444164806b0606131c15782ab03b6168c14284b700d60c0c2df816f088a110421280f9002e119c1138453096606bc24589c30de21bdc312867b0d5e0d141eb803113ca20dc08f876e835f1094220844508a612cc03582e50b7e16ac3908819107206bc3b88489091e02ec23582a712e206c434386910cae09dc334863907b60f4c09d42278a2e136410180910b0a181c1138280898f057c291832c859316e4088809b120e11142208157084a0a4455f82ab06de0bfc1c68089059212de36586e70d621296245861685930bfc2228441084a119c01682030a2e14641b1845307120e2c1d583e9098e169c2e482c904620b74109858710d9119e2228441084a06b40e481c5054e114c1098aab0916161c30b85ac88a7142c43442a7888216ac41c877110ea14041aa8971096627120cec2ed0ee1026e2dc8907088a11040ab8425046e01ac2df8303054e114c395882310aa21ac43b86c505120f5c2c1848b1386005c2f686f90de211a4232865b0c4a0b0c160851f033a026c45044538b7208dc0358907088a11042128453009a1b2c373868313860dac37b867b096d114e2dc8665022215ec0c0842b0b6a18721c1c343002903be077888a85bb21d41098878854f114c48b8003009a056c13281c504c7076c0fc42378cca0a44153895706422afc03d41b9818a06e209ac665026906e605f86e2835f06bc3f485f70d4d06be43288cd0ee1056e02680c50cca044409ac18100f504761b5848b082622fc379811c823f0bb40bc848b06d616fc18189c30512238437c86f70dea11b423386690cb619ec357863b06720b0c209840d02ee047c04d859301be18bc318867f05ba158411b84ea823b05e4245834306d6104c34e894f0d4e29740bb84a501e604741848666823b195433482ed0bce24f42f483390b76158c1c188dd0d0219240ad811d04c604d414e81af03721832333c30711ba289c2b089f88ccb013c0c481108bef232c2fb454d8302153232ec1ad03fd18d637884b30c4910ae564842b055d187614882a1065a08fc10045c38bca2acc2b085c28c2f11ac0bc88e10b1e11da2fbc5bf13b517b63f786c5009a16fc181811102de23822e5c4b306aa1aec26845b982ae) (ReplayFast.packedGroup 6 0x78427686d500f6169c064807d00920f5408c840f02de253c35380f2813f0a242df83cb036e1c443fb87fd08c611c423d85d514b6238c41686a70d661aac2aa855f0ab2130432b88cb0caa19dc29584fb061e0a7410281cf015e02e4162809f0c1604841a081b90c4d048e3fd880708fe15241a781b50f4606cc091413981be200c2db87fb085a285c40381b7091613f454d81810ed206ac2eb81b30f460bbc09c41b38a9614fc41683e1140506ae3b485c9052206dc0d9813905ee06ac2ee413987961e8c12b85350afe1b6c36c86470d5e087452d8139094d06ce3b485c905220b8c17785dd0f4606ae238847b105a1ba44c9855305be0c841f1894a833f01a40cf41a7800a16dc27e806915361e1438887f70ffa03e440081a70fb6067c50b88070ff60d5421883cb096a08b433a86a90de2200c1c0830f061a122c02284a7094611ac0bf419f800a067a0d3c069100200142db84fd15361c4c3c287110fee1ff40cf8a17100e1fec26a8355086212d41e582f70d5208b4401833d09161da423584a2833f17ec0aac45b02f501a6269815511ae13f41f580050bf6037c15c878b0e021e443cc848b0366069c21683cb13ea067c03584170b7e0c0c14489b70df21bdc32d86af0586129c52d811b089a05bc0b9817d02f2118c31387610cd6031c2a4814b08de04640a482fd073200840438068833f001406f87910916235c27e85fb0f32069c1e589f5085a06ac38087870f160a442e481810ec205e417684a70d4e1acc354894f119619a447a80db05fe0aa415584ed01ae067c2d340db8bd2179c19c85590b1a163c2de857704c2103c26684cf06a606c446e80db068106ce0aa85fb0572001406f84dc83030be41488abf0b92285c2fd80c708fe152449b8403123a01e40c083e107561e741b382a50a4a0022091c0c70245037e25f80de82ab134c00285b70bf60ae43c78799044e06ac0d3835508620f2c1168a71077a06cc0aa422d89fa03b4110836906e60dec15782ad00ee19cc17f85a500d6232c20e85bf13d1089e2fd845b09b9088607683a683ff1ebc3d483430f6d06e60228380833b117c1f44035824a00d2079c0f3113a23720c0c291022a044c121808d00f5055e0768115022602341b7412388fe0bf43d385dc81bf03b41a688d280ff169420d8976800b055c2dc8005110e2254220887d101e21142228871084a037c3be807f0206031405f89070d4101fe422836b088a21c4212807f01ae04244c186950d3223d4314863b021a048c44784b30a020d541fe84d1039e1972091c0e901ca1ce42a086a10392252410182a5054609b41bc88990a72047e1a780fc821b145c28c888f11320d5407e40df87ae05e405d846b07e21a2c35586dd1132026e2fd889a80ff241c422836b088a21c439c84250cca01fc01f804d0d420a5415681cf03b607b40fa807b024602a42d08811111e14041aa83fd145e0df203fc665120e111443888450e721094088809b0aca04d40c084fd0a2e146414a81db0856223c44c86a1071a12cc1aa83cb03f229040e285350f75003e0df81f904ca09c403d40058b72003c0ab8881100a01fc483844110e6111443383d710760dac40e884f084a0a7c07c8005015604340dc808b110a17ec44185030ab6124409d887f023e037c069411f93e6009c01481cf0406137c27482510a5a1afa002c445001e219c2dc81571102201403f8907088221cc1eb883b06d61c9c40e884f084a0a7c07c80050ee602ec04588850bf6220c281855b092204ec43f811f0dc6037e04b8295055a0aac0e782ff09d21b0436386c3135a228c33d86f309260e7c4c185e501be16ec309411f809a047c088413b87ae0d5415a83b6823f25240e481db0406089c1c68a3c81170f5c28b801710fe1b041aa892e80ff1104439883b06d6111443387270e4a207421280d701ca03a408489830d3222fc31d863f0de6005c03f825104da220c281855b09c615f42c684b9079e0f1c55985c713a501fe46f820104061b8c0e781c907fa21fa00bc5170a3221fc1db8882800b11140078867088221cc1eb883b0e4e055c44085b90cca01fc00282950af60ab41558111039e076c0fa81ed00f60c8409187eb015216fc14485a1102221fc259801707f901fe2dc8907088a003c433844110e60f5c41d815711021b8c11b804d0fd6026c2df82890a2e146443f888309660edc00bc63b0b31003e22284410b72055c212800f0206241c00b880910061fec400848b00620dac08f8768802f11142208425002e21ac43b83d7091611dc3bb80c5017e1b1200bc4450882109400b8031011620dc1a1818710d900c606280bf0d060d0c00a85fb0af1005e0558445088210942d5884b0e42206441c8573045a1dc40bc846b0a5217ec43c85030796156c36e86a70d661ab446586390c7e04ec49a857d00fe0e8419982551455003e22284410b72055c212803101ae00e407280e90212003c40488030ff61744400848b06d6146413685eb11be080410186990daa073c0e4863b131a201a007c031088a11042dc8157084a003c15380d7088a11040f48425002e022c41b88470e3a205408e876e8117022c0c3c5fb0a51037628c839d0117122c1eb850d08ee0d0c3bc4017821203a40728039088210942d588390ee205e4235801701a2256c36582210406094413688790a06)) (q (ReplayFast.packedGroup 6 0x1ce4443880f005e00c446b8a35145a116c28c888f112a21f444c860701fe01043be817900b2030406486a103ae0a4c4ad890715120bfc080800f0f762a9c4568a4c80b3001400b8887005e00c4516889508b621f446b85190c0e0104422889907960dac21684fd146a016401f804d021e0dfc56181130ce60f5406b80ac80b3005c443880f000a00bc0188a2d112a116c43e88d70a32181c020877d02f203fc51a888f096621141b5842d113213f408a811902ba035c07281950112024402c81ad03de00ac2d283d50552104417f869d0d2a1a6433488f50c760ce402e857709c500ae561802b080901660fc81cf03ae263435086c7005a19e408f4041908a1ce409080d706d610b403a85490bf60f541a78899082210bc07e402f802e00144388031145a225451a888f105e1cdc14f802f007e21141a68073044221f2017c017108a005c4388005006228b4133887d07ae221c2138895146a223c2598861105e1cdc14f80730a020dac1358355035a06ec3dd80710b6e226408683cb0ce619d45208a311156228c297855d07fa0fbc4d38643005d00c649c801780d2001414f8a35145a005c40487f70e22201c0208801006200fc1a687fb044201cc4014041945a235c28c8154806328b41338803100228d4403880902aa1fec13581ad037601c43d14017800a01a4516803b146a0a7c018881d0e4a21fc440826710e6010401f804f107601cc43388d70a3207d400b88830d861bcc4eb87eb05220162039c36b0a0203e41eb842906aa09ac1be81b1037a19cc33a894f1146260c20683f302b202640e14041800a01a4516803104ce21cc51a887f110200ec03988d709fa146441d88830c0e005c10986c30de6275c3f583930116010437180e511cd0106064815d0081022e17b85c9095d01ce433883b145a099c4398a3510fe2204214826b0b6e0a6c04540718a3209ca018c0690076001451a8071009a013c1a682210062235c28c81f503ee01cc07280e9020201ec5618ad10b421694122834a80e7241c1568295017100c6002806900e20d34110804f009a00c401d8a350a36114c03980d701ca03a40d7807b12b62b4404f82ff00d616dc05780dd0b0621aa039c51b009a241c0d78295055a07d42db4071806201a401d8005146a01c403988d708b613f428c80ef0c0e034407280e901aa10b441f884104260104091868281ab28d446b851901de13f443b82dd10f204e4020c55b096603240e28119032a02440448041005a073c1a786a30d821b0c47a86f3099a275c29682b700d501ce133851a80e300c4034803b000a28d403988d708b613f428c80ef0c0e034406b80e501d203cc24580db01aa20fc03887770d8a0f2c0bc82ed03ae256c254800f05fe1acc551896081ab07a408e834301aa084c34181cf001d036e51a88d709fa146407780d101ca03a4079848b01ae032408c816f032a0604395882310aa20fc03884c50796129c4fa86a70d661aa44a788cb0cd223d420789c301b60f5403582ff08060a442e4894b0bb60b6a0c0c1e9023a035410981cf008104763bc88410e5e209c42c811c81e703bc3b8884b0e42206443b883905ba21e407981398d96048e0eb800e81e70f2c2ad84b302f203240e28119032a01f40448041005a073c1a786a30d821b1c45588f50d5e1b3c26684a7113e294c2be852f091e095446e40d1822a241c06080c901731b2c34183830d8901ce0348005146a00c41338453030e16dc03980af8ee2219441c887902f20d12039c48b01ba21ac2b78776806301a4002845b006200fc026804f015e146c03940af809e013401d8a3511ae031c0908ac303ea07dc07285a10b4a0d2c02c824480e70014034845b007628d403980d701d201ec568806b0606027c2db80ef09fa067c43b8865107221e41aa83cb13ae25141c0409f95a201ac2fd851d10f501ce483807302260dbc14a85b70d8a1b2c3418519070501ce05f812280630014034845b007628d405780310a36235c063851902ba04640778607031201d403d83d503b62b440c0806b085a16fc14489c30c6a20fa018c00500d202bc22d803b146a00c446b80c7024214640ae811901ae181c0c4807500f60f540ed8ad1030201ac24588c3138500c600280690076116c09c80e901ae02bc51a81a700f6062408c80c501a200c436281d712b602e41968033112100c624580ab006201cc0eb895b001e1a7445f80b905fe027c32a86f301de0bac0dd80f2834f076c568806b060602e40c0819f8916270c2c186f710d619ec039418190ee0b740078265132e1b2a05cc519017101ce2f5807281a303a443b857303ae256c00780d10a320b7209cc0af022a241c06281238ae600c43624121818e04540898665009a0dbc2d289fd080903ce49e829c81bf156c13440b984da080203bc36509ad01d6063891880e7104c1b58836807700e401d807300ea2b2403b832c815f039405f8114813f07fc3da4069869201a440680690f0a00142db8a9b09fa069c06f88030916067c50b88070ff629c40db842d02721f6c14481230ed2073405c80af0bae027a05cc6f90dee1954357829d14b604dc25340af81e616fc245830f061a26dc2f182ff0ab20aac15480af01ca07842ce80b881e7169414a8293017303ec36a40af8b6e1fec21687130e221fdc3fe82ab0552035c07280e903c6) (ReplayFast.packedGroup 6 0x174c045817302fa01dc37c86f10cb6228c160820b040e0fd403a89a680ef268c2f287590aaa0ed202bc2590b7e192c329864f0cae232c30c866305820c3c2f3830d0672082c250817d07e90106002874305721cf403980330e9610c4308803b122a1d6c144873b01560a6c04b87570a2e28d4224803100ae166c2cf88250ba625fc38a81a900820e1a02bc2590b7e022c0b785dd02960544296811b00ae0b0c10e86450cb100c624084750bae116425e803100ed022e12c85bf01de0ce4231865f0bba272c32b88cb0a8a116416185e707ca1182019c17908d617ec3ad874b086203ba012c0050e7e01cc30889d9122a1d6c3a582590796022c01980b3004a1cea045cad10e961d6c39f81ad03761d5c28b8a35157a112418881cf0eb2140c0b240338e960f2c12c80970eae28d422483110eb2140c2ad857d0d9e1b6c46586551346164414e4025922a1d6c019874b05221cfc055829b012e1d5c28b8025146a072422483110dbe01061a680f0804b0094240847501e61162012c5c90bba272c2a284590252033c020814f0dbe009402d800309b6168c19f4073800a01ca042c25504c2094437d87470e9a28ac3ac8515013a054c0cb808d04050206240854b0bb901ce17182ed0e760bac39f82e500d601743ab85c90bf61d6c4ec8337002e1d2c2ee84310796141429680b480e3172404985dd0a9614fc22c8129029a018c11286ef0dbd01762e4809313be022c240847501221b7a02cc5c90bba152c29f8459025201040a7805f044a065c0af82d6802f024c2e4848108ea024422c86df0a7e08444c54005800a005c3ec82b1101d011e28a84c301b9010e0038042802f001400b87cf05622012021c517043d00c625e853b12fd005e00b804300b201cc018880300c2011c2e840598086005c0398059100601842fd85d080b3005c039843b0071010e00b80730086181c023c51911ad00c60188a4e8087005c0398005088a01842fd803905621f4c3ea87cd06861f1201cc23507be22e44698a3502d6125c1c484710cdd00c628c8606802f005c4068017056200143eb4017802e00c41588800806300e401880e100e6005c07c842508821cc440187fb0ae21fec3fb87fd03d20be417e87db0f460c2c2fd880b0ba2145402e88070a6a010a018c039084a00c201cc0e100e617ec516817b01c201cc2fd880b145a20242ad87110fee005c2db8a350ff613f440383cb062e12cc570852f0a661e8c01c876908d602ec4b884870d0e1a3434588ab0c7e1aac0e8857d010202a201cc0730bf628b44048a35100e12cc2db84fd0ff602e440582870e261c443fb87fd007203443ed86d50b7e0c2c0cc89a30de223d414780d4806303840398017050e1fdc3fe81e9000a03e4220873110061fec24583d70bf6202c2e883cb0a2a01741b8880706aa298c23185dd0a5a010c18587db008e11ac3d1876900b2028401886d4808f06ec0a088290aaa178435a882109e500c60628031020e01c2021c48b07960f5c1aa8a6308ca141430a80430aaa1564279867f09622b1430f8689099a1aac36980bd0d7a129c2bf8679010a011c1c040fd8a0a14d41e5881681c30ac400b40398b6e08bc07080eb007202e404980d106960e444de40d1838a0342070c5c9083e10842d2816701c2108a038c0c500e103ce25e853b09b100c602681c5006103be12c86dd11b20ce2038c1c5009a018c016800300e200c206dc0b113e101c609a836304ca2562034c46513dd010617c8040802f01cc00287bf0f96005c3cf8071146a1f440dd80690f89032e0dd809680e31f2c22087310f9a1f1403887d1037601a603480978a6a09641468828802f01cc00287cb0f7e025c2fd87d5146a1f4400b876502f211ac3e2897111aa026205cc3e701ce16dc117841e802f00140398097146a1f442fd87d50f961efc38580b90196034436b8199006601ac00b80da81bb076427b40db851216fc3e387c10e1216dc3e284fd0a2a0f2c3e9855b136612cc18b86f1051e14bc29988f501ab189407a863c81a30bf451a804d018a018c0ae8119005a062403d826508e60d8a065c1c5037e1b5a05cc00500e617ec3ea87bf0336016405f806b002e16fc05c87cd075a122c21385830dee035c357811302de129c3e240b981ce16dc1178160812f1f2c3df87c70f821c2421284410e621f343e2848b07ae11dc3b2809700e21f4405c806b0b7e0a244e186f104be228c312846908ca23bc05e80b113dd02e639884410f9a0bf403887c5012601642fd86d70faa013406280630686125401687d3087a0d8c2a583b0812f1efc22087cd07ae109424584770eca1f143e387c10e1206b40e381c5037e1f4436b809700b201ac2df828905ca270c37c86f104be1954312846908ca0a7405e89ee815f099439440ad891610b452d405580aa0bd42d2859d07c20f8c1a582d90196084400440a98862296a04fc50506aa08641bd409d8776289c2f2409988621b72033c431096901662e482f9017e0a640938a0705be08441068059028e052c03384750021024614c8127025a0042045c5c905f2277c23a848100c6072c24a8008811329e43c2407582e60272039c0050f0101c63e2805d0fa60d0c034c5fb0fa901762fd824a80b3057c197404182521622018c0630ad100be0938a070b3a02a200bc30506061ef2002c005002e))) (q (q (ReplayFast.packedGroup 6 0x17f400240258c0a068a002c5ff0be6009401b800501c1009601b8005004a068a095c2f1025608a2082c27104ca01ea038c14303b6041448140598966140c02c898d09c61a0411d80708373039420c41b5824a01ea0d9c19102710176220805d0a4d02e614880b8835f04ec3988158835b0464088816b0357110407b41a9809e045a0d3c17302c501e603c80e900f50696174829c8347101c01c860e80ab096c360403b80aa00ea0cfc439149e08bc469419d84360a0a001c0030a9900ee001803a80ab000c02a4155800605520cdc0030935050e0018142832f000c2a7414b8006052a0cac0030655063e00183be830f000c1d94183800627f209cc0030271060600189e682f7000c1a5412b800604aa0bbc003071d05ce001831a82e3000c1c6416780060ca20b2c0030709058e001837882c3000c18a407b800601ea0adc07f01da007209fc00305ea0e941d78063024a04fc1cd831904620b3c10682d505a6007c03d410f8be61b8207dc0fb021d027604e810e803300640874047808e043a021c4e100850566125810e82ab0c0408741539192043a0a7c437021d053620a810e8297058c087406180c2043a09eca2d021d04ee50b810e82730e8c087413583c6043a096c1dd021d049e2b3810e8247077c08741218a2a043a08fc4e10dc9047627081e6823713ec087403d89c200f2006c4e103c9002e270834c8007000c2ff873480070034001800b0daa00e4006800300161a842f98734822b0fec1ff811881bb0f2c52980ad091611b4254817702e20eec06e857c821f224c2ff88090072060a06fc03701bd043617983130349041e0268ab080eb0a4c0eb80750a8503fe07282950cca150a06fc5ff01bd03ee25d895e81cf0f9c073841e81e7007447640f18b4a0f5434b82ac814b17f42f985b70a2e1e140528a7c81df03b420c40178bfa17cc00b880e81c70acc3c240598aae0162070c039117900964588025101d037e2f985fd000903762f185e90472289a007c1d7001d035601c85ff0f4503461918313113600e4406403b8522024c17a86cd007611f410b40cf8b3e17c2061c3af0aa102f60de818e817706ec4ba40b986460aa2009c3d1095500461cb8011002502d62e7812c8167097426c40b1918e1a9a02eca170699016625c84e2802f00dc00b403b8806100407d80c3068d00e615d80318bbe0cc401c80a9006228d402e4031806200e401b85df066200142fe888c806300e401880370bbe0cc400280a900ba016401b85df066200143008061095a00ec2fe884310f6224c44b83b701be1b0c3dc86f313ae01ac568839306ba038c05886e080bb00e401b85df0662017400240b1809a032408c4031807200dc01883310bbe00142fe886e8153111c052c037000900e601b80310ea20ae439e80a50eba177c2db8a2d0bfa1d2c28c87590eaa00e4058875a814b0ae439e803700621d44198875d0c2210e453884430eaa177c2fd83f90eb602a43ac851503be27340d180a515721b7a058c3430ea502a621c875306861d2a053c87b01da1d72050c0a70339004e004801313cd02761268a2c803f0e2400f40978a02172a021c1c90085020629880808123109c1e6401f80da007a033c50900cd02362818316807310e401c408b85ea162a042c00309e102062e0852080f3000c0ad400f801a003a017c299005d012e025853880af16bc02b40778b5e0ff2019c2f5006501d602781f880e710a447740718c82074a034c36d0e1a27aa019c0910b9e0042018c2bb006600c402cc5fd03d501061988780806701a401980310082111c5164041806201042fe8842808301a40198031088e180402c85fd095a22344498897008221ea034c03100bb17f42694059888e28d202bc3d70852083a020c42904d60a6c09d4033806217f43ae40318bbe0fac1988017800a005c40280258e8a000448a8a84802f005c15d8005122a1d6a00bc1c1000a005c5468750802f001400b82bb0ea9005e15d8016803314540ef81fa802f00143a687470df6005c17f830506060c24183874100d60a444ec891506660cd456482a915a21d6c3a581cf03be0f2c3ac855b0686140c3a9857d13321b3c36c807b11561abc03e84e5013218b425c89a6802f01cc00280250c22276448a875b0e96010417e800513b224543ad874b079610c430886fb0e8e1d3400b8743051200cc37c86f10dee1bcc32a88a30cf200c43ab83550a0a2b141c0853300ae036c2978019053606c44e888a080af0d5447a8431053a02f405884d100d20fb2018c1c700610106218873b0b0202cc0bc846b0eb2026435386a91196228c31b89a2802f001430882910b9227643a58431122a1d6c02e801701021d5c03c805900e214b429f816f027a2b1422c82df0cc61aac379844b04460ce404c8469010900ce2df89b700ee1d4a018c5470a2e136438784bd090211d422c402580e6001439f80330e76009417c87430b7e0ae439e8611122a1d6c3a58259079600c40d681bb0eae28d422485d900ee26d437a87590c7e140c482403184b21d2c15c873d051216fc37d87470e9a025c3ab8a35089201dc37c86690caa196c19c829d058205cc0be80bd01620822012c00500e61cfc019873b0df61d1c3a680250e8616fc14482b90e7a184448a875b0e9610c40208057053a06b40dd87570a2e28d422480310e1e) (ReplayFast.packedGroup 6 0x1ccc28481b7099200dc222887b14e22b6c245842d01760acc00c87d701560294089811901ae13d41ea840f0d32253c45f863f0d4e1bcc06e40a5891605bc0a18191095204d409c86a70b46232c508811a8147068403f805300e200e406f880d004a026c44b8073014a21ec1a180a3056605dc3eb40bb885a192c329865111961abc31f80dc81470f2c28481b703d214d417780a30175029606f807100a600e440684ef06b5028e216848b07961b6c36886d90caa23d4357812f015a12a42ca8137053901ce043844500e617fc03f8087088a014c0398025013601c444b888d02760d0c005887b07be25dc1ad407380e200e440680a500e501fe038803900fd023e3fc82df05ae05a4051408780e200e4549405380e200e454980710072014c06f880c80a717fc3cd8061088a0094064887b0482067c09080eb01f900860638409018e062c5118119080623cc010805300da023c04380bd029204340984121824222e20d3c0c70341069604d814c834710b412440f3883e10841f280f303850686002877a825f133c09785050f1105de0bb82910365026e2fa85750c062a5c01c809a83370aec3ae409795961af433c86b5129e0d541b5826b08520f5c02b81bd06f6127c04b407f94be1fea01dc03b00fd015602a807e817f02fc03f40e181c201fa095c12b00fd0416082807e8187086c061413f827e01fa0cac68500fd003e007807e815f02bc03f40b5816a01fa045c08b00fd00ce019807e8327066c03f4093812601fa00fc01f00fd063e10d827e830f264403f4185843609f20bbc17700fd060e4bc807e82fb086c123417b932601fa0bac8c500fd05ce495807e80bf017c03f4171842201fa0b6c21b0aa105ae29e807e80c7018c03f416784de01fa0b1c21b05010586115807e82bf071403f415b837e01fa0acc1cb00fd055e138807e82ab0bec03f414f85ea01fa0a6ca99101600e4556414b841a01fa093c22900fd03662f985ff0ebe00e43a240bb8a6a207a05bc88d0a2e1e6a039c88f0072201a023c8430c06225c1e5840b14e2011c24585df085a049c15e87d707d60f5c0ac888d0a0a0d54531846308d61dec06c88a311ea01cc05580bb016e062c51f814a816f02dc3ae40bb85f602ea0a5c18b085a1994088803f009a0e04370867311962abc035816105e600ba06cc46b0ef610b434a86750bd603641c080d7031615e428840c9866200942fc8a9b0192226a093c0150eba0cc42fc802503422a6a091c1c700fd04861178a4e810312e404041178b9a05942f8403b864600ea085c0f3034603f60e1838908a2074a079c06d030a05ac07940f7864a0b6206ac94f07ba09dc22781d0819f122450e40bd87c60f7c07b401382fa004a042c1270be101fe3dc80d51539009e0b380cf0a85007605e8441017a03b4483801d004e25dc073817a804f02f403f89550016048a00ec0bd00fe00740ab810b01fa05c40138203010a08bc4ca408581fa007405e815f024202144bb83e50a4e070a042c0fd003a05c405e807f02ae042c013822f040501fe07e80bd01da0a84042807e803b03f405e80ed022e0074027807f12aa076c0a68122824303f405e80ed0382048403f895503b6048c0a5814d80f605b400589948297013c0c98116824302f40e080fd01da0074042819305420dba07ec0bd088203b44b2814d0b4a002c4bb40e981fa23dc52640bd817a17cc43d40bd802a200c01c887c80ab099413140158bfe005442140198512069200ac01901da240c00a814300a9006601285f9003217fc54c8adb1135005600a81ed009e05cc1574071800a226a02ac441022d00562fc8331129a00942ff805500e2076c00a8143017a2b8c00c8331153603261a18842817b03b40d4818680e3063c0fc804f02e600540b1405580aa05cc19d804f00e1015602a80e902120654038c5b5040501561558015824200540fc820300e20a8c2da8116805321bc06486e0802b17e40ca8185024203a408880ab14a2063c0f9826f04f60a4414285a30032005406480c50052136c05e85a900a902f644c87f5111e1eec17388a880ab063c0e7826f04f60a441428019066201543f888e910da1de444585bf05ce06ec259829d0c96194c13b861907ae21e40e0896f1081015631180190ab60a4414286a309661b24360865511ea293438287a50f421d8c3d685bf05d20a3c312829d07b202f40f182d0802b063c0f981cf04f209bc13d8293052a168c00c8183002a1a6c0d384db006e156c35280550d45048609081f1031d04863018071052a0a4c0268015024217e43504121852a0a4c026868300320484365844102b504862ad850302ea009200cc15500320554090804f03ee053c09c41218242052a05dc7b9017621ba05fc5cd05ea02fc5038165064a0c9c0c4808a81b303643ae417f81ba05fc25341e584aa186a04fc3d706d6027a0c3c173063a061a0d3c1a705260a5435041dd88de077434f40e18b9a11e202cc0e100b1037607080dc83c703844ee41e181c222820bfc0e102fd077e07088dc83bb038430440178bfe005a099c30d061e0f2c1bd8381008a0dd2066c133019907662ae82530af9074e1ef866e80cf038403341d18b5e083a05dc5350175073624e84828387127424b41a3893a12620c9c1930345070621f81a2831b06340d141bd888e068a070c85d000b)) (q (ReplayFast.packedGroup 6 0x46004801f0eba00c415887d7003a069441581e9080e01fc04e8843006e0d541e5836b003200440d181b108ca11a433988ab00b1009e0d18077069e073c0788404803f00ac15f401b81a201340bd801e801f00040d24007800e241c4ad8169020a003c08080cd07f2014445c806f005a006c013804d030500c6002880c805f0d3c1ab84cb08120a2c52a402d80be0682013c5df065900862f88070803717bc03840198a02025a00ac5af01a90046214809e801301944004003808a005403981a5000606840bc80090022145c12088d700ca11ac02986a901320ac43e24011808200260228073034a000c15d8031002a01c402e80091486134a004c1a102f2019428d846b00a61aa436e8842800701cc00a8045057600c403880190b9a002401380ef064610640dc8003005a28d4521854312b615ec081810903020724023805b0022006c01081488023173409480a108660042016c04509a5000e2e68003088a00ea001c0090b9a053c05f809300da0604001815900c6031401a814702a201ec0948049008e0732013c04503d500660d2801904b201ac0228073002a0aec0188071099200dc198873310560ae43cd80b7048228d446b887b084a210c03283cb03d60274281836b005a19cc33b894f0da6020402b88f103b215f42bf8485091a155429b802700fa077a016c09d0796090443d809b0fce092401f834f0a8215e407f86e1020e012c4a4823d02c5006600a8045057600c403882b10fae134c04e8067008615e407f86e0802f10b436e400b802e17cc17681a105d60b8c198823303360064269802d001200e4005892702ca01b40da8194805b024c2bc805f009e05d40c48157028e025409483a513d5007e0d08039012615e401786e100c60024038892701c2064c13a8323009201a41d2801f075200b200cc33105d60bb40d0823301260e2c1ca80330dc2018c0b882e30336002405a81250032134a017c14f01ca00bc18f83210006022a026c14f0341010e28b8123008601340c3805500f101ce01c840680db052c07b406782b60a4c0eb807515120412032c039078500ae2f98070804717e40384021872a073200dc0b9030a0b8200ac039116201c2004c299052e0024087800a801b17e40054009801a031414c8291001617e40048781009a06b2004c00b0bf2003414c829100121e0403680c50cca06ac2894009801a0a44004800b0bf2031401181188013005414b80210b3e0314006800b005617c40be80670bf20f2406f809b052216d4220800900360194061815105960522032c5a309ae0d7c0594023809a1e0200dc09b029a006c158880c80371efc04387ca8013003406282910b4a167c032801b001204443158145011d00562cf80c5001a002c01580df00ce00842fc83c901360a5c148838b072a005404281cd00f6058c08e81250292006c011815d0b6a07f43c04067818a00342d2844514120d8420284f5022900ae0b282c7059a2b1a010c02101be019a010c0c5004205642d284450055019e0a78063018a00d4006814705a60064148815108ae019c03981cd027e0222039c3c90015019e0318019008100860a78063018a00340a382d3006a0064148812b0f010066082815f024d00360018019004206940c580df101a0a44033800d031a01cc043c2b10fa2032c3e24073818a169415887cb088a0f02033c29101be0064026800d018a0724023809b02da010c07d404780ca15b2022c5f3002f00e4038400d8136037c0068003042a167c2d180170a5600640968153033a00860a78063008900660c582910f01003600c80710be6000c10a8189003201c40b280170b3e168c295818b052e0a4404d8021001a06740a78063008a0ac4071404582be02ba006c09b008605ac006818f049d008614887d68033177c0054017800615ac00540158ad6045a005c09b029a00641f580710072005c03880870032002c00a80210f361cb44214021804200e4406807300cd00860dd85350ab60504421401580e200e4406882b0e66021c00c800b006e011402384b309fe156c04885b7045e210c010843107960d5404680e70a5a14bc2998015007e01341c086e10ce619d40cc88cb114623d406780db01ea078200ac167002a00dc1f580a302be07e40e7811f0d460584360845d114625c2051c167002a1b840ad8173023e07540b08143032e0554069409188820082023c039101a011c033c87b088204f2022c79b06b6021c038801900161ccc415879b1086019c33a850706aa10c41e5837b06d21bc436886a90072203401b80450042110407680f2808b0f2c1c08045007203e40bb806b02660c34187848b02fd021e0388039004a2032039c40b1086008439680470f35002e005807300ff001444640738136006405483eb035e110400280c910f5014e451809110f5002e005801907d601c401c8016801701c401c880d111a0094038809b112e00e4406801907d606bc005884301f20d0c43d824101e602943cd402195b6210a00cc08700a607a40388039006e01fc03984c901be203401280190072203404d8897088a00840c58a23018e118c08c80d709ea0f541ef887b091610b405880ac8033037c038807f010e111402981e90072203401280730992042c07c81a1014601ac00c840b07be1074052c0a706b500662df809b112e0f2c01c880d1056) (q (ReplayFast.packedGroup 3 0xc400f840700fe069401b800b05621f5c00e801100c2111425984ff10860f2c216836b03ca004c0bc8007004e005444e8019002e129c44f86610cc6078c29784630772193433b802f0105001e00e840b00c200f41f580c1000e00a200ac0270041004e1e584b303ca10b422283eb001600dc4158733034e006c0358289004e0064010852f0a66197c009801503b9009e1b5842d0d4e1aac4a788ab0cee009a010c3cb096607941b5842d09fe006429785330026118c20484030f4e0d3c1ea84351462121425085550aee246c0104019879612cc0f2836b085a13fc520868f069e0d4c2ab840908c6004e25180130771) (ReplayFast.packedGroup 2 0xc0068000800700042ff875d0002008c000800f004900060188003000e00140d280390062003400480010eb900260d2800500020362003c005007200940184005804600ac0d28031000a007c203807f0576001c3ae806101d2210a003c407000a00c4004807f0196210a002c00500620aec3ae882b0e66))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2327664 : (runProg 6 (evenMask 217) (s2327664,get4 s2327664 0) p2327664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  intro h26 h28 h58 h62 h64 h90 h100 h122 h123 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2327664 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4070,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1021 u92 92),(R Z2164 u122 122),(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨(R u7 Z340 7),Z4148,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1232,Z2375,Z3665⟩,⟨Z574,Z1554,Z2650,Z3899⟩,⟨Z785,Z1844,(R u128 Z2887 128),Z3982⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4092,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1107,(R Z2221 u123 123),Z3353⟩,⟨(R u65 Z424 65),Z1378,Z2439,Z3743⟩,⟨Z609,Z1591,Z2722,Z3923⟩,⟨(R u65 Z840 65),(R u37 Z1915 37),(R u121 Z2942 121),Z4001⟩⟩,⟨⟨⟨Z156,(R Z4110 u100 100),Z156,Z156⟩,(R u71 Z1165 71),(R u124 Z2259 124),Z3501⟩,⟨Z470,Z1469,(R u121 Z2525 121),Z3786⟩,⟨Z685,(R u37 (R u1 Z1666 1) 37),Z2792,Z3943⟩,⟨Z894,(R u101 (R u71 Z1999 71) 101),(R u57 Z3123 57),Z4036⟩⟩,⟨⟨⟨Z288,Z4130,Z288,Z288⟩,Z1202,Z2325,Z3615⟩,⟨Z519,Z1499,Z2594,Z3839⟩,⟨(R u71 Z740 71),Z1758,Z2817,Z3960⟩,⟨Z958,(R u121 Z2096 121),Z3226,(R Z4053 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4074,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1028,(R Z2169 u122 122),Z3318⟩,⟨⟨(R u71 Z362 71),Z4153,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 (R u26 Z1242 26) 57),Z2385,Z3708⟩,⟨Z581,Z1563,Z2663,Z3905⟩,⟨Z795,(R u101 Z1891 101),(R u57 Z2920 57),(R Z3987 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4096,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1123,Z2225,Z3385⟩,⟨Z436,(R (R Z1389 u92 92) u123 123),(R Z2460 u64 64),Z3759⟩,⟨Z635,Z1597,(R u101 Z2742 101),Z3928⟩,⟨(R u65 Z856 65),(R u101 Z1936 101),(R u57 Z3010 57),(R Z4005 u100 100)⟩⟩,⟨⟨⟨Z178,Z4115,Z178,Z178⟩,(R u71 Z1172 71),(R Z2271 u100 100),Z3550⟩,⟨Z481,Z1477,Z2541,Z3792⟩,⟨Z700,(R u101 (R u65 Z1698 65) 101),Z2798,Z3947⟩,⟨Z906,Z2025,(R u121 Z3138 121),Z4040⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4134,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1212,Z2340,Z3619⟩,⟨Z525,(R u26 Z1506 26),Z2619,Z3868⟩,⟨(R u71 Z748 71),Z1765,Z2845,Z3965⟩,⟨Z970,Z2112,(R Z3235 u64 64),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4080 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1058,Z2194,Z3327⟩,⟨⟨(R u71 Z368 71),Z4158,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1274 121),Z2394,Z3715⟩,⟨(R Z593 u92 92),Z1572,(R u124 Z2678 124),Z3909⟩,⟨Z801,(R u101 Z1898 101),(R u57 Z2925 57),Z3991⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4102,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1128,Z2234,Z3427⟩,⟨(R u26 Z450 26),(R u28 (R u26 Z1395 26) 28),Z2488,Z3763⟩,⟨(R Z651 u69 69),Z1606,Z2757,Z3932⟩,⟨(R u26 Z873 26),(R u101 Z1940 101),(R u57 Z3014 57),Z4010⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4119,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1182,(R u101 Z2304 101),Z3568⟩,⟨(R Z490 u90 90),Z1489,(R Z2565 u58 58),Z3827⟩,⟨Z704,Z1723,Z2803,Z3951⟩,⟨Z935,Z2031,(R u121 Z3150 121),Z4044⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4139,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1220,Z2361,Z3651⟩,⟨Z535,Z1528,Z2632,Z3882⟩,⟨Z762,(R Z1813 u100 100),Z2856,Z3972⟩,⟨Z1002,(R Z2140 u58 58),(R Z3263 u123 123),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4087,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1072 u69 69),Z2205,Z3337⟩,⟨⟨(R u1 Z389 1),Z4164,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1280 121),Z2433,Z3721⟩,⟨(R Z598 u92 92),Z1583,(R u124 Z2691 124),(R Z3916 u100 100)⟩,⟨Z811,Z1905,(R (R u57 Z2929 57) u58 58),Z3995⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4106 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1137 7),(R u124 Z2252 124),Z3458⟩,⟨(R u26 Z457 26),(R u28 (R u26 Z1405 26) 28),(R u57 Z2499 57),Z3778⟩,⟨Z667,(R Z1630 u64 64),Z2783,Z3938⟩,⟨(R u26 Z881 26),(R u37 (R u7 Z1973 7) 37),Z3105,(R Z4015 u62 62)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4124,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1197,(R u101 Z2313 101),Z3594⟩,⟨Z503,Z1495,(R Z2589 u122 122),Z3831⟩,⟨(R u7 Z723 7),Z1735,Z2808,Z3955⟩,⟨Z947,(R u57 Z2070 57),(R u128 Z3199 128),Z4049⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4143,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1225,Z2371,Z3656⟩,⟨Z546,Z1536,(R Z2645 u123 123),Z3886⟩,⟨Z774,Z1822,(R Z2880 u64 64),Z3976⟩,⟨(R Z1017 u92 92),Z2145,(R u128 (R u124 Z3297 124) 128),Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4071,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1022 u92 92),(R Z2166 u122 122),(R u128 (R u124 Z3308 124) 128)⟩,⟨⟨(R u7 Z341 7),Z4149,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1234,Z2376,Z3668⟩,⟨Z576,Z1557,Z2653,Z3900⟩,⟨Z787,(R u37 (R Z1888 u5 5) 37),(R u128 Z2894 128),Z3983⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4093,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1109,(R Z2222 u123 123),Z3372⟩,⟨(R u65 Z427 65),Z1381,(R Z2456 u64 64),Z3752⟩,⟨Z626,Z1592,(R u101 Z2729 101),Z3924⟩,⟨(R u65 Z847 65),(R u101 Z1932 101),(R u121 Z2943 121),Z4002⟩⟩,⟨⟨⟨Z159,(R (R Z4112 u62 62) u100 100),Z159,Z159⟩,(R u71 Z1167 71),(R u124 Z2261 124),Z3506⟩,⟨Z473,Z1470,(R u121 Z2529 121),Z3787⟩,⟨Z687,(R u37 (R u1 Z1672 1) 37),Z2795,Z3944⟩,⟨Z897,(R u101 (R u71 Z2000 71) 101),(R u121 Z3132 121),Z4037⟩⟩,⟨⟨⟨Z290,Z4131,Z290,Z290⟩,Z1205,Z2329,Z3616⟩,⟨Z520,Z1500,Z2615,Z3854⟩,⟨(R u71 Z742 71),(R Z1759 u100 100),Z2824,Z3961⟩,⟨Z961,(R u121 Z2100 121),(R Z3232 u64 64),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4075,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1032,Z2170,Z3319⟩,⟨⟨(R u71 Z363 71),Z4154,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u57 (R u26 Z1244 26) 57),Z2388,Z3710⟩,⟨Z583,Z1566,Z2666,Z3906⟩,⟨Z796,(R u101 Z1892 101),(R u57 Z2922 57),Z3988⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4099 u62 62),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1124,Z2227,Z3386⟩,⟨Z440,(R (R Z1390 u92 92) u123 123),(R Z2461 u64 64),Z3760⟩,⟨Z637,Z1598,Z2748,Z3929⟩,⟨Z859,(R u101 Z1937 101),(R u57 Z3011 57),Z4007⟩⟩,⟨⟨⟨Z179,Z4116,Z179,Z179⟩,(R u71 Z1174 71),Z2276,Z3563⟩,⟨Z484,Z1479,Z2560,Z3805⟩,⟨Z701,(R u101 (R u65 Z1703 65) 101),Z2799,(R Z3948 u100 100)⟩,⟨Z909,Z2028,(R u121 Z3142 121),Z4041⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4135,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1213,Z2342,Z3620⟩,⟨Z526,(R u26 Z1511 26),Z2620,Z3875⟩,⟨(R u71 Z749 71),Z1773,Z2847,Z3967⟩,⟨Z973,Z2117,(R Z3236 u64 64),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4084,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1060,Z2195,Z3328⟩,⟨⟨(R u71 Z370 71),(R Z4160 u62 62),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1276 121),Z2401,Z3716⟩,⟨(R Z595 u92 92),Z1580,Z2680,Z3910⟩,⟨Z802,(R u101 Z1899 101),(R u57 Z2926 57),Z3992⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4103 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1129,Z2236,Z3430⟩,⟨(R u26 Z452 26),(R u28 (R u26 Z1396 26) 28),(R u57 Z2490 57),Z3764⟩,⟨Z652,(R u28 Z1611 28),Z2765,(R Z3935 u62 62)⟩,⟨(R u26 Z875 26),Z1957,(R u57 Z3015 57),Z4011⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4121,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1186,(R u101 Z2307 101),Z3569⟩,⟨(R Z491 u90 90),Z1490,(R Z2567 u58 58),Z3828⟩,⟨Z705,Z1724,Z2805,Z3952⟩,⟨Z938,(R Z2058 u100 100),(R u128 Z3186 128),Z4045⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4140,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1221,Z2362,Z3652⟩,⟨Z538,Z1529,(R Z2641 u123 123),Z3883⟩,⟨Z768,(R Z1814 u100 100),Z2857,Z3973⟩,⟨Z1003,(R Z2141 u58 58),(R u128 (R u124 Z3291 124) 128),(R Z4063 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4088,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1076,(R Z2217 u123 123),Z3339⟩,⟨⟨(R u1 Z398 1),(R Z4167 u62 62),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u28 (R u26 Z1302 26) 28),Z2434,Z3722⟩,⟨Z599,Z1584,(R Z2696 u100 100),Z3920⟩,⟨(R u1 Z814 1),(R u37 Z1907 37),(R u121 Z2939 121),(R Z3997 u62 62)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4107 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1148 7),Z2253,Z3467⟩,⟨(R u26 Z459 26),(R u28 (R u26 Z1406 26) 28),(R u121 Z2516 121),Z3780⟩,⟨Z678,(R u128 Z1641 128),Z2784,Z3939⟩,⟨(R u26 Z882 26),(R u37 (R u7 Z1974 7) 37),(R u57 Z3116 57),Z4016⟩⟩,⟨⟨⟨Z284,Z4125,Z284,Z284⟩,Z1198,(R u101 Z2316 101),Z3596⟩,⟨Z506,Z1496,(R Z2591 u122 122),Z3832⟩,⟨Z728,Z1755,Z2811,Z3956⟩,⟨Z948,(R u57 Z2074 57),(R u128 Z3200 128),Z4050⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4145 u62 62),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1226,Z2372,Z3658⟩,⟨(R u28 Z560 28),Z1540,(R Z2646 u123 123),Z3895⟩,⟨Z777,Z1839,(R Z2881 u64 64),(R Z3978 u62 62)⟩,⟨(R Z1018 u92 92),Z2154,(R u128 (R u124 Z3301 124) 128),(R Z4067 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4072,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1023,(R Z2167 u122 122),(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨(R u7 Z342 7),(R Z4151 u62 62),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1235,Z2382,Z3670⟩,⟨Z577,Z1560,Z2659,Z3901⟩,⟨Z790,(R u101 Z1889 101),(R u128 Z2900 128),Z3984⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4094,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1112,Z2223,Z3382⟩,⟨(R u65 Z428 65),Z1384,(R Z2458 u64 64),Z3756⟩,⟨Z628,Z1594,(R u101 Z2736 101),Z3925⟩,⟨(R u65 Z849 65),(R u101 Z1933 101),(R u121 Z2944 121),Z4003⟩⟩,⟨⟨⟨Z160,(R Z4113 u100 100),Z160,Z160⟩,(R u71 Z1169 71),(R u124 Z2265 124),Z3531⟩,⟨Z477,Z1472,(R u121 Z2532 121),Z3789⟩,⟨Z698,(R u37 (R u1 Z1677 1) 37),Z2796,Z3945⟩,⟨Z902,Z2022,(R u121 Z3136 121),(R Z4038 u100 100)⟩⟩,⟨⟨⟨Z291,Z4132,Z291,Z291⟩,Z1209,Z2330,Z3617⟩,⟨Z522,(R u26 Z1501 26),Z2616,Z3861⟩,⟨(R u71 Z745 71),(R Z1760 u100 100),Z2839,Z3963⟩,⟨Z967,(R u121 Z2102 121),(R Z3233 u64 64),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4077 u62 62),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1051,Z2191,Z3321⟩,⟨⟨(R u71 Z365 71),(R Z4156 u62 62),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 (R u26 Z1245 26) 57),Z2389,Z3712⟩,⟨Z587,Z1568,(R u124 Z2675 124),Z3907⟩,⟨Z797,(R u101 Z1895 101),(R u57 Z2923 57),Z3989⟩⟩,⟨⟨⟨Z87,(R Z4100 u62 62),Z87,Z87⟩,Z1126,Z2228,Z3390⟩,⟨Z444,(R (R Z1391 u92 92) u123 123),(R u128 Z2471 128),Z3761⟩,⟨Z644,Z1603,Z2753,Z3930⟩,⟨Z864,(R u101 Z1938 101),(R u57 Z3012 57),Z4008⟩⟩,⟨⟨⟨Z181,Z4117,Z181,Z181⟩,(R u71 Z1175 71),(R u37 Z2285 37),Z3564⟩,⟨(R Z487 u90 90),Z1485,(R Z2562 u58 58),Z3823⟩,⟨Z702,(R u101 (R u65 Z1704 65) 101),Z2801,Z3949⟩,⟨(R Z914 u90 90),Z2029,(R u121 Z3144 121),Z4042⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4136,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1215,Z2344,Z3635⟩,⟨Z529,(R u26 Z1512 26),Z2624,Z3880⟩,⟨(R u71 Z751 71),Z1787,Z2850,(R Z3968 u100 100)⟩,⟨Z999,Z2126,(R u128 Z3246 128),Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4085,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1064,Z2198,Z3331⟩,⟨⟨Z386,Z4161,Z386,Z386⟩,(R u121 Z1277 121),Z2408,Z3718⟩,⟨(R Z596 u92 92),Z1581,(R u124 Z2682 124),Z3914⟩,⟨Z808,(R u101 Z1901 101),(R u57 Z2927 57),Z3993⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4104 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1132 7),Z2238,Z3436⟩,⟨Z453,(R u28 (R u26 Z1397 26) 28),(R u57 Z2493 57),Z3775⟩,⟨Z659,(R u28 Z1612 28),Z2766,(R Z3936 u62 62)⟩,⟨Z877,(R u37 (R u7 Z1962 7) 37),(R u128 (R u124 Z3095 124) 128),Z4012⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4122,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1191,(R u101 Z2310 101),Z3570⟩,⟨(R Z492 u90 90),Z1493,Z2580,Z3829⟩,⟨(R u7 Z707 7),Z1726,Z2806,Z3953⟩,⟨Z944,Z2064,(R u128 Z3187 128),Z4046⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4141,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1222,Z2365,Z3653⟩,⟨Z541,Z1534,(R Z2642 u123 123),Z3884⟩,⟨Z771,Z1817,Z2859,Z3974⟩,⟨Z1006,(R Z2142 u58 58),(R u128 (R u124 Z3295 124) 128),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4089,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1102,(R Z2219 u123 123),Z3341⟩,⟨(R u65 Z415 65),(R (R u26 Z1313 26) u58 58),Z2435,Z3724⟩,⟨Z600,Z1585,Z2700,Z3921⟩,⟨(R u1 Z830 1),(R u37 Z1909 37),(R u121 Z2940 121),Z3998⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4108 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1161 71),(R u124 Z2255 124),Z3469⟩,⟨(R u26 Z460 26),(R u28 (R u26 Z1408 26) 28),(R u121 Z2519 121),Z3782⟩,⟨Z679,(R u128 Z1642 128),Z2786,Z3940⟩,⟨(R u26 Z884 26),(R u101 (R u71 Z1988 71) 101),(R u57 Z3117 57),Z4034⟩⟩,⟨⟨⟨Z285,(R Z4128 u62 62),Z285,Z285⟩,Z1200,(R u101 Z2317 101),Z3613⟩,⟨Z512,Z1497,(R Z2592 u122 122),Z3833⟩,⟨(R u71 Z736 71),Z1756,Z2813,(R Z3958 u62 62)⟩,⟨Z950,(R u57 Z2076 57),(R Z3209 u122 122),Z4051⟩⟩,⟨⟨⟨Z334,Z4146,Z334,Z334⟩,Z1227,Z2373,Z3661⟩,⟨Z568,Z1546,Z2647,Z3896⟩,⟨Z778,Z1842,(R Z2884 u64 64),Z3979⟩,⟨Z1019,Z2158,(R u128 (R u124 Z3302 124) 128),Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4073,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1025,(R Z2168 u122 122),(R u128 Z3314 128)⟩,⟨⟨(R u71 Z361 71),Z4152,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u57 (R u26 Z1239 26) 57),Z2383,Z3707⟩,⟨Z579,Z1562,Z2660,Z3902⟩,⟨Z791,(R u101 Z1890 101),(R u57 Z2919 57),Z3985⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4095,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1121,Z2224,Z3384⟩,⟨(R u65 Z431 65),(R Z1388 u92 92),(R Z2459 u64 64),Z3758⟩,⟨Z631,Z1595,(R u101 Z2740 101),Z3926⟩,⟨(R u65 Z853 65),(R u101 Z1934 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4004⟩⟩,⟨⟨⟨Z162,Z4114,Z162,Z162⟩,(R u71 Z1171 71),(R u124 Z2268 124),Z3534⟩,⟨Z479,Z1474,Z2537,Z3791⟩,⟨Z699,(R u101 (R u65 Z1692 65) 101),Z2797,Z3946⟩,⟨Z903,Z2023,(R u121 Z3137 121),Z4039⟩⟩,⟨⟨⟨Z293,Z4133,Z293,Z293⟩,Z1210,Z2333,Z3618⟩,⟨Z523,(R u26 Z1505 26),Z2618,Z3866⟩,⟨(R u71 Z746 71),(R Z1761 u100 100),Z2843,Z3964⟩,⟨Z969,(R u121 Z2106 121),(R Z3234 u64 64),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4078,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1054,Z2193,Z3322⟩,⟨⟨(R u71 Z366 71),Z4157,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1254 57),Z2392,Z3713⟩,⟨Z590,Z1569,Z2677,Z3908⟩,⟨Z798,(R u101 Z1896 101),(R u57 Z2924 57),Z3990⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4101,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1127,Z2232,Z3424⟩,⟨(R u26 Z446 26),(R (R Z1392 u92 92) u123 123),Z2483,Z3762⟩,⟨(R Z647 u69 69),Z1604,Z2754,Z3931⟩,⟨(R u26 Z869 26),(R u101 Z1939 101),(R u57 Z3013 57),Z4009⟩⟩,⟨⟨⟨Z184,Z4118,Z184,Z184⟩,Z1177,(R u37 Z2290 37),Z3566⟩,⟨(R Z489 u90 90),Z1487,(R Z2563 u58 58),Z3826⟩,⟨Z703,Z1712,Z2802,Z3950⟩,⟨Z917,Z2030,(R u121 Z3149 121),Z4043⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4138 u62 62),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1219,(R Z2354 u62 62),Z3645⟩,⟨Z531,(R u26 Z1517 26),Z2630,Z3881⟩,⟨Z758,Z1791,Z2853,Z3971⟩,⟨Z1000,(R Z2138 u58 58),(R u128 Z3247 128),Z4060⟩⟩⟩,⟨⟨⟨⟨Z35,Z4086,Z35,Z35⟩,Z1067,Z2200,Z3333⟩,⟨⟨Z387,(R Z4163 u62 62),Z387,Z387⟩,(R u121 Z1279 121),Z2432,Z3719⟩,⟨(R Z597 u92 92),Z1582,(R u124 Z2688 124),(R Z3915 u100 100)⟩,⟨Z809,(R u101 (R Z1904 u69 69) 101),(R u57 Z2928 57),Z3994⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4105 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1135 7),Z2241,Z3439⟩,⟨(R u26 Z456 26),(R u28 Z1400 28),(R u57 Z2497 57),Z3776⟩,⟨Z665,(R u28 Z1617 28),Z2769,Z3937⟩,⟨(R u26 Z879 26),(R u37 (R u7 Z1971 7) 37),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z4013⟩⟩,⟨⟨⟨Z247,Z4123,Z247,Z247⟩,Z1195,(R u101 Z2311 101),Z3589⟩,⟨Z493,Z1494,(R Z2588 u122 122),Z3830⟩,⟨(R u7 Z710 7),Z1728,Z2807,Z3954⟩,⟨Z945,(R u57 Z2067 57),(R u128 Z3198 128),(R Z4048 u62 62)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4142,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1224,Z2368,Z3654⟩,⟨Z545,Z1535,(R Z2644 u123 123),Z3885⟩,⟨Z773,Z1819,Z2863,Z3975⟩,⟨Z1012,(R Z2143 u58 58),(R u128 (R u124 Z3296 124) 128),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4090,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1103,(R Z2220 u123 123),Z3352⟩,⟨(R u65 Z418 65),Z1341,Z2437,Z3742⟩,⟨Z602,Z1590,(R u37 Z2719 37),Z3922⟩,⟨Z833,(R u37 Z1910 37),(R u121 Z2941 121),Z4000⟩⟩,⟨⟨⟨Z141,(R Z4109 u100 100),Z141,Z141⟩,(R u71 Z1163 71),Z2256,Z3477⟩,⟨Z467,(R u28 Z1411 28),(R u121 Z2523 121),Z3784⟩,⟨Z682,(R Z1653 u92 92),Z2788,Z3941⟩,⟨Z891,(R u101 (R u71 Z1997 71) 101),(R u57 Z3118 57),Z4035⟩⟩,⟨⟨⟨Z287,(R Z4129 u62 62),Z287,Z287⟩,Z1201,(R u101 Z2320 101),Z3614⟩,⟨Z514,Z1498,(R Z2593 u122 122),Z3835⟩,⟨(R u71 Z739 71),Z1757,Z2815,Z3959⟩,⟨Z952,(R u121 Z2093 121),Z3211,Z4052⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4147,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1230,Z2374,Z3663⟩,⟨Z573,Z1553,Z2648,Z3898⟩,⟨Z779,Z1843,(R Z2885 u64 64),Z3980⟩,⟨(R Z1020 u92 92),Z2161,(R u128 (R u124 Z3303 124) 128),Z4069⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2327664 ok2327664)
