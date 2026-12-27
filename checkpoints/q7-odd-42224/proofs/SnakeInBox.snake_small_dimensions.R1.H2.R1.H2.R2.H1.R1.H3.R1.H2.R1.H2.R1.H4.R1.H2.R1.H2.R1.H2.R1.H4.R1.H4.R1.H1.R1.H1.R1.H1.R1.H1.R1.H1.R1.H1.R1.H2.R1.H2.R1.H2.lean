import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2296182 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 14228676692) (lf 286739) (lf 286739)) (lf 100617059377319) (lf 8855446076609906966672) (lf 3309867)) (node (lf 5435957261) (lf 62126769446959) (lf 53332690034775) (lf 3318163)) (node (lf 118209782145171) (lf 11584825526706189451290) (lf 13355938164705535475754) (lf 12885426183)) (node (lf 35736342700049) (lf 1614019) (lf 17248821441) (lf 126455112319016))) (node (node (node (lf 4630585349) (lf 15034081376) (lf 4630585349) (lf 4630585349)) (lf 128104447402149) (lf 118761551593620) (lf 3424567)) (node (lf 1812127763) (lf 106114751766673) (lf 1585320401457348640) (lf 3408231)) (node (lf 972861642219094152) (lf 106115557138589) (lf 69826438324327) (lf 16107233392)) (node (lf 8265006124671490523280) (lf 15638143175) (lf 3514795) (lf 12080070708))) (node (node (node (lf 1630343) (lf 126458870415456) (lf 1630343) (lf 1630343)) (lf 24741897609229) (lf 1777879) (lf 3506497)) (node (lf 29139004465157) (lf 11363464594523139899412) (lf 7315677253) (lf 3506545)) (node (lf 8117414157133615939724) (lf 69823350956063) (lf 132507057856689) (lf 123155503644696)) (node (lf 3557072931) (lf 7315529805) (lf 3227927) (lf 12214460470))) (node (node (lf 918828891648401540) (lf 4228243495) (lf 53332555817045) (lf 3391829)) (node (lf 7822122132367603810436) (lf 1396149973036711958) (lf 130857454854342) (lf 3506559)) (node (lf 12819095703) (lf 1441187619047702560) (lf 2105581) (lf 123155772080156)) (node (lf 810742502202319010) (lf 778319) (lf 3359011) (lf 15435874362)))) (node (node (node (node (lf 1335429) (lf 15033983072) (lf 1335429) (lf 1335429)) (lf 6715398561535624495238) (lf 5839151123) (lf 3522861)) (node (lf 5436088337) (lf 35737416605713) (lf 69825498701855) (lf 3440993)) (node (lf 1253401) (lf 35738222026797) (lf 7584194637) (lf 1597575)) (node (lf 106113677910173) (lf 5704818693) (lf 3187075) (lf 100067101294636))) (node (node (node (lf 11074117765) (lf 16107823216) (lf 11074117765) (lf 11074117765)) (lf 1044931881915957384) (lf 1540282755446358038) (lf 3359035)) (node (lf 10403111059) (lf 8855301943827497287824) (lf 141302345375905) (lf 3539303)) (node (lf 32437673631771) (lf 12953559197) (lf 131957436039342) (lf 92369177608216)) (node (lf 2886000675) (lf 972891882010476680) (lf 3227913) (lf 12080242740))) (node (node (node (lf 9740061023700435124228) (lf 15436071014) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 90673421238059478307602444) (lf 15101272277) (lf 3211591)) (node (lf 99516339626131) (lf 11363464594523139899412) (lf 195720318304324) (lf 3424627)) (node (lf 4228128799) (lf 69823216705583) (lf 9445818463007429755056) (lf 92369446043676)) (node (lf 29139809902597) (lf 14027432133) (lf 3408153) (lf 123157516910646))) (node (node (lf 1187975) (lf 12819243183) (lf 53332555767837) (lf 3539285)) (node (lf 1237015) (lf 105015642742935) (lf 1071984270166769830) (lf 10469212167)) (node (lf 18144022470681) (lf 106115691421873) (lf 1810621) (lf 94569274638376)) (node (lf 1368103) (lf 1827023) (lf 3260711) (lf 13087801408)))) (node (node (node (node (lf 1335443) (lf 16107724912) (lf 1335443) (lf 1335443)) (lf 26940786663461) (lf 1531274456545771588) (lf 3375413)) (node (lf 11879456909) (lf 62126769446953) (lf 105784551419033653416149022) (lf 3539297)) (node (lf 1261025489527668744) (lf 33539064438813) (lf 15906480301) (lf 14228185172)) (node (lf 106113677893777) (lf 954875284410613892) (lf 3260675) (lf 13892943916))) (node (node (node (lf 1105927) (lf 123159530176596) (lf 1105927) (lf 1105927)) (lf 58827026571307) (lf 999917878962077846) (lf 3522875)) (node (lf 29139004465171) (lf 3557187603) (lf 9445746397715736690848) (lf 3285391)) (node (lf 10404368998033204142098) (lf 12684992669) (lf 62129856946225) (lf 10201022488)) (node (lf 87650737709102135901454371) (lf 1044953874766004360) (lf 3244303) (lf 123157382692916))) (node (node (lf 1155085) (lf 8707709976289488437388) (lf 15101272217) (lf 3195211)) (node (lf 117108525703317) (lf 12617949348) (lf 195720318058532) (lf 3187075)) (node (lf 6375596055) (lf 106115691372719) (lf 203416228479026) (lf 10469457948)) (node (lf 3557072901) (lf 13758931085) (lf 3522841) (lf 12885426234))) (node (node (lf 1302663) (lf 16040452267) (lf 15101305045) (lf 3473751)) (node (lf 47830836387863) (lf 12282282134) (lf 1908967) (lf 11543085063)) (node (lf 53328528793625) (lf 9445602264933595480224) (lf 210015244632126) (lf 105564391079976)) (node (lf 56628003282983) (lf 62127843418129) (lf 3408169) (lf 117660629778496)))) (node (node (node (node (lf 1089541) (lf 14228774996) (lf 1089541) (lf 1089541)) (lf 10920688686960707141640) (lf 121510599237781) (lf 3506485)) (node (lf 14027071633) (lf 91882494582086001678942224) (lf 53332690051153) (lf 3457381)) (node (lf 88520954912905) (lf 33538661785629) (lf 69826572574827) (lf 15033491552)) (node (lf 8264866511433774596240) (lf 15503909063) (lf 3350935) (lf 126455380754476))) (node (node (node (lf 581639) (lf 123159664394326) (lf 581639) (lf 581639)) (lf 58827831861283) (lf 122060220711062) (lf 3375425)) (node (lf 46731190542357) (lf 3959840803) (lf 811043) (lf 3408241)) (node (lf 51129505521677) (lf 35738356244527) (lf 1657386792662171696) (lf 10201194520)) (node (lf 1351717) (lf 13826097346) (lf 3457297) (lf 12214288438))) (node (node (lf 9887797112474236461060) (lf 4228259887) (lf 6376087635) (lf 3178833)) (node (lf 99516339626117) (lf 1499191) (lf 1612349146651181126) (lf 3383707)) (node (lf 14966595743) (lf 1581121) (lf 2097368) (lf 10469629980)) (node (lf 99517413531813) (lf 8707854109071898083468) (lf 3326235) (lf 1695802))) (node (node (lf 1695919) (lf 1450033) (lf 14832803997) (lf 3342685)) (node (lf 100615582834835) (lf 34638710399003) (lf 16175145129) (lf 12214255623)) (node (lf 53328528777241) (lf 565315) (lf 2105569) (lf 13892911144)) (node (lf 88858040197222780681601030) (lf 15101206733) (lf 3522857) (lf 12885934144))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362001475) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875314855) (lf 5839167571) (lf 3326251)) (node (lf 2214731785) (lf 35737416605737) (lf 69825498701915) (lf 3342687)) (node (lf 118209782210711) (lf 11584834533905444192282) (lf 1941613) (lf 12886007872)) (node (lf 53328528744465) (lf 1630403) (lf 17248952513) (lf 131952670539816))) (node (node (node (lf 4630618117) (lf 15435874383) (lf 4630618117) (lf 4630618117)) (lf 97318121824393) (lf 120960574849172) (lf 3473719)) (node (lf 82814444134824463330082835) (lf 132504104607917) (lf 1585320401457250336) (lf 3424615)) (node (lf 972865490711134344) (lf 12953559221) (lf 69826438324271) (lf 1032199)) (node (lf 1335331) (lf 15637995657) (lf 3547567) (lf 105565196386356))) (node (node (node (lf 1122313) (lf 131956428636256) (lf 1122313) (lf 1122313)) (lf 33538393350181) (lf 14564384921) (lf 3522881)) (node (lf 46732801187861) (lf 1387141674136125476) (lf 7315677221) (lf 3539313)) (node (lf 8117414155484147122316) (lf 34638576148527) (lf 9445818464107210014928) (lf 126454038577176)) (node (lf 29140078370853) (lf 6241755205) (lf 3277079) (lf 13893025846))) (node (node (lf 253969) (lf 7449468967) (lf 53332555816989) (lf 3424597)) (node (lf 7822230220957885309074) (lf 1396146124410372118) (lf 130857454854310) (lf 3539327)) (node (lf 14966579351) (lf 11806208975238779502624) (lf 2105565) (lf 126454307012636)) (node (lf 774711505958748292) (lf 909391) (lf 3309861) (lf 16107044922)))) (node (node (node (node (lf 1597573) (lf 15435874371) (lf 1597573) (lf 1597573)) (lf 8486285992611741450374) (lf 1744981) (lf 3178801)) (node (lf 5436219409) (lf 62126769446957) (lf 69825364451415) (lf 3473761)) (node (lf 1261025489527685140) (lf 35738222026781) (lf 7584194605) (lf 1695751)) (node (lf 106113677910169) (lf 11953868503918561476612) (lf 3195139) (lf 11543199788))) (node (node (node (lf 11074183301) (lf 1032271) (lf 11074183301) (lf 11074183301)) (lf 1044931881915941000) (lf 1540278906820018198) (lf 3391803)) (node (lf 1220629) (lf 3691421747) (lf 9445746397716005191888) (lf 3391851)) (node (lf 32437539397651) (lf 103915996946589) (lf 131407076245678) (lf 94568200896536)) (node (lf 3422871587) (lf 1044949476048404616) (lf 3178765) (lf 13893009460))) (node (node (node (lf 10268778629) (lf 16107159664) (lf 10268778629) (lf 10268778629)) (lf 130304007577765) (lf 1777877) (lf 3227975)) (node (lf 117108525670547) (lf 1387141674136010772) (lf 195720318304292) (lf 3539315)) (node (lf 2080595991) (lf 69823216705567) (lf 811091) (lf 94568469331996)) (node (lf 3557105701) (lf 14832771277) (lf 3424537) (lf 126456051843126))) (node (node (lf 1302673) (lf 16040468655) (lf 53332555702301) (lf 3359063)) (node (lf 30238247673875) (lf 104465886920854) (lf 130857387475110) (lf 10470088732)) (node (lf 35736342749213) (lf 141300197630113) (lf 17248788669) (lf 98967321215016)) (node (lf 30239321546787) (lf 1958095) (lf 3309863) (lf 12885549120)))) (node (node (node (node (lf 1597587) (lf 1032259) (lf 1597587) (lf 1597587)) (lf 22542605918217) (lf 1531274456545771540) (lf 3391797)) (node (lf 10805715081) (lf 62125695639569) (lf 123160269275294) (lf 3375461)) (node (lf 88520954929301) (lf 35738221977645) (lf 131957301805228) (lf 14362001415)) (node (lf 123708011454621) (lf 1630279) (lf 3285391) (lf 116559775957036))) (node (node (node (lf 73735) (lf 126458065109076) (lf 73735) (lf 73735)) (lf 32438613270563) (lf 122060287959190) (lf 3195197)) (node (lf 46732801122323) (lf 3959873587) (lf 9445746396616225063072) (lf 3309935)) (node (lf 10404369013426501148690) (lf 864795044384964764) (lf 62129856716849) (lf 105563317338136)) (node (lf 11208532131) (lf 630851) (lf 3260687) (lf 126455917625396))) (node (node (lf 24740957921293) (lf 1433647) (lf 1777817) (lf 3244363)) (node (lf 99516071190661) (lf 12617949332) (lf 1892455) (lf 3219847)) (node (lf 10805829787) (lf 106115691372703) (lf 17248887001) (lf 105563585773596)) (node (lf 88253503491431971867082756) (lf 15906611405) (lf 3195163) (lf 548922))) (node (node (lf 1433735) (lf 12819226791) (lf 15101305037) (lf 3490135)) (node (lf 47832447000599) (lf 104465886920854) (lf 15638257833) (lf 11543830572)) (node (lf 53330676293663) (lf 1153027620231053472) (lf 210015244501054) (lf 11274838056)) (node (lf 56628540153895) (lf 62128917192721) (lf 3424553) (lf 123158187999296)))) (node (node (node (node (lf 872488965) (lf 14362001487) (lf 872488965) (lf 872488965)) (lf 1333088032240467976) (lf 120960776315076) (lf 3522869)) (node (lf 14027202705) (lf 106114751783085) (lf 53332690051105) (lf 3506533)) (node (lf 119307817394325) (lf 11658630518499585654812) (lf 69826572574823) (lf 15435874311)) (node (lf 8265006124671624773784) (lf 8486466157489704943750) (lf 3416479) (lf 131952938975276))) (node (node (node (lf 1122439) (lf 126458199326806) (lf 1122439) (lf 1122439)) (lf 10994736874783114616866) (lf 14564384981) (lf 3408193)) (node (lf 29138736029701) (lf 3959840787) (lf 7181492323) (lf 3441009)) (node (lf 85837127663781805736280084) (lf 69823350956091) (lf 1657386792661942320) (lf 13892780056)) (node (lf 24741763391523) (lf 1679437) (lf 3490065) (lf 105565330604086))) (node (node (lf 112711552868493) (lf 7449485359) (lf 6376087579) (lf 3211601)) (node (lf 117110136348821) (lf 34638307680279) (lf 1612349146651181094) (lf 3408255)) (node (lf 10671579287) (lf 35738356162593) (lf 1900760) (lf 13892812828)) (node (lf 95119098552453) (lf 1695823) (lf 3391773) (lf 14227767354))) (node (node (lf 927837191354318982) (lf 62125695688749) (lf 14832738461) (lf 3211615)) (node (lf 118207768879251) (lf 11584834534455804051498) (lf 1908905) (lf 12214919222)) (node (lf 35736342732817) (lf 581699) (lf 2105537) (lf 116559507521576)) (node (lf 88859811084653856798556166) (lf 16174948557) (lf 3195179) (lf 1695811))))) (node (node (node (node (node (lf 1106053) (lf 14362894422) (lf 1106053) (lf 1106053)) (lf 127005875298467) (lf 6107603027) (lf 3391789)) (node (lf 3288473609) (lf 26941055115281) (lf 69825498701911) (lf 3375457)) (node (lf 6715326495144419672198) (lf 1548349) (lf 7584194667) (lf 1597447)) (node (lf 53330676293657) (lf 1613893) (lf 17248821441) (lf 11275321384))) (node (node (node (lf 4630814725) (lf 15436734566) (lf 4630814725) (lf 4630814725)) (lf 128104984289445) (lf 1761367) (lf 3506487)) (node (lf 10134659219) (lf 106114751733905) (lf 1585320401323032608) (lf 3457383)) (node (lf 972865490711117960) (lf 106115557073053) (lf 69826438291503) (lf 1106046)) (node (lf 2617548835) (lf 15637979273) (lf 3383707) (lf 12080144436))) (node (node (node (lf 22541666164741) (lf 15033417824) (lf 22541666164741) (lf 22541666164741)) (lf 90673421238059478307651620) (lf 14564384921) (lf 3547567)) (node (lf 46732801122309) (lf 1387141674136125460) (lf 6644342821) (lf 3359091)) (node (lf 8117414157133615890572) (lf 34638576148511) (lf 9445818464107210014896) (lf 131951596797976)) (node (lf 24741763391493) (lf 7315497029) (lf 3326231) (lf 116560447045686))) (node (node (lf 385041) (lf 7449600047) (lf 51133398294557) (lf 3473749)) (node (lf 7822230218758660702340) (lf 1396149973036613654) (lf 1071984270166769830) (lf 10200743943)) (node (lf 14966841503) (lf 1441187619047604256) (lf 2105533) (lf 131951865233436)) (node (lf 810740302977712260) (lf 1712335) (lf 3162407) (lf 1032250)))) (node (node (node (node (lf 1204359) (lf 15436636262) (lf 1204359) (lf 1204359)) (lf 8486322024707295297670) (lf 51132995625029) (lf 3244337)) (node (lf 82209907429036952849055752) (lf 62125695672337) (lf 69825364451359) (lf 3490145)) (node (lf 1261021641035644936) (lf 33539064504365) (lf 16175177933) (lf 1695879)) (node (lf 123708011454623) (lf 14295867589) (lf 3227907) (lf 105564659515436))) (node (node (node (lf 13221666949) (lf 1695870) (lf 13221666949) (lf 13221666949)) (lf 1400875) (lf 1540282755446259734) (lf 3440955)) (node (lf 29138736029715) (lf 3959857203) (lf 9445746397716005191840) (lf 3457387)) (node (lf 50031738724379) (lf 12685058221) (lf 1974385) (lf 98966247473176)) (node (lf 6644097059) (lf 1044953874094915720) (lf 3162383) (lf 116560312827956))) (node (node (lf 92919001391241) (lf 8707709976289488486540) (lf 14564368537) (lf 3342663)) (node (lf 117110136283283) (lf 103915996881045) (lf 1603340847549022244) (lf 3252619)) (node (lf 6375596059) (lf 69823216672815) (lf 811059) (lf 98966515908636)) (node (lf 2751766533) (lf 15906513101) (lf 3473689) (lf 131953610063926))) (node (node (lf 1433745) (lf 11745452199) (lf 51132995575837) (lf 3408215)) (node (lf 47830433718291) (lf 12752183462) (lf 16175145191) (lf 11274616839)) (node (lf 53328528793629) (lf 1153027620231151792) (lf 140753327849660) (lf 100066832859176)) (node (lf 56627600613411) (lf 1712209) (lf 3326247) (lf 13893107776)))) (node (node (node (node (lf 1597603) (lf 1597566) (lf 1597603) (lf 1597603)) (lf 26940786663433) (lf 1531270608053633044) (lf 3424565)) (node (lf 14026940553) (lf 62126769446929) (lf 122609909481630) (lf 3391845)) (node (lf 119307280507029) (lf 35738221977629) (lf 1957999) (lf 14362402902)) (node (lf 106113677861009) (lf 12027664488512300269574) (lf 3293443) (lf 117659287601196))) (node (node (node (lf 188423) (lf 131955623329876) (lf 188423) (lf 188423)) (lf 58827831877675) (lf 118761685827734) (lf 3277117)) (node (lf 15944596496389) (lf 3691405347) (lf 843875) (lf 3342703)) (node (lf 10604470418) (lf 1564735) (lf 62129722499121) (lf 10201096216)) (node (lf 11476967587) (lf 12175328519692063703106) (lf 3293455) (lf 131953475846196))) (node (node (lf 24740957888517) (lf 3288719403) (lf 6376104027) (lf 3260747)) (node (lf 117108257235077) (lf 12148048020) (lf 61029808365607) (lf 3416479)) (node (lf 10805829783) (lf 105565935485086) (lf 17181769944) (lf 10469531676)) (node (lf 99517145063587) (lf 14832738445) (lf 3244315) (lf 1597498))) (node (node (lf 1433759) (lf 16040452263) (lf 15101304989) (lf 3539287)) (node (lf 84023517438318590189256710) (lf 104465886920854) (lf 15638257833) (lf 12080021511)) (node (lf 18143888220177) (lf 1153027620096835744) (lf 1720444884026638398) (lf 13087604776)) (node (lf 56628540137507) (lf 12396644407632502292496) (lf 3457321) (lf 126456722931776)))) (node (node (node (node (lf 1409359877) (lf 14362992726) (lf 1409359877) (lf 1409359877)) (lf 1333091880732508168) (lf 990910679573102740) (lf 3359031)) (node (lf 1204243) (lf 106114751783081) (lf 53332689952801) (lf 3539301)) (node (lf 7969714099905612644488) (lf 11658630518499183001628) (lf 62129856897071) (lf 15436144742)) (node (lf 8265006124671624773776) (lf 15637995717) (lf 3449251) (lf 11543756844))) (node (node (node (lf 1237127) (lf 131955757547606) (lf 1237127) (lf 1237127)) (lf 11678343330) (lf 14564384981) (lf 3440961)) (node (lf 46730922074117) (lf 1482805) (lf 6913024035) (lf 3457393)) (node (lf 85837127663781805736230924) (lf 69823350956087) (lf 1657386792527724592) (lf 116558433779736)) (node (lf 29139809902627) (lf 5436448837) (lf 3358995) (lf 12214362166))) (node (node (lf 95118293049477) (lf 3154468903) (lf 12765570287955625000986) (lf 3342673)) (node (lf 117110136283269) (lf 34638307581975) (lf 1612345298024710182) (lf 3441023)) (node (lf 12819095707) (lf 11806208975238779502624) (lf 17181769944) (lf 116558702215196)) (node (lf 99517145063557) (lf 663631) (lf 3440925) (lf 14362001466))) (node (node (lf 1187857) (lf 35737416622121) (lf 1008927826794610844) (lf 3277151)) (node (lf 100615985504407) (lf 11584834534455804051482) (lf 7449960547) (lf 475143)) (node (lf 53328528777233) (lf 680003) (lf 17248952545) (lf 117659019165736)) (node (lf 88859811120685952352403462) (lf 132506252353741) (lf 3244331) (lf 1695939))))) (node (node (node (node (node (lf 1204357) (lf 15033172035) (lf 1204357) (lf 1204357)) (lf 127005875364007) (lf 5704933395) (lf 3457325)) (node (lf 5435957257) (lf 62125695672361) (lf 53332690001951) (lf 3408225)) (node (lf 7895918115861830975622) (lf 35738222026805) (lf 7315742765) (lf 1105987)) (node (lf 53330676293649) (lf 5704884293) (lf 3162371) (lf 98967589650476))) (node (node (node (lf 10000375941) (lf 16107044943) (lf 10000375941) (lf 10000375941)) (lf 792726454291169416) (lf 1540282755446358086) (lf 3522871)) (node (lf 10403094675) (lf 8855234388183685070992) (lf 123709890961569) (lf 3506535)) (node (lf 1269787) (lf 12953559213) (lf 110620845065368920025317422) (lf 85772107743256)) (node (lf 2885984291) (lf 15638143185) (lf 3178761) (lf 13087703092))) (node (node (node (lf 22541666230281) (lf 131956831289446) (lf 22541666230281) (lf 22541666230281)) (lf 90673421238057828838834188) (lf 15101272277) (lf 3178821)) (node (lf 99516071190675) (lf 1387137825643986964) (lf 7315431461) (lf 3391859)) (node (lf 2214846487) (lf 69823216705591) (lf 9445818464107209818288) (lf 10201579544)) (node (lf 3020234789) (lf 5167947789) (lf 3375385) (lf 117659958689846))) (node (node (lf 9961593105864873607174) (lf 11879702699) (lf 53332555767885) (lf 3490133)) (node (lf 7822230220957885309060) (lf 11437260579116744491030) (lf 127558852591782) (lf 10201653272)) (node (lf 1318945) (lf 1441187618913386528) (lf 1941725) (lf 10470015004)) (node (lf 810742502202318980) (lf 1695943) (lf 3211559) (lf 12885450816)))) (node (node (node (node (lf 1335431) (lf 16107044931) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 51132995624981) (lf 3309873)) (node (lf 10805715085) (lf 35737416572945) (lf 69825364418591) (lf 3514795)) (node (lf 1261025489527685128) (lf 33539064504349) (lf 16175177901) (lf 14227767303)) (node (lf 106113677893785) (lf 14295801989) (lf 3252619) (lf 13087637548))) (node (node (node (lf 13221798021) (lf 117661971955796) (lf 13221798021) (lf 13221798021)) (lf 32438747504683) (lf 122060287959238) (lf 3506491)) (node (lf 46730922074131) (lf 3557187619) (lf 9445746397716005126304) (lf 3260783)) (node (lf 50031738707987) (lf 12685058205) (lf 62129856946257) (lf 100065759117336)) (node (lf 6644129827) (lf 1044953874766020744) (lf 3211535) (lf 117659824472116))) (node (node (lf 11342651529) (lf 8707709974640019669132) (lf 1843417) (lf 3162443)) (node (lf 99516339658901) (lf 103366241058964) (lf 195719646969892) (lf 3449251)) (node (lf 4228112407) (lf 69823216672799) (lf 679987) (lf 100066027552796)) (node (lf 3557138469) (lf 15906480325) (lf 3490073) (lf 12214845494))) (node (node (lf 1695889) (lf 12819226795) (lf 12839366271999406604316) (lf 3424599)) (node (lf 30238650343447) (lf 12752183446) (lf 132506789404841) (lf 11275395112)) (node (lf 35736342749209) (lf 1153027620231151776) (lf 210015244632158) (lf 11274764328)) (node (lf 30239724216359) (lf 62128917192781) (lf 3375401) (lf 116561118134336)))) (node (node (node (node (lf 873787397950718084) (lf 14227767375) (lf 873787397950718084) (lf 873787397950718084)) (lf 1333091880732508196) (lf 1531274456545656852) (lf 3473717)) (node (lf 11879587985) (lf 91880723694654925561987088) (lf 1843297) (lf 3424613)) (node (lf 88520954929289) (lf 35738221912093) (lf 62129856929895) (lf 15033171975)) (node (lf 123705863905425) (lf 12027736546106338197510) (lf 3326211) (lf 123156845821996))) (node (node (node (lf 319495) (lf 14228111444) (lf 319495) (lf 319495)) (lf 58827831894059) (lf 999917878962077846) (lf 3350935)) (node (lf 29139004497941) (lf 3691405331) (lf 876643) (lf 3375473)) (node (lf 1286173) (lf 35738356244535) (lf 1657386792662171728) (lf 13087473688)) (node (lf 11476983971) (lf 1695949) (lf 3326223) (lf 12080627764))) (node (node (lf 42334217805837) (lf 3288719399) (lf 6241869851) (lf 3342667)) (node (lf 117110136316053) (lf 103366241058964) (lf 56631493189671) (lf 3359103)) (node (lf 12819112095) (lf 105015575691422) (lf 2097384) (lf 13087506460)) (node (lf 99517413499043) (lf 15906480269) (lf 3277083) (lf 647226))) (node (node (lf 1695903) (lf 16040583343) (lf 14832804045) (lf 3359067)) (node (lf 84023517546408279781031942) (lf 34638710399019) (lf 1974505) (lf 12080701492)) (node (lf 35736342732825) (lf 1597507) (lf 2105585) (lf 11274936360)) (node (lf 56628540203047) (lf 12396716465226540220432) (lf 3506473) (lf 131954281152576)))) (node (node (node (node (lf 2483101701) (lf 15033172047) (lf 2483101701) (lf 2483101701)) (lf 1333091880732491784) (lf 120960776315028) (lf 3408183)) (node (lf 1812111379) (lf 106114751766697) (lf 1585320401457348688) (lf 3359079)) (node (lf 972865490711134356) (lf 106115557138605) (lf 69826572574767) (lf 16107044871)) (node (lf 8265006124671624741008) (lf 13356277897) (lf 3482023) (lf 100067638165556))) (node (node (node (lf 1368199) (lf 14362329174) (lf 1368199) (lf 1368199)) (lf 1417261) (lf 15101272279) (lf 3473729)) (node (lf 46732801155093) (lf 33538661834789) (lf 7181459491) (lf 3482023)) (node (lf 8117414157133615939732) (lf 69823350956079) (lf 132507192107185) (lf 117657945423896)) (node (lf 2751766563) (lf 6241787981) (lf 3211543) (lf 13087719478))) (node (node (lf 112711552966797) (lf 7449468971) (lf 1810525) (lf 3375445)) (node (lf 6641530511650192507012) (lf 1396149973036711974) (lf 1612349146650951718) (lf 3473791)) (node (lf 14966579355) (lf 1441187619047702576) (lf 17181769944) (lf 117658213859356)) (node (lf 99517413499013) (lf 647239) (lf 3490077) (lf 15033172026))) (node (node (lf 1140957193) (lf 62125695688745) (lf 1826911) (lf 3293535)) (node (lf 118209782161559) (lf 11584834534455803985946) (lf 7449960491) (lf 1105978)) (node (lf 53330676293661) (lf 811075) (lf 17248952513) (lf 123156577386536)) (node (lf 100616656707747) (lf 16175079633) (lf 3260715) (lf 14227767363))))))
set_option maxRecDepth 524288 in
private def p2296182 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13c427b88491096199e25a86158a16132a2d0c2ad058a184c2cd863b0aae113c42289d908a606143a343d98fca205441683b90f6e26e415682c50c32168433386150b3a1774309859b0c7627543fc89db108a218c2ac83d908a21d1a47cc8f9099d276e234817f13b2155422089c99392104a4ecc4f709f6212c3c2829106cd27563f28815105a0ee43db89b9055a15ec4e8876701860b1430c868f0cce275422f8413080620fc4ebc4410ab127563f28815105a0ee43db89b90af627443b380c3055a0b1430c868f0cce274c3a386150b3a17741ecc5590aae0f64227884487b311a40bc8417027a0e1402883a707b1274e229855893a3214c194856c93730c1c4dc89cf8af61fe24e6c2ed0f9d272e19a82ec888b11142ac49c9880620fa4e3c4510ab127160b3817702fe1d1c42284510965270e193857b0ad9224e3f282ad102a20b444983b8938303fc17748938ac214444dc88930f390c061988300937f040417849bd817e1052180c05f0286093c093822d060126ee23f84ae822f045c11349b9905a2054182830f061a1d9c3ce8853136f14442b641ff83fe0bb232ac30906bd164e1da85930ca926d6074893c9367017c128443b83de0d0c16f426d871a10ec20d41b784da06dc11e415b82b604d22e7c68f0b9d26c617882ed01d20cd4085835d135f21d42e549ad861a0ab444a49ab81fe0bc24d4c8630ad9269e0f982de934b132426884b5039e072c3cc84f30ed1268e01a803705c526860f982168cd702fc16541e78db219aa0f0c1e10012079a4cfc195054a0dca044c089042e098403385ad0b1219641fa499d812e01ea4cdc0fd00f5266619e835e932f1d6c4cac7570771035606a84209327025c135807a9323162432783b4931f1034264498d8a3612142ba498b855a0c1c1614989896a132a4c3c6d30b15261614a83f30a79260e27a839a83430cf428d88568337066c03581a093030214041836492ff057c249497d880610a24bdc4b509b525e643882c28cc71b3c33144a982aa12a24bbc34705c125d628d853692e70e6421c46518ca20ed24a6c0db1299177e2d085de92e3033c4b7c32f05a525b63dc830d0f1125ae1a387f892d318e42d2862905f9259e19e87e48b33166432b49658a3614ea4b1c4850ae5258606782d292bf13dc2aa495d860e1dba4adc0c905a5256619782d305a2032442c495789f623aa1fcc3f90965255618983070f15254e183875091b313ec498422b845206cc115469f91b21a7a4a8c89b0829253e068894d88f2107a4a5c453124d252626786990b3e185c1654947865a075c16b494583ae23ba2edc6d50bb5250e47982ca9283143c2b6493f859624ee49d8612927b0e6421a493b8b3618ec1b34887910e134249cc1d911dd24b64968902926f15dc2ab44a989520672474c44f11d124d628d87469267112c2ad49318af6155a497c51b0ff124b61d783ad071a1002495c2ab058d24a622689278af61562492c38107060eb2491c2ab05bd2486209891f8d321afc33242eb84020baa48ec2691237055c03d49198af21fca175c35105d5245e2cf8616922b0f941f383ae8c0f1afc3034913853a01ea488c6b9121f1b5434a490d83aa0b42485c32305a12426229890789f6156a482c4530ab5240e1d783ad07920e42480c59d0d1123fe201841491fb16fc2e9c6d30ba523ee36a860491f3152c20a48cb9196198247bc0c705a5221e443869491eb167c34c84ce91e7217431d48f18b7e17ee36985fa91df0cb416848ed910e176a2afc4fb0aee157a400c801002d23ae22785790abd23a62bd855e91cf0ffc25948e58d9e1a5a3eac7d50dfe005a2ffc5d70d6217fa471c57b0f4517a635885e8915722ac1af48e18dae0d8a46fc3371101237645b86848bdf21f42f748db887a156246cc6d90d6d235e08588d58c3a1b642e348d380ce0ed42d786d30ca1234617682f102c2041a467c6410d1b1a3c34648cd889a156a465c6d50d0d232629c856f118f22dc35b48c5819a0b4a455c6d70ae1227e1b286d7913e1b5a321c643115615ca351c6cf0d45230e19182d28c4f168c31348c1862a22fe0bf8360917b11a40bf84a0917715ac16948b982fe0d8a45bc6d90dad22d6148836491671a8c36786dc9163056c0548104915f146c29c48ad890a1282455c5a30dc522a636e86218d9e1882453c429114b1b74451c6cf0cdd22860c28364913f1b6431c461b8b46186a44ec6130daa172244dc88b0c311b1636285509133019c02485ad0da2169a44bc64d0b6f019c2cc85b6912b070c1614893839e0b0a433c8670825224605582d2911f072c161488d830a0d82445c5a10ccd2226128824d036a08f2443c6d50c752216226855891071b6434f4881850607cc1ae82df10ff18e443ec6d90c3921ee00b820b014a0bc243cc00710ef00440f144f989f2155a43ac6cf0c79015609e813b00aa04ac09488738006019c2c586d30b5d163e001858d8b1e1632438c61710df1afc34c486d85560b12435c5a30c8521a623b83b890cf18ec432c6d50cc1218e23983b890c3000c1da858d0d9a194a42fc59d0c29217636a86128c1716b4368860a90b70764168485983aa077400b44ef89de080c114485783e6136c2a682de90ab03cc215485388f60ee2428c1f70a3a136a235c3ef08d61292427c46309021282426c28b06bd) (ReplayFast.packedGroup 6 0x25fa458c03d1161283628d897a941710e440e4a09873213824c3c40301e610a22d9c5b300cd16fe07a8003130e16fa2c5c58b0005281e055813e8c631914318491d8c2218a636c86288d8b025c48e46038db21b122ccc0b310e5163609880030b1a17521dac23b076a16643014a0588fe10ba000c131000208ea501c69505890f4e1e983d5049927b63ec89ec8a8f072c39443cb87960f4c2a34a018a2a13aa4ffc06d00d60d5a4fec1e905bd10de1cc84369323264432345b38d6216ca4fdc2ab134d27e63ef87e5090a1f721c8c381072127de1cc842e8beb0b1c2fa821681f703ec21949f58806104a4f9c35306a201ea4f8c2a5122527be07f812293db1bfc03d49eb81d227a623f84328b0f1b442c38002920303a41c9842a8b531b342d4466f81e605e421484a1120219ba4eec29f06d9226e162889b0825195e32b83b493b302fc44e49d58396087a4d0c4b51342184c265489d8222227416249cd855a0c1c16249c5825e20da4d4c2ab05c5246e17882ef04e6246a4acc45309f6013c1d649218a2e218248bc33705660d7443f864e90d3113c2ae486781de03ac4394859839624aa34bc2c70d2b153c20945f5922e17d2330c43f0ab1193e07982e08c3b0a8414d807a8c170a5c302c60b00cd17462c285588b971b3c2e545a38b4617422f9c4490ab116be2d780668bcb04bc41b85dd902a20b41dc838d102a20b4097883710d2112c20d45a58c3a169431c83608b3b07a41784589896a13622b4c32f03b3036c16940a7814e04d20adc185108904be0ad812f03b20b421d3c15f026907660ec87850cc21fe40ad8305065e15942b4832d0ece1e742ab81c7074d0ce627885548603017c127412f82b60c041978137037207643c286610ff2205441683b907761f9439288130e4620ac16980ab0192033c06c80170e8e068c0eb81b30f3a0c2414185890b3a04bc425850d135221140c283388b3b19841af87f88b37113c2ac4589866a0cdc4e6412f8a1618e431d863d0b4a166c2ce85bd0c0a1a542f982450492132c268821f042e08bc11a807f0046152c2a684b500b216ac2c485870bca193c00181fd076a03ac09780a286730a0c18488130e4620ac4d887cf05660cdc1ae86390c7a16942ce86290b960bec17e8853022208bc050814b008a011c4394301837219843fc815b0fca1d9c18583390aca0cb43ce85dd108a05fc1808556874f15641d389c5060313dc4ec884b0c76142c2cd86950601177622785650ab1167e2cf85f4867319843fc81d90f0a1d9c42c84410672219c422817f0fca0c2c0dc815b08161c9440a82d30ab2156c015857709e22764070884b109221ec31e82910f9e16742f989a0867319843fc8867108a05fc23487e5061606e40ec878502b61c944098723102a20ac16985590ab602ac01580c70aee005c42581a303ae0a443ce850b06021a5434b859b0b3a18ec35c85dd06c60ce44c2805490cf15e42ac485982b60b4c41f84030ece06e40ad840b102a1c94055802b10b2038400b81d70f3a114c2ac855b0aee15e442588450a1611a4490830090b3056c06387470cc21fe40bb81d9002200ac0558403102a20b41dc81e30a2219843fc87e5061607643c288590aae15b422f886713b121662bb857910962114148846910ce0d9a0ecc6610ff2056c40a87e50e4a13ec4ea89590aae156c05587670aca15dc2bc844106160b444258845107e076442c846902fe100c3ce80a508260a2c4ee866910d60d8a4f3c20305d926a62be89a88cc3198446c878493cb166c34a898893a306cc468487b8022029443d82f104e60bba330c15b0646198416849c982f202e44e8466182b6198419189c893a311a425284130a6a152c26549c984f2205441683b90af6155c2ac836d06ea13dc227845302ae212c143879d0a22270c4e883d5033201b4444466183721982431c3cd079615b2330c661042e07a40ad83230e4a15ec2ab855909e21104229884913ca268446887ce8cc317c42cd86950cc21e742bd88630aad19862f8859b0cc2205441683b90a22056c191857b13861564169845f088202ac4e449e583d207cc3e782f1014a0b4a4f1c6cf0be5233e46784a493c315dc27c49df8af221124edc21f06ca21d643a85f293ab155c2b282d2937306e416848938726139a34cc30b0d31194e32983b48d3305dc1b045cd822217d435f85cc8c27243c2f845a1865e1d9a2b0c0ff0869056e3db8815105a0ee40ad85030ac21444449879d0c2e073c2cf86990602155a1ecc49b02150c0627885a10995056e3f28815105a0ee43db89b9055a27543fc83d90aca15dc2bc884b108a056c180859b0c76276c30982c50c22169431489df13ba0d7a4efc27905161e744ee82fb06c208b40bf824d00be1d9a4eec335066e0bbc3e74613817e24143a3430187b2158c4ea87f90fca205441683b90f6e26e415686130c56262c16281b9039e02ac061879d06021d9a4edc0e90f6e1f941568815105a0ee44dc89d50ff20f642bb884b02b615e442285c90ab6114c3a380bf10a70614085415b89e213ec424878503960a4416186130b3617c431d821713420d7c0f489cb0f9d02a6054815a8b4312d442443d98f6e0f6405f89d30e8d0f664ea87f90fca205441683b90f6e26e415682c50c2e167c34c83d90ece214c2b683310f3a073c2d0855510c7)) (q (ReplayFast.packedGroup 6 0x1d0439f846902fe12842428746942b1c1c3fe8774925b07bc49647758eea15ec48c875308d21fe4408c4410fe2100c50a47758eea113c220881110092856242866e9023100c40884690cde284e242812e8eeb1d343ba875294231f443c787a090231fcc3ba87b0900b1fc43d7877586461dd23fec28307fe113c22087fd0ea21d843af8185122d1ff614180b902ee0d9c31c863d0b96044408580f30fba200c40d83371279163615982fb05fa15cc119845b0b190a263838289100a204450887fd124e1eea48cc57b1231284649387709023249c3c647fd8ffa2042402c9270e651ff63fe83111009237e117887290231ff42ac857b0af215dc3f387eb0ea61fdc3fc87f3017211a40bc8809142213c428588109013202446f80f30fe128461a38043141e21f449e8976941f197c3428417094a0e141f683b0927b011c02282b310fa18a416f8705125b07ac43348df868e0acc404811101d2171c43e887b934e260c3fa4815838e2622408c7f7050e1fd4406c1c71341202608688d512ed201649387528ffb249c3e847a793c61aea144c70707fe0a243c4876d0e5e1d3c141817706ce1904346863d0b9618ec48780b902161e9c37b85790f921f3c23488ac8f4f03a43e386f70af21f2423489e909411bde2aa84f109ee1f2c3e686cb838e199a144c3ff051111964d3855509e21e621ffc8050e960c243a8428985121d2c3a887270e920a0c159833706be18e443e864f134e1d7c3b187110ecd0a2623287690ede1ddc3b9872905660cdc34c80b902ee18e431d863d0c7e18a42ed8865121e172c2f0810b02220a2437b801f004223e2144c28900a6021c09e84690efe15e425983ff0f4e1e0a232c4650e561cc439a86e50e720a0c159833706be18e431f864110fa18a445b85e10d1a269c38287430f7e1fa43a0874508d205fc2358747094a128417d8489090615c41f984ff11a5119605c817704621e2c15983370d3218e431e887d0b96193c4d3810b0f2a26d43cc423184620cdc4b34231817205dc14183670c7a172c0858111008e0114019863b10ca23ec31c887d0d9608c415a87fc84631f5c3e980eb050602e4433858f03de0b7c2a7841308da119432981c70462141c12246cb82ee02e414183670c7a172c0888047008a042c320868d0c76219431c862910fa0acc36587050ffa03bc07588090dd615e42aa84f11046202c4334809817211a4252841707ba0de4433480586160c5c3c546f78dee200611982fa8def0acc37b88668ffb07ac16f47e98aee13b42aa47bf8af212cc2aa83ed09da1d143d3c50b0a791c1e3ed87ad0e7a1dec3e2875d0f261c1c39b87ef0f1f0c8c2bd87758ada24c41b783750a820d5e13483570eaf01ac1534737862205dc14189170e331104417471192ee1c3607489828e13071c10f47078f261d743bd873d0e0e004438487ef0646078c168470986220acc19b869902ee0a0c31c8881122e21f4419882f127a03a44bb88368e0f1d74188873d0566038446187ef066e1a640bb82830c72220448b887d106620bc278839913fa139a382c2b30def08bc17d46f38eee1dcc43946eb900e207c38b88728dcf0aac36982c510ba187a36cc2af0562163a36ac1cb0e911b4e15582e08da3004c35746cf80261af2044c14901111b36006887a8d970acc46f40178e42005a364c7190d911b1e37386c68d7f1bec35f46bd8e061af2358c6f70d611abe38888008d5b1c5435746ab8e3a1ab2352c6eb0d551a3e39286a48d031bbc34746378de61a02254c3e709510ee638683b8806300c431b438380820e0a1bbc70706ed0e6e1f3839a8cff1c3433f439787be0e5a1cac3df07290e5e1bd8396872b0dec1ca43b98e120ee200ac0150771002e00583b88027004c1dc40179022005a364c809002d1b1e39b80168d7f1efc00b46bd8fd2005a358c7a7002d1abe40280168d5b203400b46ab8eae005a352c815002d1a3e3ba80168d031e3c00b467f8ffa005a31bc705002d0e0e1c1801686ef0ddc00b43818702005a2cbc6370b2d17b631b85ec8bb318dc2ec45c58c6e1712033c68100cd000e34080028cef1a0433f45918d621642328c6b10d5d170636685c08c971b3432546458da619422c5c6d30b1518ce36986328b5b1b442d645f98c8a17e2304c6450c1116ee36785ba8b731b542dc45b58daa16d2315c6d50c5516c634785b08ce71a3c33945018d7e1402046c6bf0119178635f86bc8b7b1afc352445d8db211720d8c6d90361028e36c80a28aa31b2c2a845bb8d9215422dcc6c70aa1140635685008b6b1aac280445d8cee11720d8c5e10361028e2de80a2811b16e404645b18b760232033c5b500cd16b62d680668b2b16c403340038b2a000a2c8c5910005165e2cb800281130f74044405586220152492c925125921ee009887a90cf00d443348df8612237a481c9251205226601988989307110449e44a98706260a04cc099095125de159897683fb00dc0fe41f9806e07e20fdc03703f50fde1ee83f68a4f0f8c293449187c212421c5c379071501260198048872f00e41cb439580720e521fac3dd07e903de01a80f681eb00d407a499387d6264a200c3e50801041e01e8106820b00f4082420b807e082a104c03f0411083601f820c89270fa4249452987d614a224ac3e909290e6e1c1839a8a570fac295497f87d2) (q (ReplayFast.packedGroup 6 0xb6432a863910fa193c4d382310af202343db883f10920cbc06c813f116225fc1cc8a4d0861023619b86550c7222dc314887d0c7e0c241598137011a25dc4d1832f01d603bc3d2858c84630cdc15986550c7221f43278231065e275c3d74231866e195431c88b70c5221f431f808d0bc907161ff81c50ea21e2c3ed87310ffa08c20e2c3ff00c200641598337038a15e42bb82890e561cd437287390e4e1d043a2865502fe18e4320881110fa18a4346812b025a0b7c17d846b03d608d443042898af20a243a58a290f250a261448767144620da144c337056615dc2bc89690c7221f44d3864f116e18a41ff8977134603a407580ef0296288c41789831065071619b82b300c200640e2872b0e7a1c9c50b86550c7221f44d383390e85071619b82b3038a1d2c3c98699143218e443e8464838b179419b86550c7222dc314887d05660ffc4bb89a30ae203ac07783e3029607143fe8736838b0cdc15986550c7221f44d3863d13c60a0c1ff855509e21c24405893c82971d542c640618512052c1db806f00ee1eac030832f028a05040648134829722040a5878b0e621e844b3828311e215e43ef81c50fc923c619782830ada179451683cd07ae05140a080c9026a057c25787df038b06141b28639088222dc4fc8572829704dc159833714721cac39687350dca1954197863910fa22dc0a58579147d052e19b86550c7222dc314887d06120acc09b856d0bca140c408897711e202840a581c50b1928e619b82b3110228e419787870caa289e31c887d0c9e289a527c577148713b42ab4a39866e0acc52185790aee25a431c863f10fa18a445b864f14722936220883e811b0cdc18487050566269c3278977134615c42b980eb01de0232521c3370ada1794521887d0c4218e436e86550ae611fc525850d079a12bc4b44a4b8026005431b4a43866e0acc32789a712ee268c16f80eb01de07bc52184410f292926276850d09ce291e0098015070529163cd84ed09c5290e32a86390c7e18a445b8571011a15ca440c881026e1cac398828306120acc19b835f0c7218fc43e88b70bc2269c3a187bf147f1d043a389770ae620440a8848509060284512c13111fa03d2440c5590af215dc51f82b3066e28944b487870f621edc31c82830612061443e8917110225dc3d78a418e1a1eca51fc78b0fbe1f943f18283030a0cf451ec3650c7221f444188b703421f8427885730ae227e4504c515141128ee32782e10e1a1f72512c32f05b20acc19b89690c7218f431f887d0c5222dc2e5864f134e28e441f8845109206141cc8a25015604fc458897f086128e619b82b3134e193c4bb89a305be15c42b980e901d603bc0f7808d146f1e544c18798811b0f8c09b82830612204417d812708b608d40a0813100a2175c2e986510b6619ec2938047030202341f98490943f140c29e49698caa1e5c3cd88b5830a22d2478c283061220441af81270c76050447d805104912046141830912d20d7a32ac2830ca90a2616c82888e2315ec3fc891908d220421dac3470566287c4bb40238e220ed4398872d0e7a1cd437287390e4e0acc19b832d061628cc2bc8577128a1d043a387450d8e11a40bf82911332027431c863b0c820b4c43e86290bb6219434680ab05be0bf409e8417094a07bc0f581290102008c43943b5876a23c43a887a102ee0cb451785790aee1f7c3f287e308d20cf414883650c821a342508a35888227e2478c2b3066e23c42bc857714521d843b2818505220d9431c887d0c9e11043af4a29866e0acc0bb86990c7218ec31e864110fa21942e5868d144123c6478874d065a28a2478c337056605dc34c86390c7618f4320887d10ca172c34688f0944f11043d748f1889e28821dac23f0fb61eb43ff88170eba0acc19b832d061605dc34c87070c7219042bc857710fa18a445b868d106220dc41a846b05f60b7c17e857104be13fc0f5812d07691c46388823f144e1cc4396872705660cdc196830b146615e42bb87410e8e1d1414889990c7221f431488b712ee0b7c17e82fb0ae215cc0f781eb025604a427f823b090a23c407a4a338ada1444518c01500261b1a513ca270ea21e8405c8177065a28bc2bc85770fbe1f943f18469067a0a441b286390c7618f4320887d110621942e5868d0342105c08884a509421f841c2804307da27e41cc83a8945f15b42888a2d802a004c3ea4a2785660cdc513874d065a28a42bc857714571d843b38765030a0a441b2863910fa193c4d389770ebe1c343b14a298ada144400a80130d49289e5118558944b26d40854a2382ee0cdc34c863d0b960acc31c887d0c821a3431d88650af2288605c8111021601140238a2108d2129420b83dd06f2287a510c807103e287e49682de943b27ac25047118fb61cf43ae82b3066e1a6431c887d0c9e269c41788330e2220da383c56d0a221b4600a86d085130a24383876b0ede1db43a48a1b0f1e1dc250dc72905660cdc34c863910fa193c50ac4410ef91c1e1448707142a1e1c395878914321e3c3c64a198e9602e43c583370d32113c220863d0f2e1e542e580f310a528561448707142a1e7c39787b90e9e284c3c787ba94270c44141817706ce1904346844f08821f243e384691426128250ac2890e0e2854398872d0e4e285c3c78732942f0cdc188828306be1904346844f0882) (ReplayFast.packedGroup 6 0x12142c9c9d70fe105f6159817c8b1b0054009800b0d791196159857b123215dc3fb87f902fb05f431086dd063b15cc2b884850a2a146c3f887f5073213c427040018496049c000857b12d5092e3d188e30f560c9c4e1816d811a144400a80130d61000611f81270af600043f74127865a15b404f8375049623ba04fc56d0a221fb404680150d9d00062bd89190aee1f9c3f587f90fee049c000858d0566018c3f587e70e0205f4159861f0c4a18840b6862b0b9e1b742eb82fd0ae6053422d809e80030acc03187eb0e0205e40b881830b66019c2eb860102fa187c310862b0dba0bf417d85730ae2116c27f8000824f0acc2bd87f90aee1fdc03189190fd61f9c380812708ca0c742c6c0b90e2211a44048043008a011c1da887d0c42283c36e84f10ae2146c3fa44658566018c3f587e70e0218d40b6817d8c9e269c4bb87f10e1a1fd20b6c6250c421a3436e85730ae2122424185190b66164c1f984670949049e0bc817103060c7431985ae80c707bc28f82df115215c202ac2d90e6615ec02e878f00aa0d1c3a340558e5a15ec02e872b061a0acc39e88950c2e1784308862910fa1cec39c86e50e6a269c3828743004e1c9c061806300aa11a409340558c32177c3088629027a014c400805480c715ec02e872b061a0acc44a861110fa185c4d387430bc2018c093c74111620a1c22787be80c7184443e86290af601743958705116e1ce4372817d02da16cc2e18747056625dc2b982fd090a04ac07a4027865215b417e8127027e050401383d70026039202ec73b064e119200cc0190556018c3ed873100ba16344aa878b116a0a0c42e863b12ce0d7a34ac9870fb916361558065060a0cc445a875110ba05dc31d8361067a04ba032c7d90ff9018e1558307066e01942c68695116a1c3c3ff88170f2619540e18639058221f431488b7016e02ec03188368d2b0cdc308885d10fa18ec32789a70caa0d841af87950f32061414887970b7e1e6a2c6c3070e5619540e2c63b10ba2252032c307055608fc2c681c50d2a22d43ae80b70582072403248b5817e0b1234ac3370c22217443e863b0c9e269c34c836106be1d7c3b1818505221d843b285bf887e1fa20e2c58d047e0cdc18382ab026e0cc40e285790aee16fc41b86950c7221f431488b712ee248c17d82fd0ae615c407580ef03de07ac27f845b0bff04c42ff823a8b7f0cdc18382ab017e0b14308885d10fa18ec1b081850b7e21122c6c337060e0aac39e858d0e4e030c162861110ba21f431d89a706c20d7c3a1817f05221d04458c7450af2290a2c6c73b066e0c1c155833108ca15dc3a387450522266431c863b0c52217417e82c5024e281a031c97701d6163403183b4910313c4359c4410aa901862b8830304be13fc03386b30a4d008e0eb82d080330184011833100321f64398805d0ffb0234517405d8af215dc3ef87e50fc6061419e82911479006619880190e5a1ff402e80d902891ff6198894512b61b1a232c08d1465006619b8331038a15e42bb8465003201740a280ab01b21e943d487b10f6e1ed40c2829106ca18e431e887d0b960ed4023811088cb15dc2bc833708ca154c39b818510220a441b2863910fa1cdc0c2833710220a441b282b30c9e269c52682df03d21ff2408c3310f6a25144ad80168ffb18e445b85710a2a1104271883a8e6f0cc43d889450e13256c36444658aee15e4198823f08ca0cdc30f86230c4a21f4310862b0b3e173c33986390dba1a543848845116a212a384c337056604dc16c85710ae60f8c23f8709030a1214244848306ca0a3c13e82910f6a20f438f80670b6618042eb809f060613fc11d81a3002e032409f88b10865027e098809f01d6042a384c3e3066e1c5c42182910a3e146c28c836502de060403385b30b6e180433e864d0e12124420180f3072e10aa384c2b308b60c0c11d81eb034e085a34ac831116a20d2232c9c5066e0acc4d3864f0aee15e44bb82df01d207a423285bf030a0d94148883d1306211a2dfc2b3066e25dc07489a70c9e20e44c1884088cb18e445b85710ae6145423f843310760ffe27884e284630fbc46941c58ada179428185110a1e08c404681c50ab108c619b82b307d20f941f38829095e0a44410818506ca18e443e89770c9e03a450541c5866e004c00a8017052207141c182b312ee193c4d382df01d21ab435581e9087e10e4275849300ea14a20e2c62310fa18842f086390dba14f41b2857307da061423f84af0d91008e03081c50ea21f643ed87310f4205dc05c8023065a02342bc85770fbe1f943f18469067a0a441b286390c7618f4320887d10ca172c34686951441071603082b3066e071439687350dca1cec393832d00460c2c00c808d0af215dc3a087470e8a0a444cc863910fa18a445b897705be0bf42b98151014207ac24285be838b018411881c485af0cb40ef82d0846315dc2bc8337056608fc1188023003201945118a2a80cb0cdc159870f0ffe205c3ae883706161a6431c887d0c5222dc4bb83b505be0bec2b880eb00ca07ac27f82898006180411d42319032288c3ad41c5866e0acc0308559038a008c046832d0e9a289c34c41c587d20f9440c875b095e28a2046c56d0a22002a030c061038a023411887a0811b0234118872c811b02343c38231865e03640a2802905ad023619b82b30032)))) (q (q (ReplayFast.packedGroup 6 0x17dc2d044e58522259c4cc857909ca239e0dc88ef05aa02ac49e8185128218e431e88b70b96214c07482ef066a239c4b181c70f39239e0e3879489cb0a444b389990af213942fbc33506760bbc176884501d207a40c282170bee167c2e7863f10a60d9c055830505a51396148899909e2239c31c863d03ce22dc4f18a070806139439289d089cb15c428a821703d20bc448084e4940f1c544e8c21703d2234417880070022029416a82d3065a078a4ccc5790f621edc3d7833b090a190c4734967852215e42158967133206e449e82d105aa0614182832f015625044d8863d0b96214c07482ef04e6082c4d1c011001203824ccc5a112ff0cec09745a192ce0a442bc88e70c7218f445b85cb13c6085c0f482f101d225fc1a1884510a602ac05c85a105a525fe4208853015602e4169832f0ec525ae220855a92cf0a443db87b30a360cec2b886d711cd2506473836706760c1416887b6927b06e43d881c711de1e5a473c5770af225a41af83650d320c140c287b10ec21cdc06c82d285bb0a442bc87c90f9e061419d83650c7222dc1a187cb05ba1c164b187c685bb13c42bb839904eb138427382750a51017639882dd0e0a239c39f854700ba1d1443dc4f70aad017620182ad10f61ccc02e872b0aae142c2788743096a132c301869290f70c1c148887a926b15bc478c8a5084d239e38289d6916311044af489588c2119c32b487b9316217431d835f06761d1a404c33b06be201636b83428b33061c0de81c90b311c162bd85770e661d1c3a2830706760a441af863b10ba151c4c542dd8e5a0b7438247fd8056078c00889d08e0b155c27b84f10e8a1d0c3fe84b50e0a1efc265890f0d7224d429c47fd850e0a44093872a8f7f06e40e388ef0e551c16281850b0ada0cb439542dd85ba1cc234ac2d5065e03822efc5190c890b762bd87330aee1d141488747067615e43a082dd0c7222dc1a187430856258c39f442b88820f66278855a8687146c2b842dd8caa0d7c3958305061623bc0eb81df05a61c9c06486c6827303cc15986110c3221f40f385cf0c9e0b8c215810d068a0d0c0f98047026716543258396803303cc20186110c32079c2e7888b130e0f64209400180320b6400087d10fb61cc42bd863514221e2c15580bf03860b1c30886190c2e21f40f385cf0bbe222c346859f0c0e178438287e50af618d43c587d70dfa1f641a7834d05ba0c14194875102661f7c09c87e30e220ff425784b308fe10fc34a4711801628b209cc50b050e04e43ee843f096614fe1f6853c8267052c0bc84690b66042c250813b0bae03ac241813285bb0cd42bd856d06e2140c13c82dd05c607a40f987e10e221f8c2a0853f09c50b7616e82168e230b8c0f481f30fc21c1e29c851507fd1c162bd86350f16070c15580bf058e184443e89a714761f8231ac32700c91806193894088cb019c2d986010bae08ec098830282fb120c24488d28297011c0c1811080ab0444085804710cd000600c8055000205f40a5413981e604e4171810d042a09220d8c233097a06c2160c045043504e620180f3082604e408540a3880e03ac051414b88ca18d40a585e4850b0a14029824882970acc0a5867d0f26070c160861f0c9e269c4bb882f0e1a20ca160c67d0f260c3440c82bd10ba18ac1608027016e1d7233ec819064e1946046870682970acc38287750c22186443e8629116e173c445868d134e248c2b9857103d214540a58651148a1e62328c92303de25dc07780eb0566269c327830d05f60bf411a85270ca2116c33e85d709221efc09846b18f221e6c286871082970acc38287750c2222dc2b983e110fa248c0f5897701de15c44d1864f0c2e167c30c868d1116173c31480630a321ac4182832905f60bf422d814b092219ec33e85fb0b6608ec14280470386087a0a5c57305660bf422d83e112ee03bc07589a30f7e1d2c098814b0bae01142d9818313b11ac615987750c2222dc2b983e110fa25dc07489a70c9e185c437859f0ada140c51b81c30d611efe24b817914411dd605f81cb058d1c460058a4a8e0b02fc15983271386140c288850f03960b1c308861710fa22dc2cf886f134e248c2b9857103d20f8428a86b1108e20a4275808d148d1ac6268837907120ed40238293043d18d623287ef017e1fac3f382b30c6a1e3418681c3135a1b9c308861710fa24f42cf89a70fea155c27687f7050e087a31ac0bf0566027c18288b50dce184407480f310fa21ec3f844ad880e104a000c00102fb0d1c2f2400180020b640be878f0f6e0b643c787ad08ca0acc35887b1095a1ed436783290eea239a256c2d90f1e1e1c14384ad0c9e1c1440244ad85b21e3c3c382870c4618842f086dd0ae611fc25684af0eea0fb419486348d9f1eac2b6850d0b7d1ac616c878f08ca0acc358864f134e25dc52088048d630b6431086dd0ae612144eb88048b7f0054009800b0d6105f600087f902fa1fcc23282b30d9e1fdc388864f134e1fc42df87f48e23188436e857308fe113c25646cf8f1a1fbc14386cf0c9e1fc4382c43f096612b428583ed08fe14f446385728d9f1e3414387a305b2188c31085e10dba15cc23f84ad095e1dd41f6832f0c6b287c2b6417d8ff211943d187ef0fda0acc16c817d0fee18d44d382df0fea07a43f48775065e15b4286800b149118d631086dd0ae6) (q (ReplayFast.packedGroup 6 0x56e05f857b0af215dc0ad884b0fc61fdc421833b139a0c1c0c2869591e60d820adc57b017e056c48c89cf0e021f9c3f587d1055a1a5413f829312ca072c16386110c32185c45b888b10de23e41c384f10fea12d428d894092cb15ec34a829304fe0ab44e789190fd61f9c38080bf03960b1c30886190c2e079c45b888b10de23e41c4896b0fe2100c24289630852180c1a580ed097221ca34ac2ad139e24642bd87eb0fce1c0405f869503960b1c2fa86110c32185c45b85cf111621bc0a588f9070e13c43fa84b50a3607c44a0c4cb0ade14140be4695855a273c48c857b0fd61f9c38080bf03960b1c30886190c2e22dc2e7888b0b3e21bc2f0814b13aa23e40218385070e1a543f8840312c6180c2098349069612dc23088d28d2b11041d683b107320fb44b287f48b9b173c346844102db2874085415b8af202fc148815b0dfa1f4c3eb87df0fca17344fc87dd0d2a100c07680f1030a0a440e5816d008a011c4a086f70b2a0d9428f89d18c7222dc2ba49418c961b642c782c70bea18440f681e7072e109a2e6c1850fae1f4c37e8291017e10942e681cb02da011402384f10fc212d428d88110dee20141b248f5916e0d0a408c64b0db20e5416384d90b7a185a3c7c9550f16070c49f45cd884a06143eb87d30dfa0a4405f816d008a011c2e682af05621b642c885c30dee0d9431c863d116e172c2b98853091203da37bc33f068216522e6c0bf052206140b680430396110416386190c2e173c445886f0bc2214c47c80e9070a260c1d887e107da25920b6c5cd13a9056e4e6830710ba18ec1af83670676056a014c001005205b437b887b0f691bde37b878f0aae049c19184f70fed150647a8664824f155c093856d05a20b4c3fe85410a1a00ac1ba81e30fda005237bc05d0dee15642ab89d710220c14196832f089e24f427b88430f3620f43b28283080625041b3481193ae155c2ac82d70bca113c27b84f11022211a37bc7b90f9a247c182832d065e1e243a782830ded247e2b6824b8a1a040a0b6c029000201740b6878f13a21e8c12587870ab2155c4f283290e9a110422787af08061ec4278891f0f6527962ab85590f0e14b42b6837506de140c2f28269054e0cd41a9809b038e11043d78495095e1ec44b184f10db627943d949d182da1e3c296805d024e15643fe844106460cbc3a981270f1a15642ab844f0fe2100c3f984f10fea247e28584b5038e139448f84ca8ffb15b416882d30056144c0f183d7002206cc07082f1015205023c7c79f0f761bfe093878e82db01740b687b90f42156437f863b10ca113c22087df0fba0b5c201832f09ca1d4237fc29113ae0b5c182832f06ce05dc3a842d78dfe019416887fd05a505b602e816d05ad26ee284853c93330cec4b145bf8f5616fa0b6c9d702da0c14148853f0c7222dc4cc812e902b1d2c40a87629363071c26549998aae1564148833b1012113c39b421d843e08740dc81e905aa0bc405580e902191cde278883b12c6210229fc97f06bd05b6148856d0a06179419d87370f5e05b43c386550c7218fc45b85e112c615cc3d8847f0a7e12ba39bc29105a2156416981b900561cdc31e89e3042e07a44b4c2ed05e205844b3c0a5020d1cde2f2833b052214b42278736927b06140bb876082db1eac0b6856c8e6f0d9434c8969030a1cdc3b042d785221e7c16b87c7127a15b42f281030676144443187890caa18e445b89630ae626ec3e442d785220b5c49ec305065a0cbc3c4874f0def284c0bb83670c76243c37b42d7852215b42f281030a221e24184880911021f2a081c7c3002a002c00986be8053000402e857b0af215dc01487e30f9a1fdc3da884b10860cec49e883d12c61b8c435896905ae040a49ec7f710960cec42181850f6a10ac4238811060a0cb419783610f361d9431e8283038e02e44f1821703d226c2408c4b510860cec3da871f104e203c16882d3037202ac01581030c7218ec31e88b710ca243c2e585730ae223e4265814b0a4214941e2817c82071a644b488110ec900a62bc857b0002017401487b90fa21e843ef8291030a040c3ee89f9127a0c1419783670ea21904234868d0941250631d886509c924f60c282d105a606e4055869501d20bbc178833503d221d61b28875042d1a5620188530852079c2e341038af61f442bc87df030a0a4421587e1096a040c182832d06ce1e2c31d81c70a16243c26541038fc212d416882d3037202ac01581030c2b0bbc178827305bb06cc105410381d2040442987d50b92251448786150f1500a62bd800100ba0b743dd8919139e238c01487f50a36040c3f884850ade1b84339897d01d20bbc17882730416004400481b30d2a0b42081c9cf0af61fd428d84b502060cb43c68287038e142c26588e7922214e2081c9cf0a3615ec16882d30056040c1a1833505de0bb408081b30d79040e25a85790dbe16f426c84db072607a417884410206124c21740299232273c2bd842b0fe2100c242802912c60cd417782ed01d20814214866d10ca13943a9832f05a20b4c01580a50d7900a64e78919090a100c2bd86db0dc22194339897d01d20bbc178827306aa08140ae84e50ea60cbc0a082d105a600a42d0c0c90d79139605c846908250b7602e82910af20b744b3899909ca239c2d0490185de0bc42fbc2730415168614889990af2) (ReplayFast.packedGroup 6 0x1dec053876d01021dc437f8785068e1dec04082b30e521dac05f80270e920c3c16286e70c2203a407988b70efa15cc23f843301e62852013c7290ef61dac05f8779065215b4013830d0ed2023428883f8804f0b1448e802681031ca43b986ed0eee15ec2bc85770ee21dfc3c28783030a14fc3b580810bd925964bb88d510a525062b881e9140102060c2833705660c2c05c84690d3218e431d864110fa18a445b85db0d1a0b7c17d85730ae204f423584a504c613fc040817c8bdb1d2419785e906121da44a285ec9193077c16745ed85a20b4c0ef88c88bd30cdc15983610c7221f431488b712ee0b7c17d82fd10d215cc2b880eb01de098c0d4845b026207ec2f485d68a7f02fc0d5c3070a7d029e0538783024f15dc43d40a78ede029c3b5877b0e5206ac09380a70ed61ca43bd85590882113c3be877f030a25043c24127824e1dc20d5c76f0af615e43b8877f0f0a06144a081aa84a70c14184830b05a20b4c3b48749005603244a2868083571df43b787850ee20b643b9877708561e04434851b096a1b6c36f890f0b7a136426d839503d2193432582ed05e217b40b0835504a607e40d581a50b72132c3fe840512ab142432949418806266424286e10ce61a3421484a101d211a41788749065e0b4416981b3005623260648680814f1dec053872890ef002c1fcc01500261a02053c0a707f21dc2434c33b06850fe605f83f90ab202fc4e68611116e1104227877d10d21dfa1fcc3070af21dfc43b8784814f15ec2ab80a709ee1e0a053c6ef0ef215ec3098769014e15642ab82ad0af602fc2788441089e073c3c0877d0efe0b2420183f88c270c9c15043f98c320fe4445827909ca184c1ba40a78ef21bbc182830d06de0dd4053876887f3186430b888b0bc213941fc861386521d2210cc6130431231e22783d8915f146c2b74877830a14fa427c4a3102b14cc2ba47fd8a0a12dc2654775880a1184209475b8a32141429c46d1869615ca328c87701c1135628d88c880b7016c444421d842e07a4271415b80ea01ac15440898a360d0c02ec8c70a7100a613b85288003000401487db0e7a1f1402e87ad055a02240ad87ef0aae19f43c9830d043a1eb433e87930386142c161861710de132c25a831989e220ca0adc7db0f5a0ab439e830702b6072c47982c282b70c643c9815b0ca9133600586d08633206432883310eba1794122c33b0d3102262bd85790aee1fbc4188835060e0a440c283670c7621740e5898b0fdd017639e87db00ba155c044821d89ee20d2093c323024d056e19d85e481131f6c39e805d01121e4c2ac8557102e1ffc29687fd060a0c8c19782870fde1d740bb83670c7618f432088fb121e172c4f1868d043a01142788441089e20cc4178831096a142c0e3884f08d60914266823513220e2a044c819065a194202ec57b0af215dc3f78831106e20d40c2833b05220d9431c88b713320d0c417842b106500a6000805d0052056c044855703960c6434a43fd899e1a7434d861b11160b1c2a789bc86330ab43ba86170c3621bc27b84f1108e12d42ac84cf0996110441e840309821542150c37506de029e1a9861c81130174044815b017e14b415081cb014e1864445831904f20a1c3c6855906ea113c22083290eb50c6602e80bf02b6022429682a10396029c30b85e110de167c30c86110aae0c643c5850b099613c425a87e08633072c10b888b116e0ff418c832909e2156422784410eb6142c44581cb0a7220543c784d509951e3e420878f10751d6e3a587970f1e1e5239bc7890cce1f2a18cc3f90bca15641b7844f08820cd439b40a785960b1c182896d055a15b43e8878b0632144c1b7875107ae0d4c0a280a70281163619a834287f315b428188af0bc90f1e3f6858c8543056c05f83c705420c1419883270fda1f443a982ad039622d430886190c2e222c346859f10de17841fe89c90fe6113c1fc858c8dd713c43fa43fd916e072c15687eb0fce1c0405f85f513aa011402384f10fea12d40f881ed0996142428285e50a360d0c29d856f0c060d2c1f6847f02fa101c25786ea854314b42b6809f00ca14442f282ad02060ee40e582c706ea0dbc308827905360a8419a88b70bea14a44f9834303d20f9c2758824878f0f1c1828331064e1f443a982ad0aaa22d430c888b089e11043f9878f0fe10f1e498809e8113056c04483fd078e1d6c14184f70f351d6e4aa81cb0cd6217431d835f025e0cec34a43c7817e0f1c3ad83150bca14fc34ac4f70fc514fe4e6833b0d290f1e0bb83c70ada0cc427b876487fb056c05f853f04f20a0c1fe878b139a18442aa88b7089e11043cb879510d3266409743fd87fa1d6c43487d90fc6143c2a483fb0e2121a618a80bf139a217431d897f06c11e3e20184e48eb70f1c2b683050662179436a875106761a5433543fd82ee0f1c2b68331127a1d943ad854907fa26521e3c3c70a1e1444414808d0026005400b453f82b602fc3c781850a7e21a21e3c3310a1e1d92044c15b017e0a444a0878f030a05dc4b286fd0ea2072c4b589550f1619ac285861710ba167c303886f0bc218ec12489a50a7a0d7c1e3808893cb00d4019810c92830a440ad80bf0f1e06144b2886990d21f7a3c7c9410f1e01940e58305127d25ae198806492cb0a4429fc0bf139a0c1c42e863b0a7d25064e683071275))) (q (ReplayFast.packedGroup 6 0x2a2e5468638950b0aac05f80191169296e27985568a83150429d49f986ca21fc36940e781ce1dbc49dc4fb0aad223e28585388d831a540bf893a8d2b0aac44745cd88960ce2032c0650f1506fe432841281cf296c34a850305ae1f441488a910fbe06140df86c30d8221ac3468367060a2a142b680e70fb6117c3a884a1017217344fc41bf85ae1f4454887df030a1a5414881bf060a0d9c31d885d060a142c3c5832d06621e843a881cb016e0b2a0dfc2d70fa22a443ef81850d2a140c14886fd0fa61f5c542856d01ce1f6c22f812f0ea202e42ab84f10fc2146c0df84b50a7612841f989f9090a1224220892102da1a9a34ac5570d2a296e4e987308d2b0b5c3e8829115221f7c0c284f10fc212d434a86cd8d861ae4435890f06ce132c34fc3050372072c16887a08d2b2a2c29c42d78af60b5c31ac44b0ab1150634f84d885af24c438887db10e21f8c34a894b0e622a6c3ee89310af62a443ef84f10fc215041c4838705ae1e840e580bf0d9a27d422f86350ada1e2c281812f050e135624284d48d9b252c39880bf15361f7443887e315221f7c37e87d30fae197c3348665116e186c43782c70ffa1b643298481025e2a2c2b742d7926215ec54d887109e21f8425a87dd0fb61f8c34a82d70f7207cc4d0878b0c6a117c54584db0d42219444889f485af24c42bd8a9b129613c43f084b5041e1f6c34a87310fba2a6416b82d305a2117c01589f50cca21bc52d850301ce1b322a0c4b50d2a2a6c3ee894b0e620ff43d08a9905a223fc0dc854090e313dc498469592621a544a5873106521d4419187a1016e0c9c3c58305126213c43f084fb0ede073c28584b5059621c44d84a9f8d462a7636e8a6694b7132c4d881b903961e2c47787a08e2313ec3b740e78fb21c442b640e381c6001c0734913953a296c4f9818912260db254ec191054a0dd254dc57b13ad2a6605f8a990f411c4623d871095330c8c44848d585c623540864a9789e21f8254ac5790be50ff605f83fc9527180c3084a918af2166a4e3c579138d2a162b687d915092a3e0bc810a951b22dc4b14a8b8a361f922fbc5f705dd2a26169856b0ab12a1e21e842f086a058c2494a8588ee1c42541c17306c12a062f0863e94ff0d844798a1a8b4316843c64a7d887a10ba53dc1d1058d29e63278a6394c6261a53bc2ab067a0b8253ac02b01c129ce1c283a892a325441b24a7185de0bc419a81e906ca136c4a8c5bd0c7d0ff60e583fd0a9a152c4a882c694470e54325865287fb072c1fe492189b613640f88a70837f11a405c86850d0e220c432890f082e13943ba89f5080e12d41c4838712420e54324858b037e009a490c4dd09b207b4490416d8b9e1a340b6485183e6197c33488830b46214426e810b144603cc0778a71912e0e524cdc155020902d602280b50221081e4f982ed05de081c4cd4a6f81e203b443949a1838e0a1c28589a094db0ad415b858a94d7172c34447d585a20b4c0eb87d494d30cac16982d103ae2932533c4850add299619082d294c719cc3124a618e9a0c943c346cd8d9a038231bc74b12b618da528c76301b2294252fc74f01b21afa2d0c32b0b4105a60948169027529761a382b312c622a432745a185a20b4c01581d70b41296e4f9836e94b313c43d946e785a20b4c0ef81d70dcd295e1598347134e2956454834294a704b422e4a518ec603243554151880e10520a3c14702a21282526c0d901921aba25cc2b9097216e2525c2bb080e16e221dc2b308750d1615980ef068929260f482ec948f194c25c858e948b19141a6808111a5290613e833f06bd28fe48788650712073447c4a3d868e15c2291c5230ae128ee190831f0e9528e63b080c901b21b22509c37d06f210424f2c4b914251b464f286d111a528de14587689467145c26c492d85be24b41704a31808a073410f4a2f89fe08ea1a2c34505c1009e3fe80270a121912516c5090a0a131c32b8597080e02bc20a4a2b86760a44183835e94531444266c8190999283e39d800b141d289e1e3850d0fed288e0238175022128862878511140320a400a800b1401287e08185110f11027e04f878c943b03a41774a1b855a22d250cc28705221e321a6c34f069a16ba50bc1cb042d28562448572942706fc26547d5819203643ea4a11808e06040884a0f8e7628c20afc53d02be0fcc2d74a0b83660bb245fc30b117d281e06480d90d8d2806009801693930cec32a49bd88c212824d2c0350066043a4cac323065e1d4a4c8c3dd07c614ea4bfc3bf077a105a4b6c32d065e1d2a4b5c27f04c2099410b84c70a7124761f78467093d0f0e20983c3082921de2c0857f10851bfe4d380608dcf032400b44558ae6115424846d186fa0de420a4455880a115420945df817e27321fcc18307f111762028461090611722d8c3e307c215ba259c37d06fe180a1fcc04705260fcc2d8433789121b420afc53d0a720fbc2ef40a78692020628f8570804f1ff426883870c890006000876f0ef6029c01387850eda0cdc04082b30e520fe40af84b314361a6431c887d116e25dc327857301d227a43be44b38e920cbc2b685ed0a1a14443c18769061217a20afc18502ee1dfc3a4832f0ada17b443183d7096612bc0a0843f02be12522f6c77910ed0fe63b683370e521dac05f83070a7e1b9c0c280f30efe19843be40278ede) (q (ReplayFast.packedGroup 6 0x14bc24f41d98bce07f2082c10503b21f12082c13712b60b4c52f8ab30eda247c3e682d101b22b743c4850b050e06cc06781b90df61f0c2bd83570312064c53981050f921f3c2498ae706da264c1d087cb0e6e2ba628d88e687430e842ac4ae7866a09dc04487cb12e613ac3e3839308061214478896286af247c09b82d105a62acc06c8add0af60dd41ab836e923f15fc56d891e95cb15cc132856e95c7060c570c047021d2b7e432869695bb03240eb86be95b711ec08147b9867a0cec3dc4ad98b66170c07b4ad7906a2ac44af4a6f89ee24ca522c1c9037a163a511c6dd0ae51f5e23480c30806226a1bdc37b1445028e05780a28b6316c45224711864a1c421eec3e30fad08c61ee823089030f842404935806e24d2530c03514dd05f61f0817c924b24544924a2387c2288a1c5c3790715288610780008de71bb4379491b9586246a373c32b0dcd06c615c81b081470adc05146b194421ac251dca3b14c1293606d8a4c940f033c50346018afe180225dc041097512a602084a8873701041cd4ad5830e1652519c405080e165c3268657072a28ca491c0f3151d16962d28922935f26bc0854ad3860e039a568c63d06c929e62428a78944712142418a22959f11ec2f64acd916e15c233ec67d0f2510560e084149597186c3484ac98a16199c488897491a32b0c4684ac7865211ec2b64667839e199a489c57b0652244a4eec32713b90406080843882c30bc40b082ec958b0cc43c64ac3807a00fc1784ac18a2a2672292c5b90db6299a19fc33f0a4a15c20dfc17f08d206fa55fc17f0e4d23a627d88e8956b036455a466f880619ba55ec34712c52016402836295770c1407389990676238255cc33b01cd2ade3a7832f15652ad60ee82ce95671d3c4ad82d105a6075452f4ab18aee20d2557c577108516762018485153e146c0f4859c955b1fbc1458792955715ec2bb87f6955315ec35e4aa78af61fba50ac6bd0b06005a115c34d142a16ba0dfc1bf09410836115820c954b11a4465466f88d219ba54fc51b153e25ea173c2b3068e0b9a439c28b0e550d6e0c3835b05f6069c12a88728743138c1d084ea94ff0c1c53f4aa3800e00440f24a47818602dc39e402989e6080c271820314b615dc01482ec933b080c27984e289eb13cc2ad415382a62672274c4f5073213a2263c31105f9084e10982e2882b131c51684050829118e23184830941191e25b8a46884702ac21145878a36136a152c2a5053a27cc03d82f381fa0bca1c5c5870c8e0e2a4a4c41f083602ac1c28948954302c41624a9783961342539c191031201ea524c0870106128a51ac2ab0585287621e855a92ab10f420f45858b0a064c1ba49518dae223249ac1ef03d621ca109c2130219058e0b1810491bb0e1420d48d7830a258c08785a30dc5232e2b988dd0941229e074843280bb01742b84487815e02f42c54211855621ac30d862706be0b7c10882c28903121c24088d2912f112c4af4711832206244f98710902b0ac42c54423870a108a3eec4fb12651f5e28f851911a506fe0df86868fa71104483416588660bc4139816506a9162628d85888edf09cc1aa47118c3a0db237ec8d70da51b3629985708d3f1884345c6dd12c516ae46584a08b3b0bb4178833501d2229c2ba44bb88820e6a20ec20305e10e3e544841c80b316b42d5805885af0d5417740e781ce0e3c2a98a9105ae1f442bb87e50fc61f7c36684bb030a114c39844bb8dfa1f4c3eb868b07e60fbc229844108961cc43ee87db08061dbc31c86850a92128423084bb0b3a228c36e869f068220541b2469f8d3e234c1cb85191269167622087dd08961f6c22987310dfa1f5c4a8897d072e03c444b44bb8dfa1f4c3eb851b0e221b8436f86730b7a261c4be87b901d203c446984bb0b3a136a3b7c4410fba112c3ed84530e620fcc37e87d703ce22dc4a8897d01e21a7c1cb87118a36299a34fc64d0c9616dc37b851f0ae91a2e25186850d2222dc43585f90d16145428d87e109c607a4388876f0522085c34f836692a3110422587dd0fb6248620184268e23080c3dc833d0ae51a2e25186910d1617842d18685116e220c2ba853b066a0cf413c82910f721dbc388804308a61cc450e810e8e2308a40f4820312f61f82366c38f152228d22a4c33f05020d921c7ca9105ae1f4407385770fca1f8c3ef86fd0fa61f5c2ad838f09e213ec3f0876f096a146c1488549090a120c388818707e6150429d83950d9a192c3eac50512a91c46148851b096a0cfc1a086f71242192c44183950d6e15043ad82308a93039c2bb87e30ab61f9427887e10a3612d41c7833514921ee42b785490dbd0e3e2ad838f0e211b0e47a86b6871f0b5c3e880e70aee1f8c548855b0fca1f7c1c78a970fca1f7c2ba8489090a0a4437e87d709e21f8425a87d50a761adc361888310d624840c383648fab0a441f9849d12a224821c7c2910dc61b6c36f886b0bf2243c2de85e106ca0d7c0bf83050ea22a5c29d853907da142c278878b0fc21f5425a87a1071e072c4ea84cf008629ca54bc51b152d29262ad84f101ce1f9416b87d1067a15dc2ad87e30fc2146c25a84fb0ede07cc26d86a30dba0d0a1c7c7e10726162206ac38f01a908c61f982308a9316f452484da8a8703cc327854f0851039e073887b0fc509ae2a4854304d614aa54cc1cb1311) (ReplayFast.packedGroup 6 0x24ce36b806e925721744328a02923726b43e8442d806a00e4216491582fe22fc1b0867f0f41244e189828306bd23f60ef86c891e711a406189f491d723ac3f84893912622aa475c8b70406272c4b146f7851e1bda46ac16b02f6165216eca4505b9231e19d87de86830d045414133826622ae242892082670f7c099485186761e8216ec2dd05851d463af89990ea121362ca86f704fa0d92416c8b7133116662cc89cc86b70d6c1af482982e61282412c95d0ed5208616980c70d5d20762428963114a25f20dfc485037d206651587fb91e6262a3f6c83d145618ec42e87e58396262a3ecc33b0f8722fc36b8998837f100c0df47ab8386262c47989c88c5b0ab4183833b05fa18b4314862b10be18e436d82c314820d8419b8a4515a908160088204837f030c0df479188ee283a152c203054906562498438831706540c5807a8ef301b40ce473b82fe06aa388cad30fe112a627584a909c519fe33f831512a51c2e3fc83070fc91b163f783070fb519fe3e8830f0ea504fe23b83b8811f04fc0a18155011e067a1dcc0130016005436443818772004c00a83808cdf004c00a800b0d55081610288d08b8b1714150466189f61e12319c477078d18760e781cb0ed1058e0b1842e803b00745764613803a27c22f9c01d1325054e00e8152854b007415245e3803a244a2e2c01d0e21161600e8a72854300741504207803a081a29fc01d0c25002e00e800a80270074009408d803a0232280c01d0c39005600e801489e700744f944b1803a1b121f5c01d123501ee00e807a87cf0c3c073402d883600b420f42298af61fd204ac095013608a21dfc4f112650b5e050813111fa03da03cc4a1077e128a03bc47908ee265a037c33b060e0d8200ec06f104223ac27d801c80df00741f383eb09e6007427d806f12662062037c06f105a140425887ec80df20a441685010fda01bc29f873b0b0a1f0c201848500f201dc4c686e10ce610a407482d68b0b121419e8987114a263229fc01d09f6114c48a406f80de20720ecc1d906c9140646c801c89e7209427984e089630cec3ec44ab8626213224fc5190a010d6e0b9835a884b007c44c41d38b2e1932001c0030bc6074a00ec01d0ef10fc61f8853c87d324d417143e583e628321dbc5c511290b7624f82ca8413061429f80e6820322dc457401d905a04043d5801d0af215ec41087ed04122ae457f4209803a15ec3f6810115a61eaa080c01d10520edc16e87ed052204041828209104a0cbc2bc8997104220b43ec817f06762012104c10110520b743f68291003a0edc1978579132e2084416817f157610ac40e410182021e4441482dd0fda0a44107850b04121f0c406882509e22bca104c07900ee0b44169802b03c606cc577410185ba1fb400e83e707d20edc2bc8821105a082416882d30cfe02ac06681010192206440e899707b7100c24281be841320b441487c304122bf44124209841e0f9c03c83eb128a082427542dd8af6007210dc4f105b900762ac859b104201bc40e8829003a1fb4148821b0f8620b4242833d08a61cec18dc8a10c7221f40f385428437155c2cd8821043620b2037c44115f5007600e87ab041e20a4296807900de0edc212831b132e0c842c2895b054e19fc168431b93a61cec2f9881901721094330881d06361f0c414870b07b60f941f4844f118e12c4255882502ce117c25a885113e917ce2f984259042274c39d831b0f861564220881d105a105652e80e6863720b42ac85570b36208410dc8290882112c278881d10321674412410783661104468401d8ff61054416801d0ab2041c10d844f1041086e3e183470e160f6c10d8047069a18cc220844b103a206424280bf0cde0064542892b03860c6a10dc7c305560f9c1f5842501e622ac41281cb15ea086a455c0f30556112c0f98819017e2352083c559020e1096220881c820f105419a8557041e0424212807900ee0bbc1768107002217be278820a84370b8c2f7821a882b0f9c1f48415085e110420ac4150ff7274c39d44158b36208441688ab0dc61b6c30d8865121e1f64156801d0fda20a43fd870b07b624c42ac84f10896209440c8415153122ae4b1881c8e6f0ab4073401d905a007456988290a3f0a44157c80901cd0766540853a803b2ae439b8ad3039620a414887fb0e160d7c31d863d10ba278c16182cb13aa285c15782b1115600742c5851f03b12bfe414829106be18fc2f0863d13c618ec487885d0c7222dc3fd870b07b6072c4ea875b05860b2c2a68573055e0ac400e84cb0906165c28486568e6f20a4148882d067a2b4c39b4afd94ae039a57dc3e707d210ba57cc1870b6d2bde0f982e48a5f0acc297467f83ae077c33f4a7586460b4453a82d295eb07a42754829824e20a248ac04f12292bce1f383eb09c12bc6155833d05bd2bbe1aa82ec922f05dc48b4979839625e454c4aed88f60052473c50b11ce199a0a7c14f02152ba6574898895d723cc436485588062152502c883116e1624457839314092b9e43e88b714ee27ae4f5857295bb1e0c0e587b487630ec41d484f107352ace3da82910ed5297e3bf8291108528fe155864e9327144400a491f8f6a0d0c3d947058e0a1f2239bc35f11e61a52297c34705bd040e23b8102893f030436c4415817e29ec20a82c6874302f451f4357815e12b20fec4830ade))))) (q (q (q (ReplayFast.packedGroup 6 0x21ac31386730b7a29dc57881f7063205cc0c383a30b2a19342e0838507ea22ac26b85b887eb0e542c443858806101c07a43638dda1ddc2ca85c106c61bcc07a80c513e90d8e05984ac86330af40e2c82506c1018e2298063038a0d8c2ad83f506310d8e1b182c907ea156c1c284f1108d0e16234817f067a0a441b286410d1a18fc2f08639116e21f42ad84f110161d6c1c28489090611ac25283f30b610fd619e81f301ce108445f4363867a190c1fa41c580c6114c04487c5038a120c244846902fe15642bb87cd0522039c18587b90f7a1be41b186390c8222dc3468571014e146411884a483b3146c148836503b218e41f983ef116e05f20e2c0890f72264a0d0c2910a3627441b2406388a61e8403181a1090a1d7c19e85590aee1d940de81c486fb034c46441a180c61e8422981a107b21d8a0d0c1a10eca0b262bb895e838b10ac3b141bd8a360d0c52a88b310ad047e2df852e80c71e8419e845300c6039c08f86e30ae6266423f882f12e21eb456b85e71455047e159833d10d6189c4d388330fd220d451589710f59018e3d08453023e06f4073806305660cf40e2887d0c722724099896102661ed412ec57704ba1b3a0e2c9a712e221fa031c48500c625c43d7406381ce0acc19e80630522122424183e1038a188c43e86210bc218e436e89c906ca15c40998187093a14644b086f50f4a26ec46941c594ae25dc074897108fe10dc3d941bd823e1214244848307c21e8419e81090556039c16486e30ae207240de838512ee10ec4d381c50aa20df42038a250c59071627e85270d6a0e8c0e587fa837b0c1c19e82ab038a187c43e885d0c5618e44e68a3505fa0bec52080b3037a13fc2ff41c9860e0cf415581c51456206403185190c7206f40e4887d0c5212cc1c2897705fa0bec0508288823f1e8419e845301ce0acc2b986e310d6189c4e489a7023e0b24099896110fd226e278890490ff1ecc3f487b482670cbc1988786823f0cf42b986e30c4e25dc07482b3134e10ec1c286e10ce621ac1488a2b06ca059c0b98187023e21fc09987ae823f033c08f487f93061eca0d0c33d0a3615d437186df0c4e16f40d047a181121d3c04489710f3e039c3d587890662072c40c87cd0aee143c56d856c8d9b101c44d460f83e625ea033c08b00ce1b3430782988d4711a419e89ca8bf70c540618aeb06c10eb6481802f075905ee0e6817a8bcf18e443e88a712ed16fe3108a228ac327ac4bb4525873226d44a082e4810f021c252442190fe14ba204c283062e0d7a1fac8bf01cd0e8e0b98af8870b00d401b82e4868325c43b542c9860e08420e9c1d3072d071618981c51225097623d85be83e3254c3cb41dd868e1f420bdc389099d022604485e482d7022441b812f0113114c483808882af0ab44be408982ae1fcc3bf84530ab2156c55781dd12e21d843ef84f106160cec1488717103e210428d886901121b8c36f886b0b7a17841b1853b02f605ac1e083f50cb225ec0f885ac83bb055c3bf87f30f62114c2ac8aaf0396059640c87de82af114c0b285590ab625c40fc81dd15561fbc27881570fea08ee2ce87f083f3035c544841e83bb114c0b285590aee25c42ad80e7067613c40ab81dd090a258c37186e110d61a340fc817f06160d8c45e877b05222ac20fcc75d0ec616743b241dd83ba1df20abc55b01fe158417783a302ae048a0eec33b107620f43af8869052205fc18588e082cb114c2ad84f102c906ae28883c682cb06ac22981dd02ca1fc4242855915561e8c3b887f5039612d43e882ad115e1b8c36d861b121e133c1c28421129e02ac33f82c883bb114c2ad81ab0f461fbc3e882ad09e2114c2ac8aab0fea146c25a81dd0fe2100c29241dd81fe15841c985890d461b744f488ae835706ac46684f1035622142bb81dd0f06114c0b2877d0ed61bb43b982d90f02146c25a80e7104a0cec15689630dc61b6c36f8631121e16e42de82fb0cce10244bd825d035207e42f385fb0b1608ec0e887fc83bb114c0d58165119a07742698a5908a606ac0b288850aee039c19d87a10fd90776442857706822acc073859906761b8c435894f0e9a077445c47a192c61b8c435861b14562b744c547118c860d821a0c8850aee0d04073833b12c61b8c4358a2b117e253c3b24341910a15dc41d883d0e22147a0d5c4530ab606ac27885590aee1e0c3bd8781068216743be43418f0215642bb87830ac2039c1c9886906821b7a0d5c45307b206aa1a0c5bd0b1106ae0d587a10e36202c41187b3106620ec1a080e68f4315642bb80e70f421eb43da859d0f5d1e8618386f7156220f438f880f104e0d0237bc291101106ae2ac85770ab603fc049856101ce02ac1d1833b0246059c0d58ab3113e247a1cfc86b0c360e7a0e1c3130386250c48945998f4226643d7439f862a0e7c16ec2dd05622a821cfca4111aa0d8437b836682cb03fc0b282ee824327243ca409381fe048408f809307d5047621a843308420e7c249815902390d0618389990dc621ac30d806f14820d042cc898a937b120c4de47fb8ff601ba4f8c81901cd1de655584f882af055c3bc835483bb0c2c183874c83ab07540ee86bc8d5f07540ee86ae8a43034c16a417d8ae20cfc290817c939705fc465499382fe2a924beca93131525764218a5f1011254e19885770a1e15b449ac47b0771) (ReplayFast.packedGroup 6 0x224050874103020c140e18843155e05bc4a98761127a1f7c2ef833b055a184442f86290c7a0bec17e835d025204ac14c82550e82177c30c85cf017e1c5c403881f051e165452284f70d6620e408580b5080629840d7815682df1d040e182bd0f2e0ccc1828741017e04dc3ef85df06760ab4308861910be18a42e7888b0c7a0bec17e822f155e210c38b881f09f21dfc1418a1106ba05bc2db85b30cf2175c0f88209082507c620284070261070e18281f106621f7c19d81c283e31e5c07385df0676217c31e84aa8303022405087410302210c55781f1041a1e5c4a9850f127a15b43ef83b90bbe0cec156861110be18a431e82fb06ba08b413c83d2841b2abc4218741041a24f455c81f1017e073c165885f0c7a0d74141829989f21dfa106caaf108604dc3ef833b055a1d040f880bf039e0b2c308862905fa0bec11784f90efe07c405f81cf0596217c31e86191116173c38b881f050628441ae816f09ee16dc35986791072100c4fa82098786115c23741f1862a0c4c0f8876083032ae404480a10e8202fc38b8807103e2b4c3ef85df14fe0ab43088619030205bc31488b711160bf4053857308b616dc1c2868309220e1c47f41c38ec224f42fd83610f9218e431d88b710ba19ac1a188410052072c3bf40a1841202820dfc6530a3216d20c3c605053103d623383ef094903161b283850912213a059c48907b9028655c81bf01120284198872701661cc2050c1bf01121cc4059872701421d142bb850f056215b2059ca470e75028609b81c30a8e070405989cd01421842059c6e50e6a1ce406280b30b22163c2e1820d0dc6258c19b80a7059203d42ca872f030e0a544fc420d855a08320e1c98b1032184439480a1916e0284164872e837f2b4c044872b037e1cc43d58729038627843a240a1905a0282164c3430ae22b043a142b188f6283a0e1c28b0956202431c8743116e258c2b880a10a2a267439741bf948e06fc0e1873f0fa61ca20fcc85d15bd025615882c88113025404487b7025e20dc069c44d03f1031e06380d30d1d02260448095108a0e8c1d7820f0cc223321d7c3af14de212a1d7c785089a1c2c3e787f90522253c3608766874702544e2434185162022173c8bf0f8618e441d88f5107905660ac8492841b21ac30d863105cd026e3e987f0812b114c03180890abe13d41a0839b009e13ec4ac83af07921004036809b041a02521adc50b00b90d063e98062867f1f4c3d743078fa61d7a033c0670ae1028618382ab067a21f431488b714ee0bf419b85730142116c5124319891220a2173c30700de0d6c4c5406786ca129412d8066859302cc3664211830e0d9404584a482a302cc0a841dd88f60f1a0e4c3e307c215d20dec51b11cd05960bf8121862e0d82031c0630fe61dfc04487c908a604840b281a3867a06f20b2c3d9108104864218aaf12bd04763b08a3912b623f416740d582ca210a031c06301aa1dc4229811d0fe2084404487bb0fa20d1c3fa82c90681047606a80890f76077406a87710112114c031811d0f46253c3dd867f0242184434a412190fa22dc4f586d281ab022406a876d067a018c22981210efa039c3e1894f0e91048619e894f023a1d24173876a81ab035403184530112068c07387b90392253c09083190f861d3406b832d128e0b3c46281df0d490c663d780d7065a251c16788c503be1ab2090c121063226643e186e30e9621ac4e443199076084627888cc82430acc0f989a7023e21f42428639024107263e3879f0f8625c43a741a381aa018c22981a3129e039c183833d04221b8c4cc87510ae205fc0e485a5107a07cc3f4883a83470354031845301121ee40d142dd879e144a0d1c2dd0346230216ec94f0e9d068e31c88b70e090356031845301aa047606b85591176255206ac06308a6253c04480d50f3e0cf407d863910fa22dc2b080e681f724543a640d58112114c03180d5067a253c07d811d0ec61fa4073867f0eca08440e486e30ae1047619e817f062a0d8431c863b10fa217453b886d01d202ac08e40fb867a27ec30f887d10ba18e407389150daa262a06ac7b9129e1d3c18a817f01aa1f2c388847f073229f206ac7bd129e1d3c18a86f906c218ec42e82dd0bfa18e431487c1073e1b8c2b9847f01f6035435f81a301ce0ab43d582fb0ae20cfc51742e795a605fc1b08ae70c71018e04480630f760774031877101121eec2298341063212143f887d105ce0d8e21587f485cf11fc0f9851b14aa0d0c17386df01d216f4218839309bd0d065558558863302243dd855b0ae61b7c2de84f107ca1fd2164c51b131a1b8c36f86270b7a215a0e2c4f107fe139c28a839311e215d20b9c9f70fe9018e229808900c61db40b9833d05921e0c0e2847f090a1df42ad84f10f020d0c36f85bd0b120e4c21741c58d461dea0b9c0630e9202242298173068211fc242877d0eda1dec08482c9038a27dc3c1833d0f02295424d8187090a1224376877714ee2bc40fb81f507460d8c326865f11060fd20e2c76d08fe121415e833d038a0c643be438587ba15c218cc8a714ed05ce03187490682018c044876d0ef605cc19e85bf0f0213c419e8af1063207a43be85730dc219cc44941c590fa18e40e243198e1a29da0b9c0630ef602243b682ab067a1bb43bb845302120b243c1851b0aea1b8c36d86e10dbe)) (q (ReplayFast.packedGroup 6 0x27843da81850f4a1bd40a9846708c2055c3428691116e21ac1b282950165055e00487b1004e05143b589e102a6118423387b5030a1ea43d286f502ae1b8c43587d30f5e207407883650a92031414a88d30db6243c3fe415382a6057c3424153830a1284242833e818b0d9414a80c4828b009c00487b1030a083c0a2830502a62acc1b3816f8c72057e45b81578f6a039c2cc833b068615c448f8a591411054e2bb81530e9a02e40ab41538aee04cc073833b0caa18e445b88b10b31051601380090f62054c3a6846902be2ae400481450f61057e05c857702af0f6c45887ae82a7009c00487b104ba2ae43da820f02a32acc0c287a50dea228431c81e702ae1ecc52c827507260e6445587ae828b1ed41078ab3030a1e9437a88a10c72190445b868d137a12941f783f30165043e05285f7137d009e04480090e5a009c3a2874102a21c9c0a280ab0aee0f6c0874151865e03920a2c57715721d04169832f0e4e039c3e1810f91621cfa072c577141e11ec047c50d0ad9009e044874100121cb455c802708d21c9c04d808f0e51026e19780e505a5023e04480090e5a1d0455c802708d21c9c197808f140e0b4414880890e82026c0eb81b30e7e1cac24284030a1607145748742811f0224004872d0e822ae4013846912de1c9a037c1a30e85009e00480890e821cb4013808f0e5203943938993090a01ba072c32f121a281a047c0270156002404487410e5a023c39f809b05a210ac182851f0e85026e14880890e8200ac21587430346146c25a8ae90e5e142c39581d7140e1b1c39380a502fe29c2047c4030d16198c2094027801202243a0872d004e1ca407382d3065e021639387c300df1f4c39f40278dca1cd41698305065e0cb401387270e56039c31c863b0c8205fc529850b116e23ec346846b050a02ca013c305065a21cc1af400980de009c00480e4804b098426d4009804e0094044806f0fe61fbc39980bf039600243a9867f02f211a4495808e80131f441a4834b03960ab40dc87330fde1c043f387eb057a073c3c683310136117c23384610012140c042885d021e0bdc45a408588c2119c38087e70fd61b6c04281830936050e1ee856e810b1ae42e481d1017e044444c808502bd043e0e881c110ca043c2c78647037d026e0e781d103821dc41a58349055a02fc38087e70fd6051432f86690cca219430d85e1011e060c2d7860b0b16101c30188b509860be422e815e811f1dc434384a1090a026a013c06f004e1fdc04787790ee1023e03780270fee009404487f30fde1ccc05f87010fd61f44156834906960b1c30c85cf11161a340a585b715561974047845f08ce2aac399814b0fee28840b383f71162128c24287f0811f02fc4fa88b10fe1009e0128335011201bc3f987ef0e66009c22f84690ea605bc33586110c2e21bc0a887710fa20d1c3dd81530a06142c56282bd011e1e340a182ec82df01bc3f780890fe6009c234875308be009419a8733017e0af418281510ee21f441568347061a0b1c3dd878d0c22185c437808f0a06054e4c48180811f07fc00481db05de1af405480a5011d054603787ef0fe6009c2308467004a022439980bf0fd60ff420687d1055a0d241a582c70c22186430185cf111612dc0a586d0815b186c0b7402780de009404487ef0e6602fc056866b0c32222c01381450ee1009e0448733004e1fca056c7ef015a1dc439980bf0fa20ab41638619111605164fa809a8287080c33387f4815b1fbc39980bf0fe607e42e4814b015a19fa013c0bf03f217240a586db0d721a1c2f887010fce1fac1fe8389070e25ac01386690cca186c43782c70ffa153436c84cb03fa194a013c0bf0e021f9c3f587750d2e27d430c86170fe221bc220802702da05c42d740ad8fde1ccc05f81f90db6172438087eb0fa20ab41a380a706960b1c2ca86190b82222c1ab89f501ee042c0b381dd1441009603780ad004a039655587f703960762012c08900de1fcc05687330fde00940e587710fa20ab450d861110fa22dc0d7402580de1fcc04480ad0fde1ccc15f802503961dc43e881c103a2039436d88650ee207040e880e50db6243c23084670e021f9c3f58a2d021e191c4c785b8821f292c262815081cb02fc38087e70fd615c40b985730a321eec24d88950dfa03ac2cb40098e060f1c02f83011366099c11e8011001203940a281530285009615f87f301121ccc38087e70fd6072c3b887d1061a0c3c012865f0cc621f431488b70d120cdc053857102e615cc28c87bb090608c44bb82df01d612940d2818308c9009605f87010fce1fac3ba8413082e0d5c4fa810f0a9600943f886db0dc21b7c2f081c1145a0e1c2cb858f0cae183422085190b6a1d6c0b6823703060a5a0ecc4f90ee106be4b181730fe21eec4fe81ae83871de43fb41af868615c43fa851509d106063fa87d311d505be0b782c682e715c41a18515133a1fd2056c06f01121ccc3f987ef017e02b43fb8aab09ee1acc3f8816f058e2a34308416f855a1f42056c06f015a1fba059c571016615ca087c9f50fe215cc1a1844108fe05ca056c0890e661fcc05f87d1055a0b1c30888b706390286524810e80df0224050873d1062061407386c506760ab403786390c7618a445b885d05f615c412f84ff0ffe1c3c4e6898b0382074405681cf0511055e0ec81a08143) (q (ReplayFast.packedGroup 6 0x2144396809d0e9a03ac0e3813281d702141ac840b001202243968851013a1d34107825d02a21ed204ec359026e02e423480fb02e20272043c185111a090c1b24049830a00c404e85490b5a169c1b288cb0906021c34886870b4621940888049082d021e0c28031013a152407a80c50dc6168c2128110810b01540dc82d11572039c077835901120214075840b010d0216394809b010903be07383590112102c07780eb023a021e197819b010d04764dc805481df0d6404487bf00ab0d64205801c804f00d456c4021914a15ca00ec089004e0514010801d026e066c55c805501de047414589e11085047602c87c913c2210c18b817706c218e445b862910fa083c3ef82b30a5e0d1417d891710d2029c17e8573046604b40fd84910cee17aa077c9390f2d016649c802913c21e5c4208843062e0a2c15740558efe05dc08e87c900aa1e5c18b828306ba05dc05c863d0b9618ec4328639116e21f438b8807103e284405a815700b203bc079867b08a901563bf80b902ee04dc196805504f2297c2bb850f0ada11f409dc3d307aa0f2c138888880ab055c02a80f310862abc4588838823b02e40bb8137023a014e09b823f02a61f7c0bb877f05060c5c1ae863b0bb618e445b8717100e00042b8845f0ad604ec0b4813d0aae04b4029805709ee0f74421415385a60b440158650823b1dfc3cb832d11de2514169802b01c2029417782f104e607a41058a4f14be21d200ec021028a1d841978ab9003a01164868ab50e1100760108145004e02240a9801d0f921dfc1418761008a059c08e404586ca18f44f1821f008e011431c887d100e207c1da80e6803b1d8419782d305a228e40d9816105da0d54036819f003a00020abc9af06c9054e3b08797065e03da08ec9350001015638b8807103e0d9431c863b0c7a21f445b890f0b96278c1d08217043e1ff40f781eb008e0154243892d015e16bc2a685730b1e123426584cf078a194a07bc945023900860a2802701120084197819b01ce021c075c46901720cec0c281530d31021e19786e90eaa1d644b680e706760c140c283610c72190443e8629116e1a3419b87510ae226f407b874f056625dc29780eb05f60bf413181a9046a04c42ea85d70bb2163c2d98895017a021a07bc0e7060a25b419780f713c200a43b283410ec503de000856b13ad0086013814500422ae40c280f7017211a40b28153810e027207bc18501ce0c241b086390c7618f43208629116e21942e5868d03920cdc4b189bd02a60b6416982d10156042c07482d705e20bf417f81b30a9e0aec11a81bf08260edc07b4153830a0c241b086410d1a26f431e85cb134a18e445b857112c60cdc0e4862910fa054c0ab82b312ee14bc17d82fd04c608d444880eb0262175c2ec85b3010e05c444a87730fa6200a0abc7cd049606920a9c18506120d84320868d137a18f42e58639116e15c419b81c90c76219405380f5112207140b885e9156e1db204ec6410d1a06140af815680c3072402c822a80432ae4013814501120084234809d01ce054c16980ab02e2018449c89e10f3505f6064818682e306140a5828f0b962b420a9c469030a0a541b286390c7a22dc2e5896310d215cc23f88910216052c07481530f0225cc3be409d8112009c0a2802108c2119c234845f02e2039c0d781d9013a0224000819b01b202240cd82d10d6215b40be85770dcd07661698144835f06bc31c863b0c7a22dc43285cb03920cdc2b880a7038b146436841af830a22341b28291035d06fe3aa80c901b20dda0d7c09d04a5061e06c801682e322440a24021830a00844488087130205c410840878c7a19042e5868d010e0442030c7490ed21e0c2bb850f159e15b2018c29507e6233c1b2402181ce06140d7824500421bc437482d3128a256c06c80308043039c0c281af048a0d94465848509120f8444880610d0a1a44343887d116e168c43285710222042c20b825b00420de42ca85a90b8206fc0248187076a1ac40d2404980420a4402441bf85b20d5c07b406181ce06140d78245013a01820a9c90d060e2ad44ad83830d5a1104218409d85a624341688939005618da030c185094a224407381af06ca232c24483e1013a054c030876d030e096c12b8571115214ba030c185035e09141b288cb0912120c1f0827d0b6e16cc32e85d70d620694159896501d604c40df8185119601841d983f6837f011408885c710fa18a445b86fe82a706141b288cb07c20a443b6806712ca1b8c36d80eb0b4621940df81110042105a04ec185035e0d9444688cb090a122424183e105b2094c148884d0b821ac404e80f710a6171c2e488b710ca105c4bf837902a5027616982d100560274070817d03ae1b9c35681818aee22c20bec1e30f3600740c04061856612241f083b50c3e1884315890f0dba01840be83bd078213420dfc4a506ca232c244848307c20a0414880f50a6614d42db86f30ee6019c32b84bf0db608e42da41af91961224320868d1122055a0d2c74f0f9a2b6c0c0c5770ad905ce465848301ea284c059417194d604420abc4a5137a18e431d863d116e21942e5815682bf12244654157934a072420b897f06f2055a02cca6d1259006e00d805882770c5c1b388ed0275055e059815280cf0c64033415387ee196c32c86450a4616b20a2cab900121ec401381450ed6) (ReplayFast.packedGroup 6 0x18455c806300b20a444508639116e258c0828a6f008e03940734063820a2a44537804700a1018607880e680a3210c03187b0808f04142258a9100020164084810f01ea03143f487b900fe044402880471079014624280f30161011e1488047090a0c6a023c291114218fc2f0863d13c618e404088b710fa19043898803052206141ac8a3100c201f402383f9130a04844ed80510a061e540dc824f04a2099c154411180b21f1c3e68291022101fe02c810900020414225810f152203d406287b90fd220e452f87c900fe0d944a6893c80ff03cc31c887d159a01fc17240f58efe1df43b68485025903160828a6f020a112c4a6805902120414000844b021e2a4449e80c50f72047407a883d108e03cc34f8af681eb0a440d188a1104620ec405871b01e904763e387cd0f9612140d040c590721c5c403881f018a210c52f87c901ea0d92087c2d105a6156c4b480d5043504165488359020a043c08e41059522047c0c0844100b204f4001810510621f1456b833d0522228431c887d116e1492087c11f088204f4000805902120b4455c82d3085600ac08780e100062b5c4198a690522146c1ad8792821f0044087411f80b22a4400080d3029a047c001882f082a1f1208fc13d02120b4455c82d312d203540d9820b149e03040018291105e044654588a0805b00b420d838d070102c634f82e50162085418d40f58c7218f431f887d116e2b3404089e30bc2193c28c8a31056a15cc15b858f0916123c2ca86530a120fc206ac96900ea09cc4b382ee8003035400084fb0aca1aca000c0d508822a441ac8001000603d454388db143a15ac1ce841a820b000c0884001820a039c19d835915220164084832f0336035422083050ab615642b5800108360e7453e847f0c862232082ca9101ce035422083050ab613dc278895d1081035602c80d515220c14483844b027e034a06ac14508960c1402c810501aa04cc2aa8577023d04ce0a2844b020a0354182805909ee047e099811f0ef904ce02c830501ce03ec072411f81f6039a06aca910efe1ec40e580d50aaa27c455740d595221dfc0e584f701a904160a2844b15220c1402c832d0ab62ae407384f709e20414099811f01f621020a6c3590239051654880d300b20c1409fc0e701f6000c417413d80061dea099c6f7146e2022098c2b9100103ee19d80fa825b0cf4010c69f0042150a090c283038e276a08fc8391076223436b8868823b000c07a4111906620d40d187c4820b20f442187d90ad21d9207dc951133103d600487ac81e31ed44218add030a1fea072c7ed0f5d034e00188308183000c41a40b381ba033400b40b1867a03cc46b4063839627c202cc0fb00b202c403189070e5102c6001844b0e79018e39680b3041e151c078820f0a8e04143a080030e7a1ce439a86e50e8612d403184790e4e0e7c34e86a91532133c1e280f5062a05fc1488a0d127e07b405880c10715018e001873d01ca15dc069830500c50396107854701c90416001873d08e22b4c107854701a61d0c078c7e901cb1d1440c873081a7083c2a384b5129102ce39680030e7a112421e87410e7e1cc43ec89990e4e1b8c4358a2b13921d14395833101c9026e0e3850b110e102203fc51503d20ffa031c56d141e0f3c20d405981f6018c001873d00b21ca406984f50abe026c393873112ae1d0403f80b281a701643948449087a1d0439f809b0e4e1f64398405980b20efc3a1405989a629bc02c406380c60d6406989c702d5018e03180030e7a1f74394406381e2083c1ac89c700c503ee1ac80f7938e0222078c0030e7a03c43a18a4f0e8a0a442158a950e821cfc10280f705a60cbc55f8aba81ef037406686c681e303c407aca6f0e8903c654a87410522112c4a6872702fe014c3984039807200dc26e40ef88be27d2040c8b7010103ae0a685728067100c519401d850e007200dc0330035031655c884481670cec17340af868e047a03fc43d120d006e03f801a813b0cb407b408786420412042c471027d01be191890c80072a44001406788e626da02cc74500de1cba02ac37906fe1322029c33b06162012024c28b111d00760e3850b15d1000e001805506b2102c00487b10fbe02243a0832f127a1d8400e80490efe231c1968797060a201c40f80530c7218ec43e8629116e176c2b9806700b21f22033c0b905660d14263864f05f604b42488235048219ec09e846d0c89014e3b0893d02410126001835901121d0420580090f62012402a832d0f2e083c1978761033602e4029405580060d642058009023a1ec2024c003118d00c616882ef05a60bb401580a503661b22001c3590112102c00480850e5a0154428809d0ed62784001816f010d000e042835908160024044872d013a1dac02a885113c21ed43d487a50dea000c018846108ce05bc3b581850f521e9437a83650a920a5405986e30b46042c088801f113203c419f4031830a0122001c08506b2102c004805501121cb4428809d0ed627843da80eb030a1ea43d286f5015e02f4073803108c2119c2078003097218ec34386db018900c60c2803100ce18e431d8641116e2194346817280cf06144658483091200c405785490b5e174c24381310572069c181862f0c561a3436d806681d706143d487a50dea02e4234804982be012204ec3590112102c0048055010a)))) (q (q (ReplayFast.packedGroup 6 0x62086c4e7003101ce270801880e3134c1cd405389de006201fc053007e0f341e780410076113c1d44053807e0f341e780e3008200ec0078005001a1b241d483ab088213ec27b84f10e2a1bbc390801903e62a7c347403f801e0014006812d0d9200fc377811f01c601cc0388069008200ec08d871509f624942298053021a1c9208dc11b025b00fc377812b11d21c0a083c00f001a001407a403f823e1c840398041007e14a4083872501c607cc50686a90c4e01cc03880690a5e27b2095c0010e49047e020803f023e1c7427684e6823f0034296800f000a1c940008a1509a613dc096411b80e2010401e81948143060c050410d94ba27b205dc0bb14f5041e275871c81eb1af4000868e81d7003c002800d0d1d038e56186fa80cf09dc295401980322a44420401b809e03fc03082eb0315006600d874300ce1ecc24b81570fc2041c15680e3003203ac41987d701e9006e00d8563003103d60a4876281d7046c00c401b8032006c08d88328037006c3b1849713ae047c42440e380ce1ecc095801b829200660a880191066112c00d401982ca038c3a1810d108e019c3d9880b0e3a1c6c04d80bf0fea1f841568a1b0c22186445b85cf11161dd4075840300321f5c1e187cb0ec6178c3c0814b0bca121419b814281d7006c220883a8037006c419809b124e1fd2071c49702ae274a00dc01b083d018622189ee8037019c0a688330156043442387b3104605440af874301c6026c09b87f5065205943f0856d0bca0ab450d866f0a06184430c86170776144431488b70b9e222c303879901ea03ac3ba81cf02d2006c4ec81830da212dc03041698492091c14682350da1059603387b3060a15b433787e10a220c343cc415f82a2274a0abc57b011105360a681538896249a086c10d10e21fd20a4c47b0cdd04ae3b1830f0fc1019e033814c823711dc33740a38256028a089c17515c1019e1918066820f111441d40678af6019c2cd884080cf15ec0898067066a041c3e589d71076008442441138af6274c3a1406780ce15ec1b74067820e1f2c3f082b305a6044c0a985e5068e046c3a180670ec615a40c481931066124c0ab884080cf054c1b582d100ce08942ab4067826e054c3f0811b0cde0dac2f282d105a600ac0a4847300ce15b41e7887901c2111c20d41498e86041c3e58347012e044c15988410332056403a8149118a20cc0abca79107610e425d8432829300ac0a480e1054e11dc047411b85a60dac08d855882a715ec1b6414f86ea0dbc1a98612823f20ec420878f02f211a408ac663023d03e600880f91201041e0a6857b02a6053c16882d30056155c2ac8115020e04dc07080a505e2088430a4107829e156408a82d305a21d8c528895b020d054e0a782d105a600ac46280d70d5606cc46888db02a321240008228829f0c8c0a6c10d0fe9045616882d311ee00ac08a86ab121a18520a4c1df03ae1aaa068c57b01a1043600088488217142c08589b10d3a186c48d410b896a1fd428582871236185c2cf85e100fa07a438340ed8852109c07681d2810712042144061846a127a00fc0f3017e0aac32f866910fa186c2d18a3f05c60b1c086810b00c20984109801f010622620a2c2ad0c0504a617e82fb025204ac46f4113822602944cd413f83561e3209ec49708960022090c4b503e60482099c0b7124504be159834507d104b61fd826a8243154431382e2823f1a24456411d8fee13dc5558556801300243fc411194ba1eea087c29304fe234a075c34b01d60bf2082c2ad039e0c3416140fb80121792078c5790012273a058c0b112d1037e000809b106d03363ee80cd005602040f08aa301ee0cc406f4081819a020401580fb03c2079455180f081eb0d2417d825f0ae103c607a808901be2aac07840fb8102070a078c47901cb17cc2b640d18af20222040c7dd0a5a033401581e103ca2a8c0da80e501a217cc23c83c70ada017c2bc824d02b604d4040814081cb03dc06f40cd8372039401580cd0d7a075c16681b30f1a03c43b88a190a1603ec47286bb0a7214541ff892f0fe903ee4c483bf0fe903c63198aab01e103d63fb857d08e203c6513856c81cb03340ea407d850e01f206ac0010af61e32069c1b311a103160cb818b0111030606c863681630354105409b800204ba040c097033d01fe202841280fb071c10b4063837607b40d840618292053a02cc48714da01642dc403180621f2202cc1ad05c50116022877e80a7003400286c6808f0b7c17081f703ea219a014c1b312d1000602387d30002112c48380468003000400180590f8a20bc19e8a9101a6008624280208003011c014800080a3256c4684001808e1f7402c84fb00020d640018833126e255c06080d3029a146c0c282d105a624e43578aad014a12d45384047820a011c0c08a910002016421580510efe1e043c1818500a61dac55c80e712660d0a029c44b0ab20b4c462806301ba1a02028c0591522011c0c08ab900a6014407380f10522228431c863b116e21743f2891e80a7000408280471572112c548818100b225342ac82d3118a0374029806300c202ca031c56304da0052030c94d0522228431c88b706861d8c35589450f32026c2b188dc80a7016449e884314be21043b0805301cd011e0238a9100c21dfc3be805901ce209407d4061952204145378059008e) (q (ReplayFast.packedGroup 6 0xa440cc86cb038e086201dc50b13122444024401b80021eda002c0050886006a018c0010ecd006e002801b0126046402d401b800a03fc0278122800b00143f88001107d00160028031009e006c27d87dd08a601c41d6400580a600ec00284530245005e0988016800b0014029857b009a088c07d403b800a08042bd803a800b15ec02980050346041c1b482f2807703f4174899f0075014e0d08052806305244d5807b00da04ac018852902e1068e1138053009a03ea0d0c29d0251067e2a782db0851021e3cf80870e9d05762a980a88033160c00c4061839a0b0202dc06101fe03141f54051818a00ea01ec15d0aae050c49d803d00b61fbc19182d110f2230c01589d301c2078c0d98793106a1dec143850b13ae014440687c4833b1b0c4ba415d90e205663f7805b800220da01ec7db106e00043f7831f10e2008c41a819d0e7a016c14f80410ef600f407187c514ae05560a18556807b00f40ae815505de1f1452e819e80b720dc00087ef063e28a43ed837502ce15b422f8559099a056402d81a10f89016e1b6835100b600fa0d0c3471196121438c419f93ae20ba0cec31f06fa20820cdc151105d06664a2879c832f0c844ad408181021f52087c081021d005e0408016832b020443040478102011a013c081004d00ce040803283270204305418d810222520c5c0810699061e04088d2830302042db417f810216520adc0810769042e0d9812c81e315ec078401180ea1d5a004c3050cfe15b4128824f0012056c133823d0022025a04ec0c901b2027404d89450d79028e0008746813b026c3c640898286156a040c081013a2a6c3f54081810213ec0444081814612d404088830d6e049c413877702fe042c3f5417f9036028c25a80810d4e19cc0bf8153102d02264158001011105fe1f083df124104e609c855882eb04442ac40a3814605960a18930818b01b406240098afe00220b1c4970331057e24b819c803f12bc00f415d831a007a0acc4a7003d0506239801e827b11d400f413988a2007a09ac43f003d04be224801e822f064c00f41138af2007a088c581003d00262be800882170a444c840eb889e007a065c143015324c42ab85790011028e3f5809d800220aa044c9310fd502061ef83e309b1002600480798002177406f4009803e04740738009020a042c30b877110de199c09e81808013007c0448009013a039c03c878d0662020203cc75308961ccc05b82ad0fce1c0408e87f9058a184403c80a30fe101e605b82ad058a184445b83370c321a340bc848514ce2274231807914920f72051c7f9023a28141b1409d813a0c34073409d860a19fc040c08900121e340738479003e1fe4399813f078e04f402f841f0102032c4d9830104ce06dc04b80a3028202a41d3815d0139028e00f87f902b200f40aa809d88660bd408887f0812f04d401d80970281023e18f82d280a704a4100811705d500c609c8052803f007c3f980011089007e2bd89d3003e1ec404780310e82027446c877f0af6275c41c8761106202e422f8323100e207c4fa865f0cd219942d1886f1262050c27b84b5108605ec3658797128a039c05187c901620b4a051c87d01e6028c089812e813b0214047c031003e1ec4191857b1262230c168855902c6252c225802b01c213ec43c404586460b44461802b0af621e40f18a750366236c4684031803e1ec4191857b026e01144ad82d1013a1e5c49a856d1262230c1dc8a39011e0f5c0d9815f0f9200c40b08351026a03aa0afc9a10285023e4218877011d053e156830f058504e60ba804d007d03ee01f8372803f0594418801f1232000c4ef401f82ca007c1ac80fa80cb114c0c1401f82ca1fcc418801f064e01943cb401f9062007c032c9d71072100c2ab84f70286039c42184b5028a1a4c333401f8fe6274c3a0879712761dfc0e58831017e1c5c40f89d71072100c0a787c910b2007c09c89f508be01920a7c9d71072100c2ab815f02861d8407384b5061e0514308814e82cb2114000891900021fcc0bf877f02ca02140b1879701ce041430b886f0cce13e4421417f80021fcc04280e702c61e5c18682ad02d225e428588971085058e19380e5011a270c36485110025053e335874081d703ac0a04005800a053a00dc0050035057e00285c4818b0014062412b800a05fa094c0050315041e002861281d700142c240e3800a0a8203dc00502bd01a6002853e80830014280403f800a13ca01ec005096100ee002807a802f0c44094400f816e2a3a006c43d02c610d2002c00509f624c40834005807e038c007800d000a005c01d86ad030e1b240758885082a1b1a01dc041007a10f421a4017800a003c006803b002d00fe0078005001a00ee0958aa8802f0014007800d002e1ab4002803f0722110401d4017801e001400686810aae0034002800f030e1b2407184f70286005c0f98a9f01d500ee0c3803f00d2010401d855d075213dc2004187889e1744083406789a6019a07cc4d301f100665218018830b226c00c40b189a602c20c1c3390031060627a801882ff0a9400c4177840a00620bac9e7003105ce20e801882e312a400c416f84ea00620b5c42b003105a62e6801882cb296c00c415f840e00620abc21d003105464408018829b0e6400c4149840600620a1c4f1003104b6269820a823f13ac00c411b89c6) (ReplayFast.packedGroup 6 0x1a4c13c88b70b1a0db2028c931013100f6048803c804700bc43d40198bca00b4017803d01a6140c0118091013203fc017801900a213dc1b680670a89008e281809b013200bc4eb85e5021203fc011802d007a023c05580d3057a04c4498845f0282050c05887c7010e05e4067409b8a0600b4017803d0bca026404780ab01a6026c24289870cda04c443280ee8137026401789d70bca039c49881410286295c3be409981a6026403f802d005e00f4047809d0ea605e423480ab0bca033c2c9402f811e02ac01680d3014600bc06f80bd0af6026c3fc81590b4203a416889a30ea6053c08c846902f21af405282ef05e209cc08580dd82d61fc4067c11513e9026e3dd809b0f8900be0a08109014615ec03f8001005e1f3a051c0a3017b15ec04c807e814702f40518119026902f601680bd018305641ac8aa6817b034c04d808f019202ac555857b0ea611a40bc89cf0282025c3b887f1088205ac0b686a707c9028e084808f005a03840828023149a15ec04e4099805a037a047c0e905a501be1c480bd11f100b601680e9019e01bc06e8119059d00b62bd802d0ab21064047409782f222b45358922809703fc168403f81d61562001c84b01f2000c0608aab0646012c3b280fd007e02443a2818f06de0dd44ff8269024102462ab80c100961d9401f87cd0182249c3f182b301e6050a01fc32312b6026453282d102fa282c01f835106a606441ba80910ace025a025c40b01820c8c07c813700961f342ab82d313a629d44d180a505e20bbc13985ee80971f8c15983470096274c3a2404b94f2028a008c23f0095002611f8010800f0024003408f811e001a011c023000d057e11f887881cb0394003414f90b6001a0a4c9dd000d050649c800681c7038c003413d847e2862046c08d000d0106020800682771804003413591de001a098c9c3000d04b614d8006825708fc28941258662001a091c23f03c5048611f82a680bf017c003411b8a22001a08cc1df000d041e1928006820b0cac00340ff863e001a079c0f90f06110441e840301e6048207ec6b1013103e607e80c081eb03e407a40fd86b22aac49d40fb9556274a07cc3e70136102c07886690c3602dc2ab84fb057a2b7416540f591e6028e4eb883c81332b1c500407588d2121404c40058f7600143b8406d8396053a02ec03d0f59013e093874500da001c07a872f0e621d1c1a380d30a16028c49d8729050e007402e814301f2145408d873f03d2013a036ca0f0a2203f43a280fb0e520a7c4e18a0f0a220c9c069856305620f541e9888900da01d4137816306e103f628883270afe0a8c09d860081f7034c3a3852d141e144439880f50e5e03e439f8abd0dc21b7c4e186730b7a1e441f2873d028622ac1c9816e81f31d1c39880f50e5e028c52b815081eb028c07a8154814715ec05140f590f615643a28441089603d439e4029805202c207ac73f01a616743a340e9865a001a06bc287111d035601f836c8147028c39940d381d6044c2ac40cf928a001a063c53d04b614da062c871106903064258001023902be00a800b00260e0a050c4850a36261c4518a9c813316ac4794093855a0c3c3eb407f81ee1cca037c8c501e901a60a0813d132d016625e81ed0b0d008603480068037006c22587ad08821ebc20180eb0f6e1214049872d00021e8c3d286f501321e7c07989870cea19b40f388a30b46189c43286850dba13943a6832904ba1ed4010891d14ce0284572834f031614640c08187031a01bc03f838900b102663db800111c6006c22587ad08821ebc075855714b213dc2ce87b48127114c00d40518546001a00dc05100361e8a030c48501e607cc1718af7033e19d42d185f915c60184536818a8117192c0bf405186b20142044c327000d020e09a892680f712d41c3803280e3120c2b7406f88c21042035c407080a0652012c2650049016e34e861b00af04143e8402d889600b2029c57b02d1014649387a2809f1214057404d90b2108c54b404b8ada0b7420d40458a7214dc12c808b032500ee2258088800f00ec00388d90ed1001e0228007009a013c02987870096042431a8a74808b083c02780530f0e0c8c0258051009a04242ac85e505a60b44022878b10f21e2452e80e1087a1e52027c0530f0e015c027876880af04dc191806f156a18da027c04b13ae1e54027878900a224c427b81430f3607cc54f879c809f014c3c38197026e0134084890b01a6013a029c04b009a155c2ac88d90c3a275c22581430f2a1e4c25a878b017e100c1568a93058d014607581750075013e3c3874b14760304532404d8096274c395404b81aa1e72024c0eb030500ee3ce80010f19005e1598016805f01341ac802f13821dbc4d5402f830a03e40268785009e20dc01782ef05e209cc0288048805f114c2ac835900761a3c063804b0a4200bc09283b112e2026201dc0e9107e241427b884b08a615640c2805305a20b5418280cf0ece066414888130e461b2c0e3850b00761a7434d85170a3a18243468249050a015c4ef84811179014e41f84030522204c39181b903ae1e74365850b00761a4c47285170a3a079c35d853d13be26141f78082809f233406b844d009e04941d2838e809f22141ac80c513be25c40af404d8002058403580fd07d601d4024c1e90f0a114c0c28905024604b427b80431096))) (q (ReplayFast.packedGroup 6 0xc00b85e50002001c0048111007d00262f28001000e05942f28001000e002400d88d90091007630888b7157a039a00bc01d02c9004627d85e5000224c40034009839e1794001850b1592146c25a8989037a0fcc349827b110622dc2c480390012299c1ca40098c9a060424488ae8007000c03c811d00620c8c093811101f2009404180110056000c09380f900620444191806d0086002424a801e8007009403d805502f2049c01181c70bca000408e803101f2022401b82bd00062aac191805700ba236c28187e3002e00b4461802902ee02ca00bc31100460b64159834700b2187c31288fb0c56173c14280b5002d015601881270bca000408e82bd00062aac02e803d80aa230a018c5e5000200c45558635011500c62f2800100ce006c04480371556155c018807b07fa00f40a140318062179201ec387071212d400d80e7007a26b415689790c22141c031806b0289016e0f984b50556072c42c85f50c22185c441886f0c1e14c4265402d824e1f3200fc12700d200b400f8863025501663e6864f107901060478040805b01a4016404181c60314058804101a9015e2bd8323003215b4461802b0832249a008c127010a04bc0084051815e047a021c06d01460dd201ec0e7061a006a015c2d11186057c01580c88067029404d856c805b02942b6400780660564225803d005a1e8c00380da807b00b406587a2805b00cc0ac803b00660564225802d022600642f2811d024e00f406d850b00e2135201ec11d0a3600cc0ac844b00321fc44838771007a035a016c0330c6a0562003c007008621740304007896a014454c869d0c3600cc0ac8077005a001c09f84b500a2016c54c402d80ae00b2003c1cb041e12d408e803302b215b41e385e502ba107c20d894907a2007400340518066056403b81cb041e0474281850b005a15b41e3815d083e017c4a48007819a001a021c11d01261ae42f886a1096a0474019815909b20e4c02c853b13aa0fb4021844b00a20ea202cc11d00b2142428286db0bca12d43f387010fa2018415683430c22180c457834b08b2043a02cca99010e1a72028c38d078d011608085c6806701fc03e877100a21e8c0e5811d0fce1c0405f80990a1202743e882ad058e18440378045096a05ec2f28883028a0164019406f80fa1dc402887a3039602fc04c811d081603c43e882ad058e1864445861103ce027428587e70e021dd41fe806f01021304325809f00e62044049c51b0bc901ce05f809313ea00b4039409f881601443d180f102a20e5c3f888ab0bc9026602887a300fa1dc405f81cb023a102c3f3870101e2027454c84cb09a21ff44f2804502a215342a58389070e1fc416386110c32185c0f385cf1116178404c814b13ea120424c80c6813b02fc056869c80fb13ec02880a90f4501ce22f809e80a302840aa8051132a0284022807f01720284234817901ba273a028c0a1003203dc169807305a201440b5817680a300ac09180510d7901ce050815505a60b440dc87bb015601cc486809d0226028403f846902d6273c04b87f080e7028408e87710032050c05e810d00e607a428a807d0f4e035a05ec11d00fe006409380710f76028405e80d901ae19c428a80d0817b1eec35b81e701b1027605e809d0d7900a6169802905a102862f2811d0032028400e877081430284069811d0fa608ea050c0d3023a01fc3dd80a10fe21104483877114ae1f4206dc9070ee103661c9814d10aa1fc2068c59f0dd6055a064c13701c100b6092802c818b062401640bd81b200b2058c19100590296194802c81470c84016409d819200b202fc05f0059026e23d802c813310b407640338a9600ca00bc311002d024633e8158811703140ac4089824e1c7a03dc1270e8900de093880e806b00d401b89a90df101c6141813d0fed019e093802280ab036c0164049809217942bd805505a206e400c8071024e008c033816480e3049c285802280ab0c8c024c0790ee101160898048804b1794000802501f500c600080fa804b03440128064805f046c2f6402581121794048800580020424002801b003201fc191850b0af600bc03340058a3612d400080050db61b7c36e890f0b7a199c01284030e6e16ea012c40b01e211143f880310f8e183c484877c800b000420580f10a36299c00284450e25001628d8571066a15bc0388a670002102c07880250a0a142428580e7068e029c00281cb008a1a4c441837b0b110116244851b096a133c1bc837b021e08c42a04005800a11140a4877c804b146c2b784890ae2299c0128a990089009625a869311ca220c35d8589004a25d41ca83f30115011628d84b50cce262402a84c903a2070403d86b7008901ee25a88830b1201ec1ca8603102a1922048c0910bca000455389d2812324a407b408f820e00b2044c1130271021e30d806080db045c016406180da039a028c0a502e5012e0278031811200840948351025a0db2016c1270eca012c3a4803100a21d9c03080870eba275c4e9875f0e4e00b42ce874e810f1d9c00081530ea50186018803e80a30554018c57b0061012e46c8030807b281435b403180621d4a017c1b9039e242c00d402d8dd21d543af8061090a298a011c0f90f05006601789d30032013c04c401981a600b401785e5004600f400c809901fe01440a180670372012a033c98915d2) (q (ReplayFast.packedGroup 4 0x23c03b857b02620394046811b00260dda003c0030052000c0038077002e179400780090006001c073807714ae007c00d80230a06046c01386110d260132011c0030261007e01e8006801f000c0038077027615ec00740098006008c50f80090006039c00f80230a06006400d802b0bca0d1c15680d30686067437183f30c36189c05d80468057014c003402790fa22dc2978a3d03d2145402840238006001c03b8130803f034c0018011004601dc09d4009804a013a003c005000603040048090800b01e40698003000e049c00c801b000a2aac007802501ea01ea007c6b100662802002c0d30816004400180190036072c2f2801f08d2030c00283fd02f207e41bc8389019e187c2e486870db6052c007814701ce0c3c053815b012a009a002c079000e000c002857b0095007e0018079000e007c014c57b0081007e069840b0022179400180190036072c00280bf07fa0de41c380e7055a0b1c30886190c2e21f445b85cf111621bc01a80a7066e052c3ba87fd030d001600f85e500f2001c2bd80d30e5e0014032401f8bca102c03c800701ce15ec069801114ae01940274017943e04c2000c001000d004601285e500f2001c001801100921dec394801b0af6005c0bc807513ae1df200bc02f006617b2004c09b0999000e2f28001000e) (ReplayFast.packedGroup 3 0x2f28001000e001406980030012002c00880190036030449380910042110422f8167105e22b45658060801717940a980008013001c00280d30006002404580110f8a006400d800d0e7a291c02d800a801b001400385e50006006400d80d300220304222882f003a0182005c0050012001c2f280030032006c3e280d30182024422f80b7012e066a004c0090bca00040018103002d002601d80090036049c012801f002a283c00580af00262804007800d0d59007e2f280010006046c23b8130801f17940698007090a0114099400980060062003c5e50002001400180070ffe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296182 : (runProg 6 (evenMask 217) (s2296182,get4 s2296182 0) p2296182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h44 h50 h52 h58 h59 h60 h64 h92 h100 h124 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296182 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4086,(R u1 Z15 1),(R u1 Z15 1)⟩,Z948,Z2061,Z3524⟩,⟨(R u7 Z338 7),Z1191,Z2383,Z3756⟩,⟨Z535,(R Z1472 u61 61),(R Z2722 u61 61),Z3909⟩,⟨Z775,(R u101 (R u65 Z1692 65) 101),(R u126 Z3306 126),Z3994⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4119,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1000,(R (R Z2167 u105 105) u122 122),Z3575⟩,⟨(R u1 Z398 1),Z1222,(R (R Z2458 u44 44) u64 64),Z3786⟩,⟨(R Z596 u92 92),Z1538,Z2817,Z3932⟩,⟨Z810,(R u100 Z1852 100),Z3337,(R Z4018 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4148,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1082,(R u124 (R u100 Z2257 100) 124),Z3618⟩,⟨Z457,(R Z1309 u28 28),(R u50 Z2547 50),Z3831⟩,⟨Z702,Z1563,Z2898,Z3953⟩,⟨(R u50 Z873 50),(R u37 Z1908 37),Z3425,Z4039⟩⟩,⟨⟨(R Z296 u69 69),(R u7 Z1146 7),Z2330,Z3708⟩,⟨Z488,(R (R Z1364 u28 28) u59 59),(R (R Z2641 u113 113) u123 123),Z3885⟩,⟨(R u71 Z748 71),(R (R Z1629 u28 28) u64 64),(R u126 (R u125 Z3186 125) 126),Z3973⟩,⟨(R Z912 u114 114),(R u37 (R u7 Z1973 7) 37),Z3477,(R Z4060 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4090,(R u65 Z22 65),(R u65 Z22 65)⟩,Z964,(R u57 Z2080 57),Z3534⟩,⟨(R u7 Z343 7),Z1196,Z2392,Z3760⟩,⟨Z546,Z1502,(R u50 Z2765 50),Z3914⟩,⟨Z787,(R u50 Z1732 50),Z3318,Z4000⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4125,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1021 u92 92),(R (R Z2193 u44 44) u59 59),Z3589⟩,⟨(R u65 Z424 65),Z1233,Z2481,Z3792⟩,⟨Z602,(R u126 Z1542 126),(R (R Z2856 u117 117) u127 127),Z3940⟩,⟨(R u1 Z823 1),(R u100 Z1866 100),Z3353,Z4023⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4161 u127 127),(R Z164 u36 36),(R Z164 u36 36)⟩,Z1102,(R u124 Z2261 124),Z3644⟩,⟨Z472,(R Z1313 u58 58),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3837⟩,⟨(R u7 Z713 7),Z1568,Z2911,Z3960⟩,⟨Z878,(R u101 Z1932 101),Z3433,Z4043⟩⟩,⟨⟨(R u71 Z319 71),(R u71 Z1163 71),Z2342,Z3715⟩,⟨Z493,Z1384,(R Z2645 u123 123),Z3897⟩,⟨Z759,Z1634,(R u126 (R u125 Z3194 125) 126),Z3980⟩,⟨Z917,(R u101 (R u71 Z1999 71) 101),Z3503,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4096,(R u65 Z31 65),(R u65 Z31 65)⟩,Z971,(R (R Z2138 u44 44) u58 58),Z3563⟩,⟨(R u71 Z363 71),Z1200,Z2404,Z3764⟩,⟨(R (R Z572 u28 28) u44 44),Z1508,(R u126 Z2799 126),Z3922⟩,⟨Z798,(R Z1763 u114 114),Z3323,Z4007⟩⟩,⟨⟨⟨Z88,Z4133,Z88,Z88⟩,Z1027,(R Z2218 u105 105),Z3596⟩,⟨Z446,(R u57 Z1245 57),Z2486,Z3823⟩,⟨(R Z621 u5 5),(R u126 Z1546 126),Z2863,(R Z3944 u93 93)⟩,⟨Z833,(R u100 Z1870 100),Z3385,Z4027⟩⟩,⟨⟨Z247,Z1128,(R u124 Z2268 124),Z3663⟩,⟨Z479,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3866⟩,⟨(R u7 Z723 7),Z1584,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z3964 u93 93)⟩,⟨(R u50 Z884 50),(R u101 Z1938 101),Z3439,(R Z4050 u93 93)⟩⟩,⟨⟨(R u71 Z327 71),(R u71 Z1171 71),(R u126 Z2367 126),Z3721⟩,⟨Z500,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u124 (R u100 Z2681 100) 124),Z3901⟩,⟨Z765,Z1656,(R (R (R Z3233 u59 59) u61 61) u64 64),Z3984⟩,⟨Z924,Z2027,Z3509,Z4071⟩⟩⟩,⟨⟨⟨⟨Z35,Z4115,Z35,Z35⟩,(R Z993 u52 52),Z2156,Z3569⟩,⟨(R u71 Z369 71),Z1205,Z2437,Z3780⟩,⟨Z583,Z1517,Z2808,Z3926⟩,⟨Z806,(R u100 Z1799 100),Z3328,Z4012⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4140,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1041,(R (R Z2222 u105 105) u123 123),Z3614⟩,⟨Z453,(R u57 Z1253 57),(R u57 (R u50 Z2497 50) 57),Z3827⟩,⟨Z667,Z1555,(R (R Z2881 u52 52) u64 64),Z3949⟩,⟨Z864,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z3395,(R Z4034 u93 93)⟩⟩,⟨⟨(R Z269 u5 5),(R u7 Z1137 7),(R u37 Z2287 37),Z3689⟩,⟨Z483,Z1341,(R (R Z2615 u52 52) u59 59),Z3881⟩,⟨(R u71 Z740 71),Z1606,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z3969⟩,⟨Z901,Z1957,Z3449,(R Z4055 u93 93)⟩⟩,⟨⟨(R u71 Z332 71),Z1182,(R u126 Z2374 126),Z3749⟩,⟨Z522,Z1450,(R u124 Z2691 124),Z3905⟩,⟨Z771,(R u37 (R u1 Z1666 1) 37),(R u126 (R u124 Z3302 124) 126),Z3989⟩,⟨Z938,(R u100 Z2048 100),Z3515,(R Z4078 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4087,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z952,(R u57 Z2067 57),Z3525⟩,⟨(R u7 Z339 7),Z1193,Z2385,Z3757⟩,⟨Z538,(R Z1473 u61 61),Z2753,Z3910⟩,⟨Z776,(R u101 (R u65 Z1698 65) 101),(R u124 Z3308 124),Z3995⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4122,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1002,(R (R Z2168 u105 105) u122 122),Z3577⟩,⟨Z410,Z1223,(R (R Z2460 u44 44) u64 64),Z3787⟩,⟨(R Z597 u92 92),(R u126 Z1539 126),Z2821,(R Z3937 u127 127)⟩,⟨Z811,(R u100 Z1854 100),Z3339,Z4019⟩⟩,⟨⟨⟨Z141,Z4149,Z141,Z141⟩,Z1087,(R u100 Z2258 100),Z3619⟩,⟨Z459,(R (R Z1310 u28 28) u58 58),(R u50 Z2548 50),Z3832⟩,⟨Z703,Z1564,Z2906,Z3955⟩,⟨Z875,(R u37 Z1910 37),Z3427,Z4040⟩⟩,⟨⟨(R u7 Z304 7),(R u7 Z1148 7),Z2333,Z3710⟩,⟨Z489,(R (R Z1365 u28 28) u59 59),(R (R Z2642 u113 113) u123 123),Z3886⟩,⟨(R u71 Z749 71),(R Z1630 u64 64),(R u126 (R u125 Z3187 125) 126),Z3975⟩,⟨(R Z913 u114 114),(R u37 (R u7 Z1974 7) 37),Z3495,(R Z4061 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4093,(R u65 Z23 65),(R u65 Z23 65)⟩,Z966,Z2117,Z3545⟩,⟨(R u7 Z344 7),Z1197,Z2394,Z3761⟩,⟨(R (R Z569 u28 28) u44 44),Z1503,(R u50 Z2766 50),Z3918⟩,⟨Z790,(R Z1734 u36 36),Z3319,(R Z4001 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4130 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1022 u92 92),(R (R Z2194 u44 44) u59 59),Z3591⟩,⟨Z440,(R u57 Z1239 57),Z2482,Z3803⟩,⟨Z605,Z1543,(R (R Z2858 u117 117) u127 127),Z3941⟩,⟨(R u1 Z825 1),(R u100 Z1867 100),Z3372,Z4024⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4164 u127 127),(R u100 Z182 100),(R u100 Z182 100)⟩,Z1115,(R u124 (R u100 Z2263 100) 124),Z3645⟩,⟨Z473,(R (R Z1314 u28 28) u58 58),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3841⟩,⟨(R u7 Z716 7),Z1569,(R u57 Z2926 57),Z3961⟩,⟨(R u50 Z879 50),(R u101 Z1933 101),Z3434,Z4045⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1165 71),Z2344,Z3716⟩,⟨Z496,(R (R Z1388 u89 89) u92 92),(R (R Z2646 u113 113) u123 123),Z3898⟩,⟨Z761,Z1652,(R u126 Z3200 126),Z3981⟩,⟨Z919,(R u101 (R u71 Z2000 71) 101),Z3505,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4101 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,Z973,(R (R Z2140 u44 44) u58 58),Z3564⟩,⟨(R u71 Z365 71),Z1201,(R (R Z2432 u109 109) u127 127),Z3775⟩,⟨Z573,Z1511,(R (R Z2802 u114 114) u117 117),Z3923⟩,⟨Z800,Z1765,Z3324,Z4008⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4135,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1028,(R (R Z2219 u105 105) u123 123),Z3599⟩,⟨Z450,(R u57 Z1248 57),Z2487,Z3824⟩,⟨(R Z625 u5 5),(R Z1547 u93 93),Z2869,Z3945⟩,⟨(R u65 Z840 65),(R u37 Z1874 37),Z3386,Z4029⟩⟩,⟨⟨Z261,Z1129,(R u124 (R u100 Z2269 100) 124),Z3665⟩,⟨Z480,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2594,Z3868⟩,⟨(R u71 Z733 71),Z1585,(R u124 Z3095 124),Z3965⟩,⟨Z885,(R u101 Z1939 101),Z3443,(R Z4051 u93 93)⟩⟩,⟨⟨(R u71 Z328 71),(R u71 Z1172 71),(R u126 Z2369 126),Z3722⟩,⟨Z503,(R (R Z1392 u92 92) u123 123),(R u124 Z2682 124),Z3902⟩,⟨Z768,(R Z1657 u92 92),(R (R (R Z3234 u59 59) u61 61) u64 64),Z3985⟩,⟨Z926,Z2031,Z3510,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4116,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z994 u28 28) u52 52),(R (R Z2164 u105 105) u122 122),Z3570⟩,⟨(R u71 Z370 71),Z1210,Z2439,Z3782⟩,⟨Z585,(R Z1524 u62 62),Z2811,Z3929⟩,⟨Z807,Z1817,Z3331,Z4013⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4142,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1046 u5 5),(R u100 Z2251 100),Z3615⟩,⟨Z454,(R u57 Z1254 57),(R u57 Z2499 57),Z3828⟩,⟨Z675,Z1557,(R (R Z2884 u52 52) u64 64),Z3950⟩,⟨Z865,Z1905,Z3397,Z4035⟩⟩,⟨⟨Z289,(R u7 Z1139 7),(R u37 Z2291 37),Z3690⟩,⟨Z485,Z1353,(R (R Z2616 u52 52) u59 59),Z3882⟩,⟨(R u71 Z742 71),Z1614,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z3970⟩,⟨Z902,Z1958,Z3452,(R Z4056 u93 93)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1186,(R u126 Z2375 126),Z3752⟩,⟨Z523,(R Z1469 u61 61),(R u124 (R u100 Z2693 100) 124),Z3906⟩,⟨Z772,(R u37 (R u1 Z1672 1) 37),(R u126 (R u124 Z3303 124) 126),Z3990⟩,⟨Z940,(R u100 Z2049 100),Z3519,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4088,(R u65 Z19 65),(R u65 Z19 65)⟩,Z958,(R u57 Z2070 57),Z3528⟩,⟨(R u7 Z340 7),Z1194,Z2388,Z3758⟩,⟨Z540,Z1500,(R u50 Z2754 50),Z3912⟩,⟨Z777,Z1712,(R u124 Z3309 124),(R Z3998 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4123,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1009,Z2170,Z3578⟩,⟨(R u65 Z415 65),Z1225,(R (R Z2461 u44 44) u64 64),Z3789⟩,⟨(R Z598 u92 92),Z1540,Z2824,(R Z3938 u127 127)⟩,⟨(R u1 Z814 1),(R u100 Z1860 100),Z3341,Z4020⟩⟩,⟨⟨⟨Z155,(R Z4152 u127 127),Z155,Z155⟩,Z1098,(R u124 Z2259 124),Z3620⟩,⟨Z460,(R (R Z1311 u28 28) u58 58),(R u50 Z2551 50),Z3833⟩,⟨Z704,Z1565,Z2907,Z3956⟩,⟨Z876,(R u37 Z1911 37),Z3430,Z4041⟩⟩,⟨⟨(R u7 Z305 7),(R u7 Z1149 7),Z2336,Z3712⟩,⟨Z490,(R (R Z1366 u28 28) u59 59),(R Z2643 u113 113),Z3895⟩,⟨(R u71 Z751 71),(R (R Z1631 u28 28) u64 64),(R u126 (R u125 Z3188 125) 126),Z3976⟩,⟨(R Z914 u114 114),(R u101 (R u71 Z1988 71) 101),Z3498,(R (R Z4064 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4094,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,Z2122,Z3547⟩,⟨Z360,Z1198,Z2398,Z3762⟩,⟨(R (R Z570 u28 28) u44 44),Z1505,(R u126 Z2793 126),Z3920⟩,⟨Z794,(R u100 Z1749 100),Z3321,Z4002⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4131 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1023,(R (R Z2195 u44 44) u59 59),Z3593⟩,⟨Z443,(R u57 Z1242 57),Z2484,Z3806⟩,⟨Z609,(R u126 Z1544 126),Z2859,Z3942⟩,⟨(R u1 Z827 1),(R u100 Z1868 100),Z3382,Z4025⟩⟩,⟨⟨Z184,Z1126,(R u124 Z2265 124),Z3651⟩,⟨Z476,Z1331,(R (R u50 Z2564 50) u52 52),Z3854⟩,⟨(R u7 Z720 7),Z1571,(R u57 Z2927 57),Z3962⟩,⟨(R u50 Z880 50),(R u101 Z1934 101),Z3436,Z4046⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1167 71),Z2347,Z3718⟩,⟨Z497,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u124 Z2678 124),Z3899⟩,⟨Z762,(R Z1654 u92 92),(R u126 (R Z3210 u122 122) 126),Z3982⟩,⟨Z921,Z2011,Z3506,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4102 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,Z976,(R (R Z2141 u44 44) u58 58),Z3566⟩,⟨(R u71 Z367 71),Z1202,(R (R Z2434 u109 109) u127 127),Z3776⟩,⟨Z576,Z1512,Z2806,Z3924⟩,⟨Z801,(R Z1787 u36 36),Z3325,Z4009⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4136,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1032,(R (R Z2220 u105 105) u123 123),Z3602⟩,⟨Z451,(R u57 Z1250 57),(R u57 (R u50 Z2490 50) 57),Z3825⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z1553,Z2875,Z3946⟩,⟨(R u65 Z843 65),(R u37 (R Z1888 u5 5) 37),Z3388,Z4030⟩⟩,⟨⟨Z264,(R u7 Z1132 7),(R u37 Z2278 37),Z3666⟩,⟨Z481,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2607,Z3875⟩,⟨(R u71 Z736 71),(R (R Z1603 u93 93) u127 127),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z3966⟩,⟨Z892,(R u101 Z1940 101),Z3445,(R Z4052 u93 93)⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z1174 71),(R u126 Z2371 126),Z3724⟩,⟨Z515,(R (R Z1393 u89 89) u123 123),(R u100 Z2683 100),Z3903⟩,⟨Z769,(R Z1658 u92 92),(R (R Z3235 u61 61) u64 64),Z3986⟩,⟨Z932,(R Z2033 u36 36),Z3512,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4117,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z995 u28 28) u52 52),(R Z2165 u105 105),Z3572⟩,⟨Z387,Z1213,Z2444,Z3783⟩,⟨Z594,(R Z1526 u62 62),Z2813,Z3930⟩,⟨Z808,(R u100 Z1847 100),Z3333,(R Z4016 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4143,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),(R u124 Z2252 124),Z3616⟩,⟨Z455,Z1288,(R u57 Z2503 57),Z3829⟩,⟨Z678,Z1560,(R (R Z2885 u52 52) u64 64),Z3951⟩,⟨Z866,(R u37 Z1906 37),Z3401,Z4036⟩⟩,⟨⟨Z290,(R u7 Z1141 7),(R Z2299 u61 61),Z3696⟩,⟨Z486,Z1358,(R (R Z2618 u52 52) u59 59),Z3883⟩,⟨(R u71 Z745 71),(R Z1627 u28 28),(R u124 (R (R Z3103 u92 92) u123 123) 124),Z3971⟩,⟨Z904,(R u37 (R u7 Z1962 7) 37),Z3454,(R Z4057 u93 93)⟩⟩,⟨⟨Z334,Z1187,(R Z2377 u109 109),Z3754⟩,⟨Z525,(R Z1470 u61 61),(R u37 Z2712 37),(R Z3907 u93 93)⟩,⟨Z773,(R u37 (R u1 Z1677 1) 37),(R u126 Z3304 126),Z3991⟩,⟨Z943,Z2051,Z3521,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4089,(R u65 Z21 65),(R u65 Z21 65)⟩,Z961,(R u57 Z2074 57),Z3531⟩,⟨(R u7 Z341 7),Z1195,Z2389,Z3759⟩,⟨Z541,Z1501,(R u50 Z2760 50),Z3913⟩,⟨Z778,(R u50 Z1729 50),Z3317,Z3999⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4124,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1017 u92 92),(R (R Z2191 u44 44) u59 59),Z3579⟩,⟨(R u65 Z418 65),Z1231,Z2474,Z3791⟩,⟨Z599,(R u126 Z1541 126),Z2829,Z3939⟩,⟨(R u1 Z817 1),(R u100 Z1861 100),Z3351,Z4021⟩⟩,⟨⟨⟨Z158,Z4158,Z158,Z158⟩,Z1101,(R u100 Z2260 100),Z3632⟩,⟨Z469,(R (R Z1312 u28 28) u58 58),(R u50 Z2560 50),Z3835⟩,⟨(R u7 Z710 7),Z1566,Z2909,(R Z3959 u127 127)⟩,⟨(R u50 Z877 50),(R u37 Z1912 37),Z3432,Z4042⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1158 71),Z2340,Z3713⟩,⟨Z492,(R Z1367 u59 59),(R (R Z2644 u113 113) u123 123),Z3896⟩,⟨Z758,(R (R Z1632 u28 28) u64 64),(R u126 (R u125 Z3192 125) 126),(R Z3979 u127 127)⟩,⟨(R Z916 u114 114),(R u101 (R u71 Z1997 71) 101),Z3500,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4095,(R u65 Z26 65),(R u65 Z26 65)⟩,Z970,Z2124,Z3550⟩,⟨(R u71 Z362 71),Z1199,Z2401,Z3763⟩,⟨(R (R Z571 u28 28) u44 44),Z1506,(R u126 Z2794 126),Z3921⟩,⟨Z796,(R u100 Z1753 100),Z3322,Z4004⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4132,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1025,(R (R Z2217 u105 105) u123 123),Z3595⟩,⟨Z444,(R u57 Z1244 57),Z2485,Z3822⟩,⟨Z618,(R u126 Z1545 126),Z2862,Z3943⟩,⟨(R u1 Z830 1),(R u100 Z1869 100),Z3384,Z4026⟩⟩,⟨⟨(R u100 Z187 100),Z1127,(R u124 (R u100 Z2266 100) 124),Z3661⟩,⟨Z478,(R (R Z1335 u89 89) u92 92),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3861⟩,⟨(R u7 Z722 7),Z1572,(R u57 Z2928 57),Z3963⟩,⟨(R u50 Z882 50),(R u101 Z1937 101),Z3437,(R Z4049 u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R u71 Z1169 71),(R Z2353 u62 62),Z3719⟩,⟨Z499,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2680,Z3900⟩,⟨Z764,(R Z1655 u92 92),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z3983 u93 93)⟩,⟨Z922,Z2025,Z3508,Z4070⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4114,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z992 u28 28) u52 52),(R (R Z2143 u44 44) u58 58),Z3568⟩,⟨(R u71 Z368 71),Z1203,Z2435,Z3778⟩,⟨Z577,Z1514,Z2807,Z3925⟩,⟨Z802,(R Z1788 u36 36),Z3327,Z4010⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4139 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1038,(R Z2221 u123 123),Z3613⟩,⟨Z452,(R u57 Z1251 57),(R u57 (R u50 Z2493 50) 57),Z3826⟩,⟨Z652,Z1554,(R (R Z2880 u52 52) u64 64),Z3947⟩,⟨(R u65 Z849 65),(R u101 Z1889 101),Z3390,(R Z4033 u127 127)⟩⟩,⟨⟨Z267,(R u7 Z1135 7),(R u37 Z2285 37),Z3670⟩,⟨Z482,(R (R Z1339 u89 89) u122 122),Z2610,Z3880⟩,⟨(R u71 Z739 71),(R (R Z1605 u93 93) u127 127),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z3967⟩,⟨Z895,(R u101 Z1941 101),Z3446,(R Z4054 u93 93)⟩⟩,⟨⟨(R u71 Z331 71),(R u71 Z1175 71),(R u126 Z2372 126),Z3733⟩,⟨Z519,Z1449,(R u124 (R u100 Z2690 100) 124),Z3904⟩,⟨Z770,Z1659,(R u126 (R u124 Z3301 124) 126),Z3988⟩,⟨Z935,(R Z2034 u36 36),Z3514,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4118,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z996 u28 28) u52 52),(R (R Z2166 u105 105) u122 122),Z3574⟩,⟨(R u1 Z392 1),Z1219,(R (R Z2456 u44 44) u64 64),Z3784⟩,⟨(R Z595 u92 92),Z1537,Z2815,Z3931⟩,⟨Z809,(R u100 Z1848 100),Z3335,Z4017⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4146 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1076,(R u124 Z2255 124),Z3617⟩,⟨Z456,Z1293,(R u57 Z2506 57),Z3830⟩,⟨Z701,Z1562,Z2889,Z3952⟩,⟨(R u50 Z868 50),(R u37 Z1907 37),Z3424,Z4037⟩⟩,⟨⟨Z293,(R u7 Z1145 7),Z2329,Z3707⟩,⟨Z487,(R (R Z1363 u28 28) u59 59),(R (R Z2619 u52 52) u59 59),Z3884⟩,⟨(R u71 Z746 71),(R (R Z1628 u28 28) u64 64),(R u124 (R (R Z3104 u92 92) u122 122) 124),Z3972⟩,⟨Z907,(R u37 (R u7 Z1971 7) 37),Z3456,(R Z4058 u93 93)⟩⟩,⟨⟨(R u7 Z335 7),Z1189,Z2382,Z3755⟩,⟨Z529,(R Z1471 u61 61),(R u37 Z2716 37),(R Z3908 u93 93)⟩,⟨Z774,(R u37 (R u1 Z1678 1) 37),(R u126 Z3305 126),Z3992⟩,⟨Z945,(R u100 Z2054 100),Z3522,Z4085⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296182 ok2296182)
