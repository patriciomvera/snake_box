import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2296198 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16912449543) (lf 286725) (lf 286725)) (lf 8707709976289488437388) (lf 103367511432038939215151126) (lf 1085498367919587536)) (node (node (lf 1543675923) (lf 116560715481146) (lf 1543675923) (lf 1543675923)) (lf 3691307031) (lf 53332555702301) (lf 17114710238)) (node (node (lf 8117414157133615890572) (lf 138554572243056) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 140200551866551) (lf 1013431976446263456) (lf 3440955)) (node (lf 56628540137507) (lf 100344827939109294114897932) (lf 16040943787) (lf 3285391))) (node (node (node (lf 1122313) (lf 136349911810076) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 53332287332425) (lf 8523800679)) (node (node (lf 47832447049751) (lf 13422420040) (lf 47832447049751) (lf 47832447049751)) (lf 94905178115550791936065562) (lf 139103053717709) (lf 3482023)) (node (lf 8191210140627843104918) (lf 680003) (lf 13208400242012188368934) (lf 3195211)) (node (lf 22542605918217) (lf 1827023) (lf 139104127639725) (lf 3408249))) (node (node (node (lf 112710479126669) (lf 138549740404776) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849709) (lf 15101272277) (lf 16712007896)) (node (node (lf 118757994446996) (lf 15436734566) (lf 118757994446996) (lf 118757994446996)) (lf 8389107757) (lf 123710025195735) (lf 3227927)) (node (lf 15100813457) (lf 963883583378350214) (lf 57731273269289) (lf 3490133)) (node (lf 32438747504683) (lf 123709085524113) (lf 110621361578709332567638062) (lf 3383707))) (node (node (node (lf 5435957261) (lf 12214362166) (lf 5435957261) (lf 5435957261)) (lf 483379) (lf 6107586587) (lf 139104127525053)) (node (node (lf 18143888236565) (lf 123159664394326) (lf 18143888236565) (lf 18143888236565)) (lf 69823216705591) (lf 12986944728738600517712) (lf 3326251)) (node (lf 3020202019) (lf 8560262138234951729288) (lf 136905372803273) (lf 3375461)) (node (lf 1053944579064422562) (lf 12544200349672429731908) (lf 62129856716849) (lf 13422362631)))) (node (node (node (node (lf 1327238) (lf 92369446043676) (lf 1327238) (lf 1327238)) (lf 7449485359) (lf 999917878962077846) (lf 1085497268139327664)) (node (node (lf 1220629) (lf 131953878499386) (lf 1220629) (lf 1220629)) (lf 12752183462) (lf 68725718491165) (lf 140203706269886)) (node (node (lf 4228112407) (lf 139654889193596) (lf 4228112407) (lf 4228112407)) (lf 9371806279240076607646) (lf 1925283) (lf 3350935)) (node (lf 100616656707747) (lf 14832738501) (lf 8389501035) (lf 3408241))) (node (node (node (lf 11342585993) (lf 100066832859176) (lf 11342585993) (lf 11342585993)) (lf 1450033) (lf 123709622509781) (lf 7986798647)) (node (node (lf 14429905047) (lf 123158724870216) (lf 14429905047) (lf 14429905047)) (lf 104466222637210) (lf 8265136760400524181660) (lf 3211529)) (node (lf 1297054836638056464) (lf 4899512325) (lf 128108608413863) (lf 3342667)) (node (lf 92919941079177) (lf 62128917192781) (lf 139104127393965) (lf 3506553))) (node (node (node (lf 112161730035853) (lf 109962706092076) (lf 112161730035853) (lf 112161730035853)) (lf 11879686313) (lf 136904298930377) (lf 8389615675)) (node (node (lf 32437673631771) (lf 16644694136) (lf 32437673631771) (lf 32437673631771)) (lf 12685107373) (lf 123710025162911) (lf 3375389)) (node (lf 2886000675) (lf 44535120453701) (lf 8121032777) (lf 3424599)) (node (lf 10994736874783114616866) (lf 8265082710607389065360) (lf 140203907735783) (lf 3506559))) (node (node (node (lf 5436219409) (lf 116560447045686) (lf 5436219409) (lf 5436219409)) (lf 3691405331) (lf 14967070875) (lf 139104060407996)) (node (node (lf 85837127663780156267462668) (lf 138552827412566) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 69823216672799) (lf 12986944728738332016672) (lf 3211569)) (node (lf 2751766533) (lf 1695949) (lf 1117024664621465800) (lf 3506533)) (node (lf 90673421238059478307651596) (lf 12544200349672429617172) (lf 13577312605488510992432) (lf 14227767303)))) (node (node (node (node (lf 73735) (lf 10469531676) (lf 73735) (lf 73735)) (lf 7449600047) (lf 122060220711062) (lf 1007699)) (node (node (lf 1946329093) (lf 13422362691) (lf 1946329093) (lf 1946329093)) (lf 104465886920854) (lf 139103053766869) (lf 3252619)) (node (lf 12819112095) (lf 104466222547104) (lf 195720318353476) (lf 3211591)) (node (lf 127005875314855) (lf 14832738445) (lf 7584194605) (lf 3359091))) (node (node (node (lf 900812294115631238) (lf 11274936360) (lf 900812294115631238) (lf 900812294115631238)) (lf 62125695672361) (lf 123709622509769) (lf 8121147481)) (node (node (lf 14563860629) (lf 138551887888456) (lf 14563860629) (lf 14563860629)) (lf 1548349) (lf 1826911) (lf 3162383)) (node (lf 15100813471) (lf 117111747322053) (lf 7584161895) (lf 3293521)) (node (lf 128104447385737) (lf 62127843385361) (lf 62129856929895) (lf 3375485))) (node (node (node (lf 1433745) (lf 117659287601196) (lf 1433745) (lf 1433745)) (lf 16174686381) (lf 9150593986187843240136) (lf 8255266875)) (node (node (lf 10404224882845128286226) (lf 17047347326) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139100906021037) (lf 9371950412022486253726) (lf 3391779)) (node (lf 1351843) (lf 57730333745221) (lf 66528037642281) (lf 3359067)) (node (lf 129204361732267) (lf 5704933395) (lf 140203773485231) (lf 11274616839))) (node (node (node (lf 11879456909) (lf 131953610063926) (lf 11879456909) (lf 11879456909)) (lf 417813) (lf 53332555816989) (lf 69827243663423)) (node (node (lf 103914386137229) (lf 136354475212896) (lf 103914386137229) (lf 103914386137229)) (lf 12819325087) (lf 123710025179345) (lf 3391797)) (node (lf 3020201989) (lf 1925327) (lf 1925227) (lf 3424615)) (node (lf 103915460010125) (lf 120960776315076) (lf 132507192107241) (lf 15033171975)))) (node (node (node (node (lf 1122439) (lf 117658213859356) (lf 1122439) (lf 1122439)) (lf 16040468655) (lf 66526426882133) (lf 8523817079)) (node (node (lf 14228357269) (lf 16107044931) (lf 14228357269) (lf 14228357269)) (lf 991273) (lf 123709890928797) (lf 3326211)) (node (lf 14966579355) (lf 12752126112) (lf 195720318058532) (lf 3408201)) (node (lf 6715398561535624495238) (lf 778319) (lf 8389500973) (lf 3506547))) (node (node (node (lf 42334217805837) (lf 123156577386536) (lf 42334217805837) (lf 42334217805837)) (lf 11216124826914795126824) (lf 14564384969) (lf 2040040)) (node (node (lf 14563942549) (lf 14362992726) (lf 14563942549) (lf 14563942549)) (lf 33539064438813) (lf 69825498701911) (lf 3293455)) (node (lf 10805813393) (lf 56630687899719) (lf 66528037642343) (lf 3375445)) (node (lf 1044928033423917192) (lf 132506252353741) (lf 69826572574767) (lf 3473789))) (node (node (node (lf 1695903) (lf 136350985551916) (lf 1695903) (lf 1695903)) (lf 132503030800529) (lf 6241869851) (lf 1711436586065690684)) (node (node (lf 120409073885339) (lf 131955623329876) (lf 120409073885339) (lf 120409073885339)) (lf 16980091037) (lf 53332690018385) (lf 3162411)) (node (lf 1351717) (lf 128106595147913) (lf 132506789404841) (lf 3408225)) (node (lf 129204361715875) (lf 1744981) (lf 9372022478413690945710) (lf 12214255623))) (node (node (node (lf 11879587985) (lf 12482797626) (lf 11879587985) (lf 11879587985)) (lf 4093943829) (lf 53332555767885) (lf 14093884496544365527102)) (node (node (lf 6936696433977169445004) (lf 136354877866086) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 17114325175) (lf 1013431976714764496) (lf 3522869)) (node (lf 1368103) (lf 6241787981) (lf 16040960235) (lf 3359083)) (node (lf 8707709976289488486564) (lf 120960574849172) (lf 132507191877809) (lf 16107044871))))) (node (node (node (node (node (lf 286739) (lf 16912539772) (lf 286739) (lf 286739)) (lf 1433647) (lf 103367511405016791359471638) (lf 1085498367919587504)) (node (node (lf 1812111379) (lf 117660227125306) (lf 1812111379) (lf 1812111379)) (lf 93696104730988573316399126) (lf 68725987057693) (lf 17114710206)) (node (node (lf 4228128799) (lf 139654083887216) (lf 4228128799) (lf 4228128799)) (lf 140200551866543) (lf 1013430876934635680) (lf 3522875)) (node (lf 56628540203047) (lf 14027432133) (lf 1941613) (lf 3309935))) (node (node (node (lf 40134926016521) (lf 138548935098396) (lf 40134926016521) (lf 40134926016521)) (lf 16040452263) (lf 66526963769429) (lf 8523800663)) (node (node (lf 10256632915856606773254) (lf 13893173320) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 94905178124557991190806554) (lf 139103053717661) (lf 3514795)) (node (lf 1318945) (lf 1613893) (lf 13208400238713586106406) (lf 3244363)) (node (lf 2751782921) (lf 1958095) (lf 139104396091597) (lf 3424633))) (node (node (node (lf 112711552966797) (lf 139649252048936) (lf 112711552966797) (lf 112711552966797)) (lf 11879702697) (lf 136903762026697) (lf 8523849851)) (node (node (lf 118757323341960) (lf 16107044943) (lf 118757323341960) (lf 118757323341960)) (lf 8389107741) (lf 140202833862875) (lf 3195163)) (node (lf 1843361) (lf 1035941177416278150) (lf 8121098345) (lf 3539285)) (node (lf 32438613270563) (lf 132505178546321) (lf 132507192090855) (lf 3408255))) (node (node (node (lf 5435957257) (lf 109963377180726) (lf 5435957257) (lf 5435957257)) (lf 417827) (lf 104576584825608357357961242) (lf 16980476124)) (node (node (lf 15944730714125) (lf 126458199326806) (lf 15944730714125) (lf 15944730714125)) (lf 69823216705583) (lf 106389051217826615441096736) (lf 3457325)) (node (lf 303139) (lf 8560262142083443769480) (lf 136905372803241) (lf 3391845)) (node (lf 1417261) (lf 12544200349672429731860) (lf 62129722499121) (lf 13422878792)))) (node (node (node (node (lf 2483200005) (lf 94568469331996) (lf 2483200005) (lf 2483200005)) (lf 7449468971) (lf 122060287959190) (lf 1007735)) (node (node (lf 1946329107) (lf 136351925076026) (lf 1946329107) (lf 1946329107)) (lf 12752183446) (lf 123709890978005) (lf 3187075)) (node (lf 6375858207) (lf 12819341489) (lf 15705358498) (lf 3547567)) (node (lf 127004935774371) (lf 15906480325) (lf 7315742765) (lf 3441009))) (node (node (node (lf 13490069641) (lf 102265856147496) (lf 13490069641) (lf 13490069641)) (lf 62125695688749) (lf 119311441764553) (lf 7986667575)) (node (node (lf 963870386419851398) (lf 126457259802696) (lf 963870386419851398) (lf 963870386419851398)) (lf 855787295844155546) (lf 9298167940976811344028) (lf 3293449)) (node (lf 10805829789) (lf 5704884293) (lf 131407143297191) (lf 3440973)) (node (lf 128104447402149) (lf 53331750395921) (lf 1080994218401956012) (lf 3539321))) (node (node (node (lf 9961593105864873607174) (lf 11543371820) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318390276241) (lf 15101272265) (lf 8523833451)) (node (node (lf 32437539397651) (lf 16912449615) (lf 32437539397651) (lf 32437539397651)) (lf 12685107357) (lf 140202833862815) (lf 3522845)) (node (lf 10699336765825203077155) (lf 48933166964805) (lf 8121032745) (lf 3473751)) (node (lf 10994736881380318601250) (lf 8855378520966094717072) (lf 132507192058031) (lf 3539327))) (node (node (node (lf 82209907429036952849055752) (lf 117659958689846) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3959840803) (lf 1810525) (lf 139104060407996)) (node (node (lf 85837127663781805736230924) (lf 139652339056726) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 11732412989545260630046) (lf 12986944727638820388896) (lf 3309873)) (node (lf 335909) (lf 1794253) (lf 1117024664621465768) (lf 3539301)) (node (lf 90673421238057828838834188) (lf 121510599237829) (lf 111225344864161882050265136) (lf 14228185172)))) (node (node (node (node (lf 188423) (lf 109961632350236) (lf 188423) (lf 188423)) (lf 11879702699) (lf 1777753) (lf 1007667)) (node (node (lf 5704491029) (lf 14227767363) (lf 5704491029) (lf 5704491029)) (lf 450601) (lf 139103053766813) (lf 3260675)) (node (lf 14966595743) (lf 12752224432) (lf 195720318353444) (lf 3227975)) (node (lf 100617059360931) (lf 15906480269) (lf 68727060930637) (lf 3391859))) (node (node (node (lf 1155085) (lf 13892911144) (lf 1155085) (lf 1155085)) (lf 62125695672337) (lf 136904298930391) (lf 8121032793)) (node (node (lf 10805764233) (lf 139651399532616) (lf 10805764233) (lf 10805764233)) (lf 4094124077) (lf 53332690034775) (lf 3211535)) (node (lf 15100813471) (lf 13691846853) (lf 8121032807) (lf 3195219)) (node (lf 792726454291169416) (lf 62128917192721) (lf 69826572574827) (lf 3391869))) (node (node (node (lf 1302663) (lf 123156845821996) (lf 1302663) (lf 1302663)) (lf 132503030833297) (lf 1794139) (lf 8255135803)) (node (node (lf 10404368998033204142098) (lf 117661971955796) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139100906021021) (lf 1843297) (lf 3211559)) (node (lf 11476983971) (lf 99135754527527676485877828) (lf 62129453998121) (lf 3211615)) (node (lf 102815948431523) (lf 6107619411) (lf 140203773452463) (lf 11275395112))) (node (node (node (lf 10805715081) (lf 136351656640566) (lf 10805715081) (lf 10805715081)) (lf 3422855189) (lf 68725718605909) (lf 14093884496544902529118)) (node (node (lf 121506572181645) (lf 138553498501216) (lf 121506572181645) (lf 121506572181645)) (lf 17114325179) (lf 123709890961617) (lf 3424565)) (node (lf 303109) (lf 1925339) (lf 7449976939) (lf 3457383)) (node (lf 130304812884133) (lf 990910679573102740) (lf 132507192107217) (lf 15033491552)))) (node (node (node (node (lf 1237127) (lf 123155772080156) (lf 1237127) (lf 1237127)) (lf 11745452199) (lf 53332287348809) (lf 8121147495)) (node (node (lf 1237015) (lf 16643981379) (lf 1237015) (lf 1237015)) (lf 1531963) (lf 139103322218701) (lf 3350935)) (node (lf 12819095703) (lf 12617908384) (lf 1603340847951675428) (lf 3457353)) (node (lf 8486285992611741450374) (lf 909391) (lf 7315497005) (lf 3539315))) (node (node (node (lf 9887797112474236461060) (lf 126455112319016) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11216124826914795094032) (lf 16711885015) (lf 2040024)) (node (node (lf 14563844233) (lf 15033172047) (lf 14563844233) (lf 14563844233)) (lf 68723570860077) (lf 53332690001951) (lf 3326223)) (node (lf 123705863938193) (lf 98530627489893313900199942) (lf 62129454243913) (lf 3391829)) (node (lf 1044931881915957384) (lf 123709085556881) (lf 69826438324327) (lf 3506557))) (node (node (node (lf 1695919) (lf 138550008840236) (lf 1695919) (lf 1695919)) (lf 16174686353) (lf 6376087635) (lf 1711436586065559612)) (node (node (lf 119857371906203) (lf 136353669906516) (lf 119857371906203) (lf 119857371906203)) (lf 139100905906333) (lf 53332689952801) (lf 3195179)) (node (lf 24741763391523) (lf 128107668971721) (lf 136904835915977) (lf 3440993)) (node (lf 129205167055019) (lf 48933972369477) (lf 1974385) (lf 12214919222))) (node (node (node (lf 14027071633) (lf 109963645616186) (lf 14027071633) (lf 14027071633)) (lf 1387141673934684180) (lf 68725987057749) (lf 14093884494345342271550)) (node (node (lf 8117288054694580748428) (lf 138553901154406) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 17114325167) (lf 8302034753247350751392) (lf 3359031)) (node (lf 56627600613411) (lf 7315529805) (lf 1941739) (lf 3441003)) (node (lf 8707655931444491223180) (lf 1761367) (lf 132507057856689) (lf 16107233392))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17046683655) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288719399) (lf 103367511432038939215052822) (lf 1085498367919390896)) (node (node (lf 1812127763) (lf 123157785346106) (lf 1812127763) (lf 1812127763)) (lf 105015642742935) (lf 68725718556749) (lf 17114579134)) (node (node (lf 6375612447) (lf 138555109113976) (lf 6375612447) (lf 6375612447)) (lf 140200551833775) (lf 1925351) (lf 3326269)) (node (lf 88858040197222780681601030) (lf 14832771277) (lf 7584194667) (lf 3342703))) (node (node (node (lf 9740061023700435124228) (lf 139648446742556) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16040583343) (lf 66526426865737) (lf 8523800631)) (node (node (lf 12282224791) (lf 116561655005256) (lf 12282224791) (lf 12282224791)) (lf 855787295844155546) (lf 139103053652125) (lf 3547567)) (node (lf 53328528793629) (lf 5167980613) (lf 108203214782563847118569510) (lf 3260747)) (node (lf 3288670217) (lf 1712209) (lf 139104396091565) (lf 3449251))) (node (node (node (lf 112160656195725) (lf 100067101294636) (lf 112160656195725) (lf 112160656195725)) (lf 132503030849705) (lf 14564368585) (lf 8389615723)) (node (node (lf 118757994446984) (lf 16107823216) (lf 118757994446984) (lf 118757994446984)) (lf 68723570745373) (lf 123710025195679) (lf 3244315)) (node (lf 15100813457) (lf 1035945575865442438) (lf 7584161865) (lf 3359063)) (node (lf 58827831877675) (lf 132506252353681) (lf 140203907735787) (lf 3441023))) (node (node (node (lf 3288604689) (lf 12214460470) (lf 3288604689) (lf 3288604689)) (lf 417811) (lf 14967087323) (lf 16980476092)) (node (node (lf 51129237069845) (lf 131955757547606) (lf 51129237069845) (lf 51129237069845)) (lf 69823216705567) (lf 12986944728738600517664) (lf 3522861)) (node (lf 3020234789) (lf 8560262142083443753096) (lf 132506789159081) (lf 3424613)) (node (lf 26941055131685) (lf 12544182333624451366932) (lf 62129454063665) (lf 1105999)))) (node (node (node (node (lf 4630683653) (lf 100066027552796) (lf 4630683653) (lf 4630683653)) (lf 4228243495) (lf 118761685827734) (lf 974931)) (node (node (lf 46731190509587) (lf 138550948364346) (lf 46731190509587) (lf 46731190509587)) (lf 12282282134) (lf 139103322218715) (lf 3195139)) (node (lf 10805829787) (lf 12819341473) (lf 7046996005) (lf 3227973)) (node (lf 100617059377319) (lf 13758931085) (lf 8389533805) (lf 3457393))) (node (node (node (lf 110512261177481) (lf 11274838056) (lf 110512261177481) (lf 110512261177481)) (lf 62125695688745) (lf 136903762043093) (lf 2039929)) (node (node (lf 10805764245) (lf 131954818023496) (lf 10805764245) (lf 10805764245)) (lf 103366643761306) (lf 9298154428528259072156) (lf 3178765)) (node (lf 123705863954589) (lf 5704818693) (lf 1071984270166769830) (lf 3178833)) (node (lf 97318121824393) (lf 62128917192777) (lf 1135037413930401964) (lf 3187075))) (node (node (node (lf 1187975) (lf 13892943916) (lf 1187975) (lf 1187975)) (lf 132503030833321) (lf 16711950553) (lf 8523833435)) (node (node (lf 50031738724379) (lf 16913129596) (lf 50031738724379) (lf 50031738724379)) (lf 16980091067) (lf 140202699579551) (lf 3178785)) (node (lf 11208532131) (lf 57729259987013) (lf 7047028777) (lf 3490135)) (node (lf 96218878664867) (lf 5839167571) (lf 140203907735727) (lf 10469212167))) (node (node (node (lf 9731940489) (lf 123157516910646) (lf 9731940489) (lf 9731940489)) (lf 3959840787) (lf 53332555817045) (lf 139104060407996)) (node (node (lf 121506572230805) (lf 126458870415456) (lf 121506572230805) (lf 121506572230805)) (lf 12819325111) (lf 123710025212121) (lf 3326257)) (node (lf 2751766533) (lf 1925325) (lf 1080992019110232232) (lf 3359079)) (node (lf 90673421238059478307602444) (lf 121510599237781) (lf 13577312605488242360368) (lf 14362001415)))) (node (node (node (node (lf 319495) (lf 13892812828) (lf 319495) (lf 319495)) (lf 11879702695) (lf 53332287348821) (lf 679987)) (node (node (lf 5704425477) (lf 15033172035) (lf 5704425477) (lf 5704425477)) (lf 991287) (lf 123709890928845) (lf 3285391)) (node (lf 10671579287) (lf 12752224416) (lf 1603340847951675428) (lf 3342663)) (node (lf 127005875298467) (lf 663631) (lf 68727060930605) (lf 3424627))) (node (node (node (lf 24740957921293) (lf 116559507521576) (lf 24740957921293) (lf 24740957921293)) (lf 62125695639569) (lf 15101272279) (lf 1693419988264484952)) (node (node (lf 14563942551) (lf 14227767375) (lf 14563942551) (lf 14563942551)) (lf 4094124061) (lf 69825498701915) (lf 3244303)) (node (lf 10805813393) (lf 14228750533) (lf 7047274569) (lf 3227987)) (node (lf 1044931881915957412) (lf 101553310987325458780586000) (lf 69826572574823) (lf 3416479))) (node (node (node (lf 1433735) (lf 126455380754476) (lf 1433735) (lf 1433735)) (lf 11879653521) (lf 6376104027) (lf 2072701)) (node (node (lf 10404369013426501148690) (lf 123159530176596) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12684992669) (lf 53332690051153) (lf 3227943)) (node (lf 1368227) (lf 99135754527523827993837576) (lf 136905372803303) (lf 3318163)) (node (lf 129204227498147) (lf 5839151123) (lf 9372026984762366017742) (lf 11543085063))) (node (node (node (lf 11879456905) (lf 138550679928886) (lf 11879456905) (lf 11879456905)) (lf 499749) (lf 51133398294557) (lf 14093884496544902529086)) (node (node (lf 121508719730837) (lf 139653010145376) (lf 121508719730837) (lf 121508719730837)) (lf 12819292335) (lf 123709890896033) (lf 3473717)) (node (lf 95119098552483) (lf 128657491869900) (lf 7449960491) (lf 3506535)) (node (lf 130304812884109) (lf 120960776315028) (lf 132507192107185) (lf 15435874311)))) (node (node (node (node (lf 1368199) (lf 126454307012636) (lf 1368199) (lf 1368199)) (lf 12819226795) (lf 66526963769431) (lf 8121147479)) (node (node (lf 47830836371475) (lf 16912449603) (lf 47830836371475) (lf 47830836371475)) (lf 94905178124558541550665770) (lf 123709890863261) (lf 3416479)) (node (lf 14966579351) (lf 565315) (lf 1892455) (lf 3490121)) (node (lf 8486322024707295297670) (lf 1712335) (lf 139104396091627) (lf 3252619))) (node (node (node (lf 9887797121270329483268) (lf 131952670539816) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318524526761) (lf 123709622493385) (lf 16712007896)) (node (node (lf 14563942537) (lf 15034081376) (lf 14563942537) (lf 14563942537)) (lf 68723570860061) (lf 69825498701855) (lf 3490065)) (node (lf 15100813469) (lf 98531217785703672605851654) (lf 62129454243881) (lf 3424597)) (node (lf 1044931881915941000) (lf 132505178579089) (lf 69826438291503) (lf 3539325))) (node (node (node (lf 927837191354318982) (lf 139649520484396) (lf 927837191354318982) (lf 927837191354318982)) (lf 8855234388183685070992) (lf 8255168603) (lf 14020088513050138345532)) (node (node (lf 119859250970779) (lf 138552693194836) (lf 119859250970779) (lf 119859250970779)) (lf 1135011022429847708) (lf 53332555735073) (lf 3244331)) (node (lf 2751766563) (lf 8560262142083443769540) (lf 136904835915945) (lf 3490145)) (node (lf 129205167022243) (lf 51132995624981) (lf 62129856946257) (lf 12482723847))) (node (node (node (lf 14027202705) (lf 12482895930) (lf 14027202705) (lf 14027202705)) (lf 1499191) (lf 53332555767837) (lf 115457101795695841518534718)) (node (node (lf 8117414157133615939732) (lf 139653412798566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 17114325151) (lf 1013431976714764448) (lf 3473719)) (node (lf 56628003282983) (lf 7315497029) (lf 15906726059) (lf 3539307)) (node (lf 8707709976289488486540) (lf 52232775721031) (lf 132507057660081) (lf 16643981319))))) (node (node (node (node (node (lf 1335431) (lf 17046757502) (lf 1335431) (lf 1335431)) (lf 4228259887) (lf 122060287959238) (lf 1085498367650955440)) (node (node (lf 82814444134824463330082835) (lf 126456320278586) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 104465886920854) (lf 68725718556701) (lf 140203706269886)) (node (node (lf 6375596059) (lf 139654620758136) (lf 6375596059) (lf 6375596059)) (lf 140200551833759) (lf 1892515) (lf 3277119)) (node (lf 96218610196643) (lf 15906513101) (lf 62129722712109) (lf 3375473))) (node (node (node (lf 9740205152082650513412) (lf 94569274638376) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 8781505959783715651750) (lf 66526963769417) (lf 7986798679)) (node (node (lf 14429708439) (lf 117661166649416) (lf 14429708439) (lf 14429708439)) (lf 104466222637226) (lf 9298167940976811344076) (lf 3383707)) (node (lf 53328528777233) (lf 5704851525) (lf 131407277777063) (lf 3293515)) (node (lf 7046832169) (lf 53331750395977) (lf 132507057627309) (lf 3473785))) (node (node (node (lf 112161729937549) (lf 102266124582956) (lf 112161729937549) (lf 112161729937549)) (lf 16174686383) (lf 16711885013) (lf 8389615707)) (node (node (lf 118757994430600) (lf 16643981391) (lf 118757994430600) (lf 118757994430600)) (lf 11658900734477227884572) (lf 140202833862871) (lf 3293467)) (node (lf 1335331) (lf 1646665) (lf 7584161833) (lf 3408215)) (node (lf 58827831894059) (lf 8855446076609906966728) (lf 132507192090799) (lf 3473791))) (node (node (node (lf 5436088337) (lf 13893025846) (lf 5436088337) (lf 5436088337)) (lf 3959873587) (lf 14832853147) (lf 16980345020)) (node (node (lf 85837127663781805736280084) (lf 136353804124246) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823216672815) (lf 12986944728738600452128) (lf 3178801)) (node (lf 3020234789) (lf 12175328519692063703106) (lf 136904835670185) (lf 3457381)) (node (lf 90673421238059478307651620) (lf 12544200348022960848916) (lf 13577312605488510992464) (lf 1695879)))) (node (node (node (node (lf 4630814725) (lf 102265050841116) (lf 4630814725) (lf 4630814725)) (lf 7449468967) (lf 999917878962077846) (lf 974899)) (node (node (lf 5704425491) (lf 139650460008506) (lf 5704425491) (lf 5704425491)) (lf 104465886920854) (lf 123709890977949) (lf 3227907)) (node (lf 10805829783) (lf 12685025441) (lf 7315431461) (lf 3342661)) (node (lf 127005338443943) (lf 15906611405) (lf 7584194637) (lf 3482023))) (node (node (node (lf 13490266249) (lf 109962437656616) (lf 13490266249) (lf 13490266249)) (lf 26941055115281) (lf 14564384981) (lf 8121147497)) (node (node (lf 10134659209) (lf 136352864600136) (lf 10134659209) (lf 10134659209)) (lf 104466155389082) (lf 9298167940976408625308) (lf 3244301)) (node (lf 1319071) (lf 97926090784102505085681668) (lf 1908841) (lf 3244369)) (node (lf 128104984289445) (lf 53331750363153) (lf 1957999) (lf 3219847))) (node (node (node (lf 1302673) (lf 116559775957036) (lf 1302673) (lf 1302673)) (lf 11879686289) (lf 16711885001) (lf 8523833403)) (node (node (lf 50029859659795) (lf 17046683727) (lf 50029859659795) (lf 50029859659795)) (lf 103916399599773) (lf 8265145767599913156766) (lf 3359011)) (node (lf 11476967587) (lf 57729796874309) (lf 66528037642313) (lf 3539287)) (node (lf 102816082665643) (lf 6107603027) (lf 140203773485287) (lf 10470088732))) (node (node (node (lf 10805715085) (lf 126456051843126) (lf 10805715085) (lf 10805715085)) (lf 417829) (lf 68725987057755) (lf 2089087)) (node (node (lf 121508719730843) (lf 131956428636256) (lf 121508719730843) (lf 121508719730843)) (lf 12819325103) (lf 123710025212113) (lf 3375413)) (node (lf 368677) (lf 1794255) (lf 1117020816129196200) (lf 3408231)) (node (lf 130304812916909) (lf 121510330671253) (lf 13577312604388730732592) (lf 14362402902)))) (node (node (node (node (lf 581639) (lf 116558702215196) (lf 581639) (lf 581639)) (lf 12819243183) (lf 48934106603593) (lf 1666398940255895602)) (node (node (lf 14295474325) (lf 15435874371) (lf 14295474325) (lf 14295474325)) (lf 8120623145) (lf 139103322218709) (lf 3293443)) (node (lf 12819095707) (lf 104466222547104) (lf 195720049623076) (lf 3375433)) (node (lf 127005875364007) (lf 647239) (lf 8389501005) (lf 3473779))) (node (node (node (lf 24740957888517) (lf 117659019165736) (lf 24740957888517) (lf 24740957888517)) (lf 11215841098488869093392) (lf 136903762043081) (lf 16712007896)) (node (node (lf 14563860617) (lf 14228774996) (lf 14563860617) (lf 14563860617)) (lf 8389107771) (lf 53332690034719) (lf 3260687)) (node (lf 1319069) (lf 1630279) (lf 7047274537) (lf 3277139)) (node (lf 8560081976655523119240) (lf 101553901283135817486237712) (lf 62129856897071) (lf 3441021))) (node (node (node (lf 1433759) (lf 131952938975276) (lf 1433759) (lf 1433759)) (lf 16174686377) (lf 6241869907) (lf 1711436586065690716)) (node (node (lf 102815008792731) (lf 126458065109076) (lf 102815008792731) (lf 102815008792731)) (lf 16980091053) (lf 53332690051105) (lf 3309863)) (node (lf 1400995) (lf 99135754527527676485861384) (lf 132506789404873) (lf 3375457)) (node (lf 129205167038635) (lf 102157552558725185994768402) (lf 8855513644349823500462) (lf 11543830572))) (node (node (node (lf 14026940553) (lf 139650191573046) (lf 14026940553) (lf 14026940553)) (lf 303125) (lf 68725718605853) (lf 14093884496544902398014)) (node (node (lf 121508719730829) (lf 131956831289446) (lf 121508719730829) (lf 121508719730829)) (lf 12819292319) (lf 123709622460577) (lf 3506485)) (node (lf 11544076450) (lf 5436448837) (lf 13355992209000642732074) (lf 3539303)) (node (lf 6936768500368374268044) (lf 118761551593620) (lf 132507192074417) (lf 15436144742)))) (node (node (node (node (lf 1630343) (lf 131951865233436) (lf 1630343) (lf 1630343)) (lf 16040452267) (lf 66526426882121) (lf 8121147447)) (node (node (lf 47832446984211) (lf 17046683715) (lf 47832446984211) (lf 47832446984211)) (lf 94905178124558541550665754) (lf 139103322218653) (lf 3449251)) (node (lf 14966841503) (lf 581699) (lf 13208400242012188368966) (lf 3162443)) (node (lf 1384489) (lf 1695943) (lf 132507057873069) (lf 3375481))) (node (node (node (lf 95118293082253) (lf 136350717116456) (lf 95118293082253) (lf 95118293082253)) (lf 11879702701) (lf 136904298930389) (lf 16712007896)) (node (node (lf 87970997764232) (lf 15435874383) (lf 87970997764232) (lf 87970997764232)) (lf 4094009373) (lf 105784551419033653416149022) (lf 3391763)) (node (lf 1319057) (lf 127008023060679) (lf 66527500755017) (lf 3473749)) (node (lf 1400875) (lf 132506252353737) (lf 110620845065368920025317422) (lf 3359103))) (node (node (node (lf 1187857) (lf 102266795671606) (lf 1187857) (lf 1187857)) (lf 450611) (lf 6376087579) (lf 1711436585126035516)) (node (node (lf 1286173) (lf 139652204838996) (lf 1286173) (lf 1286173)) (lf 1564735) (lf 53332287299617) (lf 3309867)) (node (lf 2751766563) (lf 7969930299079227113608) (lf 128108608430249) (lf 3514795)) (node (lf 1053937981860438178) (lf 46734814781461) (lf 62129856913489) (lf 12483354682))) (node (node (node (lf 7674638256168252833928) (lf 13893058618) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228309031) (lf 68725987057741) (lf 140203773386943)) (node (node (lf 8117414157133615939724) (lf 136355548954736) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 105015911309487) (lf 1013431976714698912) (lf 3359035)) (node (lf 56628540153895) (lf 5167947789) (lf 1958123) (lf 3211631)) (node (lf 8707709974640019669132) (lf 103367511432038939215151174) (lf 132506789224625) (lf 16644104312))))))
set_option maxRecDepth 524288 in
private def p2296198 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1964560c97b0bdd0a9606b82a4957f0ce42914abd849e08fc02e46e7846e1b9c0254abb8ece14424f4c6570ecf27a43b34ab98b1a196255bc6b300952ad612b891e95670ce428f4941928209ea558c55b0c6d2abe227863a8ec70644144469d8d3a1d8a556c635155724942894aa98c3e21da391c72306cd2a9e054840c954b14bc2894aa3864e151428d4aa1887618f254fc093153b11f454dc421153526e619389b895370c9c1f44a99887618ea54bc44d0c752a5616b86689527186c47e4a9181520a2a547c22906212a3605981b295171594304472583120a2234ac3670d2a1c92544c0a905192a1e2978510950b188c32184b908f619dc50d865a8ec71d8c2894a838f821d12540c2ed05511c1e09f825506311ade35b87810e0d29fe2a1858d0c6a29f6493865894f7044c03cc07900b929e62e28a778b3a180253ac50506e929ce260840694e3029402e4a6f8286140a4b6c96d0dfd29b63df87c10ddd0916122805c8f9f1f3c535c507001129a6017898a94cf002412b802f1429299612d824700b9298e17d868294c3167452fc5a306e929761e2850094b702a4205471f80f2086402e468b8d161c7c1b349f3815227ca52cc5b5097219e252bc6430cb1295613082b704f6254c32c4a538f4a1eda528c5730a21293e1e6840080c70d5403183528cf7188429046798cf6182c33c4a4d8c9e0a72525c60f0c2619da524c223043206ea523c7b7148b1e9439e4a43849228ba520c143063528fe0e982a6947b132402e42ff839e0bfa51dc243062228e611081ba946f16d42f34a358e420d9a17fc2ff054d28ce42f82b3108928c614a886a945f05d40d94a2d83a60ab2507c097141d276e17789da94570a5442f4a29897219da513c303054d1a7e34f87650a2d28962b38a23889218f2510c4a3143f0b643334a1d877e112c2814a1b92f21ec250cc2fb05fa017250bc137018928560dd814d0379284e23d84ea931326243b64a1185da0a2a507c4a307e928362848374941725ac13d4a09852a20a2503c2d70ccd28161c483348cdb16943364a038b0611ac3314a01849a06f24ffc307051527f61c583890cc527ee2e6805c93f3037c04c49f78d3a27d63d0863493e70cfc20649f18c86166432c49ef928e148a4f6c6490cb527ae17c828a931706ec4c581bc8dc707b4371865893d31e3c3dc49e78a66145a4f2c143089a03124f1c2f90d05278614a886c93bf0a5443449dd9282145a4edc2f100b927663b3878f0e7d275e0c689cc93ab00244e9c189050d2746088805c939f062414649cd85ea0a1a4e5c099017d1b2e121818d03751a9635286ca8dc71ee43c786e2924b24943b149c9848601724e3c789138b1ed43b149c3837a06ec0a681769383146c3b1869d0f1217ba4dfc44f134926f61b1836107060cd24ddc41913730f341f249b78b4a19924dac2d70cc926ce16184870cb926c623e842307d126be3d786c2935b1fec00449ab8ffe00224bec97d0e7526a6124825710ad19062278640934f110c4d2c5670c81268e227844511b526863f588b700b9267e3d28764933b1f7c004499b8896050c0624999828620e24cbc25703752656227843911cd264e12b86069323046406d498f87120cca4c6c42d0c75262e0a6800893131f043c3498785c219da4c2c04b06ce1acc3d7872093070c8c1fb475d8ebe1d724c0c4470c7925fe3d9897d8f6a1d624bdc94f0f111dc63d2877092f31f043df49778f4a1e8a4bac76d0a4125ce29089450f3d1d2620087c50f4a1d224b8c49d091e0dd249cc6a50df11a8649c86a092df185c32d879112db1f043d8496b8d461bda4b4c4870cb5259e0ac81bc8d4f0be43534965872201224b1c7910c2d258612b812f0631257e0bc85208d771c5434dc04b0d361aea350c6a1115e256c49a495d89061392495c15303391a9e17e825712560172350c95b10c61a9c45886810b9222ac3f188a3068616bc34282df05e621ec32482670d4124ae014892a8d4318a449b882f02fe14843b787730d3a1a843c986fd0c2e0a0c04d8411114e25341e688a492b70be434249598b32144a4abc3cd0c2d255621d88a692a71bcc3db46a38d461d024a8c20103fa053c0f0494f8f6a1eca4a6c4470c75252e1e284fe929318a40b3817f0a2614844a3c761128b1f043b646fb8f821bea49bc5630c71245e05488a68d5f0014025868d0f5e1aca353c68512721a042e488ab0b8a16bc4518937115e18e42f885630cca198c41782b108d6245c49d816b1026229404986a704f6098412f887b0602218a353c81301261bbc37b86a70d461db43a086af0a4218341f1893d882618ea357c17f127900f607580e7007a032c3578691800a1a3e348868e9287144c4a0c6f5127f1e3c3b3493d85f2218a49cc52f127218e4457493b892212841ba49398d02172429988aa926f0be449ac29510c524ce3da873a926300141b3868f0f3a1c8a497c4970cc524b61b984ac925706ec0de814d03391bce34f86f29253192432c4699800a1a6c34c49278f6624963da87a092471e84378c7b50de11b9e35887ad0dcd24862e68682923f15640c881ba923b21ec440891b864e0f8248cc17f0a41245e24984a506e924560c185b70a41244e23884b309c92446488841d084e229a488c8e1083e22a2487c8d3083a2352486c5430a6623da485c54310e1) (q (ReplayFast.packedGroup 6 0x2cc2183c3df0a2d03de1838a17058211ac3a0899b0c86186432d87b30f6a1e8407b89350c6a0a642a4882e94d30f341f1434d813602a441b83cd08060d341f04935884a0a6441740f78582078c1ec865504ae29a4212842311461f8c4548b5506360c6407b893494d3095c23586430cb61ecc3da87a10c3218d414a8b4d11461f8c4318a6913171f8c297898a969b11ac321865b0c321ecc3da87a116992d2630a827107c52cb61d1839f0a5929ce50a8a678fee00224cdc741058222cc14a88770532210c212865507b22d54235825714ce29cc48f88fd0a7e18d43d187a10f4a1ed43db873b0cb62b74308888f07c60bb4049899b062129ce40388d114d300a42578b1c93ef27dc3d94a678c3a2a4c58a88ea92cb259459c40f784ae050c17682f505ee0b7402e80f7078a2ce24cdc2cb10491d0632a83d914ce266c3a04a678c32187454988d111d6155c5398b4893370b0423587a30f4a1edc2cc865e8e830b0432a83d916aa0a643a08a690c6a108c533899b0aca2cb2597c2ed05b9299e3f988390aca299a534c65516aa14bc596802f04ae06ec00e8a68965b0a643e98833106e2cd421c8b369337112c1df8501074211944cd8a3d8c0e18241c7857906e9266e1d08257048e096c3e98a3d106d1d0614c846b079a106431a8741005e2cbc421474188320f3414a865507b22d542358b2d133602fc255808901ea03b41f187410ebe1eec32d8add0c86223c540887696ab04dc0a184aa965b026c20c829908d62cb45aa4b578132031a5aac3cd1086190c32d87b10f6e1f043d287450e7a293c1f184b9011220e422580c6965b14bc12b8a1516592cbe321865b0f621edc3e087a50f221cf45aa4a17860e0b0423583d90caa2cbc48186430c32196c3d887b30f6e1f043da87a50f221e8439e8b51115a2d5c50b88e5079a2d561f182710c2d285e14c883d005e0a54438843916aa02a450b84aa96af108c20c88ef11ca2d5614a829910e220f45a9c0a9005e266a5a8c619169f10945a6c5490c692d2e29c854f11552cbe2358b2e969310e419f8389094e2d1e2328406965f0b045974a938c322a4a5a2c0a9087200bc0624b4381361002539c44b067e29cc1c4c389070a0d725a0c3150636046c4e44b3f82de2c2a0eec1dd05592cf600d801913352cde05480c500560a2c257c2f705ea0172183c307095e2cd614a829910510c5e18b80d714c913ce2638406895f12bc1ec82f902860c5418c86850d0613bc2768219168201d406380f501310c1e257830709e52cce12a89c8860f050c17c87070632090c34284ef09da2d02182c305060e017257fc02f09eb02a406244f3966e12bc59e84ef09e613d40f1865516662cfc59a804f00522bfa59ac39d16692cce27984f51666095401487070636031c17980f505b92cce1c284f5073a2ccc1e58243005e266c00d80a700b92cf625781e302862cf412a8243168213b45a18b3b16692d0e14a87da968314041d084cb00ba2cfe00d801901892cf632a814306320c6c17982dd01ee2ce45998b3b852a219a59bc4af03c6195412b8b3702860c6418d82f305ba127407b8b3916660e8c1b885ad0c092ce6014807e966f095c32a839d078a13d45994b3594321a12599c31906360bcc17d82fd05ba017407a8b32925b0db44964b338036006405f476587460e7430344af895e19541ec84ab026e11ac14c82c102de166432f82950f621edc3e087a50f221d943178b351666146259acb3504ae0c6417982f910bd2cd6414882b05f20b2c18a4b3384c2192452a8b3187be185a317c62f0a252cbe2ca865f0f6e1e943b2816f0a86144a257c16f095d2ca616582a896471e8c3d087a50f6a1edc39d865b0c220f82485c7b70f4a1cf43d987b50f4218d413b860d07c512be2358b2308460a6416083d912160be42cc865f0f661ed43d084af121a150c3b1883c964f0f3420144af921611ac16082990c5a2c1c31a860f0c16186c32d87bd0f6e1c2c3d286f90eca09ec04484af164e20f2485c46b05820a54438890b0b2a197c3db87a50eca2ca2596c01b00112cae1b984a6895f0be432a84ab026e12bc59580a9164e2392595c9d7051e02fc00e81910052230402e44af85f204dc052828f095e02fc0d680ef06212ca64388b278b2a144a592c3ad0bdd2c8e58f8b21853220e258fc8bd0fe62c7c4f044af8242030405f84cd005e1142255c4af06d612aa58fc2f90e0e2c76144818d1637017458cc0a505152c5e0c8828e962b02a4589c19105192c463ef805c94a7294c32d4b0f8962102a586c17503a607da585c261056e09ea259c3d309660ffa584c6430ced2c1e30e8634960b00fc09a81008e1b1e743864b038c3a2c062a1863495ff02ac0624afd83222bee01781ba95f3026c2014af7889e159c017836484f3197c13c851295eb14ec19c8af386a60ffc541871695e3168c3314aef91fa18a443b4aed84920c4a575c9450f612ba62b1863c95cf0e440224ae58c922b8e241865a8e531ca41b349d1851a0a2c11089d095c306341444adf94ea291c32d4add856e27b256dc6130cba2b663b3851295af0f3420b832707ca2b564ec851095a7113c2b38361805e0d8253ac47b07c5288e2b08a2294e70cfc5398a7495a318441f14acf82f20a32566c3270a212b2e258841095931974563ca4707c52b16219863a9587) (ReplayFast.packedGroup 6 0x1cae3cd86168e4f1e5430b46d18f26185a2bbc77b0aed1b3e3bc85768d7f1df42bb44638ea2118a1ebc73507ad1af639b83d68d731ccc1eb43818e560e021b3c72706cd052e367814a8d6b1b440a540878d7e021a035c6bd00d5012e35c804a8d631ac402546978d6a012a002c69700091a4e3498004921f106c5b447d580362d023dfc76514791ece3138af4869b0e6c1a647a38a6e25223c8c41d160d1cf631489148e3f0bb459446f9828628722e0c5330a25061600a81848147004c05143d786420f5a2dfc39b0b810ede1ca83b6897f0e6c2df432f873212fa013c31d065d00460088026804b0044012433d802e0cf219dc01706750ed61ca83b48d670e8c38f4631874229ea018c01900610f2e1ce83ca87930e741e443c7873a0f1a055c01b0155176610d892a833700740cd45d78746175a0ccc01d0331067600e819c8bab2d7c487450d87461752268c3a109a1133e1d084ce89f70e8c2ec440f8006294c359850d0c621064211842508260a645be86f90e7a121c2078833106e2cdc417440f8832109420983d90f222c6c3d186430cb61ec43e087bf081e2d5c54888a6881f0b7c58484b109f60e7420783c1095d1e8e4758aff11651e462098b5f15fe1b3239ec8091026206c5a988188df30a541ec8b3516ae218a286c791090e024c3ea8b1b16fa1cec3d187b30c86196c3db87a50e7a0fa431a87bd0e161be45a4850d04f51e8e305860d158d1cee3d187a10f4a1ed43db873b12af2b4432d47b38f66223a3eac29510be1ece56e87bd0f6e1c2c3d286f90e7a2e0c585479185320a545be880f101a20241308649165e2b743d887c10f222c6c41286190f66022459188150faa206c4c58957152220624c5c81505be12bc5428029131620623d9cadd0f661ed43d086350f6e1e9439e87bd0e161be4585850d07d12cbe3248809102a11ec40d8b1b104a18643ea8b2394fe207a3eacb1b06320bdc2578b89078a0dcc3ea4b1b85f20c62554c029095d1ace529800305920a5418882df05da0bbc17882f3166a219c406805d155221dc1618487012600a4321865b0f621ecc3de87b70f821ed438587a50f7e1e8437c873d161212c458d8413084a108c43186b310d92c6e31a8b490a5e259c13d4361867e0d8235bc2f90d110bae35b82ea962b063c113468d8d1a0012529c2d5063527561938354939700a452147038e161c0a37fc7c10dfd262e05480be92c72c8c31a47d78a7e18d23eac50309fe10d4268424184a6090402e472187ba1b163e089628d87034c347c0050d1e1b12359c3c109f50d361b385bf0e421ebc3bf40f792f21e7a001c0f7167a0d3400186c30d651b6e3d1864314a51b0e42687d7095e0954361400380060f6432a8b5506322cbc18d46b3909a1f5c36182550486017405289d4800711ac06f800307b219545aa8319062a03d43eb884d0caa0f645aa86b30d870a6441346b384aa090c02e80a5017e06b41434003909a1f5c42587d505be0be417684af10ba211c02f86430c32098415b8add0f621f0437f87bf149a0a7c33a8b090aea082c083845f00961acc3d786c30db6034c00181c8869b2cf45ae83d90caa0d34124823f16aa093c5c58b6d12e22c6a485c4650d091d161c7839103f90d3632a83d916aa0d3418c440f914e2c540548343081d0d361ec865516aa25c45b684ab08d60b7c17c82ed16fa12bc5b5890b1316190c30c865b0f621ecc3db82990f821ed43d28809105e1d143df87a10e7a024c2128b0907c618d425883cd069a20dc21a840a93170a644214971803600644e5490b85da2df417c865507b22d545b6892d095611ac0148b6b171225c43d987b50f42242c30c898b0c6a104c2128419122e03124c5cb5113152e062128b8092171ef438586f91206223c41288b304c2024c212854f121609ea5c4c02905ea0be41e2891f06362ce42ec81f50c092b1e563865a8edb1f043b6851e96bb2cf45ae82d5171209241278b8b027a0c525c7c0a908112e3600d801d050d2e2e5c584af053220ca5c5c2990fa52c4643f8b1097130b5449a4b87805e031a5b3c9270cad2d7659e83d90caa2d745b38249047e093c14c87d300ba12bc58c4b85870a0e3c3024b7f8c3614e431a4b3d81ee2cf45984b7d85860adc4074b3d967a11ac1ec865516aa0a54431842516fe217c13082b715ba1ef43db870b0f4a1be439e8b7d101a024c13d8b8387d214344854b7d85aa2df25c0c54f0c692dfe32a83d916aa0b245becb3516f7092418d4b798b92180a5bbc5af0bcd2da6270834907fd1b362128423115104a602581290d621eb43664b3d81ee2cf45b44b7580a2013c1844b658b6a221a59ecb310caa0f642258b55166a2cf401780c7013200bc12482d501e60c440048b650442290a5b9c3a1073a14025abc02f16ad2dc62da852092e311ac56e8971111e0b0c5b7c6430cb52db61b4836f09592dae2258b55078200ac03f803f16ad2da607b8b6916611ade35b804a96d32da41248b3496d319541ec84ab16cf0b5432a83d916aa0c6a5b2c175142a290c0fb855f12552aa630c8aa896c703e41c8804696c312e45844b5f884610644704b5d86d20dbc2534b5b8c3a187c4354b59910a223c25c8882969b169c3024b31852a21124b8c971101d285e2ab85c90c0d25d63e089749337037c2564935827a0c6a3a0c7c10f22))) (q (q (ReplayFast.packedGroup 6 0x2e464a28b9093ab0ecc4ea4b91972214824b3c9670a2d1db63b6876096bf05ac5af4c398ac2190261bc92b110d30b629a8c2c986b157431c4c33931217b2618c3ad0aa617b2617c5910bd130862488666922b17bc3c489c5122930462218ab098170e3c3334aa5888618ea4c4c9890a3d26d617d85d68f671ecc41586391816221c2aa888918221cfc49f816b154a160c2c889b5108d304631d84471102113c54c8883152e2214608846b08fa3082605c63b088e2204227887b064e1ecc4158a9911060f3420986390a5e189c19c8c0b07fe30b63a3874b138a1c6c39a851706aa06842914c0b8f6618ec22786390a3a15b454c888310f60ce4313844711020f34209852f152e12c45ac86810b5e17c428f86630ede11ac499891c8f672a64441863b088e22041e6844f10f618e4209852f152e22142b1855d1112221c19383ad0c4e0ce41a987b30e2e12c46058b589857147c3ba87710e9a1f141ff8c298c222fc2613c99f15992f8e2358666939330945f184af025627241894c258272308e12a831a9843287c4074c1f88fa30761e683e307fe306e49987469833144460bc9d907c1305619183f0982716841ba4c11879a0f6443d8417123918de2268636981f10fc31d493b8cca199c2d0887f127530363a68774931f263c1fa49fd93fa0cca605c94517ef2fdc3404c09888a0fda603c85f0c9221d2602c2af054e0b2c06d4c038e4e1eda600c42d080d2ffe11082230d05096610d815303bd091612c82448d770cec389872282fb148428f817d0d760cea5fec09707e91bf639a86fc969b0ccc1f84a71895e0a24145819714e112ee2c58914877b0f4c1ea8930813b261439184bb0d220274527425384a60ef45a64bfb8ba21a0a4bdca5712f617a25fcc2df17212fde2d7851e97eb2fbc2cc8bf3927e1ee432c4bf18c4612e43394bad8cb225ec2f34307884211ec32d87b7133e29143d883270a9a2a6c5f68beb07c2165c2c486150c1a0f441838729175a05b434c4bef8b3224525f6c3270a9a14425f5c3cf08e62f7432d4be98b2a08c45614be790a60b5440d4be58e361cfa5f1c4af06292f86066810497bf24cc04489ba97bb1edc52283e097b70f441f24bd98efe12fa4b4c649057a25a25ebc26b0da12f562e2868097a709442074bd185c219d25e7c5b30ce92f36190831d07c12f2e2d8851e92970b7c25786770962252a5c9c31b17260c525e4c2f906292f1e4668374978b12c433b4bc3916e0dd25e0c5a50b5223141ba4bbf8c3a293a5dec4b10d010ba617482e7156d2eee0b5851282bf057c2894bb9824e13aa597c5ef165e0ecc55b426d84da0f443684bb7975e099c4304bb5872a0e642744475875211e42704455879e033423a845508c52ece190831d07c911561e7845507c504161e7846d096a118a081c103020a19da5d8c39b073219ca5d7c3210d892db632784bd16d92eb60af83070d892cbe2f785e907522cba5d5c64f05c616e433a4ba797122e9c28b4ba987a21b125d3c32b0e152e96419837497471f1c39a851e97431c9c3e24b9f8d8a1ce25cec58f0e452e6e0b9851697330c9c4eec9dd04f52e5e0b7827a972b0b5c5b44b9385ee29925c8c17905112e2e2da86210ce52e262c2851297070f3c23683e296db0b9433b4b6b8a0e26aa345c1ed03ce00ec0e2868b0d592da618d831505ee2af25b0c2db0cd52d7e29b851296932d241aa4b5d938a1c625abc73f127e145a5a9c86706e92d464e385e896931c644e285169683193c5144b3d8c9e2ca24e0c2310b220eb44e04b378432175a597c5b30e1528a63118a28965318842da867496471a5c389833c96131534583c3270a2d19b616b866c95ff12d425e898495eb151c289422f8386052a01ac22f006a07b252fc84d14be215a542c2b10ccd29ee1e883e294ab194414e4a3d8b222a8a51ac8fb0a0e1e3250ec57500961e0c25f49d5875226124c5c54d13a925262ba8005800a1b7c0e440dd81ba03fa495c5550c71117e22f86c28d5f070435747a38b221e8a48ac1670a251fce11885ee8fdf16442f747eb809e09723f3c54b10711f9608a80aa8fc7058c44a88bb0fe21aba3e0c2ed05920c4458c8abc8f6b092418847ad8f5a22f23d7c8a3084e22f23d6c41d11711e9601583c300fd1c7e06c871e84c7098c13286908f3b0b2411f824f05491e6e25a84b90d2a1af436242a593b60a9402e4799818e02fc21780aa8f2f0b7c1798b6111a11e5634885970e451a9e17d86a68f27192452a478f8fe600223c6c80300111e063ed80088efb1fac004477b8fde00223bcc80700111dce3e980088ebf1f8c00447558fca00223a8c01f0011176600e85d8868b0e7c1a24341873e0d021a1c39f06851c263f38008867b0e5c19e433b872e0cea19ec31f06790cee18f833a8e0b1c2438246ed8e121bb2370c7090dc10d9e3aa836680971d5402540058eaa0012363c7550d8d1cc63aa87308d571d5435546938f021a4a1ebc79d07ad1b563ce86d48d831e7436047138f3a1c4a35cc7af0d711c2e3d78a348d1b1ebc34646b18f5a1ac236cc7ad0db11b9638586e48e4f1e9439346d18f6a1b4235ac7b50d69021e3da808680d71d7c035474d8ebe1d3238ec75f0e391cde3c7878c8e6b1e3c3b9471b8f1e1c6a367c7c10d9d118e3e0846282971f040a546178f2e185a399c7990c2d) (ReplayFast.packedGroup 6 0x221404e888b10fe1f7c51580d5129624ec0178ab50c6a1e7c4a28ad91622222433d855f133a221a33dc1bb0cf606445b24b11849216942b28609078612bc189499d81aa267256ccc79111d2ad604e888b0a5e14cc0dd8191110d24ee64983bb110a28ac4a580d5010a18bc446809d111621ec2a486350f4224cc49d8a9f110128ae04e8a2b111521e61d684e0810b324c04e888b010a187c06a885e810b324c1dd8885010a11ac04e888b052a217c4a588790c6a1e844e28ab50a26160c317866311192ad6317888d02de281c4234879813a21e44454aa984aa090c257805d051f0294147499d8b6a14840bc8a431339292e054842f081927ee0178568810b324c04e888b052a217c06a808510f31524299854310f6221c44487dd805e2ad206ac09d13f6222a042cc930776221404e888b052a217c4a586350f3e1eac3d087a9150625e449c86a512661d740428a91013a222c64983bb110a0a5442f894b0c6a1e7c54189790f5624e435287a112661ea43ae808501aa048c27284b10d0a2d6206ac09d1116324c1dd8885052a217c4a586350f3e2a0c4bc87ab12721a943d089330f521d7404289c50632095c12480d48d1f022413d40d59112211c2c8816f0a25021664983bb110a0274445829510be252c43f87df0fba21e416f84af05f2095409f8029111e2aa44418b591452139452584e10c22193409283a508022ce404d8033017e022413d80e902c605cc042868f01a92aa605480bf018a022421c842f10f62a6c440494b813a222c43f87df0826109c20e887b110600bc0548aa88c5f0eec4428c93013a222c161848315b2252c12b82491112211c2c6816f0cbe1edc4cf8977052a18bc588885e9297027444583bb110a2b6424182c31926252c444858d0cbe1edc4bb829510be2c444fdc61b0c32221c447895d85f21d8a4a5cc93013a222c1dd888515b2120c161894b110e186c4fd856510f6109c31a87a10f52253c3ae865b0c86223c14a885f16360be40918685096225724fdc09d1116252c443861b09060b0c4fd87b712ee2c4451549fb90fe1f7c32f865b0b06190c44786a70c061c1c4b089fa96230274445887f0fbe1e4431a88830826109c054887b005e2aa664780c5027e12ba4a5c483013a222c161887f0fbe15644a587b712ee1e4414a888310be02a40c8891f15520a3a56cc09d1116324c2a485330a8621ec443888904ae0274445802f123e28aa4a5c65f0cb6160c3218b79111d0eee649809d11160a5442f83bb111a0b0c632894b0a9214cc2a1887b110e2224017891e9297050c6328b1b111e252c0178c47037606cc4ce856502b2290c44488470b1a258e56c89f09297050c4b18c6512960274445887b083e220c054840b13ae031426480291621252e58d888f0c860274445861910fe1f7c53f863511121e7c3d08979129e0c6462b894a92c702744458413086a112c220888310f6220430e8549064e121c4b143bb813a222c0a1829510be324c06f887f0fbe2e5442383bb089632342a4887a8777050c43f87df18ca0c641dd84ae991b05bc04e888b086a112c220888310f622041938b5713750eee01480c70132125c28183c107762d32632c87f0fbe095412184af00ba0294646447788ee3192649c82b013a0a64445447188e212d4270493b85620afc49d884694c7174c5314c91867e10e45534c8f815232364e9899c99170294062410f818e043c0614c89840e13ac272806902161a5a102c209040a1482643c1630d2126ee0498327137532160b5851a990712942d1866a990304e4095805c98ff10ac2034b6396c603f263ec59d0cc931ee09b831a98f31f7c1588c7793c6247617c83150626247435949b588ca242c4da868098eb0ce45ae4c73849a180a638c52f0c7110b621683f48c6309541218a19062a18c43424c6f8b1a295a636c76714ad1bf637e852296bb14445ae835298d70c9c23d8abb0cbd31a62ae863c98cf04dc04b80c098cb191c32d4c6392660f82626c2df02460c4261bc7350e7d2fde2588bf697770be44f18527051112ce11884b295ab16345dd409d813a25344404ac18bee278a48ec10f05151ece09c812b095e3132259cac10cbd027631d809d089e21ea04ec63b0876027444487b3111a18ec2098883079a12cc226888489670c9c2a283470b1a0f6423d8ad51239027631d841307b21ecc44687dd10f221f4227843b089a21ec4418885079a11ec48e87390e7e2a0c4a2871b127e30dc19385350c4e0ce456685170966018c28f85230b2e16240b98163041e0272630c2650d1916ce2dc85b313092b7e1e6847b15bd317e1d6853b146d2f965f2835695d716342a28ac2934b10dc4d240a38b1a2acc5758a56810302040514c5d8eba243c1f0497f8cae25fc2704c498a6218846244c5b8a622dc2559c6230b6a2aca62cc323150d315e235865a96cf2d9c31a4c558a26314e3b3865e98a30d7c627c3230a2130366068404923314dc48c472b8e561b1449c87390f6209ec1f3850f0cb92f265e482f90256313655e8312989716a43354c498b6a147a623c189133925f64be84e48e930a2414682df01361d2433c4c4592fa0f8261fc64b187d310e1e683fe8cf706ec0bc81910cf6221a38bc3530a3e251438b4b9d8b0a2e72620c5b5165219e43258afe987f19344c24c3d89220fd261dc64d0ce5)) (q (ReplayFast.packedGroup 6 0x101c45c4d1d8826101c3d64d1b8c5e234268cc36f06e20da40a18137117a120c44641e180b60dc40ab81e096a31644660853116a1345e1658c2513b632fa68ac83d0a9623fa67cccf918b5344e19388aa82db151c0b6832d1a0134460ca8288945b2cd4506c29310e51e761938862859f0b3c0e98a0d145a001c0e9879c9a1f10e43f24d0d85322102685ca09107d342647f858d1209341e3218a28945b05440fb4a0d945a2832609c5a9182528360218a0c9a0b341429b854711ed341641e85311075340e2a3854d115934062c6851a9817302c3324b2b86da2caa67fc49109422d4a516c2cf01b228b267cc5b516a133c619386ba862f04dc18b4cef8c0e0e1c3014b67924e27c218bc31704a20c6a422ccf116a518de23d842316cd0c5e5198316872711ec67743178fb6219c1c9885f13b60c5c15443938636219c3ed8cf910ee193c42286370452095c5328829062a045c07f8033008e0e4c2528875057633f62cc81670dc50c5e4ed831699f716743344cf997ca301c0958a6499eb19dc10886729913012c3c141db85de076a603c31b062a096c50c4a3384b60c6a31bccf510d2322409b800310e611ac60387db10ce18dc18d83150c7e21b4532825105fa10ec178887710d628cc0094c078caa1f6c433852f0ac2218c193831b062a299412882f1108a301c5198599194d32be2cc8cae99eb33d467bc94d10e533d609b8cf483b7076c1534cf5966a095c18d4cf384ae20a2644cc8910e933c6284878099df0b042cc816f0c922c2c4a9865c996b124c3334c898cca320c249859d16a531ae24383cd082e2b1a0aec16902ba1a420ccc52d0a0e278c5318198978f169c2cf8bc6956b12443314a9b82de21724e0c029017d1e6e5d7879a8e9310543a4472d8c422ad235dc16713811ac62108a9a876f0c7c35d401388f6190c32d87b112f22fc420a8a83079a188c25c83ff0f6e29141f087bb0eba243c5148211149e04241cd801309ca138403386970e260cf41bb86b10e5a16d41db479b87321e6a2f0c3950bc12ed65da8c889383154c4e044038c4e100a5e4c31d19692a6e2a28a9a93ab14d463549b586e626d23d9c2d50f6516ce1cd85b28ca70e544ea44558ca6115257fc39915fd1aee1cc86ba95bf105456f4ae58a7a2b521dec2d517910c8619083bc854b0b2c15249d1993e274215ec2bd15c92ace2988ab297d7191c5f54be18ca62f82117c26b045d2b3629a8acc820b19340824bbf88322efa52fca5f178316845e04ced90fe0dd2294c8c906e90d1600e8528803f007c1a24343803e0d0a445c09d11151a661e783d10d3233b20a9c153033533b638a872906762f2a675c50119d311942684c37879a0ce420b83270a4630dc1f24403882e0ce41e68535064e145c3b0876915061c74351840306aa0f9404d80210112030a631c6c50ec11c66631871899cf043c0554ce58b421992671c3ad0a760d4a670c7670cb92e6e0278029015603122f1c329173517862f185e099bf0e0c1e54cdd8a6a144a602c2af022a301266dc41308362a9c4734cd98e4a26aa016c2550059335e5b588f899ab0c9c1f24cd3854e074c4d54cd1831226aa667c1b5199b05d44d546bb897212d435d4ccb8a3a15b431c4cc98ee21f1459e4cc78b2233044e38a368683007c1a04cc585da0a22661c51d0ad9129616c84a50cd133060b7859118b5272616c89c895db0b5c5764cbf86260c541218c80821b14ec2da810c96f32de43e14cbd8a6a148a65dca8307fd32e61d784e8957f14d455f4cb78502148a65ac325065224c2659c28d02360a22658c6030c0e0e1c03d83c8995f0c9c6534cad86021a0a0b0c2670c5206040e181610a461ad635a876e8e67100c2d8c74d0e6515de2d881c50aed2f9618d831305f6320254dc327075a2f9454d4c9586da3252655c74d0ed11bf631486fd05052ef62d78bbc995316440b7894118b5329e55d865c994b203416a8844972f0b045cb4ca390320b544284c278a8a309a4c4c9890bcd328625884e6931f263c1fb4c9f803600741464c9d8b1a2fcc63c4b5996b22b1a64dc2b70566216a649c2ed05960a2c144818d1926095402e81151501326623d827504ee197c5238a74992f0b845a04c9586e612a24bdc58d12f52c463db899f0a311d261e6862709722c442da81790e9131b62c68c6d18f1324e1658c8106212d6630a8c8e962316d43118b1116b21dc404d87c505160b7c52c4c8f945609ea646c2ed0625248617d8920968712c45a14c798b1a316a632c62505d22adc25e867687bf195c3db899f0a320f7c4b74c5b8a62144a62bc46b02461392615c58d0c8630aa623c62118b531160c4877a9857195c5b2c62116c930a62bc84fa96f3253c4f84b658b6a1ec44a28b1096b312e42da8b110eea1dc43a687c518521002588c5310a412b8e2b386cf805e06f2016c02d037917864ea85e10d9d071e39181c70d2d2b6605489ea956b1ee439b87b112f214c42da8a3709b219ca530c195051900c601880c48a5314a41a14a2b8dee1bcc35187b712ad06e60da8075037126762ca87929297190c571493b91662a7c46f488d902a0dd2423cc4509c1043619c8623083612e46154079821a01e23efc8c914c119ee15c829e8c5f0e8c1d0868087772b4432b40d58c8a162432c40859926021415f884704920ac4317888d0776) (ReplayFast.packedGroup 6 0x1644e44a4180b2324a3d9c0590f6518c602c8630877b01641de4a2580b2320250cc05916d127f602c8a70848b016412249ef80b22e4a4f4c0591729276e02c8abc854b0164152437580b20dd23e0c0590f8112be02c84ae860b016418249d180b228623eac0590fa9271e02c8b1c8483016412048d180b22742466c05914c9232602c89da8d4f0164353405d80b20172423c60d0c1611ec42348c18a0e1de242ec85d0582242245ec80d0c56206245cc8750c5623a245bc059104a0b3c3bc48a3999e216243fc491094214a2433c9fd07e12136283877c8f5f16144c2459380ee01f40dd442d90de10262838780874715742ad882e8743160c54a439f91c624ac472437980b20b3c4d54371832a26aa0f0c8e3085a235a0efc8db1042128c482415789ca0de4274405b91f2158c47b405980b2016c4648d1b0c421894460859310cd016e0f0805980b2077c20488c902ae22dc02d88bd08462c0202dc409119201641b884091192055c45b81df00b6228c1cec4250c69016e225805a82af055c1ce839f0742347c20488c900b222f40ef841d16050e7620984091192077c1d1863482af055c466839d0742125c27c8413087a228c20488c900b2153c0ef86348ecb15744c047098876101a317cacd138e179a204c4090eca30d44608d1b00b226fc31789e911791ade168866a83bf077c4648d1b0f3e25143b28059186a230431c85671892228c19c8409953222e21d1c37100b10da619c8ce283bf077c68d41ef87662ee20efc1df05be1e7c4bc805903de21fc59e8a4083df077c1768b3a83bf2cec02c89ef11a21c2446085b50a722e443cf415782ae102446881ef11920e841d1861f0d6e219a0abc15700b207bc46481df08120da446841df8c920adc53f4157881223440f788c9073e104c3d781df02ad20ce124840e902b00bc4c746378b1a150c31b4409902a22e4419840910cd20ce0f78295119120560f788c90c32190c02c876503be29fc15882c10586213440a824918f5077e1fd81ef03be23220f7c7651a3607bc45e8ac511722894451883300b2303c45b858d1566251c56641ef80b220cc3b2839f073a190c2da81ef117204345f888a30f86159c4e28af7116e110c1ae83230b1a14c42884af78c86016441985b503de22e45f887c3126604344518765073a0f3420a847b07c20c8c57b41ef873e0e84203839f0742300445b86431066016421b88a30b1a07ba419c765186a23023b2c76510651a2619c83fe8b271d9441981910aba2cb21b8c53914810dbe195851082bb164c0ae436986e20dbc1b48ced07420e8c17986888e131c2414447978b2a19623b2c7970ec92dce09b8310948f037c06d49ef87420e8c3444709832a1c224f4c10d1145231621d8b8e82bb0574391488d8a8e2fd2423c3270b1a0f8452386568f2f01641b7837106d2346c3178a99129a22f445c88b7155e12e420a83cd1146154c1d68cf1064e2134423846b08fa11ec44688cd026e0b5454a831b0b0608a42f78c270f1501663cb8059117a18be226805a80b31e5c46283a3073a01643008555118218bc46886210ac2228c2b18833129a18ec45b8413087622e44c1c327079a12e419c8c2d07fd24d604d84048f5f0e7c1d08d1c8f5b11144c1479780b223141ce83a30eca20cc12b86048ecb0a6446444f3885e101a208c2cd0cc910261cf83a108210b4e25c8a29189a13920f0c6191a35055e27988b880b30164464829902ad077e20987ad00b7050c5b9405982ae016c2c188c506e20da40ef85ad0c72155431788d100b207820cdc1550335016646086210c5a2d7c3b0840911160bb41b78059054e0abc16980da8813193c13086c50c76111c21d88b7079a22e20f0c29310cd077e0ab88c506de2f045e381df1482160c0f0434b867227bc56641ef88f627a456641e19a361884321862d073e0dbc1b883a106d22d7c3b0899f12f21edc12881e1056e0b0c445888d126a22f432b847b116e300445c87970625077e1b78bc70b0607bc0ef8d1a83c3190c5f98b5e83bf0ac452b87b7133e1d942aa8b5f1181055e462883302ae09340ef88c90ac61d920efc8c502ae0dbc5e08bc703c220cc59d858303be2304299861b049a0e7c1ce83a10746181c690856511460d2c32c87b7133e25dc2e086350f5e0564209841f03662dcc45c80b308110d2e158836f06e20da415b8c8d19d90786462815706de2f045e38833049a160c1ce83a302f20784303852f0ab2159446088a31a420d2c32b86591a320ac418d434b8f621edc4a2899f12ee32f4288834b0c6934863218d1a83c3186c30f81e094832304283870882af055c41941e191820644433415783c223240ab8179109a160c462839f073a0e841d182570c0e14bc2ac85651182228c30d816f0b821d844a2852306720a5445c8867082302a420841e1926e23120abc84d02ae0dc41b485ac82af23140ef88c102ae21fc0ef88c10b060e7c1b78371073a0da41d1899304ae14bc2b285631146232430d81e105620b64446826102de144c3b589c512721e8413d82950126219c45b8a4b11721f5e20f863483c3186c0b78513138a1e8452087ae82af160c1ce83a31326095c2b2856302ae23220efc5591659055e30d816f0b8227143d087af059a290202dc05b06e207840ab81de8f5f228c3d787d683c307840e987089a3f)))) (q (q (ReplayFast.packedGroup 6 0x27ca66dc42719b5270609f89c0945b067c5164d63871a0cca57ec52f121a2bf4609436f8b1e0dba669ccd310b1358611e805c99db2e344e34af999da221a285c57b0a152b3e19c8a8315f22b3a6afc32716b935761938d5b8a8a14424dcc4171371312e24d8c4a9ab316a45a94d57891a0dd234fc65b0d3e1eda676cced1039355618e85109aa7338c40e4d458a7a35125f9c54517e5354624d86629a97193c6a54d4f8f6e267c5664d4d8052031a567c945159e32f2680c93f14792fce193858d17e634026a5cb2901ee2dfa6a4c31f0a3d351e1e684170d1130de29a8c3692f716d4298897a9a8b059c2c88cf89a8705344d54d41879a10641f14d3f864e25465888656843f1d141c88b85043e254269ec827136e20f269dc1471355083610685209a731c3401341d78b42075c0fc4d3786560fa2641c61304f52c766418667163a199269ac64d096a19da699c44707e906de0ba818b036d32de04c80c08e670ce429a86d10e661dbc65b4bdb811e2f6a698c5b516a134be0ba87809a5716741ba48798972106c43c40db854e036c15647cf8f9e20724bac5b512e91c662a283270e320d4a53dc08f14f5036e08b80da9a4f0c1c45546418ab619021bcc37911153486327888a909b213446b4c4d8922313260bc6650cce160c2358c1719093476193884886b30d641a14d17883a105446d4b6b8ac62daa49dc0a9139e24ea49ac53f067224d25b5c245037524d631a879f150624d45b54b0f866e31243b887c5161e2e2a606cabf08360ce46064d11821a234a676c85519c70b3c5334cb98a6e2fba1bcc37910b101ce05480c3018201cc4684b6189462d8262ec94f1295310e3938700983f27dc32d4be582ea06cc11e824b00b92eee50a878e972b024c60f4b93821a23625c8c10d13591b4e34686d303092dae4bc8a83128a0ffc30886771722148a5b4c3390a7e148a596cb8d17ca0a1a565c61115952c8e1938c170a2d1b6e36d8634963b16745994b019042111c40b421b91ce111c46941538436054a565cacb0ced2b6632782610d892b5600c8d169527152c31a4a6988fa024c53449eb8c921b124aec127197122f625c8c428f930e5c591477d812e1df20d2c0a90349146e3b3851a8e9b20dc0098834869b33d41a6867286ab0f343e187c912661d3462e4023804618b41aa8c810c36187c43780a913d62a4a401c0a9139e299a204c7071a390d56011861f081222f456c8802804b0d540318024917b22f440180230c3a257441b437186e21a1250bc16f10a524ee3a88a4a9183302c1ba48bd8532008a401c0230c322302345c3c3142d183e0c88a70899b0b6404c4371899a0172011c02306e2320447c86210c52241c56c887287cb064453881ba873f34444d5437180462daa0d2c371051903ee09f812f00b9008e54b863b004610ec6718b1d0c720be464f828b13c60a2434280a9014a088c267805d06e604fc2eb8ac10631008e54c839f129a18341f286390a5e15742aa855b0c76104c226802301f62cb45b48b931a420c9c56a87690d460f8423d8b0081f7113417c8a6313c61a142938cc5050e006c05880b5014a31dc18c805d099e276c038846508d203ec16e40238c76113420986390ab615542ae852f07ca0e7c4a6860d0c1e237444e88cb100623cc458890110820ac41d6832702d62c243b5876912721b9438e86a304f60d5c1f08a9f012a008c0d2846d08f2208c16582d5013a216c2c8868a87cb0e7c4a6860d0caa18e431d8c350ab6104c5dd8b691a422e4c193816b16121da435183e507c2024c23588bc873f2a641cf48479212189443a439f929a24ec31d8413089a113c423851d0c720e7c2aa86231729211e2ed8d271a5634645ca8623108e234a49dc94d0c7218ec61a852f0aaa156c2268d2b1276188c69788e4927722cc46f8843064e05ac28b87690d4624ec676882508d6287a697c8d3114e20dc193816b19e2145c428876905ae1a8c5f18cec908f211c4534d2d81522842695c8f50c462382694c02b018d349e484862311d131ce2ac8c728b4f21642d3859f0a5133366668858941f10bc5074d258182031c053802900b9348e16886649a4320a4315883699a333441464a2f849628bc4d54d1f8a1214a268ecc9f060a271a68dc02f1379211e21088469a33346420a8421114d3466469841b114904d601581349a2f00ac02e4135826a031a676c60d064e10841f04aef95de1884312886e99c72a645c7cb8f0c42188c4714ccf9526241a65fc72514cd220e47482b71105324e46e82b711012906520801d19893206640861b0c3a238a640c8e70c4e23e2626c4a106e9304e2a185491159301e1ae8c0186620dd25f2c18d00b92f1e3338c0b092214a23b9c83b0a0e1dca5dcc5cd00b92e5648488df120623d442388b29727234c31588688f671ecc50c491d9166159c42148b993c6327c48e4803900631dc45c4b8f971e23f25c8c17905be0a1a5c7c62711d52cce2498374917b22e450f88bc963b2c745994b6990c618ac4534b3b967620bc29a883a9677153429b88aa90cf12444334b1d8c522c72599c86f0c56238a596c8710c56239258ec62710d52c06470862b10d92bde0b7816b104d016602c8d16859f01641674ac580b22cca55ec05918252aa602c8be4952b0164603407980b201e2538c0591551299602c8cbe9393) (q (ReplayFast.packedGroup 6 0x1eac3d087a90dfe2a0c4bc86e5138a253c3ae880311c612e44ae823b110e042432188fb059a3232084c4b912ba28a45f88cf505d6049408484e91226055c202834d0692294211dc19f0bb6008c45f87f504c20ad415e864f16da0b8c47d8bf10d36012c57687850dd6215425f823b02de15cc0e281e696e7095c2ed8023026e368458d888711fa193c6d1852f00b6158c2b283431156336c31a879f0f4225e44a78da716e60ac416c82d511f627c442a4da785be28a46d2c80311c5368e12b8a7304ae04dc58d88fd00461fdc0178029068622ac2578b730c720ac416c82d511f2336c47d88550a9227dc4f84da185960bb45b94d9f85b219926cec42f07e9366613082a088df191c23786568fe716543f949878c9e261a3cbc2bb0f2d365654b88f89b17121c6574d699532238a6adc93711f134e66c58a3c9a5712446954437886e18ea683c6490c86221c17988fc8adb18ec31c844f0ad933ae09284e499c30c6c18a82f7158932c62438d40985b004c471496d853e25b432c4b8d91f62be616082c3056e2be20f4c03303d12d263218b6f1ad21ec256cc5db12191a9e12b86a712c21c1c18c805d028602f45248cb0958316346ad4a53924e197a519c02315b1288e2418d949323338465c476d86360c4c09f88c88d5f193c14f8a4d0192032c35741a3974634e44a681a311be1db44b8c2f9171a18e45608b1b124203ea0ccc5550b9206623b6c4531069068e41a8c390346114e149886883472a644698835114a15344b8892b152e18ec46b88d508260ce425c876d0b5e068c33682d704a2294c148c13f0635068e46b85bb11aa12e445288350fd222d44278991150a199c16682d91102205c148808b0cc60ce42a6816b0fd222d42c1859d0b46288c5e1817b0346114c5e48b48932316bc6168a53056204fc519476d80461db44c885830c9e10444404c2d909e235425c88a511ae0ce401188350fd222d42d785bb14a6013409f825b06362e14166866105b222043028817095201dc22982910112022c05f809b001210140a38bc918590a4613083390a9a05ac011827b100e1bbc0e1829094a7294c675824705ea1814330831299d726845bcc0a505ee0a2a529c385079125c654c88d311ba25c442782c114a62a5c46a4a5396f2341a4b8c8dd0cde09446758971026e294a4b8ca9911a6205c62e88d5089a050c537831912e20f142574ceb84a22a645aa831b06320b5417a82f70956268422683c519d533862cc8ce09acb271436885e3197534e64a688d898bb341c1618c5d0f852e8e4a68ba299770f541e98321179235925d1c93711b1288e4f9894719b926465d1867c925f0b5c4db480782de0afc4ee827b064a0ca437783211975003e0078d388e1f28b441f4331852620fa117c22f06611b8601381cb0dc21c3a198c497125e10f41f88331132108be24b837306d608bc497866705ae16aa117c92f045e16741ba843d092e24bc2d283bf09f2130c4038d991086288c6cdc299120d366621e8497077e140c27c81130aca091401789c286ff166c0f6837f0a292f463278bd0959f2b3c3b046718ce21b123b6c0230a6e1db45af4b5796ae26e26cbc76719712aee601865c846b2aec32b422d846a08b44c24d958b2a0b1432f472f8c8a162432b470d8e1a1cba4abc933129e255a6c9c3c30c0d101625c84049b230b9414f81070ced34fe2cc8d3e9b1f197c23f872287fb27143d0876112f225146248b8b07fa18d2171c2e3053a082c33a4c83993a250c6414d8d86d60dcc2d54d8b93b226e25fcc94512f2311c5fc8b289b1319cc33c8207187d361e2a68bee9b0b120c60f4d8383122f92673cce7018535862a58bf4860b095c58d814506092da630e8b68989f313c1fc4c89873632242df41b9837235840da4bc798fa2f1a643c59902de33725e0c173190d297e5e08a5f0b3a215a69bc32d12612b5e2c6854515ad2a2e1e18a8a954705bc551447988f234da6c0c25f04c2217a5a1c3750b3a23ba4c8c57b06e9066e18086851686066a182c305132135fe18082889afb0b444564d7b8b460dd26a8c6510d890a460bd814a83370a445ff819a845f168c6a8415b82b605ec1174c1b88fa039a5dcc9b918362afa4c8c6850d06132c5dc458185521a14234899084b3160412c4bb19762190c4654d7984d6070c52647d78a921f5a6bbc87f0a1226aa68fcd1f135535d662686669ae7054c1534d7188e60f3c563475382de258a197c32f0d721d4a29dc53b1076154c455453b8a7614f44174d6f82f2311a6b6c7250f1d258e2cc8962940300bc2b28a009ad715941228a14826304c4645439f873e23e26b4c97919e92af655e866a95eb163432c87b7133e2bd234fc5370d3d359e00b80150a4535962cb85109abb02a44744d479652335a6a2c58d1ab933e621d8072834b069447c4699879a1a625cac2311a892c8e29a8b228b0f008c5ca434b8c4e0d2a2bbc5870aed2466314891894d3105453448bd882a22f21b0c55f06c11a6630686988e67189c399472b80461caa1aac41b06a9028e29d80a2998f14c467c4acb8c1a2b2a317c53b0c5d25d63108974972b10545ca4c0d8c4e30321a5c535069515de3288576986f14c466348bd8c4622f25f2c00717c90d8621c836085a3189c61b41d785a2075a55fc6271a8d1f2600b87c893e7189c55f442b8856) (ReplayFast.packedGroup 6 0x8c02d890d0c6a1e844e28065189e07c440e805b11ee160c2c88b6110a90af609b802f0872031a13cc05b11ee243413c83bb11f509e601186350f42253c4e2893308f6163413c82bc877707c450f881c857b11ec2c683ba83e3016c48688f700ca008c15e88d7084611f404986350f4224cc4e28a7b1a822a7c5c1836f11c622ac26b88fd00b6243401186350f521d743d089c50872120421c805b11ee22fc44b87f70fea048c09281270252080c69481f082531a5c094898489af108c049847d0046016c47b86350f4224cc54f88ab1a82238c4e2836f17062b443d387370f3e25e445f88970fea10e426b8125024e13742d984db0bda19d42f382070f5d135e01186350f521d74240c4e509620a5452d886e857b008c02d88f7121a019415e88fb1b3a238c20e86350f4e1cdc3d4875d0f3e25e445f88970fea135c22288ab075a0a54437847111fa0e845bb89e288e30eb4238887909721204274895d024a16cc6c485ec89af008c02d88f7121a107431a87a1138a019415e88fb07e630f419183a10a2a05bc42a82d715790e862c185910cd60b5c42a42bd80b623dc2c684830586197c3db897705321e4441d829515ae238a0cdc0fb016a275a08ac0fd062204545624155805212bc65f4065833623e402d88f715b2066c47c8a8b00ca23f40118155033623e446b84230c6a1e844a7893314a20e8440e8a6911c60af45398886857b0af447d82d71172055a1d0c02302aa066c47c88d7084618d43d0893314a202241d088e3079a29d447d82db0ccd0e860cd8b1d11f101960aa88d7033623e421180230c6a1ea43ae83a10972238c03284d709d611f440e8ac702d620ec58ec29515af200c4374ac7804618d43d089c5052a145c4378327053222ac41d81371689135e0aa8023033623e402d88f711ae108c31a8ad7074212e447180890f4224cc5c189c50f3e25e445f88970fea0ecc26a8a7b14e6221c5d586530d2e04a65e08b8880cb055446b819b11f2108c011805b11ee18d43d0893301120e8426b83e914f6136c56b8b830f4e1cdc3cf897914a222fc44b87f5158e2074671888714ce2eac0a3812900ca2cbc2f6857306fa34da563c15511ae066c47c84230112008c31a87a112660e8426b83e915a2048c56b8b830f4e1cdc3cf897914a2049c14c802303c6016c47b88bf112e1fdc3fa883b106623ec16b87b505be19d42dc85b30dce0df459743a195ae055401188d7033623e4211808900b623dc31a87a112662e0c3d387370f521d743cf897914a222fc44b87f508ea0e8409184dd053220ec563812710392b1e01182d519c6221c327867705be1ed226ec5b30ce6362456884dd0bd90e8602d88f7033623e40aa88d70846008c31a87a90eba2b5c04487a112662e0c3d387370f3e25e452888bf112e1fd427284e908f60ecc47d83a1158d2b5e0aa802311ae066c47c84230c6a1ea43ae879f12f229445b684bd110e2b5c6a94af997821c8a56bc47d19d52b1e23a85b31b1217a2528c19b11f2016c47b8ad910aa066c47c8a5115170a6441d4a51804605540cd88f911ae108c31a8a51110e1e8449987f700b2207453488e314e70a54696886e94a3055446b819b11f2108c02d808914a113d621c84f494a30acc1308023121a05bc491c635124609ea514c31b062a093c464419b82aa235c0448023145220ec52888fb08f62be46b48415079a004c56f895711fa19243a388870526066c4374a51950a35a4514883b0cce055446b808912260b6416b8887103a21541308a6902ca282a514cd69137e22ac0aa88d7011228a447d89bf1156055446b8639064e02244dc873f127e198c2c18a869453016c56b88f6943b21bc69688e282bb11ec02d88f7117e225c3fa815d158e1854322c16b191d057650e847b0c2618443228c8f02ba3262384c47b1156108402d88f7075a255c3ac84e109620d0c56f870911c528763238d7093f70b04259c5950965055611d8155110e098402d8097103a299c15a8299052a20ec43788030312238c20e862d011223dc58187ab127209ec0ac816f10aa092452189fb0369244e166866682ab299c1a4886f02aa33121a4c2950477253447c405b8476221c489881d056a098402d883b02d60a641a488f91156253446b809314162a7a4b5c96b1615244e02d883b12260a6447c4913922623ec16c8b1c9227253446b823b110e192415b805b107622fc44b87f50692349a11dc91304751e16165878492270b2c3fb8785826e0dc2375c59d08210dc63b6831504b6232211dc81d04760ac416682c911f621542cc848300b620ec0b5837116762b6c4a1827b0532024c47c894d11ad0dc602d883b06930a6461c88f8847708ec3fb88cd05e2091c07d83148477016c41d8c8d052621ba02dc05b1ab507c64e8837082ef0b6463d405b80b6055e14a886e82130f0c02885650c0e30a4545405b84ae1fdc08484af05ea0bdc07d802900b622ac2b2802d0f4a35ac0ab831a80b7042417c88fd05da221c3278b73103a0ad413087f7095e017c16f85db004622fc3fa81770a5e016c21386350f3e1bfc4bc829d05c6364450e867482ef04243fb84af0052095c53941098bb6102447e8177021223e402d863882ef095c017856514e5055e0f88176821322ac2a4862d0686336c5b9881d04fa095c2ed8023117e225c3fa86350f3e))) (q (q (ReplayFast.packedGroup 6 0x6fc2408295053221bc41d81550112299c65f81890fee0bb425788870052272c0d9885502b226720aac05b11da050c14a886f053220ec17887f702aa031a0dfc04f0fee0a6441d829510de12bc05289d314cd04c647d805b11da050c3fb834911f204c444383bb11ee06fc42a87c102ad06fe02d88ed02860bc40018401090212ac47e804f00ae08a40a987f70b2a295c3de87b70dca291421c881d0596035c15280ff037e07a2255c4cb09f912063fb8ac51515100602d88ed02861fdc20788550b2a10043db8a45087220746d081568873024c14a8cb1143910060a9805b11da050c32c8d0706310eee098888711f2000c178805b11da050c3fb8a6f078a23241dd831887430474018413191f2000c178805b11da04c41d08a6f078a016c47681430fee0fb618c84af02ad0e860ab805b11da050c3fb840f10aa23dc3248797053220ec3db897715fa008c3fb8635073a106445581f111c504c647c800305e2016c4768143074221541dd88f702620e9428143bb91f2095c5454131845219240a982f100b623b43fb8595158615445a5883b158a00bc09881568743016c47681430fee20cc5454153971a2a1402d88ed093e207415f815285e3016c476844d11f20e8454582b100b623b40a187f706360c54562824905e22154159888687430fb402d88ed089a23e414c883b0882235c3fb8143077623ec41983a087db016c476844d11f20a6441d844111ae1fdc0a183bb11f620cc42a83ed0f4227144ac805b11da113447c844b0a9222aa1f6c05b11da113447c843511c6112c45583bd80461f5a1ddc05b11da113447c829910760a54437844111ae10d4471844b1156050c3fb8359110e09844e4881d01260eec13d86f70d4626ea1ddc05b11da113447c829510de1fdc0a189e9074305bc42a4359859a1db418a825511910d2602d8a9711d905060a08a5c83c3016c6ca88ec8327089427d415390aa019602d88ed05ae04546258d570ccd016e0a9886f052a0a4c47c883b137e019445581e111ae064c47d8b5500b623dc1d6806508d616342a28c270f6e1e2c32f86570bde0ac46838a8e832722ac0f088d70842054c437829511f2019402d88f71ad20d2447e8639136a064c39f8327127e0d6416b811511810d6642a8591150d0d26149883b00ca11ac02d88f700461fdc25c887906aa1d644c38933110e29a402c881c83c3054c1a4886e82a7054c47c82991076078447d880311c6107402d88f700ca11ac486858d16061e844e2894f0a2609d432f41e18fee054c47c82991076078445581f1005e019402d84d306b223f417c88b912b61a0c48582d9099e015c09780a51916175c05f83ed19290d660a988f90fee0a6441d81e1115607c4471841d00b623dc032846b0046225c3fa84b906b2026c1d088d709461284248881d06ea15c4581879f0f522a0c4bc875d08021384272861107a6049467a86528743107402d88f700462efc541879f15b218d21acc7f702a623e414c883b03e2238c25c841d005e016c47b806508d6008c50889d7110e03ec32780bf018a02241f688d71a821ce4522893312f21d6c3d0867309c2177c31a41f1805e02a427a89d701f507860a988f9053220ec02d88f700ca11ac01183ad084e153c31a87a90eba1384258895b11fa12e46d2415380ca11ac02d88f709a61fdc31d8413088e113c21d88d71156238c0a988fb032629143ad887911fa278c63b82f9136a0b643428c95099e015c2eb4193879a0194235891a82a7134c032863b088e1954595805b11ee113c45583ad0876238c209846b16aa054c3ac84e110f212c447e82f906322cdc343415380ca18ec22384d30caa12ac235894f15ba221c6628a1105da1c7c52081531809057616b87c105fe03ea09ac3eb07de031a08ac2d719c901960f888f900ca045469988d6822b07c447c811511f635a450f881d14d21cfc49f805b11ee18e431d844f11560c9c1d08a86822b07c447c81e100ca11ec1ac811510de0eec41d83bd089e04d440e809302ba099432241358fee04dc09a80c1095e0294533819300b90ef61dd883b03e20454437806511f20d6423d805b11ee07843fb8343115614ec1d689fb10aa10e4443864904f21c243dd80930eba207427083bd096223f400988c511c510e666282ed059235ca1ddc11510de01941ac87f71006238c00988fd05f21c1c4e3411580ca07c447c835908f6016c47b81e10fee097c149883b022a20740498957191e1d640ac83bb10aa092457188ab0e120eb43248a13110e048c1648a28877711ec0f0825f00ca0d6408a881d012628ac5cb411580ca07c447c8359052620ec23d805b11ee078408a82cb05aa221c42a82790b2a1edc52283bb003e238c1e683e106462b4c68943bb857a309c4554115826e0194149883b0fee03f408a8117158a31ea08ac13700ca07c447c83590fee0c4408a8631018223f421d8c2c86b31fdc15882c3056e0b0440e888710aa04dc58280fd1192035c4ed831084f311ec4f641e184f2235c20a81f111f2104c0f088ab00ca238c4d2863d10760a4c43780a9154e0d640614279882601941fa419383260a220f0c1f111f20194210841b03c107c603281f1083a108c4718d9d11ad07c6011805b121a18d43d089c503e2207413c8299107604dc1dd885502de25621ddc2d516f509e647d827911ae) (ReplayFast.packedGroup 6 0x281a2eac543127623841fe851083a316845b082d70cd6117c41c88f1052a21b40e887b5046a0bdc01485699b061e3a0e8c24901f604fc0e88ae703f91426284878e85530504154421384c2221403cc2cd05da0a9c54087fb191a084c03c41778abe23c447988c5107215a447781770f820644436860f05ee029414389ff11ea230445f4191852a23c20bbc8f113c2235c442826102ee206c46488d5012623c42b488ef0baa1b2c18c82df05f223d46a581908d97008c07d89d7031a02cc0dd81b30a5e0564491456991aa095c58f829510da15a444b870712c20c6437c8b2d00ba066c05480b3031a238436581b30aca056420188a8912f095c47188d7110a09840bb881b012608d401482f1021222a4193889691db095c11a80291775238e257831305ea03ea46bc2cd0ed915a62978569115214fc1f288cd8df200a411a456984ae00bc2b486cb021203ec366c235063117562ea81f10d99232615882b50eda2212204c2f9081123162af845f853223c2151c261012a024c047800508be0a8a460c0230abe23c43cf89450b6a14e44af48bf91aa2dfc146c5d50d9a0a540f8886c832323544788023052a21b42ac8191027e00a414683e5015213ec470845111521f5c063832717be1e82443c7e516c521be052805c8abf253446a88f3110e23d431c863b153214bc209844f11c222a41e6855f10a618ec22788a90c720c9c0b7886f08d6244c3338663013a0ac416c858304c2206c54380931281157e16b89b7022a199c6058375064e157c60b855b107122ae51987611981221e44388d4912f0ac416b8a1713b9221e54c88e1110e244c04e8261155e22a433382b105ae0b64429881b02de024c50589b8910f221c55788a8910f11ac437885305ae207404e8a9911c20f34193841707c228cc39c4879856a09ea437ca9911c20f340b78aaf11520c9c20b8b2307c2172c39f8d0111dd215619c8627164e32ac566483b8586252a419c293107920763fb876d025e103a167c2551671036e0e982cf01b5200e51f80088fff068c47f4007800e2f4a3fdc00719c10d66003835883e3001c0f8415d800e05720cdc00703351fde0038a288f67001c3d94785800e1e121b8c00706e1190600386408edb001c3b647f5800e20ca0dcc00703711f760038d6a8fb7001c5b54759800e1d62307c0070c1d03ee00380fa8fa7001c69243e5800e0f9202cc00700b11f060038ac48f5f001c5544791800e2a5203cc00700f11bce0038a708d67001c53246af800e2722318c0070c611a9e0038a248c53001c50c4559800e1562122c007048912be00389ee8873001c4f4440f800e276a18bc0070f810906003840e846b001c257422f800e27420f0c007048106fe00386b282ab001c4664141800e232202ec00700b904c615c86ae8207062c21c40558b1a2362029c80d062e21c2026c4bd02061392004c007001100762e682fb0d0d006e24380930586006c13d86f70de61a8c3db8ad10cb9006e30986151591006623d8545064e163411786110469001e00380190f1e06fc00e81550036159c3af83ad0d4e14bc098862900aa014c02681e1082610ec223877b1342043419c8327079a05043bc46a7837e0554282801a8a3b0b643c6415582aa1ffa00ec01d0ff5064e28e819282131474084456d8a3a15b2320c51d0d4d016e320805a8333066402d47659562016a285c51d0a151d8e589805a836f06dc02d475994d6016a215c42b00b51c7e530805a8c1f183c02d47098a3a320237cc76300b51a2e28e8b3a8c8b1a2c02d45ed98e6016a2ecc51d199d175e28e8aee8ba714745c745cf962e016a2e5c92b00b50d861b0805a87cb0f9402d43a38746016a2e4c76500b5170e634805a8b031474682456f9922016a2b5ca6300b515a63ee805a8abf14744da455d9822016a2adcc3500b515664fe805a8aaf2c5402d4197832e016a0c7c18f00b514ae295805a8317062c02d4195832a016a19fc33f00b515562e5805a8a4f149c02d45518ba6016a29dc5cf00b514b62e1805a8a0f141c02d41918322016a286c55900b514162ae805a89f7157c02d44e98a3a15ba26ec55b00b5135e2ab805a895714742ec44818a3a175a0cec51d033910e6296805a8803147428643f58a3a24321f6c5c900b50eee282805a803f147400f438b8a3a13ea1a4c51d0ad50d0e28e8568860b14741a142f1923e016a152c55500b508ee1c5838f07e108be193842108f6306200dc1550c721ffa00cc1550ffe006400d89e483d30bcc34141e182aa18ec3ff41bf8fa60a4c098401d82aa1ffc2b1801d0032265a0abc59d0cc5055614a813082a70bcc2c0414195e62ef438b4131993e1f6a032c0931731016e02d88ed1b2a050403281310fee0a5414c886f1076272404c414182aa0782032c05b11da04c4178849707ea016c47682f10262050c24b84fd0962140c1d2806510aa054c011808902821be411788f70cc6199c2c182cd02de221c130864f04f61bbc37a89790e6e19dc16f8c0f063223e4114890d0bdd050602d88ed05e204c40a184970a060504098805b11da125c17883f082830e0c19941318262235c11d8a8b037e23dc02d88ed028605041788a6f078a1fdc12b83ec82832a2c02d88ed0262235c24581bf11ee0bc40ab805b11da050c12b83190fee0c1417b8803095e13440a041bf91f6)) (q (ReplayFast.packedGroup 6 0x10cc0514397887e028a09ec13d01450e5621e80a2871b14b453b430f859a095c3b6424b8496141c3aa42f18892028a125c2f1118e008c4a688b5061e20c429b816b04961dbc4e28517064e2abc450430f929a22d44df88a1127a0e6c1cb83950a6a0c9c38b42f187320e6c011853304961dc43e2830f11860a6414a883110ca095c20488cf176219cc46b82f0861f008c299824b0ede2714660884b0ee21f141cc839b072e0e544c482950b1a2194465815d05ae21f445c88cf0c9e2e2a178c64f10f90a3612b8afa84970e5c1cd851e81ab03546c7423d859220720b4c42f131d02c616487f702561a9c20782ef0625028e05188390902078c058823d052621b41258169129a30e44718a9902d623544548be705922384049888512d626e20b4c23d071a02c4051883902d204dc40d82c311de121c049816b0b1a151c137cadb07d505a611e80a310720a4c436824b163623d40588481062e221415b82610c92008c0f1894d06360c6446a8be705be08d44b4809300be1ec43de86ff12f224e4171829f1b222c2c06581690fc5092e0518839052621b42408b79081d08f6051845f1071028e051881b090208f409b81e317ce0c6a11ec24909010526125823d00b9028e0a480a311e1064607d818d151a275a0a4c61701620644146848104920f940a488ef0c6a1e844a7826f15721924187426f858602c20a4c3e7115206441f284810492185c058828d117622543f8840911ea190c31a879f0f561e8437f8945127227144a7856911aa0b0c32d8a5708ee035423584890e460bc449d826f0bc62384191850f04c62da413d8d65011203940a483f31b32066c18b888485e32334178426f8c2e06441f2828d016218d43d0894f11760f9c454856911aa0b0c06a89c50c861fc44f3893b04de058c6b288e08ad3190c24382c3183d0f9e2408249005e0f9c477856517750f9e0c883e50902092430b80b1051a163431a87a1129e0fbc187c88505921db20c8c86d0322028e24082490146172446a830f012602c4243828d0b1a006c0ac8ae311520c9c33083e881470a3405880a3129a26fc46a88a9090e024c19383e90e7e24fc56088ef0ac6190431f40a391ea26fc45480b10c860b0c05188ef0ac6260455088d511c2024c63540a38162028c2c68c6f11c21edc4c68c2711a90a36209828d11aa0f9c478829510da24ec488802f0ad204bc6454569805e15a424043e7871a0a36209828d11e2024c05884870c3e18fc30885670ac622a4477832707ce19864ec8ac0851b0f64146461f816218fc2b38563115223bc193858d15821d9c4d943e58a5e14cc2a483e51151185e30d861d0c3e238443680a90ec50dde2b286ce804f0ddc013870d0769182e3058aac8c1f19243cb89271701173e13389ea8b8304fc6a645958f2215fe189813f045d157e01481bc8903214c05882c10abe21b424088f10afe23d432185950b8227c42ea87bd0b9e24e45088235110a27040448b3e8b2b02c42ca85d5858214cc3a94595815202c432185950b8213ec1f245c181620b0441c87e717e90f9601783e48b2b238405882c1004622a45b387d68aff157c436848111e20a6441c82f91ad912062af886d0162008c429848111de253454c816f1872235447088a90b32105c1e685cb159e3372293cc6319b91206429855f10da2abc454816f0bb602c4160894d11aa2fcc3248643110a23d46568cc50afe18e42938bff0901157e4298293052a20e4478855f02de02c4477859504be0b04011855b18f21dac4cf893f12721edc4a68b9711aa024c40d8059110a192430b83dd0cb9157e14a88f1052620e42ed8ba3052a23c461c82931072158c0b78aa111c20f3431f84131152097c05885990036206c02c88850c921ccc2e543fd814a00c21f7c2b712510fae4a1827a871b253446a430f8b9623ba109c1671479076647181d1825e05520bbc1151ae904d6054871f001102ee2178072817314cc3ac40b191e6157c478817703a2214c05c836b06e6124414a829910da20e40b781350bb6150c2c880b10b560c8c335851505620b344428261017504d6429816f09221fc444a88bb11de095c20486670cc62884109807911ea0ac42c1881b110a04d42e087610ed61bfc49c827b0112024461e819b06320b7c11a805f078d04d628688ed0df102ee011876b138a24e43d0827b0c6a02242098c3c8173074447981770abe23c4590885311e2008c05c80bb06ea30041c6838302de27844548549064604d44f3893b138a24444fa41358c1e156409f8b3881770eec05c885311e202ec0c8886c81770c8c05d83ef07d6175429984110cca221440a830f026a03ec0ec8008861f0fac1f7893b11c20c8c011881502de04d44f380fb061a0c3c0c68bfb044e23d42e3864f07fa23ba2eac5790afa198440a87fb021e03ec3e082f5031a089a05dc36d00461bcc33185830af2199c4f182cd11ea221432785d4817302ec05c45098a1a095c2ce852d0c050f1e6bc81308177142462640b991e202ec37985db052a21b4058c3f107f2111405c809701620f1c024878f13a60b3c11a46f39686198a05dcaf1017501b60c487250de60bd411a8a1501f601b403b8b388d9703ec06240bb91e20fc41fc8445016202ec00486cb13860a543e0886d05ee274a365c8f106861c7c4f041d191e605dc2af81d1189a) (ReplayFast.packedGroup 6 0x314016828b061608d40c480f1059e12644d6439187222382098c749035a06443fd875908120a3c0c680bf018a104c016810907360f9c145830b037a14bc11a805f05da0b7c313818902f20ac445288db11be236444987e90efa220440b8261118227cc46e87770ede10e438189c5109e178c6bc81308e9306b40c8828f031a0314016839b031226ac0c8818d035a1fec3ac8409051e0314209828b061606f42978627031205e449146cd8b6a25cc31a41ad851e064401481ad0d990426017844b018900b63ac8627031a0a3c0c481910ff60ac4204874911e600bc4df80c508261114016831904ae240c46c83cd0026240428e8359103e222447e8a68805b189c16f823505da0c2c084802d120623fc444852f01ef18d407b8b4091e71d241fd818d051e05e40c887fb0eb223cc47d82df046a0c2c01489c1018a06f404484510ac635f40d148fb831a0a2a479c8fb051d0636147818d123d0a3e0c887fb11e61f04185828e91f725340c488fa923f0294142870700b923ee4d583fb081223ec3ac490b921626aa3a4c3fb08121d6448f894d137e34643a488df11660eb400c88b7121211f435788248e9304343a488a4923f06442048759125223cc18c8179031208d448f841d124d24a60c887fb04aa0c2c67649278a72189c491c6350f3e25d43bc419191a2064248dc91b0631247e3ac8409120e0434457802f027e095438381b3050a03143a489a29237322c3e0486f81f6170443780c0922300a4486c23519d9242e1828a4b11f523f63278261173d23ee3bd875f09fe1de247cc085101d23de1598ca891eb024c69c48f38366064401486cc91e30fcc66f8077018d0df61be837b06a523be1f3843d17f923b61e0849e91c70f140a04395872a0efc24f48e186d60ee4262811f09a119c62258b868c030efc300433d92f219c419e8bf10e22192c38548d584ae0c42468c24301f5019e03384e4919f00bc22280c680cf019c27048cd82860c62254c7fb095204cc3e083129197095c25483129193109c31a48c781122e5a45bc3cd06721c6242ec655056e0b0c42e88b7111d23162138549183d177648e863889eb0e942ee8c50899713d405484cb11a1230e1f286629183190c31a8c1f1b0a1e7c23583c512f22f14262455f8abe017245fc48d087e2f0a45dc133092a028a45ac21717f51efe2b282570f7d22a615d89289143130c1c280a289ff107c25c84fe912f159c178863e911b0aec321888c912b1f0418c44a9846a05143fd4373819603343cb421d8b560dcc254406f840207e40378111822208720f0c1e10c092216099814500b921f607b867290db0efc1b14831878a028a05ec0bd106a114c2ed81a305be20c42ed81a305be0c6431d80b5051502f62ed81a305be30e412b85630e0e258418c863f1096017405e8a4919de0f243034499878a1264366486585aa1eca10ec21d00b917262b285c890a71134342484b873618fa41cc2c90fee0c4c0a2814090632c640aa43fd809e0ff2283c0a902860314015823515210e26063802b0ab10d7624f83b916990cd61df84d708620cfc283835d093e0e2419a4507828a04cc2834641867e31fc26b86408d1f05bc6608b350ed600bc22289390d1e1fc240ec667022a33fa0eac1d50b4207e240dc44d17a920562d08d58900f11242458b528fe3367467347eb88be0dd2125c3cd082e0f8a06ac24b01a91f9e1258af8878f092c1e34471849611c2094c24b02511f8e1258cba8faf092c5ce422d849608b2098c24b02611e5e12589308f2b092c61f42eb84960baa34cc24b0d311b9e12586e6838f092c0e3479184962f223c7c24b18c91d8e1258c408643092c190417d849605f2183c24b060d0ba612582e88eab092c4c2475384962e9a1b3c24b06cd1a5612586948e17092c385472984961ca234dc24b0d351cee1258ab68097092c025472384961c8a34bc24b0d2d1c7e125879481bb013c09c80dc8e1b0ee424f46f9828a08d2379c80d0da7024c43446a780ae1faa0ecc1d9095d1a26211847b0e7618d2330c3c1028a028a1aec33f08620d72320c3bf072a127419f83bb180d188e23283f089830f141174397872e18ea03dc4c300f6130230fc43f0ad10e661cc863a8c2f10fc33445d9873618ea2e4c3bf0c1115a624683748a1f0f9433341138982127c08981450a0f01740aa85550c0d140e2258143093d14061258806878f0ae41e344ff8c4224d227ec64912d90b8e32782e289f3193c6c844f7802a1b4a278c2c10ea513be3138688880b188c20244ed8b222a8a146c56505190b3e09f82ce89a718945e844cf8c4a261a265c05101f5132631085d888a3134c22844a989a612a2253c4d3094d0f2626983c8898f134c26740a38a02028a262c4ff0145130e27e80a2898313e4051449f8a06028a0a2c145014504b609680a2826704cc051449d8982028a247c48f0145123624680a28917122c05141438286028a214c429014510d621a80a2886310c4051444b8896028a24dc4f10145126627b80a2878b0f1405143c18782028a1dfc3bf0145125e27780a2892b132405144818996028a23bc4c50145117e26180a2889b131c05143b98772028a224c4950145110624e80a2887f126c051443d8932028a09dc13b014510ce24f80a287d713b405143e78882028a1f2c49701450e6e22680a28733))))) (q (q (q (ReplayFast.packedGroup 6 0x11fc00780d480d317a403485e684d309a45d44409862a102418944458286112c283831506360be417b823500fa1984674849e881304cc0aa42078bd2179c103806980d21b9a00ec01d110a1312203c51f0a46083c0c2439183420a64016882682ff05fc5728947188d0df61f88b4d0706127a168cba1192d08764898411071e08720d0c391109e21641be863b089e347431c8a9910a20f34297841303420f8439f893f15ee145a0d0c1a106fa209c23582d10ccd068642c85d910b2068442d8391109e0064424844f080d06861c8884f10b60df4413885910ae101c209839b0876113c23d885110920f3468e83e10e721cfc4a2871b0c720a9419c89f3164606844c544078c7621621c8c94d10b10df642c855b137e212429a894d109e347449b8a990c76215c42884130736006419c83cd075a216c38c830b94062d72168c2b105a20b6440542d190b20b44489888a85a309840b5863b08760e6c22388510336213a110c0a9085e292c182840b15222a242658221023e2b52153c2a7053e11642308aba854f1c0437f87270f62115c32e428f8b76071435f870314990a1e04c888a850b221418c42658852101a0f8cb6518dd06c629a84f0835f0acc0d6c16f13b906ae3b383ee833729a40498a0a832315940c840f380da20fa05bc77d102d01fe0a2802900fe031c05b80f3093d0646017844b10d9063633f86a082a30f1424f402d8012054401641898c862d620a6c26111ed03c60a18670816f259424f4087864a166c5ae406d810e03c40c480b700da253445240b7805a06c40c680b70c7901b6078806d015210ec4eb86ca80db03c40c48087114e0f340168759033e1d7c0a681750e4a01b46628849126e0be448e887b115622b20c4c759005e07c42b389a7089e007c4de40f1810e22bc07881370312025c4674189805a1d6404388af03e2239c46d83cd135605340ba828d10b223fc660876119b20be417689071466222a078c02d010e22bc0f888e7005e056441080f11116064446d83cd0126026437786f714661a8c4838a6905f206220c8c02d04c2021c4578759032202244d5814d02ea0a3442c88f711fd064604388af088a21bc2e082f519d903c607889aa8313050c225891a81e30bb40168087115e05643ac814f029a0a9c1468d7f05620b3447f890718da241204cc26110f1021e04380a913ae06344e780fb05a20312043c347005a05643ac827d033e062404d80a50f820264209819b016e03c444d87fd11ce1c2419c8535035a236c1f389ab028e05d450a885906862c6c48384b9080a30343a3874b138a1c6c39a8513190e178c1be851f0b1624142de83210d5e0c3c27b8b011116099404580cb010d03c60c480a50132066c05b81ab0eb21f0458d85d30736111c209809b005a05640788191035b0ce45938cab035106ae3e087db050a0c620d4c535160d03c604c8189014a1f041cd802d02b21d6410d83270a6a145c3b4899f0d461edc54f88191b421abc44588e9110609e204cc911013204fc4864099813208d448d4099831202943e083470eb206b40d7809913560d0c50a4099835a06bc01680c70112062405287c102b21d6458d8287035633144458099012e1abc0788175193606a4475840311bd06a614781a90972239204cc94d01310a3e0868c6d11d10a1e50a80f0835f031c0c480a50f822c6c57487590ba600b40448189014a1f0404d8347060a056413e819f11361ff44738cdb1356241c19c814702ea285425c840510b214bc5dc87470e96303446d89c50e6a025c28985e30a3e20842b985bd0a02099427b41ad818e062405287c112360a140dd81ad1196158c1e28a2f093e03d44b241ad868e1d6431d8342835306a463688e5177223620d4cd5d177223720c4c9d701f606340628cd103120e6a0c6c02d035200a411a8286831324dc01689d701f606340c441919726237a0c6cb1b035e18e20c4c9cf0eb203c63bc8b910ef500b61478189005a1dec0c68191035a0314078828f03120b4621d89aa826326544aa88ae81e303c40c68191035a0314209828f02f21d6430d82d102620c2c0f888ad0a721b32185c02d188a0a3a098c02d051e06243bd87590a7e0b4430d80f1032206340d680bf01120314209828f031205e43fd82b1127610d454882df06161a2428e81308617186c36688d882630d1c182853f0c360e74366879f0f4204c440f42d1851e0624204877881e300b40c8818d035a02fc04480c5051e06243fd82b108121d6412b831906ee06f4176852f0ac613244d580f111d622cc447893b086a098446f8689064e24244ee8439153503c63ac840903221fec1478189031a06b406280bf04ae0ddc18c82ed037a14bc2b189ab09920c1416f808908260ac4168890b01e2114445286890c6a14743cf87a10262204a168c191051e06240c681ad018a00b421a877a81e3132418280890826242c0788450826325e4499847d15960f8a078c6350f3e1e844bc8933159633545198880805b06440c681ad017e0224062828f02f210243ac802d02120e6c098830b01e20b44457430b85a222ca078c749051e06244d680f1026206b40c887fb0eb21024147818d017e0314209802d02120a2c18581bd0a5e08d416f862707f602240bc82b109322ce41c882d10092204c16b88c1116103c63a481910ff60a3c0c681ad017e) (q (ReplayFast.packedGroup 6 0x22b408b811f16c602241138421072624042ad8a9911ca0ce425c8be31839089e1cd80a309860e141e5421d8c5a01b409b877f0ffe025c22382df0b8203044c687b5110d08461088871044e23fc10e82bd14d2239454f843b046d0af639c8a831532239425c8833153223944df855b157e22b210ec21d044e23fc5348a9f026208de456863f0ace20ca10ec90304be024c44c87f90e8624e4149883d09de0ac413d816f03420b5c11e890103ee222a108c02d107a05ac11388ff01260f6406f82110e8624e404c888b1a5a08f447281a1043a1054480801b8b32006a113c5d911fd084654f8aaf115907de52287b70e72058c0b980230c9209844d986c50b12165c10841db85e218ea0e7c8ff02de160c2cc89010822222c6cf881f039e24e404c80930369073e2c188ff0b322404208888b04c20acc0b781cf107a18ec0ed88ad03ee111c3bf41f78ed62c220edc2f1086e110c472819b11b1073e3b5855b0c72159c45681a9036b25343bf41879992311a0c2c057025e1f4a0a9c1cf0341053e23e84b90e91051e1ac88d6800b058c0b9800481a306cc0da802f0685030e0fb81a0801f1d6401184130846109c20e8299052a0884435886910c62cd415e880d005e061431980c3014e1e043ee887101a221dc007816f19821dac4cf89390f6e288c43a815310be360427780990d1e33fc04480c701f60c345fd400f8442218c01787dd10e2218443481a117ca05e40c380fb00ba233c02f8097101a051c43a84830b1a314c2c6800f0f621ee44a287370a42148c2db8337067613d438a85ef0dda08da0a3c2d71039034643187c10f0228543ee8871028e218420980d1034234bc5f28179095607c462388750ede0b5c0ea89c503f233fc2c18c5907e103462da8023198230dc698876107521364115894512f219cc06884cb0c961c8a061c02f18ce030c062880d011203ec09787810486061c3ee8be5036621c40d0814f198205344cf885f0f6e0bbc511822710ea054c16681db080108860168835106e20bc110842a830b10742118413030a0a6414a84e5056a101c01684f70a3a21d2272c29505320ac425a886910ea147440682bf103a068225ac02d106e34b44154185852a107421382b705820b0c0c281a105320a5425a802d09ee21ac43182bd812e0af225ac809016220aa0c2c41d084622044698d2d10d1034638986d506760614292400d879e12d432686190a7a18d42dc879f0f421ea44bc810512661d740268709170612dc03384e50d2e26bc00680e101061a445eb80d0902b192c5e745b181f60c620bbc2d702ed021e1d3808687ff16c41ff4811846230ba401c8030341202e11a83128ff72e543ac439d8a8628f4492839c8fdf127426147db889a256a3e7cacd0f9b1afc3b041af84c206ba0d6c3270359094e12981a082a70b340a947b39462239a104c5ef0412179a33cc3bf0cf114f643e863482fb14f42da83ad076612e425e817c826b04d447347af8efa1194051477f817a23623bec3bf0a051dee32185990cb91de6246843f0a511d7e09f8b9a8e9325f4534474797422e2a2c9c8a508f622c203bc7b3034101463038cef0792164c0288077033b28540ce42d3882a0b4a31ec2850c7a1a1233cc88501450cf625c897915062fc426586790c26184419e83fe8e77099c1708a4c8e4b20e40d04719859a143a384ccf500ce1cea381c17b16e11b5e3c88516887310e40d046cd90ca1162365c47b0cad1afe3138339150625145fb8abe8d5f1634592425184a20682355c4a115e11a8650381a085930b240d04689874a127a31ec4810f810e86027812f074117ee2fd876c8c63160c2c88d230341174e389869685d31a3417445bf8c8611ec0b38d3e89df13bc07d82fb04860c4a28ec869012e11645b08c3d10290c2e31887ae853713dc410829b1046147454c88210ab618ec1cd83ad082620641858b008b7b160c2c8857f8cca154e16b81a086170ce42988327061622da29fc399103114764df881285370a6c32a851d05ba078c638855b0a3a0adc324858d04c2008c40887cd07de32743d887b702c605cc4a286c5133e144429c8817131a269c651881306722f2c3f14539864e0cac34c451d8a3a14c42ad451d8b1a0fbc3db899f0a3a0684660855a8a3b092428e88250afe13ba28ec1e30b1a0fbc3dc87370f6225e437f82b704c2008c3e6819f09f22eac03485b50f9d13de0168295101913be18a831b05fa1f0222eca8307a61b1422e84ee804b1c6c39a802488b700b4525883688af116c22b84e0899712d461d44b788da0f82203c841106e2024507883484230f441e78796841b08441064025880e009435586d6841f359c65e851f041e2bfc2df8c890efe12dc38542b98572193c33d8d7906e51326431802d105d11665108459114a12a446d89a30c7512a614c846188c220d224cc0bd11b60a540ec886888ff1a743a344598342288416c8459086604f418d831508de20d425487c110d2047c14a84c30736236a237c2990bb2236a22cc2d908b220d414c88db017a23641d6855304620a4c4348137153222e418a88d311be0b7c176809d16821f1c39b87ee88b3116446d8461805a277a22cc2d9017a156c3598c2511b208bc46f8451953234421c8c0f310e50d664688358834306841c88b3081ab063c57d400f8b1a31e432f846f0a22) (ReplayFast.packedGroup 6 0x68e4df88130016207c00c894d102d066600582c31042176c1588b7d0582066418b829500a506661588b7d058203ec1778802817b0b0415b80bd026e001a05ec00b06f102762a2882e80df0b0411e8b7c80c710a42458b4c80a305040a2837080632b340d4858302b205bc03740258cca34ac333400b926e30e4005827d00a218b42ed80250062018c44580bd013a211c45881991082242417081a309aa172a04ec0510bb60adc04e825106360c4c09b82df0362068c402889f116609ac41240bd856218b4031888b0062009400580510bb602d404e82d50362201444f88b3104a02f4135c3270842045a0d8c2e1034609e43db8a45052620bc54f8808816b0a4c420409d82de176c2cc8649013a0b840d1829308f634fc417409d80a222cc42180bd064e153423d8ca680c700c4012800b0bb61e1411e894d00c61dfa036c5410eda096c0a0406382de0a4c41788411012108400d4031929a176c3bf8a990b960094005805105261a2c41b8843105e12e419c83530b0e05bc40482d51a7900961cd800b04fa01440a1863f054a0094466831b129a00c41e28b750146127c3c282cd08ca24b42568193170900c61cd863f004a23340a1806d001609f40188a990155002e2ed800b073630e4574863f0a5e0a9401288cd05be068c031800b073630e40a18ae90c7e0094466806d00a20f14051849f08ca2a642684063846a218c4148063153221aa036c04f023600c2012c14302aa17fc1d080a28017172c028862d0bb6027405a888b187201b443b85d710c620a4327853515d2104c223843b0efe21ac19383cd09720ce41a98abf17720ffc005874b04d60092036cc3900a218b403681d9129a2a6405e8843105e0ac441b874d0d1621041a9816f0aa502d604e8051187208f41a082cd016a21dc43181b110e90d060ec8cf30ed902761a0809d0806104416685fb0c71100e20180bd0682027411e8c390ac202d61768a11014a055418c80b50c75158643185bf10e9150618a81d10ed9100e0288c390ac202f420188b289ab106c4c14341868202f64a680bc86830d042a0840309aa06642b58a9910d60c9c0ec81af05b2024c40c456180a22a6447544d5868210841308023056e11ec32485ed15321fb418344038a82018a1a0c26118720144431816b1532229c0ec834105620b640cd8812868322cc45882b7002508be016886a83332a64474418d8a6e359c19c89f30a3e05ec2b9832080c705ac1a9405180a2066461c805100c606342d840518bb21a0c11782fd02aa100c4f18063068220bc2b180510b950d06341822f05fa05541a084038ac2364a1a0c9e300c60a4c43141998bee18e2031c34715320d04031819f02d615340cc8595129a02f41a9897110d50d4e0d487690e3a1d8454183270672100c20b83cd157e0e6c1a984d51645165654c829300c507de0ce81ba80c724dc1a3834103321a2c41b894d00c602f4128816f0f9a06a2031c837068e0d040cc868b129a16c405e8595082e18ec1cd806310820b640fb847d1011045e04981168b6324842d840638bb619bc3088293187220bc4168837045e191416f85db00c6068a322c1990c8a0d02308c611126e25c44218c390b9622cc0b5894d153202f44758d1908f60f345914611926e06d4414816b0cae11ec61c85cb10c614dc0d4842116461da430886a3195e2a7c326465785620b0c029464d994a014a058c2c3056e207c058809c8c671f6401687d08c53016441e408d87a202341f145ed975e1ce45e640638c4e018a2dbc32d0a7116b6224837483ef0f3419381f683a70c9c5ab41a183a600220bbc1770341078e0f18d8c88b3078c22c407f83c601fa2d5ca010341087e10f81a083c307840d041d583aa06822d4c865034101be03781a08b4b078c35340b18162068211ec23d0341036e06d81a0829305240d041b7836e068208ac115034105760ae81a0800f001c0d045a18bda06822cfc7f7034115ae49781a0837306e40d0425983c6096229ec6b70341149669781a083af075c0d0451d95da0682277c629034113963da81a0881f103c0d044d98cda0682221c74503410c5e18b81a0848309040d04437961a0682215c9cb03410bfe17f81a0880f290c0d0440183c6270a01fc03f034107360e681a0847f08fc0d0404983c601220fac1f503410f862d081a08727078c2d6437b83c616aa0e9c1d303410b6e16d81a0849309240d0404783c6011a12ec1e304b907fe0ff81a083f707ec0d041fd83fa0682021c04303410d662d481a083f307e40d042018402068216ec1e305b90c2e2cf81a085af16940d041f383e606820bac1750341093612681a0849f093c0d042d585aa068215ec64308f6016441e85bf0b3222b432b8d9709b908de2b5863c844f10d4261421d85b232d452f8d9e80b300b402c8870841f1fd40d0405980b20a5447f4063867210541e6847b064e14d41f087390e7e291454189450e3624fc3db8abf00c60d4c566872f06f6083a0fbc3e10d7e1ce202cc62d036a0164108881e822f121c1f48743127207dc04c4059836a18b402c82cb11160b64480864905aa0684158806d10e2097c4df88ad022e0e6c23d859902de0c9c588865c822f1924011863f0b3214bc282816f064e149c0d783dd195d016610e86b30616240c09b80230c5a01646128c7b137e222c12487c11352))) (q (q (ReplayFast.packedGroup 6 0x7463e8553059a1674461836d071a10d41ed83bf1176055430285c700ba01243d243db80de0f6c4ef82950de6360414c8863084a09ba1edc0a9196d0e3602b806500de00741ed8c7d059a154c016829900ca01bc2ce88c3106a20ac41b809304c20e321edcc7d0aa60b34032806f0b3a230c0ab829510d221ac0498d81071b106413741ad82860c6a032c43305b233ea00ec0570b3a230c00588db0126019400e80f3107e21cc12b814b04be22bc0a1830f11160c6c15a81ad0aa500762ce88c30016236c049801d00ee05ac375888b01321bbc37a893f14660f6c28b406580ae16740328411111508761df84d70719052e12b85c880cb0ad402b859d1186050c2b880650aa6094418d406584c2002c46d80930ffa226c0b7827b17321bbc37b86f5115e1a8c49f83bf0efa115428b846b0f7e0cac196808d07c620fc3918691079a070c0a588e702f60cd202bc00b00ae1f7c294843f0c2e129426c82b1059a01bc445816f04c2050c3be870d115e0f9c03288da8327162c289411d87ca22fa02bc05706ea10fc1dc801d02861c34262843509a2238408e828b02af067c59a405786ea10fc6bd84a500de185c16684d90772015c415816f04c2055c59a877d07ce20d4049821c82af10fc0a1870c80af007412b86090c0a14340c9838b00ae0eda00ec15709d2168c3f584f7003a130434244f789d2168c0ab856889d3055c30f8662848b14d46af41578b8a1a042ce88c30b8a206c005848109ee29e430288b5048a017403a815707d60eec00f84e9140a0d7a27bc59d092e198a26ec629108220d400c882e89ab20fc259c00b0c510ede0aa88cc874311ec32f40f7883a03da1b0c16f00460d84314854315590d8600d88410126037c13782bd84c2097c47c8829059a076200dc16f003509be15f816f004609ec0e986f70de21a8c3d0826f005a0af45348635106e14cc2b742bd805a112c3be850708d6350441b426f84f61bdc35183d90c5a09bc29982bd0efa0cd42358d410f650af653489b106460a5459a827386c221aa137c27b0de21e840118634843b00b40ec882f056215245cc41d382de0afc10e882f0a920a545cc882904c2074c25a421d857e05bc016829510c615245cc86131b02362c1878874839f264409a40b18c5a002c108806f043a2404058863f0a5e04dc127807500fa073c15e82c1018e127c044846b04dd02c621d80b10735087609b800b00b218a416c8a99043a0c5418d88e5042e0f3412e807d04e6105431d844f115a340c1d04273873610cc24f422d92720262103c3670dbd00c62da86210c5a081c3e187c70f8a24cc4e28735198200c41e6841514d21c9c037826105b6222c333863108d6316c13983e280632a640d1855310d6246441b89bf0a3a092445380310635081e2da8bf1040e2a643f642078b6a188433a82df0ce612f42658bf10c5a081c2c2858f0c6216444458261175612cc0b584d50ec2267c4a28baf0f1631241168c31076d135625e85b50a62188428b81a9063a0edc1168653186512ce54c851d106d081e2da86210ce612f433a8bf109662d7c10344b38a6218843b0899f128a1e2c624820d18be28dc19d83b30ba5081e2da8531159a330462d8d550a2205cc0b184b30f0e081a259c5310c422514624853906761b14630871086ab00bc0db800883cb178c3cb40dd83ca12f42f0407184c2193c25c816f0566066c037813705b232d418d83150b4a0b7c10b867700ba0d54038846b01b9053e599806e824b12e420a85b514d2053c0938739148a04944bc875b17e2296423a82e70f2902c600588e500260b0405844ad852621d2156c7e505590de612485530635042e085806880ef12b4483807706f1025e04b806e80ef01dc1498843095a241c00589030966242431c85d90c76177454c855b0a5e104c1d688eb0b7a0c9c63a44b3896601dc1498843095a241c0058903137e006445944b3895a176448342d585aa01ba256c29500ed116624687ee888f00bc200443d805e15942004429857e1164037407780ee210c0168876881310f403744038a62163464143a1864e305a1a0c8ef00dd01de6cd834110ee01bc2d480771212217400589030c7618e44a68aaf073614bc46f88b308f60eb425940778016240c16c80770d9a199c2198cf1155e22ca1a0c29910ee241c0058903068224242a3816b0b1a0dc41bcc94d11bd0dc61618487012609ba1b4c41b06d10d06483894d11be024c0b5800b12062a6455781a311d634e445942ff8846024c5c142ef862e0b2417f80fa827b04f4037405180a21022152c54911910a6e30d85990a6627dc4544285875a109c1ab42798c322eaa11bc6190c8616bc2aa867505be0a12037c237101201bc27b8820846f01bc14c88208347154c21c80fb05ea08fc189406f8016068c2b6806f104618e426e8813129a205c193852f0c76104c0d188090016207c54c839b10320f3435d8553182d01be4a6881700de002c40f858d0346202411b805b0bb22b9423d8c52846f253440b800b103e204c00c85d883632f0434b41a38ab6002c40f829b101e068c0f481b1112e204c005881f0b220e5c40b8acd0ec22514559853e83d3092439241b18016207c0d188971026151414d880f104a0bcc31e823710a60e5c0f482191032205c39285910f9d068e005881f0536203c0d181471045) (ReplayFast.packedGroup 6 0x302c1f0814e8b4f11ac5a641fd89021582022c04503f9161e2cf85868b470e342b04469982611a42a288ae84b7096c18c4595929a23722c3c3ed0aa915ee17c855484cb0be418c40d581aa03ea0dcc2650371123e209898e872716d43ac438f87f209966b1810084970074005890503eb00b427b4149823e05220cec0490146181423284d10a7d064665983b680ff233406f8141078a01fa08cc38d04c903be1c680768093092c2f985f50af217c42d7811901de0e3c235801d00160af446682b105be08940c8819d07da0e2c2478393115e15ec167804903e915ee00587fd113600744828225028617cc0a0805d023e028c20983e71116236c260c327022d0e4e01184f70982286c5b7438b8b4614a20cec225071607dc014859e83230a34017819d0321092e0778595023200742bd824b09ee161c1c945a3852a2d4a125c759060a002c077801d071e15ec12b88cd0b0611ac4828529115e122c24788db0126168c32189b30f6e291412588e7086a2d1a2d1c2bd003a0bcc2cf80df078a07d4167459f85fa0bec02e459d920a22bc3bd8767190d16562b283bf1325161e14a880689ef0a5443a4393852a000c43442f594a618d20cac57b0725046601680ef871e00740778143032a210459a81d9000620d4245840907ce2e94039830b0afa23341db80df0bfa0abc08c80a2832b0a64077407383b2050c00e82f9046a0bdc1e280a308ca134403980f513360f9c0a182f9046a0bdc1e280a309a212745538a89060a06543a841218c321b6a077c00b107e0a4c0a1800b003a24142c1846b10e6076415880ef05f208d417a8643078a048427b80a3115e0f9c46d865d0f6e267c5f64121803a002c48280ef05f2190c17b81d9056211ac232846d09a226440d240ef83b20ac40a1801d001624141c7846b119a0edc128825b0bfa029407784810c8626442ac40ef814604841f380ef08ce266a159c2f90ac1091e159888a808f091c023457385c2193c37786f50dfe24fc33d8d790326032c06686d68ae31a345ec456f84ae0d4a2b6c25f04ae007400588db05ae0ec416c83528abf097c13d82b300d90ec60b78093153a0afc5054353826e0c6a036c88b059a01b2122c4d71b2503fe01f80fe8477135c3004201860215520dcc09708120fca085c5b50f621ee44a289790e6e1cf45c5810b165106c611d8b4c831f128c33341498236102a050c15902de06e40a4818f0abd027e20b8353067212941a58245013e02840c183b10361010e0218200825b130c03d812d00b915ae2d78076827704ec24784c48ad30c2c0f045638a921552280c5410c090b762a4805c81f3008c28040df81be0b72024c0df0091011606f804480df03e403740ff81fe01ba07ec0fd00dd0b6e16d806e825b04b4037413b827601ba219c43300dd1106220806e891f123c037412b825601ba01fc03f00dd03b6076806e81eb03d40374139827201ba09bc13700dd128e251806e85970b2c03742d985b201ba020c04100dd010e021806e81b3036403740ef81de01ba06bc0d700dd0c263378308871719bc1c544d18cde134203bc68100ed158634280768aab1a0c03b45518d0e01da240c48100ed14ee29d80768a9f174403b4303860601da17ec2fd00ed0bee17d80768a9b154403b42f385e601da17cc2f900ed15262e680768a83171403b43ed87da01da29fc67f00ed0c06180807689eb177c27a418d8c1a06320bec62102f914e63108746854f191c153428f8ca20a3a1a9c53506a500160b7800488bb00ac4de436d8c4e117210fc36d043d14ae005856c81ef187407b43358c820cd2142c54f050914262a286ae8a0f151c40844f7889619e2274c6210e0512de1e784b68983190c33a44a5882e215224ec44b0a0d124e2258660890b0b242cf447780162f1a236c00b0b4d11a602c8d1488bf002c3ef42878a960a1a105c20b12911166457800b115911563fe800b0ff1113622f8076887f226c0058898884b0244045879682cb024c079816500ee10943ed801d11ce34e447f442585f2024c07981651116026437b86a3120a121c125885311cd0fd622583bf02861eba1f1c07702a6289a1edc0230c9209845d743b9980619621c6c44d00ed0d8e1fa8758857b095c0d6400d88da00320ccca69153e04c206dc0db13550406080806e817b02f40cc404f809e0f040158363018a0cfc05542879a06002c2a688ae84df124c037422789761e5a10ec29505321322103c48b0b59072614e829f0392033410341bb893a089a028c4850b2e1972023c5550c05007600e848d143e011c21a801d091a1df400581bb09b201bc10e88e7115e236c0b7809313721d0c0288939050d08760378047082606ec00e848d09b2014414a8299043a00b46c081d310d108760378835057a074a028c2cd00a1074e049826e808f002c00e848d09b206ec0a1877d08b2130c23b815506d6127c1e28469008e01bc10e805d119a0bd40378295053221a437981d2843b239c45788db02de024c4dc8743063624e41668286808f0b6402380fe83770074246877d07ce219a0c8c50d077e064401786070a5606ea032c1c3038a1e5a02bc885086a1f4a00ec00b003a14bc02b87df00ca095c0a58609115e0ee429485350a1101960058057003a20fc29b854d115e0874294843f0ef9015e3ac8533003b050c02b806500de)) (q (ReplayFast.packedGroup 6 0x1f40a180590b9102ae14a86d302990166020807d05f60bf4055814701da0b64042814306f2007402c811903ba0e3421a805701de2284044813b06e904660a1802d0ba606fc14a88690696218a055c14701da0b64042814306f2176401680ab11b60f9c1f285c4815705bc2ec801d00b2024c04c814d0dea24fc27688af023602ac08440ed8b5a167c099407d8082051415984810af6050c132821900ba01f40b28119008206542d180ed05b2154c00e82990c5220d441b859108320d8208cc041028a03b416682d90aa60acc240857b0286099410c805d00fa04640b2c3e707ca127a08cc01d0bb223fc2bd808511b6046404981650a05051659a8144832b0be459a82f9028b176438740ed81da04ce099855481db0be42cf81450636093c0768b350e1d03b6020801d0cce03b41f541658ef204ee0a6853a825b11fc527411991b6059445740ed8cca302c2bc837a80f71044605837a808303b42e5804109ee17644824041808203b40fe88cc808304b4020859f05e603b406f85ac808301042cf814501da0bf43e082f9023201ec1e282a9098a1504103825280f701042cf814505f2046407680590a86163409d85ad056210d403d80a308d60e9432f87b90e6e085209dc14505020652096c0410b3e051407682fd0f820bec17c82f3023204b402c83c50552131409d854108820dd2096c2010b5a10d402b80f5025908562b585e68083167c07682f30b5a010406f8214850305141404215808203b429f844d071a085408c4253828a065210ac59f0b5a0ac40a282f905e6094c10a805885030f9c5cd421596b60214324821514fd094e17e859f078a094a0cac20f13bd01062cf80ed0b5a0bf43e0853f071a051417c82f30232080402c83c50c0a0b543e08b3900820652100c5ad05aa2d6c0a285d317360f9c14a821d10d2183c42f41bf852a08ba099c315062604cc0df4119823208042b0411985e6222c2cf814501da0bf43e0819f04020a0407981ad0926046447382af17360f9c46d8301115e0f340cf83910c560ac4179888b04ce192416a859902de149c2d88bf300b1046607682010502167c24988af05fa1f040d682b100520bcc445864905f610d402b858700f60164684846b01ea19743db899f1a8a26ac46d8a150232037c1a2840685030acc2b0859f073205141cd8b9a84031204076820101da12041b883490b3211341c682f30b3e222c15d8649055e05143e0819f0ba62e6c1f3839b0936236c1c888e7115e2ce41e683270502175c243804107760e2a1b8c2f909ae22521a4c481040212043e0872511160e342cf81450b5a0b5415783018ba62e6c1f3839b11b6226c3fe84c1115d0abe0a2821588262e6a100c143112903b60768d0d042a166415780ed02860c0441482f9062a0c64158822904020d042538023106a20ac0018649069218a41db85bd090217e426243498a8629fc56184130d11085615783011052050c10a43318a9215ea180c29901d902ae240838d01550abe13e8b3501d9084e224870c82270f0428140ed8426044c076833110e608060a182f906320c5411d80df0b4a08042778a468513122c29442138226050c1098873042b103c13242138662044e1cb80ed0bb2241446d883f02d6055447f82130b32006c1b88413050e14dc0894213828623fc128829304ca21ca0c8c21102ab05ac2a3858d06e103b61a082af0b8e1764482887305f2236c41f813d04ca0644076844b05160a24052821502aa0e7c02e8349003e11720c8c4a711160be42cc8023115e0a1c1938213190a23fc3b085bd0322251418042138c9209842cc82c10046084c3b0876b133e24e43db8b3f0e421972157c2af0661044e1f68112855f171c05a82af0b320b04005825f02de008c02d84a70b02222c28986490ec21dac4cf86c512721edc1498b3f0cba0f7441a42af8016129c425888b19860abc32482c1001605bc149862917e60e8a207c5cd081d03b61c6843101d90abe1498834823717642ee8077055e04cc08d45dd8ac2155424082ae8baf2f7432e45d3815604222c3c145106115a62a1858d05e9129604b88ce869705bc47a4281894a0a041a5411b823604222b1c3ed0b410f861f08ba4860316bc4af83ec855f112c2a6853b110a01743bc88ec84b30a1c5838458840308041808259055d094e2b4825306e9110e04b83e708860fca04ec287013a18a2181c2f30e0e258402e83030ac5091612285868ba30ff417683b680ff0f9c03f45cb89ae172a2e6c4810565135e17c8ae1110908ee0ec83b701be02945084113877e135c11d8049022503b633080ec8b970be42e4c31903fb07f43e045b184ae14342d844a7827a0bcc165831488871c3419941a185aa04aa080c03f020201bc06c84a70342110a2e3c2d5026e0c6c18a82fd081d06e620483e7012e06e2021c35900851716261838d09022e6c3e0859f063112364fc867084bb17ac2d7857a842f103c18d41dd891a050c0dd40ed8b3e158203ac00b026e1db418a821704ba01d405f80ed03ba0022277c44d056508fe27786f9047d0a4617e859f02aa0a420cec19d093d16f62a88481076d0aa626280490c09035e15480d700b916c61f68607078a161a095c4ef025604e4207880a847f0c4c18a823f110916b60a28c228b5309542cf43eb80ee0fac31d425984b20a220a7c6650cce) (ReplayFast.packedGroup 6 0x17c01481bd0a5e14342b284590232160c2c4859702761b2437787610bc603a404480c71382104c217809b11ce0ce439986fd03021f8a074c27b02b2058c0d98373095603a401981fa8277192437f89450b9e0a7c14e80cb019a03240e3875507ae060c4f941198c920b0c011865d054e1ec43db86ff133e0a7c14e85110a26032c06483251782071a050c025014208f444540a1812601dc161804109061954012864904c207dc314858d07421e4c3d887b702c625141ed899f014220fc3e882010a621cac2db8510814307dc3148249012616343c98159005a006408c82c307421edc4cf87bd0d4a1ec41ed89450df6192456f813102c605cc130802309060314091812f183602841b7813b115e1f8431f83a306e61a646a8413b937e09543fe86990e55028629785310141031618c82df0b3e00a40d9813b018907de2ed800b04a2019426a843f08aa03cc13588af005e15941bb824503e607dc2a48602837b06540de81f30ac5097601f82ce84ab13ec367409f89ca0f8c07d407784ba01dc04f825484bb01dc04f825b929a241204fc02502ed01de0128041048601dc46e809f0532027c10bc1f51081027e0498905043608f4445809f108205ac04c86f70d462a7c55788b0813f0ad4130847d012622744008249005a26fc4588545153e1ac45cc87430e7e00840ac817302c61a9449f81bd036614142558acd0b06163c2c281fb06e600cc0744077804a01dc0d1825b166901de3ac8077052601dc0cf8025034614ac4394077804a154c12d883f04ca199404f80ef0cce119403b85610a9a0bf407d821684b70de428e813f0b3d09560fa8d0c848b0fb4128824484a70b541248352848700942e3414f85aa053a10dc9050016240210cc4fb119e03ec12180d481af095406b4215906a00b44344211801608443bf41df8caa077a087c02f09f6268c467810f0f820352100c00b0082253402d84dc83bf077c3334025804a1d620e8c29700a50516332866704de117a032c2910626074418a4025842a0104032802504020a6430d85330c5208644178841084e05bc2cc82c102890866016861b0a660864213821b052a077443a421b884e00b42b782cb052a217c14d887484330a540b2402580ca01041008065053201943148295004a096c4144025808208540328629043208740768295005a21a435580250b062ad44224025805a18a41878d8100820854032853304320874076829510d20afc0b785130ed624e413d80890d5600b4012821b05fa167c18680290f31086e4b0870705ba155210cc62905b208640ec8b3480cb019429b819f042a010404f81b7115e1644660823105260eb44cf88730f1609720dbc8ff0526096c43940ed82de11f41d8861501d9027e0058cca80cb0854020806519821da44cf86a30f6e027c51181b71162241454f8594836f01942ed8215036e019404f8cc1133e1da438e8761004600b40a380851b0205342bb80890126022c10d82a90721086e29889451ace08540208253129a18ec452841308760a0c10d42538a6225146b388db042a22bc298804104a6263c21788e705070ce41b4836d02c21e42129c48f11b5027e660899f0f6e16442ed821500820a0c150802d013e06ae1c8886310ea253400c8868813f04dc660899f0f161edc2c8809f0356253445288dd0a120fbc114888b05e60c620d5ccc1133e1e2c4578905035608a428440a7915e1424482409f84be04dc298802319821d844a28d67133e1edc3b4871d0b2205bc12988b1120a22741d683270842027c1ab88e9004210ec06380c50112029c4ee87c105620d4a141c219036f332c41f4065842a010422c843f08aa135425986290722095c0d582bf00ca24142cc8c870906267c3db865d0c920c0c44540658082097c12b81ab0762236c0b7830f0d5602140328cdd0b062ad468f40658082097c12b81ab0762236c15f853502de08543b0876b0dfe251449c855f0112024404581b7082610bc473833913e60db4043816104fe1e5c0328a54836f095c02085c110ce117c0db41ab84320d4c48282cb0b32321c0d5888a842b0854020828304020854157829905050abe10a82830c52096c59a4283855e09941188293050615ec2d78b50855f13541498059155e23fc12dc33105f203ec12d8b1900b90aa64a68868854320fc420894d04a620d2141caaf10e50996557883e8277026c09d42158082067c132862904020852140c02d0ebd08560cf82650c52010401689bf10e60854017816f057e330412f876b133e24e43db827b14460224049890511b6268c46785c10fe203ec2cf887f0a9e1552132c02f005a095c2b281f7142a15242858602842b00bc016819f026e085431482010432067c016802f026e085431489bf120a16440b78cc10582267c20187b70112094c46788da84a70b041d04219826e0b6418a85a906a5085612b8565032a0c62103c039074e0e020f5c1eb01c60a82100c59102de07f600781be83bb1664162848305e906fe299861b155906de33184a110fe0f242804195947207da0b2c02d10c5051631a860b14f904ee0bc8282826706dc4d5411b82b204660cf839115c6218a077c35907c103b62108b2280fb0b6c332866704de297a02cc873001621c2020c07d00820074016814300b20f9c46183e5093e0e1c2618481071a174c5cd83ca80b3)))) (q (q (q (ReplayFast.packedGroup 6 0x27c43db8977054a05bc14a87b10baa166409b821d00a60854252877280a7003c01286430c3211ec4a8818904e21d02015c00105320004314802b052a00a2015c137005a210416c84ae805321d416c8052800300a401e88ff00520004032802b0caa28b401cc1d904760bb406f402b80da23fc2cc82bf02de009441d84830f6e267c149805900ee00e456d85590a3214bc143802b07860c8c4d1836480730094036883b0f7a24e4149805900ee236c3db899f0dca1ec424186430b320afc0b7802308aa10fc5cb80890122022c0508979004a12e45f88cf50072069c0af84bb0ae100e64bc81e703da15d401c80e3069a0f4c2314077804a0afc009813480db067c47f80250c86166415f8455087e264404f846b0906121c44588db052601643be814307ce1742032c06d0052000401286430722097c03288db11fe135412b865500ee0094321806511b6166415f816f0046115441d84830f621ef43db87bb12f224e44cf875d172e0224045821908b2258c1dc8519069e0d444bf804d08ae13ac25c8123024e239c1eb8697085e080c3e9406d805200041c884d511fe0094321825f00ca236c12b865500da01de03f82bc80db009412b8655057e05bc24189630b3a14bc22340658b32024c4d98953172d000603281b500ca086c014816f0046115421f802511fe236c03a801d0eb20b34445864f04c201b429b829300b201dc22c83051496336c47384b90672021c1ff83d3013e162c0518001038605ec35a818c8147109407c409f82de2d7c04f822d0ed501de29b802511b605bc4d1807701320224048809f0b36162c3d685170ec2056c5198321014302ec473409f8116024413080250c9e0afc0b78b5f0ec21dac37f815b0dca07ac348803503820f1c172869680ef14dc0b786f5127e145c1918d7707e101b610d806500ea0b3444588db004a0e4417088ff09aa095c130864f0eb2007401482bf02de008c22a843f087a116429a85730abe0224048806d0b36162c15c8701133e1c9c28b832307ee10bc473833902c20c82036c0250c9e0a3c66e8761133e1bfc14f82b901ca0c941034065843600a41ec82110052115421f88ff003a1d64032806d0a6e024c0b78025013206bc37786f506560cb40ad8a3317c224fc1e8822680cb23fc00e80290eb203b445784d50aca010612b8446805301940da8065008200a4160802513e20a4c02c87b7133e32e403b8d8708b101de46d8097026e268c1c44065808200a403280770bb1020e149805880ef0b04012864308f616fc4c8805b08b1019602082c1004a190c2cc802911fe0a4c02c8077027a019425782cb1116020c22c8287064e32143b0876b133e24e43db8b3f0cba0f745194083827a12bc012877d08960cd41df83f501ea030405180a509a1019601288ff00520104149805900ee04f416086430b3219544c8846b095e1df4165845911160984032407785820094321801308f6073a020c21b05b2010403a818f0efd01d647f847711b50106020807500b2086c16c816f004a04dc18a831b016208d2020c041043501d6149802880bf1dfc46d405195320ab403a404185b2051447f4029896618a4014813d0082236c2048395088501060128029027a18a4020821b0582190c2cc84b30722097c26a825701e6115421f831b06320b2c16f888b00be01dc3b0876b133e1bfc49c87b7149a35e45cb80510cba0714047809508e61e5a03bc13d0ce21164193859902de1462032c32702de008c012859d0a6a149c1ee81ae80bf04f412b831b011203d45cb877d0dee1bd422c86a3127e321c4dc88e7077610d40dd870d071500a6020821b0582009432184b30722097c31484d504ae05bc01189f10f621ef43db81370dfe25e449c899f172e017c46d84a508b2321c286806511160b2c46a814100521002032c2e10e7613e426982e3053e34d40e284bf0106034c363878280bf0094321859908f60f7a020c62905b20512012c025053200940b580770082090c24182c300be151c2c68c5480bf090c0db803d929a0842012c243007a01dc012804109060b0c032805f0c510196011800f0ad1017e1618023090608f40428649118a017c299800f183d017e122821c807b090c0508077004a010401e805f107e253441a405f804a017c44582f30592027a02fc0770586008c13080770c92009412480410906163432f87bb0eba1ee439b87b10dfe01944a689bf0fd222942a283ad00be2baa032c0770c92009412480410906163432f87bb0eba1ee439b87b7133e1ec44a286ff0df619543fe839100ca02b445780a7075a017e10485e70b5e017c18c85510246328202fc2df0b3e0a7c02f80c90dcd02b6124802f134602b4091813f01f6167c06284fb01a9031663c8159036605e411185230a42154419b84f5194102b61248ccd0189019601282490bb614c42348ccd04a900f6259862909aa10fc22a839101e6236c1288065047a222c0638123027e03ec097830d0a92154425880e90a5e14342b2830508b200f42c1860507920e141b58383098e10bc20680ad07e500f632482c30046120c32e87b10f7a1edc3dd85cf0d4a267c3ae85e30a22144c192816304ee039c01e80cb019a0ebc34986bd0836138a074c6030c0e33bc0f985ab0791031e11e888b0c92097c032825111b6115421f82c30046120c18c82df0b3e) (ReplayFast.packedGroup 6 0x25427c8d79053e34d43614071804a009c00083ad186e222c01185db0ab618ec41a843b00e220da030c0270006224441780610ab5014e2ed85310ab60272013c0270002000c2ed8469009713c40124027804a009c482808100a60f94025819f0ffa226c00180010b22050c1f3850f0986219c166888b013e0a4c43983fd034a1342040c0010b22000c45783ad0bb611a402582311229012e013890500060004012883f0722012c0b783e504be0f6421485db02860f9c0a3849f0986222c258808104f6022447840818dde25e4267405387b20b640ef404b80060004013890507b2176c234859102de10a402585130722097c0128625115e176c23487fd11361d843b58769133e25e449c875d0f1609ec0448053083611c2029c16911cd012e013890509460b640018137012e0e3a013c0270002000c45788db004a190c020c16f05822fca013c759004e000c45788db0002164456680250ec225142da87a310e62acc4738c4702f22a22013c9050002009446d8591000622bc5668761128a311c1c88181107e25e437f86210b6a1ff444d825f028e222c123864f029a0b84519829f04d2024c04a867d079e041c3614003804e2a9401380250002020401381db004e016c0138003004a188400085310b6a0d1c6608c371a621d843b483b3075208ac4a289790d46359c6248d49099601b419d8a69006f26fc41a4035804a188400085310b6a33043b089451ace3524030402780060d1c0008591004a022c32182c515721ef43db87b90dca267c39b803507b2009c0b382310a8e22340af850719fa079c25d851506fe16e401b86e0804f00d41ec808b00060b141a3805300820094321800115721edc4cf85910b6a14c464e897b175a14440b88233004d0106045883f072200d41ec80250c86000400182c515721ef449c825f118e043a01ac08b004a190c0008003058a2ae43dc87370f6e267c3de86e50f621ff444d83470b22236c02081670462151c4468be9006a05b40af850703ce0dfc0c985b903961b7436f86910e62012c1b380cf020a0ed2029c39101160094321800100060b1455c87fd1136014c3ac408b804a022c0b380010b2208c46638cd68117010441f89050002022c38c888b01371d640a6808901e1022e44d87fd07221d64030c025000230dc6988cc107660ea41158761128a25e4623827f0ec5010641f80030082050c2464041907e000400182bf0722097c0b788db012609ec37a893f198213ec0cd803b8082239a001c0250002000c321809b00760bc40b782c1193a1d9201dc0250002022c46d8025013604f400080030c8616440b782c115721ef43db87b912721b944cf8737014208c42a3816d02be12ec3f98507111a1b8c0f3837f0b72018401d81cb0db21ab2050c83f0722097c46386708137000401287fb0136000c00080250c8605bc1608c9d137e019204dc001004a022c0008003004a190c2c888db0d961edc4cf809b0a8e2fba04dc02500021644001864311b61b2c3fe889b0722335c029c0250c4a1ee439b87b7133e1ec44bc89450002190c2c885b50a6231e45c5873d0bd2179c26580dc8007000c0ed8003120a014c16c8293088a21ca029c905000610cc16c813d107e044c3ea81088007014c012809b004600041a3855d186e16d42988d310006330204dc053004a0004045c7fb107e021e09b84a481032e5402d407f8ab620d2029c00100a60d1c03380770eb1019e2a3853100cb016c41f4053868e067c012806500ee13ec020816f0046000402d8137005e241446d839111ce345c16c825f00a601fc033827a80ff009425c816f004600042c88089017e026c096407782de008c01280010b2230dc2da8c5b1a62000e1d983a90ec208a4115894512f231246b38d49099601b419d8bf10c9e222c165800280db1c4438a870b0d36192c25e8b8a80cb0004297853100820004298852f033e05bc0118025068e1644016805b026e00bc48288db0722239c16c825f0972014c0328067848e04dc51d80d70801019620a802304f6022405f809b0fca293c07e806f0e9e2a0c23580330dca1d5c27085e503d9014e20a84b911361bbc37b8a830eba22f423a8337067a16bc08189aa80830cfc1fd89951a3500e624483250a36197200dc77d0092052a001c31b062604e40a0400180060afc00d8001004a010432a86430baa27c403287b10c5225e414a803910520af412b850d01be08dc46688e30c0d010600d8001053218a400e82168037000401280030c3205bc15f80530b32190c2ea848300ca23143148295001e18cc00d81dd0a5e019c10e8041044220a2033c64310761eec3ae84830f6225e40268a8318ba12e45a480670f921a5c17584050d8202043c940538006000414c86290eb2009430c800f017218d43d089c50f5624e414a829902de279c1918053005a21040ec82cd010a098404c81d301120854604821d060a13fc22d405382de009430c800f017218d43d089c513ce0c7419181bf0b36064c3d4875d0f5624e43cf86ff05320a5431984f7166a0c3c12b80851b02193c04c81d301120244045821505721e6c16f83f918ae0c62015c313063604e411a4003804a0004015864300ca18a402980250c86019416089f1052a1edc4bb861900060d0410a400380061df45a7821c80cb0b046b04053800200ac01286190582)) (q (ReplayFast.packedGroup 6 0xf641fd803a80630c2c018403b806e1ec42d38b6e806f1bfc4bc86c509f20a7c33b80cb019a0cba018c52d0b410076314801d04962102014c0290c520004128800308f600542118025048202f407d874d02422cd429980a9032e2732014c003002a18a4000825108f6108c01286430c32083c05e88c502420874297853301a9000e3148001000623742a98498802f09442a982d70061000e00a8003108200040d18a088007005401286190002005c00182a50f4224cc54f82d5025600a2001c017000226a43148001005a21d40018862802f0a5400ac025002e1954321801509aa20fc41687d1106a176c2c6847b0d9613743d887b70f721eec033805b12f229144cf87370eba28dc2da872d16522e2c63c85e909b629ec5e08bb4802b005c01b84b3002a21342c680250c8611ec00c86cb0f621edc3dd8979148a1d7401d81990b8500ee0008249004a0b5416981310b85005600b80370966163401280010492190c32a8531002a1fa410a810b1076295c16a8137192613940a0803f020210dc05b40158a621634016800104920094321847b00321b2c61587b7002a267c085811b18f100de00b88db0eb20e4412f847b0ffa226c0128643004600ec3148037017a108419389d516de25bc5f585890b2e1edc1e8899f0fce06a201dc0250c8600042c6853102161b2a01bc8af00020924314828d1a860dda00bc0010046009400b883f108220d411e81a31532222c6c08829106e193c1e682d0802f005c3ac403397b600943278001054611e428b81730f2d009e0c58406802f009c012801711b611442594017804e0d1c29a8025005a00cc0118327006e12cc1d685b50c5e1c5c2c1858f0b0a005c18f803b0356010423e8a9f0e7229144a2875b0e7a07bc57f84e08083000412482d5026e0c4416f80411116050401f84370f19010619380230a6a00942da83ad0e2e0c7c00b862f0b0a163c327818709a606043e18933138a09b425b81e4807700042bf4037804e0c9c29a800104920d1c1c88905006e18a41a18253012611f454f86b10e7e008449f8966806f00042a982490ada00c626c830f043e094c28e8379027e04440224027804a00040138037107e210441a882f0062016a01bc03b006e01042ad88ae8083000401d8037049200bc27d805b026500ee46d89bf114900de0008025004e00dc45788b1006300c411e8d20806f009401680010492009c0178037089e265444d87fd072224141e684b9024a097c2a98539026e193c188888b032a05041ad825c806f26fc012804108fa00040498249004e176c019889b0ffa0e4409288e7009e05640b9816301a205e4623876f0eea1dc4499875d0f8a2b4404681ef05d22ca2019c033068e108468c8a9911b500ce01a8033006e236a019c03508261054028803309f6016c01d40518c7620fa019c415006a0104049847d006500d64578a991a3100ce2098041006a00040138033009e26fc4734033805a000412485db004a056457180d1120a05e42558553188e07e40618777128a160c01986a50f0e28dc13a84df01d5013e01280410002009c2da80350046012c2c1804f0ace0e44482855300a2222c4fc81850b8201740a08153055619ac2338a4680a3026453684d2809f00bc0008249137a28543a8404b804a16d462d8cc70ec2267c4a289790f1631246a48d67040a132c51b833b07520ecc03640418002094a01ac001004e176c2978531006a09241aa8053115d00d6032809c804f12cc31484d5043611640798251000715942a98759005e065418940018eb2000400185d50049000601a80030532009c0208001004a000c30c816f073a0d1c10a814307ce013c016804b1081013e020802700020094001861902de0e7410a83e702860d1c43a804b87ca0df2020c0010bb6000c1b1816f0b22009430c8aab054900d60018299006a009c02084c90002012c00085db004a08541f3802d0286127442083e51186044c26181e3046a13442d28318809720a443a88690e32026c42f4041806a009c26480010b22000c020849d005a210441b8419088a0d8416c404187b220a443a804109f60f642258143009e042433884cd0fa901060008025000634c411481ad028e0b64055885e806b0004001859102de07f43ac402b84e620a2013c2950007009400187fb0001000e0138003004a00040158643006a0e5c0b782c1193a012c020807e8097156c4174035804e25340158001004a190c32a80030bb6137401a81650082085201ac001006a151402540358002164401282c114ae1ef449c825f172e190c0b786550046000c452859307bd00ae013894d00a2000c015807b116100ae01a802700060094000802b00c20eb461b855b106a13b44ec8a9e80c320bc45288630ab6024c03c814d111500ae0138025000200d400180530b2201dc16c83ad186e156c41a882909da267c3c585ef045200aa01ac03500a31764013403584be009c028803500c20ec403f406180061f840304051800200940138077075a30dc03d855b00a21f44038407b800200941d68c3714690146165802704fa00042ed84111226156c03d857d00a101de0008003004e014c41780770ab501c60138025000201841d68c3700e2156c4164071848e0184012888b05c2193c000825f0006009c029816f004601c446e84ed0ec22e6437f8979011e) (ReplayFast.packedGroup 6 0x400c82db003a00d40ac803b10be20a412481d700862d4c13780d9026e139407f814080770a540054035800e002c21180250c32150c31a87a112662e0c23c8bb3138a1eac49c801300022e2428b87230e520cb41318705058e09ea00ec00100320b6c13b801c80530a54319401d826e002c0128619000e108c2a186350f42271404480010a2e2cd414a832709ca218c42f8141007e17044e08d0f00dd006e14c800a8033004c43a80130002094c05a400b8026000400c800b0036240401e807c8037000400e81a3003a000400c801b0126001c1ec8013002a05ac177888b01321bbc37b86a3153e009400082ef1116193c4588bf900b5007600c801b0126001c1ec80150a8e05ac0118025003a222c6c0864f056a02640cd86ef0dee1bd44a28be10d4624fc0148bb7153e1d4c2098711067631243b280348053001c1ec801502d6151c00d8093003a222c04c86f5127e2e2401280230dde25e45d58d81056a1bfc27c86f70eba1a8c5f0864f08fa17b423c81ef0eaa0a4c3ec401d800208f200dc001034200040a7800707b2004c25680148033000400989050346001c1ec8a0d0029004e00e801b001618b40c8801d026e0a4c014802500360074000816b001618b4003847b062e222c15b8add00261ef449c8b0b0112006467c88e480330074000801b02d618b401283171116001c23d8add0f7a24e45858089056e004c3218019193a04c402d8917018100a600e801b02d6009431680070c8601643ec80190b1a151c431869d00b61dbc3c487c3146e05f45c5401b80360076012864307b2001c00a80290c3218da00dc007004a006c30c842315261e844a7883b0002068400380250c32108c321847b0a96307c158863703a1006e000801b05860adc09b84851115006e0b587fd1136001c23d80250c86004c183865b11ce04c43de8939052621cc69680a911162c2c0448093026e0302003c001003a006c00388dd0d42045408e400780360074000800711b6008c012877f00161fa432a8055007620d444b81e9114a2204649854504c20fbc3d887b90dfe25e439b82e309f201a42da855a80770074237801b8bb2001c00081430036241421c83790e1d006e00387fd11360094321803b072220fc079825f009e024c24382c300a2222c0298629003622bc19381170826105c47380470a6a1cac4ee83cf07a2058c0b980490b121c7a024cd4f1365011e0008007004a050c0248249008e0c62024c049037611b2023c50d008e05241844053804a0b84161825f0046163463784fd0f621ef437f897912721cec17188150089014600081430909013e003800100760106129883e8077001c000814302d628b418b888b0342024c0c881550132094446686f5046a0bdc49f83c504b2112c24e819c800f0a6400e8461000e000416a823f0076001c09e8001041e2cd201dc007027a000416a823f166a0de427b40078532001c00e8460800f0a640a1803b000200941618241000e083c114824f0c522cd44bd8558807700040208295007501060a1802d0872210201dc14310520de443a40378492095200ec341129a050c1f3801d0002010401b804f11fe0944109803b003a00044a68041006e013c04140398b2e00e2027c0250c860b0c0b58af480830a6400e403180020fc40d88d6303fd007600e8031129a20fc2a180250c32050c0008041108216343e88b35062e20ac15b826107de1ec43dc86ff12f21cdc27c8279072601a2022c09901960012020c55307ca3084077866880630074018802f0bb200040128087008200dc4d582c3004e101c0bc81f08083021c2ec8045004a190c01680010492176c1618ab9052a1ec4292894504aa35bc068403780822412018c01d0bb617642348001004a050c018802306f200dc684889b0ffa0e44482825f058631bc3d887b70dfe25e44cf804f11160b8439d8bab09fa205406580050a25013e012800102860de42ec89050c860b2427282df1a8d00de00e85db0bb211a401880450b1a0094321802d0046000412483d905860a5410e8ab914fe1f643d887b9083e1bfc4bc8737045e013c6c0808509f20b8c03485af0b6a00dc16f805100ae155c0e6878080a300b412483e70f02062c013842b015e102c24a805d039a155a01bc0250c860b0c55c87b114fe107c01b404f805a050c00080250592139416f8b2908590116000814306f207d2020c5530a1d00761f3801d09aa18a4000899904a2084c59a803b919a08d403981508063000416a813d037100760008629003a12cc1f381430426006c01d843f08aa0e4422c804100620a2402740418002094c11e808504ce006c01d824d02860c6416f82bd0562009401183e70426190c29a83050082239c02287610f62178c027846b0cba16242cb805113e61dbc3688d3b0fc501461338183030207241908c42809f0f9c5a64045867214d413380250c86000437f89450d8a29344f9851f07aa0f4c2ba81830302082c002879101222772020c01b07ce050c1098001049a0c6411e802d00c611b41ae84f30002009408f8497061208940f0403b87ce050c109802d00760ccc14a80010062084c403838b0c46130a01dc2950a66000411e802d1b020094126814306320b7c1298085057a0ac401183e70c86218c01d822f083e0ef460f879f08d625e45e284c28077009416f82130c86))) (q (q (ReplayFast.packedGroup 5 0x5d445181d5095621fc0184009801e00943ac8001000a154c0018075107e00340178009010a0b840c38179080e26aa004c00f0006268c000855308ee1d6401180090502050466940098002003c2a98347000601d41fd80110ec2002424880da80130004007802f0006268c12480090a7a0fc450a858318b1004629880250b6a001c0008249128a25e46248c4709960cec0bc871301a21f5c0ac804a800b003c41f87fd04be1d640128023001a000c00389050c860b0c41d87b10dfe25e400888af0a6a006404282e105c61cec26984cf053e16ec065800500721e6a008c00f001a2414003802510761ef449c87b112f21bfc3dd825f0906008c3218759058625bc41f87fd000600041a38019010a0b84171873b1682134c594829f1a6a16ec06586b90d7a011435486e90f1e1a5404880e101c6004411c83ab00d50066000824905921db2007c00f003a00b400c401d801e0a54430400f800612a400780010eb2068c00e801f0a6600b400380250c320034010841d0c6a1e844a7883b1a19008614c845a803b000c1fd8a4b060a0a641a38220802f009421780a9161e292a007c299000e009430c862d0002003c59a8295049200ac43a801706c618a431a879f128a00a40128619000e000400b83630c6a1e9c39b87a90eba1c743cf89790aa61f64124800d003a218c238886b085e14943c0802703aa008467f8c15050900ae14a8b35000e003c0128619001a00043218483058636144628533003a0872014cc4702f21494068401d8a4a00da00cc2991059003600c802b001a007414a8001005100760ab800d8eb200744a68001001a010200ec00310d223740198297003900ce0018007004a017c0bf8014805700040a7402984a620a200ec0030002094c41a401b8ffa25343f4401399ee21a2006c94d1459002e12d88dc8007001c1ec80130016006c001400b804a002c30c80070846150c31a87a90eba003423e81ef0f4224cc5e6808d138a1e7c4bc82ff012629a423c8ad1009a006c00e827d0c6604a45d584b4803b002c2a1800d0036001c0128619084618d43cf897908fa1ea43ae87a11266024c568804d07d20c8c23c8a69153e0bfc0f78bcd011a27144a280290b6604a433a820d05ce00ac431400d801a006600081a0801b00940058619000e108c2a186350f3e006c014800100320b6c3d089c5126625e437f801d0c9e2eac5b68bb7001a00d40ac8163007620a409b84e505be2cf440a8677006e1e740194035804a002c30c80070846150c31a879f00360074000801905b61e844e289790c5a342c14a851706460c9c09b84e5043a0b7c59e80f704e50076005801b0052) (ReplayFast.packedGroup 3 0x190c24182c310761a7c3d887b70f762a0c4a2899f0eba2d7c2cb800b115e0c141948a4b11ce12e40c6890e801700143ac800f000200940048007001a20ec3dd875d0f7a24e40b584830c860b0c34f83230022239c00f84b918ba0b7c00983170015004e00780031346001c09184e7074a0d7c059828a802300240b5800d1a5a002e604808501120262004c00f129a03ca002c00f0006001c002845300290016007800300261d640028293000205dc2598531004a001c007800d00060004005801b0c8620ec2c6810a800b0a4c3ac800f004a000c0038001107e0924002855300ea11dc00488af06860434473842f1356)) (q (ReplayFast.packedGroup 2 0x3c0048007002a05ac02f8025001a190c1618af4801325343ac8005001e002c48280250002003c2a9800300ea16d400387fd001214dc0b5800d02ba021432782b504c2005c47384b917e214e43e587c30f8e24e44e2873504f62d7c5c484e90122163c190400b8eb2003c0128005001205ac011800d000e) (ReplayFast.packedGroup 0 0x40018893001e253444d4001800a000c0048001000e068c46e40078006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296198 : (runProg 6 (evenMask 217) (s2296198,get4 s2296198 0) p2296198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h28 h50 h58 h64 h66 h73 h76 h90 h96 h113 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2296198 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3935,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1128,Z2193,(R Z2906 u128 128)⟩,⟨⟨(R u1 Z389 1),Z4056,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u28 Z1349 28),Z2344,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z704,Z4163,Z704,Z704⟩,Z1592,(R Z2486 u128 128),Z3593⟩,⟨Z932,Z1931,(R u101 Z2742 101),Z3823⟩⟩,⟨⟨⟨Z141,Z3977,Z141,Z141⟩,(R u71 Z1172 71),Z2234,(R u57 Z3010 57)⟩,⟨⟨Z512,Z4103,Z512,Z512⟩,Z1472,Z2372,Z3335⟩,⟨Z754,(R u37 (R u1 Z1677 1) 37),(R Z2616 u49 49),Z3663⟩,⟨Z973,(R u101 (R u71 Z1999 71) 101),Z2788,Z3859⟩⟩,⟨⟨⟨Z288,Z3997,Z288,Z288⟩,Z1212,(R u76 Z2262 76),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4123,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,(R u26 Z1518 26),Z2409,Z3425⟩,⟨(R u76 Z802 76),(R Z1813 u97 97),Z2657,Z3713⟩,⟨Z1025,Z2055,Z2830,Z3881⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4036,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u57 (R u26 Z1242 26) 57),(R u37 Z2294 37),Z3204⟩,⟨⟨Z653,Z4140,Z653,Z653⟩,Z1566,(R Z2456 u64 64),Z3525⟩,⟨(R u50 Z871 50),Z1868,Z2690,Z3775⟩,⟨(R Z1075 u69 69),(R Z2138 u58 58),Z2869,Z3915⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3960,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R u7 Z1139 7),(R Z2218 u105 105),(R Z2911 u128 128)⟩,⟨⟨Z440,Z4061,Z440,Z440⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2349,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z722 7),Z4167,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1605,(R u121 (R u113 Z2532 113) 121),Z3613⟩,⟨Z945,(R u101 Z1936 101),(R u50 Z2758 50),Z3827⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3982,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1182,Z2250,(R u57 Z3014 57)⟩,⟨⟨(R u76 Z529 76),Z4107,(R u76 Z529 76),(R u76 Z529 76)⟩,(R (R Z1496 u89 89) u125 125),Z2377,Z3352⟩,⟨(R (R Z779 u12 12) u32 32),(R u50 Z1728 50),Z2630,Z3670⟩,⟨Z999,Z2025,Z2799,Z3863⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4005,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u96 Z1219 96),Z2266,(R u57 Z3112 57)⟩,⟨⟨Z602,Z4127,Z602,Z602⟩,(R u96 Z1528 96),Z2415,Z3451⟩,⟨(R u1 Z823 1),Z1819,(R u50 Z2661 50),Z3719⟩,⟨(R Z1046 u5 5),Z2059,Z2837,Z3885⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4041,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1251 57),(R u101 Z2317 101),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z677,Z4145,Z677,Z677⟩,Z1572,(R Z2460 u64 64),Z3546⟩,⟨(R u26 Z878 26),(R u101 Z1889 101),(R Z2694 u114 114),Z3782⟩,⟨Z1100,(R Z2143 u58 58),(R Z2881 u64 64),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3966,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1149 7),(R (R Z2222 u105 105) u123 123),(R u57 Z2924 57)⟩,⟨⟨(R u26 Z457 26),Z4079,(R u26 Z457 26),(R u26 Z457 26)⟩,(R (R Z1393 u89 89) u123 123),Z2361,Z3322⟩,⟨(R u71 Z739 71),(R u96 (R Z1653 u92 92) 96),(R (R u50 (R Z2562 u49 49) 50) u58 58),Z3644⟩,⟨Z952,(R u101 Z1940 101),(R u50 Z2766 50),Z3833⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3988,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1195,Z2254,(R u28 Z3062 28)⟩,⟨⟨(R u76 Z576 76),Z4112,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1500,Z2382,Z3382⟩,⟨(R u76 Z791 76),Z1749,(R u50 Z2648 50),Z3694⟩,⟨Z1012,Z2030,Z2807,Z3873⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4009,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u96 Z1223 96),Z2270,(R u57 Z3123 57)⟩,⟨⟨(R Z620 u5 5),Z4131,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1535,Z2434,Z3479⟩,⟨(R u113 (R u65 Z847 65) 113),Z1832,Z2665,Z3733⟩,⟨Z1053,(R u57 Z2074 57),Z2847,Z3899⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4046,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u28 (R u26 Z1291 26) 28),Z2333,Z3226⟩,⟨⟨Z695,Z4150,Z695,Z695⟩,(R u96 Z1582 96),Z2466,Z3564⟩,⟨(R u50 Z883 50),(R u101 Z1896 101),Z2700,Z3787⟩,⟨Z1119,(R (R Z2164 u105 105) u122 122),Z2886,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3972,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1165 71),Z2226,(R u57 Z3000 57)⟩,⟨⟨(R (R (R Z491 u66 66) u73 73) u90 90),Z4095,(R (R (R Z491 u66 66) u73 73) u90 90),(R (R (R Z491 u66 66) u73 73) u90 90)⟩,(R u28 (R u26 Z1409 26) 28),Z2368,Z3327⟩,⟨(R u71 Z746 71),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3653⟩,⟨Z964,(R u37 (R u7 Z1973 7) 37),(R u50 Z2771 50),Z3840⟩⟩,⟨⟨⟨Z267,Z3992,Z267,Z267⟩,(R Z1204 u32 32),(R u76 Z2258 76),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u76 Z585 76),Z4117,(R u76 Z585 76),(R u76 Z585 76)⟩,Z1508,Z2388,Z3388⟩,⟨(R u96 Z798 96),Z1773,Z2652,Z3707⟩,⟨(R Z1020 u92 92),Z2051,Z2815,Z3877⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4014,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1227,(R u37 Z2285 37),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z635,Z4136,Z635,Z635⟩,(R u96 Z1542 96),Z2440,Z3517⟩,⟨Z864,Z1854,Z2680,Z3759⟩,⟨Z1062,Z2117,Z2858,Z3905⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4051,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u26 Z1305 26),Z2340,(R Z3235 u64 64)⟩,⟨⟨Z699,Z4159,Z699,Z699⟩,(R u96 Z1586 96),(R Z2482 u128 128),Z3570⟩,⟨Z917,(R u37 Z1907 37),(R u101 Z2729 101),Z3801⟩,⟨Z1124,(R (R Z2168 u105 105) u122 122),Z2895,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3936,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1129,Z2194,(R Z2907 u128 128)⟩,⟨⟨(R u1 Z392 1),Z4057,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1367,Z2345,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z713 7),Z4164,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1594,(R Z2487 u128 128),Z3596⟩,⟨Z935,(R u101 Z1932 101),Z2753,Z3824⟩⟩,⟨⟨⟨Z160,Z3978,Z160,Z160⟩,(R u71 Z1174 71),Z2235,(R u57 Z3011 57)⟩,⟨⟨(R Z514 u12 12),Z4104,(R Z514 u12 12),(R Z514 u12 12)⟩,Z1473,Z2374,Z3337⟩,⟨Z758,Z1712,(R Z2618 u49 49),Z3665⟩,⟨(R u28 Z978 28),(R u101 (R u71 Z2000 71) 101),Z2793,Z3860⟩⟩,⟨⟨⟨Z293,Z3998,Z293,Z293⟩,(R u96 Z1213 96),Z2263,(R u57 Z3106 57)⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4124,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,(R u26 Z1519 26),Z2411,Z3443⟩,⟨(R u96 (R u76 Z803 76) 96),(R Z1814 u97 97),(R u50 Z2658 50),Z3715⟩,⟨Z1028,Z2056,Z2833,Z3882⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4038,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 (R u26 Z1244 26) 57),Z2299,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z657,Z4142,Z657,Z657⟩,Z1568,Z2457,Z3531⟩,⟨(R u50 (R u26 Z873 26) 50),Z1869,Z2691,Z3776⟩,⟨Z1076,(R Z2140 u58 58),Z2875,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3961,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1145 7),(R (R Z2219 u105 105) u123 123),(R u57 Z2919 57)⟩,⟨⟨(R u26 Z446 26),Z4062,(R u26 Z446 26),(R u26 Z446 26)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2356,Z3318⟩,⟨(R u7 Z725 7),(R u96 Z1634 96),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3620⟩,⟨Z947,(R u101 Z1937 101),(R u50 Z2760 50),Z3828⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3983,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1186,Z2251,(R u57 Z3015 57)⟩,⟨⟨(R Z545 u73 73),Z4109,(R Z545 u73 73),(R Z545 u73 73)⟩,(R Z1497 u125 125),Z2378,Z3357⟩,⟨(R u96 Z787 96),(R u50 Z1729 50),Z2639,Z3674⟩,⟨Z1000,Z2026,(R Z2802 u114 114),Z3864⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4006,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1220,(R u76 Z2267 76),(R u57 Z3116 57)⟩,⟨⟨Z605,Z4128,Z605,Z605⟩,(R u96 Z1529 96),Z2418,Z3458⟩,⟨(R Z833 u49 49),Z1820,(R u50 Z2662 50),Z3721⟩,⟨(R Z1049 u5 5),Z2060,Z2839,Z3886⟩⟩,⟨⟨⟨Z360,Z4042,Z360,Z360⟩,(R u57 Z1253 57),Z2329,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z678,Z4146,Z678,Z678⟩,(R Z1574 u32 32),(R Z2461 u64 64),Z3550⟩,⟨(R u50 (R u26 Z879 26) 50),(R u101 Z1891 101),(R Z2695 u114 114),Z3783⟩,⟨Z1101,Z2154,Z2882,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3968,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1158 71),Z2223,(R u57 Z2925 57)⟩,⟨⟨(R u26 Z459 26),Z4085,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u28 (R u26 Z1396 26) 28),Z2365,Z3323⟩,⟨(R u71 Z740 71),(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u50 (R Z2563 u49 49) 50) u58 58),Z3645⟩,⟨Z954,(R u101 Z1941 101),Z2767,Z3835⟩⟩,⟨⟨⟨Z247,Z3989,Z247,Z247⟩,Z1198,Z2255,(R u28 Z3072 28)⟩,⟨⟨(R u76 Z577 76),Z4113,(R u76 Z577 76),(R u76 Z577 76)⟩,(R u26 Z1505 26),Z2383,Z3384⟩,⟨(R u96 Z794 96),(R (R (R Z1761 u66 66) u97 97) u114 114),(R u50 Z2649 50),Z3699⟩,⟨(R Z1017 u92 92),Z2031,Z2808,Z3874⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4010,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1224,Z2276,(R u57 Z3124 57)⟩,⟨⟨(R Z621 u5 5),Z4132,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1536,Z2435,Z3500⟩,⟨(R u65 Z849 65),Z1839,Z2666,Z3752⟩,⟨Z1054,(R u57 Z2076 57),Z2850,Z3900⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4047,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u26 Z1296 26),Z2335,(R Z3232 u64 64)⟩,⟨⟨Z696,Z4151,Z696,Z696⟩,(R u96 Z1583 96),Z2472,Z3566⟩,⟨(R u50 (R u26 Z884 26) 50),(R u101 Z1901 101),(R u37 Z2703 37),Z3789⟩,⟨Z1120,(R Z2165 u105 105),Z2888,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3973,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1167 71),Z2228,(R u57 Z3001 57)⟩,⟨⟨Z493,Z4097,Z493,Z493⟩,Z1447,Z2369,Z3328⟩,⟨(R u71 Z748 71),(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R u50 Z2567 50) u58 58),Z3656⟩,⟨Z966,(R u37 (R u7 Z1974 7) 37),(R u50 Z2772 50),Z3841⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3994,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1207 u32 32),(R u76 Z2259 76),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u76 Z587 76),Z4118,(R u76 Z587 76),(R u76 Z587 76)⟩,Z1509,Z2389,Z3390⟩,⟨Z799,Z1787,Z2653,Z3708⟩,⟨(R Z1021 u92 92),Z2052,Z2817,Z3878⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4015,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u96 Z1228 96),(R u37 Z2287 37),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4137,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1546,Z2444,Z3519⟩,⟨Z865,Z1861,Z2681,Z3760⟩,⟨Z1064,Z2119,Z2859,Z3906⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4053,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R u26 Z1313 26) u58 58),Z2341,(R Z3236 u64 64)⟩,⟨⟨Z700,Z4160,Z700,Z700⟩,(R u96 Z1588 96),Z2483,Z3572⟩,⟨Z921,(R u37 Z1908 37),(R u113 (R u101 Z2732 101) 113),Z3805⟩,⟨Z1125,Z2170,Z2898,Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3937,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1135 7),Z2195,(R Z2909 u128 128)⟩,⟨⟨(R u1 Z398 1),Z4058,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1384,Z2346,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z714 7),Z4165,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1597,(R u121 (R u113 Z2525 113) 121),Z3604⟩,⟨Z938,(R u101 Z1933 101),(R u50 Z2754 50),Z3825⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3979,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u71 Z1175 71),Z2237,(R u57 Z3012 57)⟩,⟨⟨(R u76 Z525 76),Z4105,(R u76 Z525 76),(R u76 Z525 76)⟩,(R Z1494 u89 89),Z2375,Z3339⟩,⟨Z762,(R u50 Z1724 50),Z2619,Z3666⟩,⟨(R u28 Z987 28),Z2011,Z2794,Z3861⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4000,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1215,(R u76 Z2264 76),(R u57 Z3110 57)⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4125,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,Z1520,Z2412,Z3445⟩,⟨(R u96 Z804 96),(R Z1817 u97 97),(R u50 Z2659 50),Z3716⟩,⟨Z1032,Z2057,Z2834,Z3883⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4039,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 (R u26 Z1245 26) 57),(R u101 Z2304 101),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z659,Z4143,Z659,Z659⟩,Z1569,(R Z2458 u64 64),Z3534⟩,⟨(R u26 Z875 26),Z1870,Z2692,Z3778⟩,⟨Z1077,(R Z2141 u58 58),Z2878,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3963,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1146 7),(R (R Z2220 u105 105) u123 123),(R u57 Z2921 57)⟩,⟨⟨Z447,Z4063,Z447,Z447⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2358,Z3319⟩,⟨(R u71 Z733 71),(R u96 Z1635 96),(R u50 Z2557 50),Z3635⟩,⟨Z948,(R u101 Z1938 101),(R u50 Z2764 50),Z3829⟩⟩,⟨⟨⟨Z186,Z3985,Z186,Z186⟩,Z1189,Z2252,Z3052⟩,⟨⟨(R u76 Z573 76),Z4110,(R u76 Z573 76),(R u76 Z573 76)⟩,(R (R Z1498 u89 89) u125 125),Z2380,Z3372⟩,⟨Z788,(R u50 Z1732 50),(R Z2645 u123 123),Z3689⟩,⟨Z1002,Z2028,(R Z2804 u114 114),Z3866⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4007,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1221,(R u76 Z2268 76),(R u57 Z3117 57)⟩,⟨⟨Z609,Z4129,Z609,Z609⟩,(R u96 Z1530 96),Z2427,Z3469⟩,⟨(R u65 Z840 65),Z1821,(R u50 Z2663 50),Z3722⟩,⟨Z1050,(R u57 Z2067 57),Z2841,Z3897⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4043,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u57 Z1254 57),Z2330,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z685,Z4148,Z685,Z685⟩,(R u96 Z1580 96),Z2462,Z3551⟩,⟨(R u50 Z880 50),(R u101 Z1892 101),(R Z2696 u114 114),Z3784⟩,⟨Z1102,Z2156,(R Z2884 u64 64),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3970,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1161 71),Z2224,(R u57 Z2928 57)⟩,⟨⟨(R u26 Z460 26),Z4089,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u28 (R u26 Z1398 26) 28),Z2366,Z3324⟩,⟨(R u71 Z742 71),(R (R u96 (R Z1655 u92 92) 96) u128 128),(R u50 (R Z2564 u49 49) 50),Z3651⟩,⟨Z958,(R u37 (R u7 Z1962 7) 37),Z2768,Z3837⟩⟩,⟨⟨⟨Z261,Z3990,Z261,Z261⟩,Z1201,(R u76 Z2256 76),(R (R Z3073 u58 58) u64 64)⟩,⟨⟨(R u76 Z579 76),Z4114,(R u76 Z579 76),(R u76 Z579 76)⟩,(R u26 Z1506 26),Z2385,Z3385⟩,⟨(R u76 Z795 76),(R (R (R Z1763 u66 66) u97 97) u114 114),(R u50 Z2650 50),Z3701⟩,⟨(R Z1018 u92 92),Z2033,Z2811,Z3875⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4012,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u96 Z1225 96),(R u37 Z2278 37),Z3158⟩,⟨⟨(R Z625 u5 5),Z4133,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u96 Z1540 96),Z2437,Z3501⟩,⟨(R u113 (R u65 Z853 65) 113),Z1842,Z2678,Z3756⟩,⟨Z1056,(R u57 Z2080 57),Z2853,Z3901⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4048,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u28 (R u26 Z1299 26) 28),Z2336,(R Z3233 u64 64)⟩,⟨⟨Z697,Z4152,Z697,Z697⟩,(R u96 Z1584 96),Z2476,Z3568⟩,⟨Z891,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u37 Z2716 37),Z3791⟩,⟨Z1122,(R (R Z2166 u105 105) u122 122),Z2889,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3975,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1169 71),Z2229,(R u57 Z3002 57)⟩,⟨⟨Z506,Z4099,Z506,Z506⟩,Z1469,Z2370,Z3331⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1666 1) 37),Z2594,Z3658⟩,⟨Z969,(R u101 (R u71 Z1988 71) 101),Z2781,Z3854⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3995,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1209,Z2260,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u76 Z590 76),Z4119,(R u76 Z590 76),(R u76 Z590 76)⟩,Z1510,Z2392,Z3397⟩,⟨(R u96 Z800 96),Z1788,Z2654,Z3710⟩,⟨(R Z1022 u92 92),Z2053,Z2824,Z3879⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4016,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1231,(R u37 Z2290 37),(R Z3183 u58 58)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4138,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R Z1551 u90 90),Z2450,Z3521⟩,⟨(R u26 Z866 26),Z1865,Z2682,Z3762⟩,⟨Z1067,Z2124,Z2862,Z3907⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4054,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1341,Z2342,Z3237⟩,⟨⟨Z701,Z4161,Z701,Z701⟩,(R u96 Z1589 96),(R Z2484 u128 128),Z3577⟩,⟨Z924,(R u37 Z1911 37),(R u101 Z2736 101),Z3809⟩,⟨Z1126,Z2175,Z2901,Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3938,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1137 7),(R (R Z2217 u105 105) u123 123),(R Z2910 u128 128)⟩,⟨⟨Z410,Z4060,Z410,Z410⟩,(R (R Z1388 u89 89) u92 92),Z2348,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u7 Z720 7),Z4166,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1598,(R u121 (R u113 Z2529 113) 121),Z3610⟩,⟨Z944,(R u101 Z1934 101),Z2757,Z3826⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3980,(R Z165 u12 12),(R Z165 u12 12)⟩,Z1177,Z2240,(R u57 Z3013 57)⟩,⟨⟨(R u76 Z526 76),Z4106,(R u76 Z526 76),(R u76 Z526 76)⟩,(R (R Z1495 u89 89) u125 125),Z2376,Z3341⟩,⟨Z773,(R u50 Z1726 50),Z2627,Z3668⟩,⟨(R u28 Z988 28),Z2022,Z2795,Z3862⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4001,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u96 Z1217 96),(R u76 Z2265 76),(R u57 Z3111 57)⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4126,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,(R Z1524 u32 32),Z2414,Z3447⟩,⟨Z811,Z1818,(R u50 Z2660 50),Z3718⟩,⟨Z1038,Z2058,Z2836,Z3884⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4040,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1248 57),(R u101 Z2311 101),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z675,Z4144,Z675,Z675⟩,Z1571,(R Z2459 u64 64),Z3545⟩,⟨(R u50 Z877 50),(R u37 (R Z1888 u5 5) 37),Z2693,Z3780⟩,⟨Z1098,(R Z2142 u58 58),(R Z2880 u64 64),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3964,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1148 7),(R Z2221 u123 123),(R u57 Z2922 57)⟩,⟨⟨(R u26 Z450 26),Z4064,(R u26 Z450 26),(R u26 Z450 26)⟩,(R (R Z1392 u92 92) u123 123),Z2359,Z3321⟩,⟨(R u71 Z736 71),(R u96 Z1646 96),(R u50 Z2560 50),Z3641⟩,⟨Z950,(R u101 Z1939 101),(R u50 Z2765 50),Z3830⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3987,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1194,(R u76 Z2253 76),(R u28 Z3061 28)⟩,⟨⟨(R u76 Z574 76),Z4111,(R u76 Z574 76),(R u76 Z574 76)⟩,(R (R Z1499 u89 89) u125 125),Z2381,Z3375⟩,⟨(R u96 (R u76 Z790 76) 96),Z1734,Z2647,Z3691⟩,⟨Z1009,Z2029,Z2806,Z3868⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4008,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u96 Z1222 96),(R u76 Z2269 76),(R u57 Z3118 57)⟩,⟨⟨Z612,Z4130,Z612,Z612⟩,Z1534,Z2430,Z3477⟩,⟨(R u65 Z843 65),Z1830,Z2664,Z3724⟩,⟨Z1051,(R u57 Z2070 57),Z2843,Z3898⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4045,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u28 (R u26 Z1290 26) 28),Z2332,Z3211⟩,⟨⟨Z688,Z4149,Z688,Z688⟩,(R u96 Z1581 96),Z2463,Z3563⟩,⟨(R u50 (R u26 Z882 26) 50),(R u101 Z1895 101),(R Z2697 u114 114),Z3786⟩,⟨Z1117,Z2161,(R Z2885 u64 64),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3971,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1163 71),Z2225,(R (R u57 (R Z2929 u49 49) 57) u58 58)⟩,⟨⟨(R u76 Z479 76),Z4093,(R u76 Z479 76),(R u76 Z479 76)⟩,(R u28 Z1403 28),Z2367,Z3325⟩,⟨(R u71 Z745 71),(R (R u96 Z1656 96) u128 128),(R (R u50 (R Z2565 u49 49) 50) u58 58),Z3652⟩,⟨Z961,(R u37 (R u7 Z1971 7) 37),(R u50 Z2770 50),Z3839⟩⟩,⟨⟨⟨Z264,Z3991,Z264,Z264⟩,(R Z1203 u32 32),Z2257,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u76 Z581 76),Z4115,(R u76 Z581 76),(R u76 Z581 76)⟩,(R u26 Z1507 26),Z2386,Z3386⟩,⟨(R u96 (R u76 Z796 76) 96),Z1765,(R u50 Z2651 50),Z3703⟩,⟨Z1019,Z2034,Z2813,Z3876⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4013,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u96 Z1226 96),(R u37 Z2281 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z628,Z4135,Z628,Z628⟩,(R u96 Z1541 96),Z2439,Z3505⟩,⟨(R u113 (R u65 Z856 65) 113),Z1844,Z2679,Z3758⟩,⟨Z1058,Z2086,Z2855,Z3902⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4049,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u28 (R u26 Z1302 26) 28),Z2339,(R Z3234 u64 64)⟩,⟨⟨Z698,Z4158,Z698,Z698⟩,(R u96 Z1585 96),Z2479,Z3569⟩,⟨(R (R (R Z915 u66 66) u90 90) u114 114),(R u37 Z1906 37),(R Z2722 u49 49),Z3792⟩,⟨Z1123,(R (R Z2167 u105 105) u122 122),Z2892,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3976,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1171 71),Z2231,(R u57 Z3003 57)⟩,⟨⟨Z509,Z4101,Z509,Z509⟩,Z1470,Z2371,Z3333⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1672 1) 37),(R Z2615 u49 49),Z3661⟩,⟨Z970,(R u101 (R u71 Z1997 71) 101),Z2783,Z3858⟩⟩,⟨⟨⟨Z287,Z3996,Z287,Z287⟩,(R u96 Z1210 96),Z2261,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4122,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,(R u26 Z1517 26),Z2404,Z3403⟩,⟨(R u96 (R u76 Z801 76) 96),Z1799,Z2655,Z3712⟩,⟨Z1023,Z2054,Z2829,Z3880⟩⟩,⟨⟨⟨Z334,Z4034,Z334,Z334⟩,(R u57 (R u26 Z1239 26) 57),(R u37 Z2291 37),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z652,Z4139,Z652,Z652⟩,Z1553,Z2453,Z3524⟩,⟨(R u50 Z868 50),Z1866,Z2683,Z3763⟩,⟨(R Z1072 u69 69),Z2126,Z2865,Z3908⟩⟩,⟨⟨⟨Z386,Z4055,Z386,Z386⟩,(R u28 Z1346 28),Z2343,Z3257⟩,⟨⟨Z702,Z4162,Z702,Z702⟩,Z1590,(R Z2485 u128 128),Z3589⟩,⟨Z926,(R u37 Z1912 37),(R u113 (R u101 Z2738 101) 113),Z3820⟩,⟨Z1127,Z2191,Z2904,Z3934⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296198 ok2296198)
