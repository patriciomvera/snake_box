import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2462740 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15436734566) (lf 155653) (lf 155653)) (lf 3288719399) (lf 16980386005) (lf 140203773386943)) (node (lf 9961593105864873607174) (lf 35738356244511) (lf 1062977070778040516) (lf 3178833)) (node (lf 87421711769747) (lf 468418346611163144) (lf 1071986469458690218) (lf 14227767320)) (node (lf 55528088969251) (lf 132506252353681) (lf 508967238012370992) (lf 12482895930))) (node (node (node (lf 4630585349) (lf 139652204838996) (lf 4630585349) (lf 4630585349)) (lf 35737416605737) (lf 69825498701915) (lf 3227907)) (node (lf 401425) (lf 4362592317) (lf 127008828350631) (lf 3252619)) (node (lf 10537361557) (lf 12175328519692063703106) (lf 68726792233005) (lf 10469629980)) (node (lf 56627600613411) (lf 46734814781461) (lf 1007667) (lf 14227767360))) (node (node (node (lf 73735) (lf 15301804132) (lf 73735) (lf 73735)) (lf 3959840787) (lf 8265145767599913156766) (lf 3227925)) (node (lf 14161240211) (lf 55530236715013) (lf 66527500755017) (lf 1597575)) (node (lf 2080612377) (lf 7315496973) (lf 139104127590605) (lf 13422362664)) (node (lf 102816082665643) (lf 122609976631447) (lf 17114783975) (lf 14362001475))) (node (node (lf 1155085) (lf 12752216234) (lf 6913024035) (lf 3277119)) (node (lf 1237015) (lf 8412634141899923931268) (lf 132506789388489) (lf 983047)) (node (lf 10625756967207314882576) (lf 1958095) (lf 110621361574202983892762670) (lf 109962706092076)) (node (lf 59927477723173) (lf 1794139) (lf 8389607532) (lf 117661166649416)))) (node (node (node (node (lf 1204357) (lf 1695864) (lf 1204357) (lf 1204357)) (lf 4228243495) (lf 16980385949) (lf 1153061708313116862)) (node (lf 1695889) (lf 69823216705583) (lf 1062977070777794724) (lf 3211615)) (node (lf 120409073885339) (lf 128107668906183) (lf 68726792478821) (lf 15435874328)) (node (lf 55528088969221) (lf 6107603027) (lf 9445818464107210014928) (lf 123157785346106))) (node (node (node (lf 4630683653) (lf 131955757547606) (lf 4630683653) (lf 4630683653)) (lf 62126769446957) (lf 69825364451415) (lf 3326211)) (node (lf 11879456905) (lf 565315) (lf 8781695141208057757862) (lf 1105944)) (node (lf 1302559) (lf 1925325) (lf 132507057873125) (lf 123155772080156)) (node (lf 15503581351) (lf 5704810516) (lf 549504032302579762) (lf 15435874368))) (node (node (node (lf 1122439) (lf 15436021862) (lf 1122439) (lf 1122439)) (lf 1564823) (lf 6510329936) (lf 3195163)) (node (lf 46730922074131) (lf 97926090784102505085681668) (lf 62129454227529) (lf 1105999)) (node (lf 6509813785) (lf 15906480325) (lf 9298240007368016167116) (lf 14362001448)) (node (lf 129205167038635) (lf 8191327264458147414166) (lf 2023655) (lf 15301640259))) (node (node (lf 95118293082253) (lf 35738222026781) (lf 15772475619) (lf 3195205)) (node (lf 10256777031044682629126) (lf 98530627489893313900199942) (lf 131957033566408) (lf 17046683655)) (node (lf 3422871587) (lf 62128917192781) (lf 140203907735727) (lf 117659287601196)) (node (lf 3984766962290204688396) (lf 1794259) (lf 8389492796) (lf 131954818023496)))) (node (node (node (node (lf 1335431) (lf 17047347326) (lf 1335431) (lf 1335431)) (lf 12819226795) (lf 16980222109) (lf 141304358904033)) (node (lf 1695903) (lf 12819325103) (lf 4353927054535982596166) (lf 3195245)) (node (lf 981871590655615122) (lf 8560226109437932765320) (lf 62129722662989) (lf 17046683672)) (node (lf 15369281699) (lf 14430150867) (lf 9445818464106941382832) (lf 12483231802))) (node (node (node (lf 13221568645) (lf 125359358771296) (lf 13221568645) (lf 13221568645)) (lf 62126769446929) (lf 105785658228184424664121374) (lf 3195149)) (node (lf 1204243) (lf 1614019) (lf 1908841) (lf 1105960)) (node (lf 2080595991) (lf 1925315) (lf 130307900350637) (lf 10469965852)) (node (lf 468396903785332744) (lf 531476438915366982) (lf 16510632146) (lf 17046683712))) (node (node (node (lf 1122313) (lf 139654083887216) (lf 1122313) (lf 1122313)) (lf 12819161239) (lf 17248821465) (lf 3227943)) (node (lf 46731190509573) (lf 125907840344261) (lf 57731139051561) (lf 14362001415)) (node (lf 6509797401) (lf 1695823) (lf 69826572574823) (lf 16107044904)) (node (lf 837765199746654370) (lf 9076798001593970114710) (lf 8389615707) (lf 983107))) (node (node (lf 112711552966797) (lf 35738221912093) (lf 1876069) (lf 3227975)) (node (lf 963857191810515078) (lf 7896134315035445444742) (lf 7449960547) (lf 11543085080)) (node (lf 11476967587) (lf 62128917192721) (lf 9372026984762365821102) (lf 131952938975276)) (node (lf 130303739076749) (lf 14698569883) (lf 69827243663455) (lf 14227767375)))) (node (node (node (node (lf 873787397950718084) (lf 126458065109076) (lf 873787397950718084) (lf 873787397950718084)) (lf 35737416622125) (lf 1135026967093543068) (lf 141304291786976)) (node (lf 1140957193) (lf 140200551866527) (lf 131407277777123) (lf 3211631)) (node (lf 1946329101) (lf 745549) (lf 62129722466349) (lf 10469507100)) (node (lf 15369281669) (lf 14430134419) (lf 974931) (lf 1597504))) (node (node (node (lf 13221666949) (lf 138553498501216) (lf 13221666949) (lf 13221666949)) (lf 131953275027628) (lf 140202833862871) (lf 3244303)) (node (lf 10403094675) (lf 1613893) (lf 57731273498665) (lf 12483354682)) (node (lf 10671579287) (lf 5436448837) (lf 132507057823917) (lf 12482723880)) (node (lf 32438613270563) (lf 122610110882003) (lf 8121147479) (lf 1597519))) (node (node (lf 40134926082057) (lf 4501284810151336230938) (lf 6913040483) (lf 3309867)) (node (lf 10537312389) (lf 125907571875973) (lf 66527500509225) (lf 15301640199)) (node (lf 6509764625) (lf 909391) (lf 69826438324271) (lf 102266124582956)) (node (lf 1417261) (lf 123709622493385) (lf 8523833403) (lf 17046683715))) (node (node (lf 647185) (lf 11658630518499585654812) (lf 486445941139456036) (lf 3244363)) (node (lf 13745371906056) (lf 40136939708425) (lf 15906726059) (lf 1597464)) (node (lf 15235113123) (lf 114912724066449) (lf 62129856946225) (lf 12482773050)) (node (lf 1062944631225090188) (lf 16980336853) (lf 572024230804963390) (lf 15033172047))))) (node (node (node (node (node (lf 286739) (lf 16107044943) (lf 286739) (lf 286739)) (lf 4228259887) (lf 15101239453) (lf 1153061708850118878)) (node (lf 1187975) (lf 69823350956091) (lf 1062977070778040484) (lf 3211601)) (node (lf 102815008792731) (lf 468418346611146760) (lf 1941613) (lf 14362001432)) (node (lf 55528357404707) (lf 8855446076609906966672) (lf 508966138500743216) (lf 13893058618))) (node (node (node (lf 2483134469) (lf 123159664394326) (lf 2483134469) (lf 2483134469)) (lf 26941055115281) (lf 69825498701911) (lf 3252619)) (node (lf 663569) (lf 4362592305) (lf 131407143297191) (lf 3187075)) (node (lf 10537361549) (lf 1695949) (lf 110016824881924623630630988) (lf 13892812828)) (node (lf 56628003282983) (lf 5704925252) (lf 811091) (lf 14362001472))) (node (node (node (lf 188423) (lf 138553766936676) (lf 188423) (lf 188423)) (lf 1351829) (lf 9371954918371161129118) (lf 3211543)) (node (lf 945840594210685075) (lf 55531042086981) (lf 66527500754985) (lf 13422362631)) (node (lf 4362330141) (lf 14027432133) (lf 139104127590573) (lf 647208)) (node (lf 129204361732267) (lf 118211661586583) (lf 17114783959) (lf 14362894422))) (node (node (lf 9887797112474236461060) (lf 12752216218) (lf 15504023779) (lf 3309887)) (node (lf 47830433718291) (lf 8412670172895966150788) (lf 131957033582820) (lf 1106040)) (node (lf 1335331) (lf 1712209) (lf 132507192090855) (lf 11543371820)) (node (lf 2213825486369090469900) (lf 6376087579) (lf 68727664902204) (lf 123158724870216)))) (node (node (node (node (lf 1335429) (lf 16912449615) (lf 1335429) (lf 1335429)) (lf 7449468967) (lf 16980287693) (lf 1148553160883421374)) (node (lf 1302663) (lf 69823216705567) (lf 1892455) (lf 3277151)) (node (lf 102815008776339) (lf 128106595147913) (lf 59930565189677) (lf 16107044888)) (node (lf 10773348923200854310916) (lf 5704933395) (lf 9445818464107210014896) (lf 125356808634426))) (node (node (node (lf 4630814725) (lf 14362280022) (lf 4630814725) (lf 4630814725)) (lf 62125695672337) (lf 69825364451359) (lf 3350935)) (node (lf 14026940553) (lf 581699) (lf 9076843046387410583718) (lf 10469212167)) (node (lf 253975) (lf 1794255) (lf 139104396091627) (lf 125354795368476)) (node (lf 1035923583015338118) (lf 14295802005) (lf 2023651) (lf 16107044928))) (node (node (node (lf 1237127) (lf 138553901154406) (lf 1237127) (lf 1237127)) (lf 2023615) (lf 15101321433) (lf 3277083)) (node (lf 46731190509587) (lf 97926681079912863791333380) (lf 62129454227497) (lf 1695879)) (node (lf 6510092319) (lf 13758931085) (lf 1957999) (lf 15033172008)) (node (lf 102816082649251) (lf 9076798002144061571222) (lf 2023639) (lf 15302418532))) (node (node (lf 112711552868493) (lf 68723839311931) (lf 15504007331) (lf 3227973)) (node (lf 10671546515) (lf 98531217785703672605851654) (lf 1925227) (lf 17046757502)) (node (lf 6644129827) (lf 62128917192777) (lf 140203773485287) (lf 123156845821996)) (node (lf 3984766962290204639244) (lf 1794203) (lf 17249050861) (lf 13422755912)))) (node (node (node (node (lf 1335443) (lf 117661971955796) (lf 1335443) (lf 1335443)) (lf 16040452267) (lf 1135030266031145164) (lf 141304224686305)) (node (lf 1695919) (lf 12819325087) (lf 4353927054535982596134) (lf 3309933)) (node (lf 981886983952621714) (lf 8560262138234951729288) (lf 62129722662957) (lf 10469310492)) (node (lf 11611185285) (lf 14698586323) (lf 9445818463007429755056) (lf 138550948364346))) (node (node (node (lf 10000375941) (lf 126458870415456) (lf 10000375941) (lf 10000375941)) (lf 91882494649641645491191824) (lf 105785658223678075989245982) (lf 3326221)) (node (lf 1543675923) (lf 1630403) (lf 62129454243941) (lf 11543085063)) (node (lf 4228112407) (lf 1925339) (lf 139104127639725) (lf 138548935098396)) (node (lf 468400752277372936) (lf 531476438915366934) (lf 2023543) (lf 13422362691))) (node (node (node (lf 22541666164741) (lf 16912449656) (lf 22541666164741) (lf 22541666164741)) (lf 135252682260630) (lf 17248821457) (lf 3309863)) (node (lf 10182728842672787832836) (lf 112713432342661) (lf 66528037642313) (lf 14362402902)) (node (lf 4362313745) (lf 663631) (lf 62129856897071) (lf 983080)) (node (lf 1053937981860438178) (lf 123709622509781) (lf 8389615675) (lf 1597560))) (node (node (lf 918820095555379332) (lf 68723839311917) (lf 59930162520133) (lf 3342663)) (node (lf 1677910037) (lf 8486430125394151096454) (lf 7449960491) (lf 12482723864)) (node (lf 15235063971) (lf 101553310987325458780586000) (lf 9372022478413690945710) (lf 11543707692)) (node (lf 792728653582860428) (lf 15101288661) (lf 69827243663423) (lf 14228774996)))) (node (node (node (node (lf 1089541) (lf 131955623329876) (lf 1089541) (lf 1089541)) (lf 35737416622121) (lf 1135030265628426396) (lf 141304157569248)) (node (lf 139273) (lf 17114325167) (lf 128108608643239) (lf 3285391)) (node (lf 4093878293) (lf 876621) (lf 68726792429645) (lf 10469531676)) (node (lf 1026915284114751620) (lf 14698569875) (lf 974899) (lf 13422362688))) (node (node (node (lf 13221798021) (lf 139653010145376) (lf 13221798021) (lf 13221798021)) (lf 131953275027600) (lf 140202833862815) (lf 3260687)) (node (lf 14161191059) (lf 55530505183301) (lf 66528037642343) (lf 524295)) (node (lf 12819095707) (lf 7315529805) (lf 139104396091597) (lf 524328)) (node (lf 10994736874783114616866) (lf 119311441748119) (lf 8523800679) (lf 1695939))) (node (node (lf 79791760533807327459983364) (lf 4501275802401721630746) (lf 7181475939) (lf 3178801)) (node (lf 14295474325) (lf 125908377247941) (lf 132506789404901) (lf 15301927012)) (node (lf 6510092313) (lf 1712335) (lf 69826438291503) (lf 11543248940)) (node (lf 33538393350181) (lf 123159866687700) (lf 8255135803) (lf 17047249022))) (node (node (lf 385055) (lf 11658900734477227884572) (lf 468429893160960036) (lf 3260747)) (node (lf 1269787) (lf 44535120437257) (lf 16040943843) (lf 13422362648)) (node (lf 1017906985415508131) (lf 132506252353741) (lf 508967238281003088) (lf 12482797626)) (node (lf 1062946280693858444) (lf 14698586269) (lf 572024230268092478) (lf 15034081376))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107823216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449485359) (lf 16980385997) (lf 1153061708850118846)) (node (lf 1302673) (lf 69823350956079) (lf 1044961022799544484) (lf 3244369)) (node (lf 102814874558611) (lf 114912455614661) (lf 62129722712165) (lf 15033171992)) (node (lf 24741763391493) (lf 1728595) (lf 141303419363565) (lf 116560715481146))) (node (node (node (lf 4630618117) (lf 125358687682646) (lf 4630618117) (lf 4630618117)) (lf 62125695672361) (lf 53332690001951) (lf 3260675)) (node (lf 11879456909) (lf 4362575921) (lf 9076870068535266394310) (lf 3219847)) (node (lf 10537312397) (lf 1679555) (lf 110016382146554406048989228) (lf 116558702215196)) (node (lf 10847144907794593103878) (lf 5704925204) (lf 811059) (lf 15033172032))) (node (node (node (lf 319495) (lf 139653278580836) (lf 319495) (lf 319495)) (lf 1343636) (lf 1843297) (lf 3227927)) (node (lf 1220629) (lf 46734412128261) (lf 57731273269289) (lf 13422878792)) (node (lf 6509813789) (lf 1712333) (lf 130307497500845) (lf 1695784)) (node (lf 102815948431523) (lf 122609976533143) (lf 2089207) (lf 15033172035))) (node (node (lf 95117487743109) (lf 12550750362) (lf 15772459235) (lf 3350935)) (node (lf 47830836387863) (lf 1630279) (lf 128108541542600) (lf 16912449543)) (node (lf 2617548835) (lf 53331750395977) (lf 140203907735787) (lf 13892943916)) (node (lf 3984766962290204688420) (lf 549490837693284378) (lf 8389607484) (lf 125357748158536)))) (node (node (node (node (lf 1597573) (lf 16913129596) (lf 1597573) (lf 1597573)) (lf 7449600047) (lf 14295867549) (lf 141304359002353)) (node (lf 1433735) (lf 11732417495893935505438) (lf 61029808365639) (lf 3318163)) (node (lf 120409073901723) (lf 8560262142083443769540) (lf 68726792478765) (lf 983064)) (node (lf 11611185315) (lf 6107619411) (lf 8892402629997261095088) (lf 126456320278586))) (node (node (node (lf 10000343173) (lf 138552827412566) (lf 10000343173) (lf 10000343173)) (lf 35737416572945) (lf 69825364418591) (lf 3227913)) (node (lf 14027202705) (lf 680003) (lf 9076870068535266164902) (lf 10470088732)) (node (lf 516127) (lf 1925327) (lf 132507057873069) (lf 126454307012636)) (node (lf 216195324652584968) (lf 972894631594852500) (lf 2023635) (lf 983104))) (node (node (node (lf 1368199) (lf 16107110512) (lf 1368199) (lf 1368199)) (lf 1368215) (lf 15101321425) (lf 3178785)) (node (lf 46731190542357) (lf 97926681115943859833552900) (lf 66527500738633) (lf 14227767303)) (node (lf 1946361873) (lf 1941709) (lf 62129856929895) (lf 15301640232)) (node (lf 129205167055019) (lf 9076770979996205891734) (lf 8523849851) (lf 15436636262))) (node (node (lf 95118293049477) (lf 68723570860077) (lf 15772442787) (lf 3293509)) (node (lf 14429642899) (lf 98531217821735768159698950) (lf 7449976939) (lf 10469212184)) (node (lf 3615787041520735256611) (lf 53331750363153) (lf 140203773452463) (lf 125355869110316)) (node (lf 95119232770189) (lf 14967070931) (lf 17181941996) (lf 138551887888456)))) (node (node (node (node (lf 1597587) (lf 123159530176596) (lf 1597587) (lf 1597587)) (lf 16040583343) (lf 1008926177527169180) (lf 141304291885296)) (node (lf 927837191354318982) (lf 17114325179) (lf 4353900032388126785574) (lf 3342701)) (node (lf 1286173) (lf 8560262142083443769480) (lf 68727060930637) (lf 94568469331996)) (node (lf 15369347237) (lf 14295916691) (lf 1007735) (lf 139650460008506))) (node (node (node (lf 11074117765) (lf 131956428636256) (lf 11074117765) (lf 11074117765)) (lf 132503030849709) (lf 123710025195735) (lf 3162383)) (node (lf 1812111379) (lf 1728707) (lf 66527500755045) (lf 11543830572)) (node (lf 6375596055) (lf 1053962173398220994) (lf 139104396091621) (lf 139648446742556)) (node (lf 468400752277356552) (lf 531472590289027094) (lf 8523817079) (lf 13423370312))) (node (node (node (lf 22541666230281) (lf 17046683768) (lf 22541666230281) (lf 22541666230281)) (lf 1531963) (lf 1153045214564909264) (lf 3326247)) (node (lf 10537312403) (lf 125908377215173) (lf 66528037642281) (lf 15033171975)) (node (lf 6510092317) (lf 647239) (lf 69826572574767) (lf 16912449576)) (node (lf 1053944578930204834) (lf 119311441764553) (lf 8523833451) (lf 16912449603))) (node (node (lf 918828891648401540) (lf 68723839311901) (lf 59930162274341) (lf 3162443)) (node (lf 1677910025) (lf 8486466157489704943750) (lf 16040960235) (lf 524312)) (node (lf 11476983971) (lf 101553901283135817486237712) (lf 1974385) (lf 138550008840236)) (node (lf 1062946280693907620) (lf 16980386011) (lf 572024230805094494) (lf 14362001487)))) (node (node (node (node (lf 872488965) (lf 14228062292) (lf 872488965) (lf 872488965)) (lf 62125695688745) (lf 1826911) (lf 3187075)) (node (lf 3288473609) (lf 17114325151) (lf 131407143526599) (lf 3309935)) (node (lf 270231922305826828) (lf 745551) (lf 68726792429613) (lf 13087506460)) (node (lf 1368103) (lf 8043744303020015894674) (lf 1007715) (lf 647232))) (node (node (node (lf 7231862348606289805445) (lf 126459138850916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 131953275011216) (lf 140202699612375) (lf 3293455)) (node (lf 10403111059) (lf 55531042054213) (lf 62129454243913) (lf 1105984)) (node (lf 14966579355) (lf 7315497029) (lf 139104396091565) (lf 548904)) (node (lf 10994736881380318601250) (lf 135804250415255) (lf 8523800663) (lf 14227767363))) (node (node (lf 110510650499205) (lf 4501284809600976371738) (lf 6778806307) (lf 3195197)) (node (lf 14295408773) (lf 125908377182341) (lf 128108608659657) (lf 15436144742)) (node (lf 6510092305) (lf 1695943) (lf 110620845065368920025317422) (lf 11543273516)) (node (lf 59926672416805) (lf 123159866687688) (lf 2072701) (lf 13422420040))) (node (node (lf 647199) (lf 1564735) (lf 486445941139210276) (lf 3293515)) (node (lf 10404224882845128286226) (lf 468418346611163204) (lf 16040943787) (lf 647192)) (node (lf 1351717) (lf 132505178579089) (lf 508967238281003056) (lf 13087752250)) (node (lf 1433647) (lf 16980336797) (lf 572022031244836926) (lf 15301640271))))) (node (node (node (node (node (lf 1106053) (lf 983119) (lf 1106053) (lf 1106053)) (lf 4228243499) (lf 15101173917) (lf 1153061708849987774)) (node (lf 1433745) (lf 69823350956063) (lf 1062975421309026468) (lf 3342673)) (node (lf 120407060603027) (lf 119311039013063) (lf 68727060930667) (lf 15301640216)) (node (lf 55528357437477) (lf 5839167571) (lf 141303419347177) (lf 117660227125306))) (node (node (node (lf 2483200005) (lf 126458199326806) (lf 2483200005) (lf 2483200005)) (lf 35737416605713) (lf 69825498701855) (lf 3285391)) (node (lf 14026940557) (lf 35738289143856) (lf 9076870068535266394278) (lf 196615)) (node (lf 86321998758028) (lf 1794253) (lf 110016824881924623630434348) (lf 117658213859356)) (node (lf 15503515811) (lf 46734747664404) (lf 679987) (lf 15301640256))) (node (node (node (lf 581639) (lf 131956831289446) (lf 581639) (lf 581639)) (lf 1564839) (lf 6510338129) (lf 3277079)) (node (lf 15944596496403) (lf 55531042021381) (lf 66528037642341) (lf 1695751)) (node (lf 4362330137) (lf 1679557) (lf 139104127393965) (lf 14227767336)) (node (lf 129204227498147) (lf 9076798002144061571270) (lf 16577781975) (lf 15033983072))) (node (node (lf 112709673787525) (lf 35738222026797) (lf 15369789603) (lf 3178821)) (node (lf 10256524826167014998022) (lf 56630687899719) (lf 131957033582792) (lf 16912539772)) (node (lf 2886000675) (lf 62127843418185) (lf 140203907735783) (lf 116559775957036)) (node (lf 3984712917445207425036) (lf 1827035) (lf 68727664902204) (lf 126457259802696)))) (node (node (node (node (lf 1204359) (lf 17046683727) (lf 1204359) (lf 1204359)) (lf 11745452199) (lf 16980287645) (lf 141304359002337)) (node (lf 1433759) (lf 11732696719070832476190) (lf 61029808136231) (lf 3342687)) (node (lf 120409073868947) (lf 7969930299079227113608) (lf 68727060930661) (lf 16912449560)) (node (lf 125905692565667) (lf 5839151123) (lf 9445818464107209818288) (lf 131953878499386))) (node (node (node (lf 11074084997) (lf 139652339056726) (lf 11074084997) (lf 11074084997)) (lf 62126769446953) (lf 105784551419033653416149022) (lf 3178765)) (node (lf 936845489248239752) (lf 811075) (lf 9076870067985174806694) (lf 327687)) (node (lf 778271) (lf 1794243) (lf 139104127639781) (lf 131951865233436)) (node (lf 468400752277372964) (lf 1761367) (lf 1859795) (lf 16912449600))) (node (node (node (lf 1630343) (lf 138554572243056) (lf 1630343) (lf 1630343)) (lf 2023575) (lf 17248821471) (lf 3195173)) (node (lf 46730922074117) (lf 117111747322053) (lf 66527500738601) (lf 14228185172)) (node (lf 4362313753) (lf 1679501) (lf 69826572574827) (lf 15435874344)) (node (lf 129205167022243) (lf 9076798002144061472918) (lf 8389615723) (lf 16107724912))) (node (node (lf 112711552835717) (lf 68723570860061) (lf 8634112179769926238370) (lf 3211591)) (node (lf 14429708439) (lf 127008023060679) (lf 7315742763) (lf 327704)) (node (lf 11208532131) (lf 62127843385361) (lf 8855513644349823500462) (lf 126455380754476)) (node (lf 97318390243469) (lf 14967070875) (lf 2089087) (lf 139651399532616)))) (node (node (node (node (lf 1597603) (lf 125358553464916) (lf 1597603) (lf 1597603)) (lf 1450033) (lf 1135030266031145116) (lf 141304291885280)) (node (lf 1187857) (lf 140200551866543) (lf 4353927054535982366758) (lf 3162479)) (node (lf 1946378261) (lf 647245) (lf 68727060930605) (lf 102265050841116)) (node (lf 125905692565637) (lf 14698602707) (lf 974947) (lf 548928))) (node (node (node (lf 13221601413) (lf 15033368672) (lf 13221601413) (lf 13221601413)) (lf 132503030833297) (lf 140202833862875) (lf 3211535)) (node (lf 10134659219) (lf 1859779) (lf 57731273498697) (lf 12482723847)) (node (lf 6375858207) (lf 1679437) (lf 132507057823949) (lf 11543085096)) (node (lf 1400875) (lf 531476438915268630) (lf 8121147495) (lf 1695811))) (node (node (node (lf 40134926016521) (lf 139654889193596) (lf 40134926016521) (lf 40134926016521)) (lf 34638710399027) (lf 1859683) (lf 3195179)) (node (lf 14295408787) (lf 117111478853765) (lf 62129453998121) (lf 15033491552)) (node (lf 4362280977) (lf 778319) (lf 69826438324327) (lf 17046683688)) (node (lf 1053944579064422562) (lf 123709622509769) (lf 8523833435) (lf 16913031292))) (node (node (lf 385041) (lf 68723570745373) (lf 486445941139456068) (lf 3195211)) (node (lf 1677893641) (lf 1646665) (lf 15906726115) (lf 548888)) (node (lf 15235080355) (lf 132505178579145) (lf 62129856946257) (lf 139649520484396)) (node (lf 1062946280693907596) (lf 15101288605) (lf 572024230805094462) (lf 14362992726)))) (node (node (node (node (lf 2483101701) (lf 138552693194836) (lf 2483101701) (lf 2483101701)) (lf 62126769446959) (lf 53332690034775) (lf 3195139)) (node (lf 5435957257) (lf 35738356260913) (lf 131407143526567) (lf 3342703)) (node (lf 86322065875085) (lf 876623) (lf 59930162339885) (lf 109961632350236)) (node (lf 25841275035683) (lf 1744981) (lf 1007699) (lf 1695808))) (node (node (node (lf 1105927) (lf 131956697071716) (lf 1105927) (lf 1105927)) (lf 3959840803) (lf 140202699579551) (lf 3326223)) (node (lf 14161207443) (lf 46734143692805) (lf 62129454243881) (lf 1597447)) (node (lf 14966579351) (lf 5167947789) (lf 132507057627309) (lf 1597480)) (node (lf 96218878664867) (lf 122609976631495) (lf 7986798679) (lf 14228676692))) (node (node (lf 79174032212100) (lf 105015911211163) (lf 7181492323) (lf 3326269)) (node (lf 954848892909928580) (lf 7822338331541218279556) (lf 132506789404873) (lf 16107233392)) (node (lf 10625756948515482959888) (lf 1827023) (lf 110621361578709332567638062) (lf 13087637548)) (node (lf 59927477755949) (lf 123159866671304) (lf 68727732019261) (lf 116561655005256))) (node (node (lf 647215) (lf 35738356244527) (lf 128108474425509) (lf 3342667)) (node (lf 10404368998033204142098) (lf 468414498119122952) (lf 15772442795) (lf 1695768)) (node (lf 24741763391523) (lf 132506252353737) (lf 508967238280806448) (lf 109963645616186)) (node (lf 3288719403) (lf 15101239501) (lf 140204310388959) (lf 15302516836))))))
set_option maxRecDepth 524288 in
private def p2462740 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbce1ae82f28d231b2c34842ed86aa0bb2175c35505d50ba61aa82e885db0aac17642eb85560baa174c2ab05d10cd63608334802f005c19a400d801a0cd200ac015066900663e780188f731f1c00c47b58fae006237cc6f900311e663e980188ebf1e6400c473f8f86006238ec7cd00311afe38e80188d4b1f2c00c46a38fb60062350c73f00311a6e3af80188d2f1ed400c46918f760062346c7b90031199635f8018865f0cbc00c42b38566006215ac2b500310c96192801885630ac400c42b7856e0062314c6650c51197e332865e8cab199432a46338cca18ca190c68d0641020634680808cdb1a3433640058d360012328c6a10ca1191635086448c831a8432046718d4219c233ec6a51169187e352861e8cd31a94348465d8d4a19a231ec6a50cb918c635286308c6b1a8c31a46398d461a5a190c67d0641020631e80808c6b18d404046258c720202002c625000918a631480048ceb0d4c33a48698e3a21a233bc3590ced246e157891a91af1d1449e477d8f061df22b9c4b511ad069602281a481cf010c073455f86b2157a1bac35306e90b2e15482ca8abb0d642ae456186b21582219c357086510be1ab842e88630d5c21842cd85520b32164c2a90591016e020805a85db011c17642eb808e0baa174c04705d10dce1a9837281d3010c074438386c215ca16fc2950cc1017e15882de8093012402f435b86b60e0a078c04b01e106ae02681aa8adf0d842b7444386be110a1cec2b507390b8615882e08ae30d842b8446f856e11ba220c35f08810bd615982f485e30acc17842f385660bca495c2131255239609088e491970d7c46549858aa2116424949839232179246ac5c705de129231dc63b0101190e00288d50c8519862e2860a851b1984146498187a225fe2d584868c3f187c002497d857a0bfa4bdc4cf09aa20fa4bcc1c703e925de20e860a92eb119c0bd4973846e08d404a497181fe096a4b7c1c504c125b615c83a28d33071c0bd46778642157433b86a50d3125ae12f81f292d30f9c3034967869a0d3c0fb49658096013437585c504a51ae63c186b888a7162c229858c92c716bc2804961839209824afc5cd0bc125761a2834d0b1d256e054803c92b314e4244495789f209824aac11104c5254e2168429110125461d083a2879f0f3c040494f88c6171c25743cf8c6a1a8c32643c9879216b41e7464f8d4a193a330c661010118ee34d863a929b140c2f0494b869a104a4a4c3eb04c521e6034812685c70ac4171477d8efa21e438b4947822a10624a2c5650a5a163a4a1c38707450e862d183a108f50fa61f483e7078d25061a38345061924fe0e78264927b1cfc43c87128fcf1f9c26c84c10e9d1f9e3a084c30fcd24ee14d829d012924e62f289378b3e0e8a49ac387076924ce199841292630dac2c1441b89c2120220bc41b064e105a497c5cd0bc9249623189248d731ae404a457388c611942b9492d8b9616c2495c4fd03a524a62e685f8924f168c1d8466b8d4219aa316c6a10c5924962e08567094919fe33f832092470db418049218ba6247e13585e4923b09ac42f491b88be118443049198b3e0e92484c2bd1211245e0d08494922b0b9c24a46378c6e0202489c0810d021a8c31a4911870e0e92487c0c5074924360ca82449217136c24146798cf20c82484c45908ed241e15e84c908f924160ce81ae920701440da48f3817a23ca480c47b0b460e9a47fc2bd075123f615c83a891f70b6c24348f9830a06d247bc2290cf7099c15346278642189c33d48f580e207ea479c139022523c602c80f891df0b6424248ed8b3a11e2475c4630b8e0bbc26e84aa91d311e42ce85e291cf04e4088467586d20dc419080630cea1a8c31748e581720fac08848e381020a3c330c63b0d361982470c50f0bc5237e23182d509ba121246ec52b0b11236e2b184690949236629484650901187630e86750641235e22c847891ab1a9430f48d386e2160a468c26307de182a467c5cd0bc5233627684f108ed232e09e83ef088523261c383b28bfb0bfc04f82fc8bf717f42ca85fa8b37166c2d085f8918f206c3098814918b184c44a48c38b421792460c8b3012a22fe08188bd8526098a459c1c1116522ee16a848091730bbc1e848b788ce120a45ac677064122ce14882609163099c3c948af907209cc3b548ad8f4e14d43d548ab8c1e22a621c85c30c0d229e0e28264914b108c2fc44ef83c607ac27781bc90d31ca439987350e2a183c43448a388c61202450c18d0489227e0ca85430905227617785c70799226e2e6851d0bc522662e985e4912f116425a847a912b14f42f64893870e0e9a324c6a50c91224606b888a911f150c2f646578d4a195a3dfc7bf0031223636787f30129222e1ca80c291131df435c8018910f183c3d248858e1e183c3824883827a0442440c081064218dc352867690ff0e4415c83ac90d317b4299886890fb08bc43dc5510af921e620383f7066921de139879a90eb0e441e3487381b60912438c06903f518fe339862b810218ac31f486f8a720654241486d83f607dc0b881d68c470014040861f0d4a18da310c0050c461882435c39707a121a61fc840b0669219e1d28865818a0912431c2c310c3001419086210d4219e242fc5d30bc513960fd819509c9217612f81f690b70af41d1485982e2074c198c3310031) (q (ReplayFast.packedGroup 6 0x9cc1534ae18b92069c1294adb95b61202317c6350c5e018a565c5d515952b7e1c383b09597175c440405188f601445654add88d216c24c8c5d70be90dc61b8899095b700ec02f4ad985ce124256bc36b09ae160256ac5130af92b4e1c885b095a314d42f64acd841e2b32567c7bb12de1b3a566c17503a52b2e15c830e95930ba4550c6710cf118fe2498491034618fc174438f8a162a821c6c38d071e2182563c1cf02f5188e07280e30c452b1616a8485158716bc1d64ac18bc2173c2e8867e957f143c55582bd0b3a11da55ec4c505ce16fc17f830105720d8c240858908ae152c2484abb8b7a108c2fa4ab98a1e24724dec5bd076226f42fa4ab78a3a26ca55ac19512b12ace23b85a307452ac6233886e954b1cb406c8aa4955f03b41cc889c955b03541224aab8a1e1782554c39b0b612a9e3f182ef10452a9639680d50d592a8e231886e9543116c4d94a9f9456218a54ec0d901aa1afa54dc0c512191d7e11f875e848309041c585a89533082c10281ae952f174c13785e4952b04ac07c4a9388b611da548c5650c052a3e05081b4951b035406c8664951719e422e862095131aac38d888092e3169c1c58970950f086c14282a6950b19e43388881085a0ba253ec195048a031453e8a289507137c2e4846b034e129a540c2c70312240253fc56b0c15149629283210d2529f62338a6494f70e241d14a79907e20c4308884494ef016417f4a758e52035406c86d294e717142d84a71888a186a537c5150bc129b61a98357089129ae15682a9074529a64ff82ca94cf1a041b94a2b88ba28aa532c50311fa121a531c46314c313742414a5f937e27dc44047638ec61acc3ae888094bb1ff43e486d91101296e1cb85b094b3171430348b98b8e22e252bc15b0e9529562a6849091f3014c47c4a5382ae1892528c2e90929293e02f8a4d88ce121a525c4e100bd29260a78732948f014c0c481b4948b152c46a882c9487056c41c4165836a05940d94a4182b61c3a51fc1a5036527064e081b293c3276c4f085110cf928f6288850508ea19fc314838b01920e9a51dc57d0b06082c489c91306e528e64068017001a005436746df8fe61b7a51bc5c50c092676519899c8447088c0da4a35933214ec3d54a318a7a151c5184a338a6a1504518c805002e003400a8018933b20fc3ff853b002e00344ce4a2f8b722322516c225045e1d6a515c18108f128a606a80d91111289e0ad8788944b05f44d14a2382b61bca4d5c58313560dc431b4a21836a06cc32881650349007e0d7801f0365287e06a80d90d9128763b581951061286e07b81b4943301640d84a17818a03dc0da8a1582fa0912443c8870f61284e307860d106928461a983590b01283e19c83a8941b056c3ce4a0b856a0adc2d84a09843a16042c1820b140f11d40d74a058cfe18743148667140708fc3af82ca94030cf41d449ff80a600ac0da442f93b218ec3458911085d27f64ec842e93f717bc4fcc4450c3127de15682a9074d27d610d827f054d27ce3d8860d0f5527c6344842e93df17644f449ed871210841f24643870e0e2c32180e893d718dc4cd861e93d304b409785f882c30f3c0b049e786b20d5c2fa49e5847e2792145c5d9084e0a2a4f2c18108ba0e842d449ab8b0615f41b489aa93c7176414485550bed27864ed847d058619f24efc745001a005c00a869a93bb15442dd85f493b7141422d847893b30e241d249d78b02111c2fd49d58a9e14142be428b851617e220dc2d10835274e141867a93a30b4426e8480939f053c39849cd8b7a20aa4e5c479035e115c0ce84a69393183c4e3c15b106d27160348048935b0a0c4d649c3899611e236fc00d0dbd27060ce80e104a526663cf8998931300344c449bf8086010407c49bd85ca152c25249bb850a0a1c31249b986ea187434049b78c521a1a4dac5d9050622924d9c18708f126c60ad814f0e5126be06683a4935b17644d449ab8a9e19f2452c5bd114926a62dd85510bed269e312867105d5262e0b985b0930f00344c541bb801a261a07fc0810c76196432581bb01fe09724d2c421084e22024d1c05909ae06d24d0c1b908c205b24cfc7650ee214ec4c7c00d131d267600a86a293370e2c1d24999802e005400686c0932f0f8c07f499581b2035436249078a26241a4c9c0810d3a15724c8c369110125f6268897c931f005400b8696931b140c2c1486582fa219233dc2210cf5262e00b80151111262600b80150d491b7e00b86de930f005c00a86c4927b0afc1d448b5844a160a434c3550c7e0bb23edc2290b051f5e28184788fa71f4c38a82670e2d0d2624284830692017a3e9c26904e21d623e7c18703691f3641884cf0e951f2e03481f28f8f1f143fc86d50c451f0e10f850711011efe2b584690a011eee08282628f7311942d847b58e3a098a3ccc29504c11d7e22e85a88e7f1d342878750895b0fac13244a9895216ac256471d821e0cba37cc7f3038a072400686df802a1afa36ec1c1038a1a4404a46db8e4621a200cc6df00311b4e36b87b88d9f1b9c3da46c98d521be2362c6e30f311b0635e875e8d7f1b3c3df46b58da61cfa356c6dd0e391a9635686be8d471b6c35246a18dd61a8a34dc6b10d411a5e35a869a8d1b1b1434b43358d960cd2332c6c90d1900fe01f86648567013c15942f586ba0bd2178c35d05e1) (ReplayFast.packedGroup 6 0x2e6e0668b26901b09841958093065a0c8c3cf814f0e461eec40681710b0e074a406c79f047a02242ba809304761fec2ee832b012204440f987650d97145c2a4c2730bd107ce11e85750d960244044832d06461b7403680d903f624342a4411f8dfe08f42ba8093011209f412f879f047608f411787fb06560cb41918ae30eca053c39181050b0e091408f81f28ff71e7c40687fb06560cb419186ff029e2e6a58dcb1b03492e7608d83a4973710243914b99945606925c7c19103320e5415a4b8b84ee24ba402c273125d1a465808636847b1a444068b8b047a201430985ec97171e7c3fdcb8f0ff51a463cf823d0d960cac0488089065a0c8c5c5827304d609d43b289870e461a4412180d501b21b745cbc12503f11a463488244972b04145ca87ba8d23064c0c68691020a2e241324b958492030a5c5cb8b0bc92e4e0be8872971b05743154b8983da049a400c2bd1271161e0c681930d2108f6402832b0a061d1411e8587100214e45198765101a1e7c11082731719200611e87450ffe1e7c5c48765030e20025c4c8050a060cac5c94ae595ca11e2400c8090ffe12c4281835d06c208842b98801035e26cc0ce845717112e4615e847c847b20243a28b910a062014195823d172728c45648b8b0bc12416281895e847b1e7c3ff84cf0a061d940c382210ae62004482823c9723140c402832b0a7228cc3b2880d0f3e09cc5c585e2971f056c37f4b8b86560cb41af832306c2174c2e68b8b130d089e1138880971b0d7c1b082a7119e09f4304881097170b7c4084b898b9212ba5c3c41107fa005a5bbc75112f6213243dc7570e9e21ec3a848a796ee0714453818d069a07e2453c8a7002e25bc0e2846d031a091c0bd4b8581ea06ca5b9c4cb03120b1c5b94b838e8e205c267881c94cf0af430e8a669207240c0574b8182fa11e25bfc841109a143c4294b7d831e20f40fc48fb831e151447d4b7b8e9608bc41a4b798b9a229241ec53110792dde008806911812dd62a38533002d211e0c68872907b151400b44b38966211c41e84bf107d211e25c84cb108d12ce3a6875109661d3a5b9c50f08f92dc61a685ec9267215441b86111099248e02b892286530ca449948a78212229a540c0cf1501266e064899a96df175c21085f50aee11225b6c385074919d633a81e68c87190c2484b6b832a21ca5b4c19104892d9e2fc820d0be92d96040869c9497121c241834714952d8e294848296c3042413146478a5617b2074c63b0c8e03a25afc5370a5228e21e7c3cf02bd2d760c681930d9d1f3e26887ce959314fc2968a38958f072429685630a012afe2d784809477011451d4a8585562a124b8c38912e128162648abe8c870aac56442ad855a190a3dac00f0f691f0e2368ac6847b0d741b084a8847308e4043823c85530aa4502423184621f0a4f5c9f713d528ee5088a3a96b70d5c2174a8586ae2a12504c4cb141125c62cf897096970aa45a54b478b7a2d1a576c35915d90dc61a9837095f70d5c57d46238086188a4a9c35712a526961ab89a495930d5c5644af58bae2bd21c6c2ad0719190e021864295131c8454449a1847e2682484c4b71211242e231890a93db175c4f649d188c6274220dc537083521a60238868933f28c44cf4b4d8b962d3258bc4df162d2c6629a8b18953b036c54e4a318a6628c2519c52f1465263e3b2898e930f1e0c4c341bb901206ea17ac04f05e90bce02782f284bb03ec091825d036e07da5acc2a704fe05743124b2d902200345964a5587120e2c3148a5496af05d40d54a558ce619fc1748a5496ab12fc11781ae96a707241324b2d9022005c00a86a08f6b043c009800906661ed4596826496a316ac2414ac9884610845644b4f8a5e17b2178c04f05e12d361cc80ed07a1245625b845912290db61b6830296970aec160886096930af423d4b47884622942cf83b0968b00e402f4b338e5603645994b43852a18125a0c39d0b612cfe305825107a10b861d6834705c12cf613787189677145c46740f1817a03c259cc5bb050a2cde2ad85f6966b03643604b338d4603543954b3184e6226a597c7a104521d9a596c21103a504e622c84b308f103c609c80f0931310dc303403180620b8a391c72313112cae404853b0a5606ea594ca65164d296e2e18a5a92f314b44bc4b2792321782592c5cf0a12178a591c3a70b4611da590c5a508f12c7e1b584489517116c5454b1d8aa2124a58dc6510c492c6626d88a29547136c5514b178ac611a446a4b158ac611a42534b1396261e42588c79116221e2c267873896232c443c984b10f221ce426a84c309b21e3c3c6877f0a6a118c45d84810f0a0ae44a183a30f0e0e142e385b096231e44588878f1627135439c4b1189621e443bc87390986133c3c6878b08c609cc4378758813f027404f8582859b0084166492589b62492587c0cd12212c362e7850d0bc510ce313868b08652c2e3448430961314240c08860960f143c2be4b058a1e11da581c0f916030324067861e95ff16b41d64afd8ba2179257dc425083e220257ccae508ed2bde0d98157054e08240a388e295eb10a42de8af38aa217d2578c285050e2202577c50715dd1f0e10f87c311022bbe2e785e295db15542a7888095d7015c1b78ae695d30a144d440e78166039a573c4bd05ce0c024c2c4b313092b962ce85e095c7))) (q (ReplayFast.packedGroup 6 0x5740a586a70dee03144eb8707098e0e844ed83a30586309c21089a515da30fa4ebc70d02ba052c35386f70dde13541178371048a275c5b7819515da146437843718296135411781af13ae0a9c2c1820b0a9e30d41b846878c5626943438b9e989314545764c478412124a2a3c5471331311620883fd133130ee2fb8c3b0bf1089e586822698872f8c3944c418ce608dc43845598ab219e261fc21f13ad2f7e5ef8b18987b2db42d84c3b884e2bb261cc41107fa2f1261bc465090530d62eb8421054217e25c7c2d5171e237a619c2d5048a2e3e5c783ac976b11945da44c98992144c1b587da98630e141e34c2f899a23fa256c35906ae17ea038c12700e207b4256841281a71e9460c80d30e5130b644b87a8984b0984612826498571dd413587589853064c1984c278bf617e42eb8aec984b04ec0884c238a561b7a321c10516a600522f8c459096a225c15e82c30be2057460045f18baa17c43214c2184d609cc3c88773048a1e7c0c986c4982706246094c1f83220664362401f803e016a60ec1930489306e28f8b8d0cfd2f762fc85fb0b3e156c0a58bdc97630fe45d8489f89ba118c44f4c19844209c41534b8d82962e3260bc6c103261d6a049c09305d530562e68a6f15d92f760ae8acb08920ce41d14b4784422b8a320c2c31285034e20883fd174e250c15c8bdc804f0e8c33c8027071619040694aa1875e2d1c5f383551541304e163847a979b01b4093803d07d62f32608c76d057a1d82607c19903221a6a5f6cbed0489303615e889685c30b8401d83ac98170c2c1794c09870a0ec2603c13307650fc61f8839c980b0b54270830c83e707cc392416f82de282a601c2e705fd30062fb8b390aae26925ffc59d0be2124a5fecb71106a14ac1fe8ba697f714e45abc6c703f5083e1078b5697f30a9c11683ce97ef2b2c2d4409b81360f3a5fac17517dd21e6173871e876f010c02383b68c8b003c08288790129039e53682870846244451780e702ba19144dd4bf38a6a13842414bf18a8629320bac25302ea09825f7c25304c2083c0d54bed832206643604beb84ea17925f4c423145d2f9e2118ade934f0d544d346b5800e1ad25a3c2ab168e1f025f2c043008e24d43684aa1884622945a38943089217542eb82eb06722a825f1c275125d2f860c0862097bf0d1c5ed4951833a085c0d748ff857a254447f4bdd963214bc30c85ec97b72c6429a805f0076242a5eccb670cee17d25ebc5c903520a4412948cb873203b406188cb1699161e1cc80ed0b0e030a5e0c46b17812f56017803b062127364e6885497a700e42424bc5801a005c5e24b1b808a2c6a182c60d06092f462988486979f10f43054bcd868e104a5e5c2dd032e121a5e4c7730a7e14b40dd4bc7887a180a5e2c0150d912f0e0068015002e1a8a560c1c90f7d02b62c480ad0b150c16492853516320bc41828ac09783069c2554bbf8f720b6a5dec4410c152eee1178ad690b7166442d4bb98ad611a42574bb787fa10440dd4bb58a5e121a5d9c54b16852ec62058ba6975f0a54129423b873e07cc11d4bad85b612125d5c3990b612ea60068015002e1ad25d3c015001a005c3694ba589b2133c3f24b9f86ea112216dc2dd05b60cd45c3c015002e0ac25c0c46309ba22ec1fc8a3296fb119c2d84b7585b615142444b738c1e18444274ac7928a06ea560c56709be162251ac0170d1926063d5852b146925ce26c84d50fd1013e025804f079924ee37f86070c0a10fc2b4c5690129230640a84090e49229e41d886b88121cd241ec53307fa1b7a408c27d0c0d202613e89768fff03c413147fb887a21aa3fbc5bf10251fce2b384a68f6f16542f2408981122e1a3cfc089114d1e0e0448b748ecb022441e474581122df2006c089001900560448014802f022400b46ff811224ea363c08912e519ce04488c0812b022404a466188c614e445d4113824e0fac089458791960f2a1b0c95b10e10d7e0448949002a003419a8a0a86bb11a456343518b2e144c26589b2865b0ae4189432b86660fe411d4323903a1cc42078852847b192407e423b903e1ccc20683fb147107ce20783f908161c8a05dc399172902de32280e6812718a4339408981121d12048c2e70761022605b80910ff6177411e85750656024c044832d06461e7c11d80bb047a1e7c117809106be0d84153827d04c61e0c1418661102102ee13a826b04e61c8c4c3876504ca161c0f940b78ff608f41ae835f06a2031405b80d701761bfc3f985030a1e145c48887ff0eca0ea43fb8195057226021a8cba50ff60cac196832306a22e7c3914351974a1fec404823d0162135436387ff0a1e0d442f087f30b3a2e0443946c78ff624343b282730f3d0d4611e88090ff613543db86c706a2143c5158b730bc218a42ce8ac1058611da5cfc2750f3d1bfe195832d0646035c06a86ff0fe62e7c3914ba58f3e1fec11e8ba50a2e1d9428787ff0a06004c2ba809301120cb411d8ba703ae06540fa4ba7847a08bc153827d0122098a5d2c7fb047a0244195832d0646178c2e9898704c609f43cf8ba3845e0a9a5d0c5150bd1047e10481ae81230cac048811f0f06044c05c8ba317421ffa5d1c7fb0ba608f45d285e30a2e2e8a5d2c26d174724343b24ba1823e1fec3c185d3047a2384135879e901b145c2f1411f8dfe047c4064b9f8ff6) (q (ReplayFast.packedGroup 6 0x2fe62fb814702ae2bb2030c14700c12a9e2048aa6946b00540068a3497ef01641af48c5881223142f68b7107ea14ac00a800d002e066c06f8244973f1f4c2028b9f0bd926de22e89b697e317b45b8852b17bb0fd45e24b9f8a662dbe1fa8722954f17b45b8852f07ea1c8c138898e8d6b1c9c3b48195154e2ac455686b49607088447c815702ca18dc3118b028d5b1cb4356876e96ab097c0934a53828e294a51fc165147d209e39980d5104d2ba63cf8ae896671cac3b6879f166609140c98acd0d452cee02080f7141e244a595c05903652bd65b08a3895d327ac1228193159a006256ac4bf045e2d540da81a31227015402c8912954b010402281b28d5b1e7c552824503261ab4566c3f7080e190a097ca87025e2fe2511c4b3107e116455b4993880e0032075c0eb0202030a4aac3f5165617b21b3c36712a522de1148ad48d8b12bc17283b48ab3064c0c686c4885b09cc59d436f845e12e42168ae906dd12f615582af092112e61c3809086df0b9c2a884bd15ea16042be849106760dbc22f888082730ccc4aa4089830e144c09c407188b212e44d9402b8e6e064c0c6869a804f009c015874a80c3055c31b402b805617bc013839f00e22d1c33d8c1910721e24394806102fa09140448a74858b048449f40718bde009c382839f0ed601c441c8061029e05f439482450f0629d2038c027073e310c5f180710f120616135892e80e31e7c53a879f0bba09140c986d3020a01c2069c191116d00ae0158027050e0a1438280d30ed606140bf815713361f1a069c02705061e24382802b029e05f4394879f14ea0912015c5ef004e0e7c03081691071009e0ad86ef004e034c0be824502aa1bb450f802b13261bca015c0d302fa009c38782c5048a05543768a1f018a1764145867b0bee1bc40b189d90dfa1bdc353817d02ba0ea41d282b900560e2c5f8861f0c421c1c31b82c30ab1264e3878089824224fc0444783824a0ff40448783038e07e2413c8270e650b161418a2301a609f40ad817d058a091201bc03700bd009e0ad802692af1c4c39b895f0f761e7c281873f0d36001c62041ad92ae0912013c5dd01a61bdc37e81ad0de224bc4af8be312421bb4379879f186a287c486870708ea142428d8027075103a63b989930e61034e2f7839f01a5010e02180e88707065429c886f0b1a07d40e08382954f1e7c486886f01b2035415b4197832e2fea550c39901da0f2a4c9c79f1329209e06c86ce8f9f1e7c50f41ad900a1c3a069c06101a6056c0d6462f80b213640da46198a1217821a0c51b0bc10c1e12985c90b96209a0d6c70f02d30a8449740d380c2056c37e86f70d4e1c3c38686ef0b9a2f8c490892f0bc21bb437982730de230d42fb815d02961e7c62484ed143e243438384cf185e146c54c868680c301840a787cf00c20c1c39488370daa1fe43a580d30442274c13e8287050a1e24131810504c206dc0b48157054207940f183410c5e00941d441698e961b543e287f9018a033c064824502e21b4c0cc88310f9a06bc0da83a100aa1f1c515845d02d2147c5fb40d3906e1b543fc874b0442055c0a38587035a03dc02c8b5b123217dc59c854b061220cc25887cd01a617242318aa7094906b63a58837035a06d40ce84b10f9a1364261883301a617242318aa70955161e2fc85fb0baa161c07b89188b0f06b40da820b09aa130c4c943078f9e1dac550878905061f3c3b58aa10f1217643a58729106e018436a85f70bf20c1c0ab814707fa10445d385330bda186418484b10f9a11944374309836a2a6407b8b5a860f17642fb854b0bf21d2c36a821716f608b410d8307018a051c5ad43078ed614f42ec874b106e0914450890d143a064c3e686d3150202c41838823070e10b43af87c6860f172c465858707be0c24183858c95431ca436b879f082229d41fe8245174e190c61449eb81aa036400c49578e261cdc3cf80d501b21a6a47fc4ff1599007600e862e8f9f056c03045f18bb217542eb827b0cbe19fa1b8c4d111fd0d7e11087ce816f0e740788add15c22f5c0e940618dde1c1403080b704fa0a0c37982c584c203141d28385070e1c0c2e585b102f2287c4eb40b780c21c143868371018a276438586a70dee1bf40ae83a9074a167c2d185f7058a1c1c26780b7058611e454c84ed0ced0b1606283a50b3e17e41d482b902961a9c37b86fd16321c246008b39058a27ac0aa816301cf287c376406186e21c2c030870d0e0a09f414186f3048a09840b88aa10e0e098c07d89ed050a1a9c2f880e70e06172c5b784df05de2c5c4ab8bd506ee0d7a5b7c5cb099e09840b886a70dee1bf43848bef0ae603b436481930de20e3c60d4aa183321b243dd89d782aa1bb22f8c70d0e0a1a9c1ef86fb185e1c1c07381990e061b242e5858680c31c340308707099e1c1412286a70dee1bf447f86fb016e1c2455084df0e062c5c17785f112af171c5e088cb0d9117c65ea837702aa2f141fe86ec816f17c45ee40618e0a052c37b86fd048a06440ca81990de21b24110815513a60a9c37686f3186a04143da812704ca10445ca80bb00c206dc5e283850e06079c27583a50746108c464833d016e19e21b8c5750e0a18641b883eb84fa0a0c37982630bda2dc41f5895717890dc638686a70dee05744eb89d9074a0ea42cf8c3b067a0dc437749d78e1a) (ReplayFast.packedGroup 6 0xc241c3872b08c616c41f8826304ca10141fa89110e4603cc27e82470d891a4607d8307095a055c0a3814f09aa009c222822f07d6102420283f514d61cb439185510d2213ac2be85810bf6175c583833b03462a224a7c0390489244e1f58b23004d02de01383eb050602dc59984090e2d02de55385c909160a14143827d004e111407d822f07d6098405b8acb09aa0c1c5088b3315c2016402a86350d0204742a589131376118c2d8838507320e94062824502fa05c40cc81af056606744a749bb88121caa489c22f142226ec32883eb050a09f44898a3c95c328fc3288a52816f09f41318aa70b9203ec11780f115c2094c0ce804d016e13540d7817d048a031405c8a0b01b224445c8c14f0e4d02de553839f04fa009c05b8b7f96661cc21f8c0c107e102de13182610b921eec5b086d9016d2cce0a780fa954f009c07d83eb1666053c1838aa708121cb25afc00d002e282a553c4d5045e03ec5088285050e009c2228551097a2a9a599c3eb164703ec565c409139d2a9e2be85810d220cec0ab8aca94db09145e9834887d715d40d685b50ea615d40d685b510a608bc1f58791050609ac15343eb8aea06b42da80fb10a6053c39885ef139a10b43b980e90176156412240fb81f616d438641198586144459140fb804e15d40d683eb02321bcc134857501f618ee5d186ee823315d40d681190c7529561c38a54844f08641134041899a2e4200ec041003909ee2da827a8d0f29b43434a558b322952113c273044d1b162dc86c4950b011c5424a8b911e2a9a04cc61317e1007604c801c855f0abc545493b8b8a24ea4aac61312a9065e0038196960f16545ff45bd8b7a2f9a25cc5bf0971269e02389a6922b16fc48a4af584ea1eda330c4db0cc123ee23388fa9543172c5504ae988022ec256ac5c3179d2b262e18bc6954b17145d74a6f8b822ee2534c5c917810cae1cf832a8a7b14f45644a5d8a6a2d7a522c70d09aa1bba08cc1ad01f61bbc08a8027045e306415386f10236244438185cb07ea046429981c90bda3094228844f154128f6204840507ea1c544b087229227022451e487d88121c4a07dc0fb035a18ee01383eb88121bb2183c041008a1abc117813989aa06ca08ec57d0b020cec1b940fb85061bcc38681ad054203ea08cc40517b903be02580ef012903ee37784d504fa098413183eb045e04541438285004e11140a981390e12172437784d501f604641d780f104a606740d7817d048a0314488411989aa06dc37e86f70d4e1c0c08e80c5023209140be8171035e078c0ce86f1060e064c07686c8823b18ec345891913fa17d41b78aed023a0ea21b7c38907c904e637e86a7050e0a1431a8681045e1bdc13e8027088a122c2a8857d0b020cec5658373080a0fd4228844f05ee0dbc5e282f30e062d341e480ef0271047619f811c90f7051c4ec8a5e8db32d8413081c90be3101c0dd427b8bee17e42aa8b5a835b21ec0d687550faa202c429884f045e135443e8913054e053c13d85550afa17dc2c0833b123217c407b81e1036909ee3aa86e50faa202c42989130612210c1178157028e053c1538027088a0184529863d0ca21b643ba827b032a176412285f9018a2d6a36cc4d5147e2cec07b858316b607842c3430989aa08bc0ab8147029e0a9c01384450db217dc2fc855516b60c240308181160128f60c38513173206ba489c2830f260a1c142827d10a61354117884b10161b940138445029e055c4dd8651130a1dd4489884308c628fc02c8b3b01ea1fb44d3858109ba24d452249138a26244a4c2c73312c2101c57a49139456160c0d28b3b036521f60d6870e8db31b6428885130be11b662ce89b30b0611dc19c85f0835b009c0d68a3c8a9f2ba43b8412f825e17e20d6c5cd1226153c357873d17c610b453787370db206540d682450e72031414189d917f11b6639f895e8a9f244c2e6887b045e153c36c84d513ce05a42fb8a6b154a15540ab8147045e018460a89d901ee1f260b28b008db3053c11786d9168e0a9c13589ac8db3053c141842d1359153e013898510fa1734537822f09aa279c2fb85f9028e055c2a7855512be143c2bb86d90f9229745298953071227643358869074603dc1808a6890fb10b40a7828310f926162e68b7f0bc1244e37785cd045e244c5f5842d15aa0a9c135898495ab10b42e68beb0506261204dc0410135244e489826b0b9a10b45f5802710fb257c287887c93ab143c4af49138b9a178c287870690f7009c222887b13aa1d5437287d51016213c25f822f0aa216042be833b0d2216742ea85d7092619f40d180608d23154425f822f0afa160419d89a913ba2ce4143891302ca055c3488b5a93ab009c4ea8a3d97c61cbc497827304d62ccc3b84a23832a06b24eac5cd02d226a24d6c7730f2203a4486487b8e1e21ec38585cd085a26b45f589858de21bcc37687cf121921ee583887b091612cc01384450eaa1b943ea880b1086213c1178551150226144ea85810afa068c0d0833b1446175c33e806094470cec4d4828715aa11d453d8a3c90f7122c013887b0ea2288c3b88be30e5e24bc1358b3395d21e3a3ffc7ff17dd21ee24584b3125e09d4135842d004e21ec43ecb330f1521ee2e6848b0bde143c43e8bfb10f521f6287887c960f1c3c385848b09661544377822f160e1c1a5fdc29f1351)))) (q (q (ReplayFast.packedGroup 6 0x286a14fc0fb0b6a009c566840707ee09f414f8961066a1b1c0fb81fb0dba05f41c0890285c70b8c1a5c0d900da049a171c0fb0b6a17344f3895f133629ac0138acd080e1e7c027839f05c600fc15986a3099e2a041a082ff125217dc2a582bf08ea0af454c868d00ea0dfc0628a1b042e163c2288127138a0c3a17fc27d04c50b4636381f6857f29ec46682af0cf22f8423d4235800e01b40c98b56831703ec2da85cd12522ce403ac0fb0b6a17344f38027088a055c0a3842e809f2124027807504ea1d5203ac34b0eaa09cc51182730e6d013e0a780fb0b6a21240d68027088a1f2c027807504e6088437280a50fda136402c82a10c5e06cc0be814702ae091406289190bee17e41058b5a814b1ccc05283f714b90296270837f0e661b9c0698827048a066436781050f76099445f8211125602542c680a5024d01d602788490eea17344a680fb0b6a21240d6823509c2013c38a87cb01a601d413e8b61031606643dd869683171384510848905a2263a03ac0fb0b6a21240d6823509c2034c013837f009e1dd42e687150f9617dc0c5854b0332090c2c68697020a049c20380a500e908d6027876101f6062c0be82a50c5d062e02788490eea1c5412280c501aa036434b84671651013e3e580fb0b6a21240d680270bde076429c8aa3032a2434062818b06fe13841c18b5112b2120c11b8235057216bc44986b507ae03bc027896b17e9062e07d85b50f96243406289bf03b2009c42481ad15461ab42618471057e1ccc390818b0e3d0afe07d85b50f96243406289bf03b2009c42481ad15461ab4261819508e21e7c55680d9104e2a34346818b8b9a016459c82a1054a01842fb862f03660594327848f03160afc17f47cb90921f2c4aacc2b116309cc45847cb81f616d442481ad073e14e45518195048a03140ab89550e2e03643e58a2892ab03ec2da89bf004e111414185d904d617e4425814716722d6a424c14f01f616d40138849016e245e204872e9093184c545434b8eaa09ac39c4037869600da3e7cadb09051a46387869104ea09cc13586ed0de21f3c3794559925e1c3a04cc0990e010c4e2038bc2825f17b45b8852b16dd02660978559016e0262097c70f025e0614379412f86261bb438785cd01f616d40d689170ab2111409782730de21e7c50f884905220a4c4aa86c7012a01a4093894d10b9255600780070d91212642486ec825f0c4c38785cd0dfa1a9c07d85b5025e1bba48bc701016e245c2ac809981321c2a48bc55904fa0a0c379870f17c624bc37682731093101c43e86f08ab303ec2da80270e010fae26786ee8647279c33e89f117b10c4e5f1870e81f70c4c07d85dd073e1fac19140fb903a02dc426831301f617bc1f5873112aa009c2dd89cd10922c5c5db43eb903a1c3406683eb004e16641d243eb8626207405b855886270c4c4ca434997462132174c2e9122d0c4e429875306262f8c5a38349030a1e421a4c7310ee603a41f582448627173413e82830f222c8c2f2402d85aa0c4c18680ab009200bc0168ac481f726541a48955109a03ec200881c91ef0a0c47b49ad84520a9a4cac83702b61c324b5c2930d8d15664aa884c869325ac1a487910ea615644e987730fd62dac398496b86921e4438687530ab2207405b814f109a1cc44e987730a720654122899501b21f2e2338a4a86931d4c1a4870d04aa15643e5814f13591f2e5a3885286930d242ac827d0f961fac39847cb8f9621ca3f5c14f0e190d263f5870d04fa09543a980590ab2053c39889ad044225ac06280d5132a0d2460f8467105629b42e584b11383270407c496b848a1f2e3dd8c1e8693207440387eb0dc21c340a787310ab20a1414380590fa203544ca80d9183e119c1a484b11605156638689c70ab21e440c288528ab31d4c42088530e1a2cec5a3896b0ab22b8440e4559968e1dcc37180b717c62ccc426873101d20a4c14880bb0d8e02542ac806916aa1f2a59dc27d1082214c599c70d029e2cc436c496b8ea61fac429884112d62074420870d16622b82591c27304ea1b663b986d90e612b863b9814f0e620fac439496b8bde273441588530b9a1b8c38681ad17d62cc439880e90ee62b84424835d16460a4c14886c7012a01a41f5896b024d2c8e5b085f095c30af402c84d118052b2e29b848088bf117c2484aa78f3e2a744864a9b8a362bc2544c47505fd28f63cf8a9c944311945b149bb88c6136c485848114d2244e01d82b090fb25845b08bc48d8b10341fd86428d2309cc48686f08cab037406b86c8808f1c6c4a98726808b011c0228494895b195434f43eb959a1562184c51b08ed02de1f580fb0b6a009c05b8b3310f909ee27f817908dd03ee3a980b781f602dc2da89c707d6102405b85b516fd02de07d822f07d617740138445016e244c0a7814702ae12b415383070d22102453587170fa60c242ec872b153609ea348c6c5004e111448984d5016e03ec25683070d22122c4dd85030b92053c1f585dd0bda11442278409080a0fd45508a6b184a1c8c18481cf15ba1cac35283850332219a362c0fb12260c1c11780b7054e12b40a7802707d61774362840914d61c9c3e9830912222a6c39546c5804e0fac20486c4937703ec0a3822f0b0615f42aa8a5316762882362c3eb016e244c34885c901f60c1c256814f004e17741cf871b0e4e) (q (ReplayFast.packedGroup 6 0xa9c0508049004a06b40138445012e1b9439987d50eaa2a1c110804f14a61dd406280c9019e1884486879f159a01bc42186cf0526133c0c0845d0fae08d2000c0fb0b6a0124000802593ce17344054001808e24bc06182a302ae0764142828704aa053c07d85b5009206b40238027088a02dc37287d50eaa294c0308671000203dc580817f02ca18bc26787ed014a210a000c0810d3a195c33486310b6a24645ad85f500020c6c1d2855d0b460e2c1c384c3008623e447882e90c3d00060808063003a000401280f91126010a080c10109da148c267818703c606bc0b384ee820307ac0f4817f09e606f2061c0fb0b6a009c024814f04fa01bc04bc047125d01be4c28774809f16d448c8b5b0bf1012607d85b5004e02dc1cf814f122e184c56886131189011e0a780fb0b6a009c05b804700921cbc38b826b0e66184c5cf404981f616d40138409008e013c07d85b5004e02dc0d6895500921f5437288430dce1e4c14185d900de025c0be8b5d020e04043aa853d0d8e133c540810701620764203825d002a169411f8b2109d611ec31482c30d2a149a04bc06f00eb0484122406f81f616d4023804912aa06b4013806f031a0fdc203853d002e071c0fc8125048901be07d85b5009e01244218755099e2a0402387930bb20a0c2fc85f70a9625540138827048a2d7405887930bb21b9440585b5024e0fdc20381f103da00542758963018603b441683870c82250c21482bd05510126135804712aa1ce4024818d00dd012607d85b5008e09ac39c804912aa06b403a817d0326222400780b1017a040436380fb0b6a009c0d6826b008e013c3c585cd13ce1dec35b834116222a0421782bd0efe0dfc02489550efa048c275852d03ee0a840e184fd125217dc35c84530b1e107454c8097015e11444a9830b07921e1a03ac04704d628a4122406f81f616d4023826b1622013c3c58a81009217341a0877b0d6e279c4aa81ad004e1df4091899b0bc214b421781fb08ea0a8410b89290bee286c54c8074809303ec023826b1622013c3c585b50b9a279c4aa81ad004e01240c687390efa11b454083410ef61adc3be899b0bc2071c4bc842f08ea25440bd4049808e09ac5148955183a222412280fb0b6a009c0d6826b009e1e2c2e689e70ef61adc1a0873916222a04058842f057a1dfc1bf82b912aa049c0f8806903de012415089290bee10742a584530b1e137c228830f15420bd2023c0fb0b6a009c05b804700de1cbc309812e80df011c07d85b50812009a023c04700de1ccc139871480df011c07d85b5035a013c037812910161b9442187750eaa03ec2da8027088a133c1108187036a01541508a1b1232051c2c385f715322d6a094c10504e604a406280d90d2e03ec2da804f04e608b42e686b3054217dc0c5854b15061dba094c27301f616d4084802702520a46203898e8253048c02782730eda1734082810301f616d401384eb02521a5c00382bf04fa097c2fb854b13361784281850108d209143b7817d005630343b0829106fe0a7c04a42bf800e13ac13985cd009e03ec2da802704c2073404a8381133617841508737053f03ec2da85cd0bee025c00d876d06821d7435989e7099e10bc608847500ba2a64057887b042e286a094c5b50b9a073c236826104fa17dc2a589050a0101be07d85b5004e01bc0948127104e24fc20382e2825304a4023806f053e1d5403780fb0b6a202c0628919008e1dd40278843099e061c0ab838f12020b0c131827d0bee2a6443d429f8eaa1dd4027884301f616d401384cf030e101c3ba82210dce03ec2da802707ee286c51c8911127e0cc405d882c80df011c037422d98220ea2037c06f01b2049c094c0d9006a0912037c27301f616d4013806f01aa1a5c49f83f7021f101c00b406f809e09140cd817104c9011e14f8733120a0a7c38980fb0b6a0a7c39985cd009e1cac1a086ab0e361c840d68027073e133c540806f02520d2c00780b1017a042c087842f0d8e0af438f837f045a07ec0fb817d0382072404a8723012e178428482a1125217dc20e854b153225742c6804708a2137c0578c0b079108b6007841900d622cc04a412981f6013c39585b50b9a0d04355871b004e111405b800703260e0c0fd86c70252307406285e112220e94150850907120c8a037c0fb0b6a013c39584cf150217341a086ab0e361c84013839f057e0dec037834b016210bc2f0850908ea0a8449485f7083a152c54c80751436085c116858f008e1144550442f94f60abc23d8b0908ed01be07d85b5004e17341a08445016e001c0c9806f03f61b1c0948245018a055c2f08911074a14241c48af10647062c19142bf96a603ec2da804f0e56133c54085cd06821aac38d8721016e0e7c39183e104c609f449485f7085e0d2c05882af057e0af42f0850908ea19e454c862100ea19dc0d08a1b092a08b4542442f800e064c1c181fb117a1b1a1c1c193006609121a5c0df11421a9214fc0fb0b6a06b4013829f0a5a14fc48282e387ee28e214fc1d901f616d40d6804f004e0fdc2038acd05c60a7c015834b024607e412f895686970d2c07d85b5004e2b343cf869a85c71e7c51c8b5d0d9e072403681f8853f03ec2da899b14d6009c566879f009e17344af89e705c6048c0818235007e1a8c2678a8106820a7c49485f7057e11d454c8075054a) (ReplayFast.packedGroup 6 0x6413e8a4302ef213c2e286e7075e0e7c0b38b73010e181c3028989083a159c51780e104a606ac0bb8013168106e60238ace8087010c0dc8b91081207c20dcc04303d209f400088ab0b860a0413f825903de25940a7815b054626c43e286d50ff201843a584d5133606e43b5828f1062291c30f829f830205944f0829181ee2762147c195121a2ab43c181c28373266c32488f90c3e06e40b2897101ee0e920f7c27d02b607ba143c04714150a1630684110c0a25a42b2825d802a2d7a0f7c8ab0b86284c0f7883484b322ac4e3422d8996081e0c381ae808707a4140827f03d6056c13e8019105a170c41c84390c16152c4548b730faa202c37281570546018431a86810eaa13544cd811d008601643e488f083d7006442941e9803209f40f487930f0e22ac51341e983d207aa0f8c15b104507a60f4827d0002098c0a3815702b60a8c4d887f90daa20dc3a588bf11c6135410481af02fa239412241e9803209f400081e90b8622a421c860f0c16214c037c54b10161b942ba826109fa084c2b78755045e13540a7898500de2bdc49588b700b215f40b8846b10861fb42818a6083d320b43078b710bda098427c81e883d709f400c81eb03e208160ad883483e3006413e8205003209f40ad81f0840b20b43c3860d16e217b44a4852b175107c62e188390c1a07be303860516e210f42b28ba683d72dcc454882d10522dc42f6852b03d30fd45d44133826604dc51740c98fea0322090c3070e861cf409041e3842e08842c7853f0ee5006600c81e3000224843ca41e39242006451385c504fa00044b280190bba04b40f1807703fa0834104820303d209d458889550e2e07ac3c7857d03db143c53e878a83d718440b38605131201a411b856510da14fc4c341e9888a17140f4878f0ef61e045898afd15de2e842c0867d0d060dcc595873883d318443028565029e1df20f1c0190f021adc000815711c5059e30886070c0a10ec2b4412195fa2bbc5d081571101043e2228933109a18144c485650be1006600c8807003209f4087815b0ff1043e000880f06aa0d5c08787f50b860c7c18e831700fe01f403c835906a610e4454860b0c22200c090876302ce053c390416796c21eec13084fd12de264c33241218452145c2bf410f8b722b7a054c3ef110501260e7810e808f036460e403f8a7e08d200cc2a10031008e1318023075e03c4023402396c2059c130401984fa00040a7815b00460984090827d0002053c0ad802304c2098c02482a302ae051c12a839f007e238c106820900320ebc07883f1015226c42e28aa5041e1c4c0f182df0c0a10743088a2f0e5e079607980f509aa27020f1c49f14e5062e2e282df11a2220a054c26116c21eec023896f039225942e281c3121a17a449c80a910621f34503874a8153101c46b8bc3099e281a023c26103161daa00cc14f02b6000401f815704aa0e7c00c89b10e361c9c45486110e5e2bf45778ba10cfa1c4c34184d515ee016408e401984c217745b087bb02ce25bc4b28673003229d4369819312962f34054887080332d843dd896f04c207244b285c502ea22a40238611003215f428781c3121a0c4a0e1c0d9141500664c9801882eb101c5d440479152184402384d511ad011e5bb89eb08e2011a0b3c76b0ed2170c21c860b09fa0a4201fc2610d661aac36a896f03922d843dd8993007d041e26c8b2a804701241518157028e095413e8001020e0ebc2dc8be511c607f410385b901862c3457e8387075e07640ad8157028e053c000826304c203c40b386eb0fb21cd433e867f0f761a243198431004628bc56f85030a2e147407982e510a221141d3817f13760ae442c897f17e9059e1d7826301e209840ec85dd073e070c2e2817502cd070e13183af01e209840ec818a820f07641518157028e053c12a827d000209840db81070dd21bac3ec8735105e238c5b087bb0b9607f457e8b0d018619fc31980230a2e147442888450eae05fc3508859039e05e40ba8017048a038420d80c511e21fba0bfc0d903320912083c27d04c206dc151815b02ae051c0a7800102fe26c438d872711521844083872e82ff09f4130826303b205fc41180f1031717140ba892b05be113c302417f84fa2d8413081b703b209542ee839f0b8604a43e286d511c607f457e8b0d018619fc31980230a2e147441a88310e96059c0b881cf02f2005c0ba82450836038406288f10fc5059e19481d28253170c5b0826103b210e430584fd021e24aa064c7c10da22202024c15b029e09f40648048824320ec3bb873503922d842038b2c81930a8c0ad8157028e053c00080c9075e09f413180f110aa17a428185170a3a1cc442688410f7617145fa8c1f1215032612a86e111c6081c13e87d1106e215406481078a2e2bf45868ba10cfe18cc011406396c21eec3028261073a24ac0bc85b0804707a40f2802300c5040603b828e819324cc454882a818714842f440b795fa2c9444080a58a3617a204bc5d106dd013e57e88c302da2182024c6d9106d011e023890d104a211453c88a91061011e3bb876b0ee21da430888a88003025c02380fb0b6a02940a3814f054e02840008049004a009c22286e50f261f542ec85f70bf208140278a5300c2032406786210c9208fc4cb8258814b01240008283012e1e4a000c04701f616d40008147029e))) (q (ReplayFast.packedGroup 6 0x2e40c5854b0ade15f42818a6280470a544b785c50c2222a430285670ffd00660248a43004601243c9802b0b8a255408a80b7088a1d5402684d5045e051c0ab840707ee28e427580191222250c06280f7143624340d9884308ea0b0c15e8a3a803302dc26a801902ae051c11784450dca1f5440581d9105a10e403780c501ee286c48681650366210c580866f0d0618dc10581a30afa04741768a8880df266c372880b074a0ea448c83850b4e16642d1838913fe01bc47887ed07ae0f1c17282ef109612540d181a101fd01be07a816505590136373884f16e6048411b8072809300ac011826b144e00ac1358023016e25542e28b110e720454152877d09d601340f6878f0c2201245488787083a24440798a2e809b266c3c0877b0d6e2c9c2f080c5019e03dc2cf85d1121a05941d188630f15012630885c5022a10e4548877c8047008c2e28049008e1e7c000829512ca021a024c02b02b622ba011c0230f3e011c56680490097171450540498096013455240238b8a00ac1cf8445052a1e640118b61009224ac139860b087201ba0e8c3850b61070e518899f0a561dc205bc9cf016e10244e341778b8a0a540f24175887e182a074c60d112902de429802b04d61e4413982750e6203a46108043852a1eea015c02b000202dc42b802b0002056c02140b7800200ac3ab80b702ea211205bc00100561f6440786e900320a9c0ab8147043602da0bac1770056000400c8757174621440a787350dd613840ba8777008e065455a8ab1155a0ac20bbc02b000200643ab8ba310a2053c39a87d9101e1ba41cf82a702ae2d1c0a3821704361ddc05b8047108a243429c819501aa23d452786a082eb000401587d9101e1ba400c81470509059e28785e88243171437f81668057053c09089b1024200ac00c817502ee056c5094175805600640ba81779746295a0bac3fd0bda2dc40ad8ba70a5620d2097ca33133a14ac41f4129818a23f2090c02b08120064090872f17461c4a090c02b0c1e1024097410f9236124c279816c814f15940f440338a6e13842c4402b80561ccc4298a430eaa00cc41680190eaa1b9c5d1884f16e60a9c10b82210eea05dc37f8073880e0e041fb8945147100ce00c8a43087217145d1884f16e60a8a015c5c50032043c0ad802b075e16e45f282a7028e055c01987c50ff21ca436b874b044e086c3b58073008e1e7c14a80878f76282a019c01902ae051c15383af0b8a00041cf803317462d1c10d8073052a098c4b280f117ea021c308854f0e5d021e14a85c50c0a078c2b3872e80e716e457e83af17ca250c2f285e914d60cf42e785d30f022202019c019028e0a9c38980730c2200ca039c751043e0482019c5c50d6200641538217075e0e7c019829b052a0afc37f8407086e18041c081e90b1e251427b81d0806717144c48605080e15944ef402b82b60064000802b10461f143fc86d50e521d2c5d1883500660a9c0ab8b47028e085c10d876b016e29e450e8539121a04940fd40338dae1ca436a87f90f8a00641538157168e051c10b821b0ed602dc4188a1d0a7207ec034893a805700641cf802b0e4e1c6c355872108720a9c0a38157042e089c11887150e5e1844389821b016e1cac29c8aa3032a243415481f503f600cc1078073014e037c0438945002603b455281d6805700640158611050e05d45d181c3003205d45d1812912421e3a094c01902ea2e8c094854e82eb1d44357873d0e860aaa015c01902ea0a1c454802b1746070e14a88990f1d00ae3a889ad0d62171421c8603080e00ac1fb81e8805713f427d85b1073200ac122824702f6070a143c82917461d220bac175050e0afe2e282a2850f0a5421c88990f0d05d62e286070b8a262421c86050aca05d20f1c5c50f321eec03181c5050d07462d8839d0012004c06a81d1048a1404294819a821f1cc43a980190002271c15f86110ea61b8c2e2810f0dfe0a8c1c084370c020a9c5a3821703c62b1c3b942bf80320d22087c575021d0a8e1fb82a285570064153814704610aa61bd859308aa0d3c1eb84e48547180c2b2840703d108c65d08afd04610a16153822781862bf41134043829e229a00cc0010086006412dc15b1075006602180010032215c2048259829e1cd2109c3470a82228a0f2c8bf16c20792102c54b12ed07ae25d84d509a6131c3a787410e9a227c39b41e584262ef20dcc5c504b6284c41b874b09aa1eec130817d02e206bc369819d008e05fc129876b125620c4305851313660f04099c4570b6101be2e2826104c606e407883f104a623fc53940438542010c037827d026626c42e2860f02d718144b48b7104b217b2099c27d000225942e281eb0b720e1c1d78409050a04cc5f2820502ae07945178935083a0aac305821302b60d5c0b5878883cb09f40ad874b16f6079212ec0f501e6270212dc60516e217b41fe825989ea07a2102c001081209f42e28965050a0812109c26116c213f40f8c41103d107be27e82130add07ae4e4827d02b620dc2e2860513122dc42f684f5037507a619a825c80df010c1c3801904fa07ac2dc85c503d204cc0f78a2f02b6055c20e80190b8a1f5440586e504fa000441c816b00de182a0b5c00104fe18dc3158b5b16021a3c11f84310bb60f8c2d4816b04b501be037879283df03841298755033a08bc26a8b8483d3) (q (ReplayFast.packedGroup 6 0x1ebc3d5807b0a12047c28d804e823f133c07587a103120b1c37a80f7819e2402027c7ab0f36047c2f781d90a0603ac3d087af022a1aec3ce87970dea013c03dc7a7032a13841228aad01a62cd2027c4cf133610bc239847502b2013c03d8233036a03dc14889b881ef052407b407b8cb6052431a404f82b2266c03d819f03fe08040d880f706ea1a1434186210c7a05b411f8279009d03de22480f713b22444219419f933606bc0da819f0522218208fc7af01d61e8435d879d0f2e1ec42da85cd0dea266c0fa87a7099e2a041a081d30a1e078c217847502b20a7c54c85f70406047a14fc1490d0d0a6e35d879d0f2e031406a80d913b21b040b1886083eb06541228aad018a2ca42338b3483c70d0415e842e81d71ebc22286bb0d7a1e5c06d86f5059e0a8c3ad884703c60a7c122877902fa06540c985d30f4e1b04267803501d61ec430b895f0a06143c284851b0f561b1c0fa879b05c2016431783dd0362172c07688cb033a08041728253124609f44d2892883eb1eac167828b0d761e5c17b840d07f62664154829b057207d43d188a50512056434342a989be158c2c542a38f5e0a8c15487af081a0fec4cc84650556257c15f42ab8a06145c45d84e10f550a8e3cd87af03b20aac26c86f501b60a8c168824502fa18bc0ef8035125e1ec2168c0db0f5e09140c881990d8200d43d888cf172a0212167c5b5057f00d43d842a383b21e9c07f82a285570e5406d8bed0f5e0aa60ec87a701fe133c151c51d15c90a7e1ca8847008e1b0214dcb9302410a3e2e08adc850f12442e28bb2850b2c34061801884bb002c0c88a4a84b72bbc57e8ba102a6220212cc2d7059e2e1a123c76d112e1dba118c97b0e9a131c5bb422d83ee1d6a113c73b0f5201c43d3421f834a0b2433686528423154c0d18496841f0af43cd41f78a66151a0fac3d504860eb20f6c0cf1279079638c852b1889078e42380470d8a1b020eac51704ee17a20e9c5cf0c3106e60668982835719ac342418b8b8e2b4a0b9c54d08bd05c60e7826082df17043f9416b88ca07540e9821104c5051e112822c8227173413a815315fa2a6c2f140ff8f4e1d6c0c3873a81eb06640c882b481e7133c053c187011f1474474408592aa1ebc3ad826d0ef100d620683fb0806103c2e280db10e605f401a839113160214004800f017603ac00a80ed15ba1ee444585b10336048c22b84f709f613fc0fb82170d8e186c259860504fa03d415c808f132a1eb2047c08f0f5e1e9c3d487ab0a1e15ca047c2a708f603fc1358842810b17142068873006a0e444c583fb081e07a42d884ff010a1e64089403590e6036c2e2808f01160a74053813d027e049c4458253006a05ba047c3fb0806110406d8873081a17140f480a704fa0a540478b6b02fe06443dc839517da303c34b867b1111023e2e283fb08061104053829504fa10340f48873081e03cc047884702e205cc0a3856502d625541538b7b02b61bcc37881758cf61bba0a3c5010a0605ac4aa85e903c5023e207808f022503ce2e2840d07f607a4201840f072a03cc2d8861b09f6180a089c6cf0d822484444408f81b621cc20683fb08061714004800d006a02140478441014e0a5408940a787f6100c053408f8b8a023c14e88bf024e23cc09e814704a5021620683fb001a21cc01a80070012036c2e283910b6213ec27f8799010a1bfc0ba8112810b0e44004808501b621cc20683fb0b8a003401a85b109fe1e6408940f5853a171406d8009001e004c1ca86ff075a103c20183fb081a005456e85b109ee13fc0c581ab01da222c091887302fa066c0fb8217046e12cc0dc80f503c7290441c40f590e605f40dc829504fa2654439817d054e03d413581b50efe016437941b98f361cec37a89a30f5506ae20183dc8317036c1ca840d07f600542e285b109f6100c20783ad07aa1104301861b01e710341fd80150b8a0e542d884ff09ee004c007800901b621cc079819b02460b42053c60b0c0e103c20680a70c3505de46f819103320aca0b5c7af0eb61de43d3826d0a3a217a0a3c5c5048e29fc0d54121985a1e9a07fc78d112e1e2a07ac74d10e605f43a8873f098e2b92079c5c51116005412485b109f6182a05bc5b905ce130424a408786b22d942af4075882220f42f640738a5a0032037c39303d100ae2988c3680470b6c565401995fa19e2000c0190002096c00080190056008c3ca826b10ae09a443540238032000412c80010032096c00080190046102442b40238002006401582730eee096c3cf8acd008e1a8200cc02b00de008c00c89b10fa6183c2028b9f0bda09a41fa8533130d008e2e2806f003202dc015840902ae056c152874b00461e2436b87c50ff21354133841107fa1dac5d3828f09d620c40398a17074a0ea408c838914ce2822039c99b00560a94523815b0daa1fe43e28157028e018414f87c680df0064015829504c617140b5860f02b60a944d88177037201d2011ca1317fa17b200cc02b0032008c024879304d21cca024c27504d61c5a011c019149226c405b802b04ea09cc38a829504c61c4c0ab88b30e421aac38d80230e5e135411781470092031407b890d036605943958b010a1e18dc105857c809302dc01582750b8a0a5413987150e261cbc26a822f04ba23c438f80490e5601362878b2680930a544b0890d032a) (ReplayFast.packedGroup 6 0x1f403c880706aa16cc2da85b9101e032454882d11592186a1aac4bf021e0ffc18f831d062e01fc03e8079051e03241a483f30c362a4426b428f821e0d5c1aa83b1004a0e14147880e89af009440744bf9006135c25f402d865200b226bc4d70ffa131c40344d789ae12ec40344d7896200b43ee84d70e8500b61ec802c851f0ffc1f9828f0c3518c617784f88b9317243ce4617897612fa2efc5bf06ae0d542ef44e7887203221a9c35506a618621cdc39b0acd12fe3ce8a11045e1d0a0f6c15b0801043e3ce85c90dfa2834200402d89ce00b2001c003021d018e03181ec80470c9c01143778b7e0242108c4bf042100ce1bb8032835b09ec0d6445588022302222c4450c2d0f7e22283de87b711141ed4415888a1052209c44508250f7622283dc86b711141ad4443888a110a20bc445082d009e22a8026886b10d401343f787ee009a1fac3f5004d0fce1f9802687a70f4c01343d787ae009a1c0c381004d0dfe1bf8026889b1134013443b8876009a21bc437004d10e621c8026889f113c01343ff87fe009a203c407004d101620280268c23184401344038806009a204c409004d112e225802688a3114401344018802009a309c613004d183e307802687b30f64013462b86f62372314c52f117511a62a084688c37005c00a800d0cc917262e486fc8c33136402c83008bbf0ec42d183588b9300043f8435986aa0d6424845c7965e206a256c5330959169e13a85e88adf012444c4027804e1e942d380db0bbd009e01387a50e0a169c2e3856f1076186413a826b048a1ca43c481930b91186649780268be3037460e45df93621c122edc1a10cde29422d3c5a7102917262e3879f0d8a1b4a2e3c7050f4a000440a85c7107600d44d845c78f4a1dac4028026891709dc24541ab86720b240d583728b4f169c38245c1834e05ea2d3c0010f49169623382b682df07fc14d816e8b270d2c16886048b170a6c2d844e782ee035c2734027906e009c3d240df8f06037a099c3350265161e5ce82a68aff14d424c40278e0a009c2b7c9b1006a1c140008814804f20e441d85b5004e1c1440a840f136115b616886028ad70f5420c4569869e159e19a85b08ac717145a1455f8a7e098a0f7c79903de29ca2aec605015a148a071c0e301f1076e0d881db0365153e00981c50f3e309207ac33504a5001e00380f484b3001c12c454d800e244a273c00709cd151e0038c328a7f001c38e42b1800e0ac215bc007056d0cbe003832e8663001c19842b5800e0ad2192c0070649148e00386fe89ff001c36344fb800e19ca04ac007012913e61ea83c680971b24007c04b000e003c00086bf0662056c574400f8d9e000435f892f04ea1a94201800e8097001c02586a089e708942be448b9232179a13dc5b501f507be245827a8317122c0f740cf8316033a147c28f019d089e245822682ef05dc067412189160482123c48b048d05be0b780ce8427084c06744ef91b6033a273cb8f019d13965ef80ce89c7122c5fa44df913e033a26ecbdb019d136e5eb80ce89672b7406744af9702033a256cac1019d12ae53780ce860b0c1406744a994d2033a253c661019d0d761ae80ce894b22e406744a39546033a250c8d5019d127e45180ce893b2c5c067449b962a033a24cc90b019d125e58c80ce891f2494067446f937a033a235caaf019d11a64e880ce88c7298c067445f9506033a22bc9cb019d114e3df80ce8883122c3f3443391be033a218c8eb019d106644e80ce835306a406743e38946033a0d3c1a7019d0bbe17780ce879315b406743838ad6033a1bdc563019d0dbe24e80ce869f11ac067434b8b82033a1a4c5c7019d0cd62e480ce86531374067432389be033a189c48b0add0c2e25780ce85eb12a406742f3894e033a171c4ab019d0b5e25280ce85a3159c06742cf8942033a15fc499019d0aae24f80ce8553126c06742a3891611ba14fc469019d0a6e23180ce8467122c17a42038916138a100c48b05e507fe26d80ce813b122c273408d8a521622045c1af013a06c2041c19508ca2f42008c0010131003e0ad86d2800f07fc354808d0116020c0088007001e1b04000888d08060044003800f029e1a920ffc6a90022001c00786d302b61b020ebc01703ad07d6256856083db181430381ed125609820f6c0130152098a0b6c5d302d9078e27088ba83bf17442f0419f844a23e20c4c02f015d05b6136880c82c709bc497411f8b861812067c7a90e12047c41980011032100c067872c823f1ea40ad870881d71d94526409b854e06bc0da812d0412026a067c14f0e11024e1d983b101c6024a027c04f0f5e03ac3d086bb0f3a1e5c37a895f0f6217842cf85d30b9e17443bc8b2713360e8c06280cf023e1e9c2678a9e809f1ebc07587a10f3a1e5c281804f0eb6147428685170a421e9c3d581630f361384069816d0bca02140bf86c101aa02ec3d1894305722afc5ca416d8bbe174430e89390cce260c01482ca82c71ebc027875b0a3a1e9c290850d01d61e8437a899b03da0a6c03d892f0bca1ec42e98779023f0a543dd8bec80f7077c0f0862e809f1ebc07587a10d761e743cb804f09b201ec3d386f510022a042ef899b03c501ee07587a1032a2ab437a824500b207b406280d901f20e94360812b02c60ab2027c0eb0f421ebc027850f03ea1e9a027c79b0a06))))) (q (q (q (ReplayFast.packedGroup 6 0xb9c3d084b10fee08d441080250ece17b440f82730bca16742e982870f09041e0288107046a20842e2855d0aca1d1c3d080250ece08d441085c5168e09f4303870102b6053c21b86790e490bee3d0823510420bec332843885f7014456887a1046a20840128767103e1d1c2e28811168d08d611a85ed103e1e8401288050ecd08d63d08051004a1d9c2818535103e09cc467409f813e1c02109c4370ad9027e028809f020f2b4440f409f903a1d1c3d080510cda196c0128767044201440b7819d013e041c3ef409f8696014414d82ff083614a433e86de80a300943b38817103a01443d0827301e61d1a03ac2731136205a028c7010e8e1e8440b881d103e014403a80250ece056c1098821069615b421b867705fe2fdc3ef40518e021e840ad80250ece1d1c3d08221103a205c0c3809f0fbe12d422c807506fe0bec41083ef046601c428e8051103e171422583f5080a08d21f7c4390b862a4418f867e87d30fd420286de863f14742a442fb902e01d42ba80250ece2cc4295881e80a301440da409f902e00943b387a10e8e2fdc3804075903a01d43c2881b102e131c01287670a261e842e387470afa152c2b188210132056c01040759036205c26380250ece144c3a38187044a1e842b988f7066a208433d857d04fa152c3024021898e144c0c38225036a11f42c1809f00420bec0d5402580ea00943d042ff85a20c8c2ae427b832a118a012c025027b24843c2413388720f1a03ac81f00ea0c7a054c4790ae604ca035c34905de0fa2012c7a1004a207c342807507ea0554392402580d6208404c80a902b60092054c14f0e4901ae035829514b101ae035841d015204f417f87a1104209ec494413d87ce1a12089c4ff0b1d02a6035813d07de110c34280a9083a1e84410881d102e16d404c86cd0f7a24a4089862a80d7158c300806a863b143c2f0859d138501ae131896f0bfe01ac0c986bf018202f4346406b84c60fbc13081c90dbe04f40e0809500d625bc18e81110d7e2a74344834712b50c7613187a1020a0c72346c4e3154a0aac2d846898f760d3435f819303f51a1640f85ed16e214cc36f40a9954e243405c80a88cfb15b40ad84368cef14ec611452b9036231c2f68b710a5619da057c0af06bf0d8c224423595221b7a039c5c30872181a01fc03f00e608d2109c6430f4202641098817066a0d7c3b38b31030e088440f862f035e1f7c0ce8323093619ca1afc7a106be0a0c3c28213102e0d7433e867f8ce6207a33ec7a105061e1413e86cd0f7a044c3928b610cf3101c36f411384ea2c94089435f8f420d7c40f8b47125e06143b382750f0a18ae3928025880e0fdc012435f8f42084c40b86130c561f7c02c835f112a1d9a315c61306fe0c8c315867387ea101414742138426139433e421383fe0dfc339881f042619e2321c4d510361e842618b8309620a6c26c87df0836190c1bf86790cfb19cc40f46798c2618ac33bc3f50dbd190e2618b83053613643ef84d51036106c25887a10cee207c29a8bf3093e137c3b380d30a9a10544e98784882b1ed432184148cef2e0c26187a10ce724bc336c27309461d9a12ec46704b913e65108bac80f30e441a482ef09f20c8c03c408d86f602322b6c34b0ad918c61a483910c61074615c81d1074519a644b834a8ccb056c38046438c861e82330c51712bd190e40e87010e8e190c40f815b0811190e36f8643004a1d9c13980f3102e05fc1228191001e1eec14a865b925e2082321c2c51539009636f879f0c861be45a9800f0246064c0fc80250a06257c41040258df21e6200cc0250031026e012809a8caf009458d4285804a0a12327c0251371096e012825a822700940894003804a000a217c025085d18fe012886080c30094030463d804a294a00ec02500390abe01282ae8c6f00945c6428d804a0a321e7c025079d18d60128a548c6700945ac4627804a2d2a1c6c0250719188e01286228c4b009431f461d804a26aa0b0c02502c1186e01288808a4b00942924617804a297a190c0250641177e012861c8b93009431345bd804a19f2273c0250cfd135e01286368103009404044bf804a18d221ac0250cf10fb6012862486b30094471435785ce16f21a9c0fb0f590c7e3d0831d8e4a053c3804317844a268a147c99904b3005400b800d0095075e1c38586821f01fc06480d501b21b040c680c5021e1e0c59387ae837f0fb42d8410f8e7606fc1fe810e837f035406c86c1031a140c39d8b970f5a1e7c0df81c703ae10440278406821f1eb402783f6819301fc06a80d900021b240c680c90f061c3a064c00101b20354364879f12421bca03fc6f100021d6a03ec2ef07ae0c32012c5c90dfa2834012807d101e184425f407d821e0d644034025804a201a03cc37f07b210d4177849d04b20c32012c0c900f201f421c8025101d01f63fa80c900f201f43fe8357051d01f603f8803100e01f43ee8617005901fe064807f0fba01f4403407f85aa138446c83e707fe186a03ec74306a61bf2012c10f004901e618f831d062e01fc03e80790b6a16e4273880e819303243ee84bf100e0ffc26b880f07e6186c548834b0b8613042ef87f48193032425f83ff05aa138446c83f30c35135e08783598b6a0092064c8070ffa03241abc4b508b216dc1ac435586fe009a064c4bf07fe0c7c18e831700fe) (q (ReplayFast.packedGroup 6 0x22dc03f857d0d9206342d0850f0e1e228406780de807b019c2db85b90e061bbc21887070d9200f40c9835100fd019e2db85b50e2216e438186ef0dea08bc2cc80ed073211ac55280f50ad60f5c379827d0e02161c060403d8b6a1c4437a85b90e0616dc2d982ef095615d4033803d15aa047c305843914e201b60aa81f10dd900f62d985b70b721c0c17785b50e221bd42558523007a2f1412487fa80cf01b42db85b50e2216e438186f505de12ac15f83c90176148c01e8a5b178900f602e85b70b721c0c177806706f20b4c01e830f143e275c1eb40bb8b66094c077805d14b62f141bc82d3061e0eec2d8406d8b6616dc2da87110b721c0c37786f5045e10c438382ef00860b8c17a85af0a960f2405d86c900da06dc12980ef00ba16dc177858106c6253c18841b78c02092425240bb81da2d3430080f480db1b240c98bd500fe0d8c28987da8087010c522870a808716e438185b700860bbc37d84d90ddd010e2da87110b6e123c1f58706803b1bb42ff871101821bcc0f5806d01d20914385801d00fe1044213829512c22f1200ec17d0dda17fc38882290296010c23186ef148a1c1c3cc81b50a2622dc0db81e708fa2a6419f801c808717fc021871080db1bb42ff871100da00d4380406d8e1e1bb406086f303d617fc38886a70dee0e7c0ae821900fe24343cf870703a60a940a580bb0c3607f411e86c9032601b409381090206104c04a834d068e0d8211ec7bb0532191205dc6f3121a1c1c376879f07c20e244ec83a30ba2077c15e850f0e1608f4224841f0e0622fc05d803f0d9108f6223837507ca1a0c05a823c854b0b0c49b834084332b8c1398b0d04322bf4061848283d7031406d8701019207ac3878273130507ae50f82c5187103a6306864718710306376862b0e0203040ba80c88183030415388990e1e1bbc2ff871104422e8c03f80e90e15030631587010dda17fc38886a70dee09ac13382a50e1e01fc45080e90e1617141228047121a1bbc0f5817d0d921c1c0d78c39016214cc06084590342068c609861f0ab90306259845301822e22315c6ed0bfe00d438845ff8bfe1c3c04c840f0dda05542ac45ff813224bc139826b04ea01fc37986ed0f3e17c436286c88ab315642ff870f013209d420186ec8ab315642ffc401013117f614d85668bf70e4c2b34083810601fa29cc5cb0b590c0629c807e85fb092c4b742cd86020b3417e427b84f601fa0c7c18f00fd0ace00b800d002a0aca2eac86f00fd16861a782b6865f1c0c0008812864b0c9419784128b17145c2be4425884a301a175c4231576162c2fd85a10b3e0bac1d843e993b20fa44fe44d196ce028c26b446188c2068458e430989a20af45408309074517262a58bba820f2c9430d40518aca041c29680508b8f028c5b3868680fb0dfc191807c8b5b0f4c43a458f8e020f4c381458b884226422aec14b02ba135a241c63709cd0e2e1d1838b071218fa106c20d188d117e1a582d10ab90cc62d785ad07220e541c980070906121c16d82d505ba0cc4178809d034e163c4ba4369869e069c19a845f09e108ae11588d280df0cd4037858a843f0da410f457b8a3215ea2c9c5cb16f9007e00f81388b1f13f41854563800e09122a3c34b05ad11de23b8a9308b2158220cc5cf0ba210d2184c5a307160c24217424f89b228620b4c39107aa093a03fc75b00fe1d9c0b481ed0de10f7614a84e2848f108c20041698eb61bc40b4814f0e2905a63ad877500fe1d9c01a88730eee0f740b4824687bb1dd43bb875b030a1d621dec37f07b200b41198c0485c318442c9424f85de10642b18874848f036c1fd8247049e0b840c881990d2e0e54082888b080610341ee898f077a1ee2170c24f048e1d841fd817d0eda151c1c883d30de200d43bb82e1069212cc206898e85c31dcc2da875d0d66225c2b982bb081e1dd42e689290bee14244f484210ab6056430d424f85c2036c1fd819103321a5c1ca8105075a222c1278bbe85c3091c06d82e10722151e2c785fc848f036c0be87730b8e17242a38aff0eda0ae412386690692163c3bb45c98b8e17242e287768b930f542c7c58f0ed1171e2e385c901b605f42a385d50bfb00d43bb45f38572225a2eac7730b1e1da443f82468b930fec01a87770b1e1da41ea839105de106443a813f0886100a2e3c3d90de2056c3ad458f881e100c5bc87748ac704fc221420586d62b5c102844887730a7c280439d8a8214bc00a41bf8ace06fc1dc839c89e30bc418544b78b7a2c2a246c0111025112e22c84b7169104ce1e983910b8604ca15ac3950569109e14a8b6085d7109c1758abb0cde17542de44278be616a4213844a88c705fc0c886c8809f013c38c444b89e20bac3388434884f108c2d183b10b3a123455d40a3814611221f7c71902ae1bb21f4c5c90d150e062018734839f073c61242ff85ce116415e84b9126a245424889090bfa0bf409a820b119a15dc04342fb899a0af4559428784ea09cc13587250ece2a9c3c24235884e10844d285110c39041e30283810a45018e2608ad880a31594548843b0225009603180250f42206c02887670d96207c5b885ed0a5e0fa436f815507fa1c9204fc51704ee233a031c7a100a2027c29a881f004a1d9c139850305f608d441085c50bc6174c3c2829500c5027e028810705f6204c27087df013e) (ReplayFast.packedGroup 6 0x144422e838a81ef0b1c07b42c581e6091215fc21b04320ad2154c1c1048a03cc15a427f87fe2662128c42908dd043e54b810f0e3101fe1358b3c808f011c03f4043808601fa126c2fd00fd08f6553807e8227044c03f41d983b2105211cca3d00fd08de5e5807e844712b403f421b8be201fa10cc54f00fd08561ae807e840b128c03f41fd89be01fa0fdc4a700fd05ae0ec816a8193032403f408583b2021207fc1d901fd00ae015807e83f32d4c03f41f796ea01fa0f8c90d00fd07ae29e807e83cf25bc03f41e391f601fa0eec74500fd076e0ec87b483af076451641d18df201fa0e6c96700fd072627f807e838f258403f41c5916601fa0e0c8a100fd06fe27d807e80d301a403f406580ca01fa0dbc23700fd06ce0e4807e8353071c03f419b8a6601fa0cbc53100fd06560e2807e832707640cd418d83f201fa0bac54500fd05c60fd807e823f217403f41178a5a01fa086c54300fd03d60c6807e81e7064c03f401983a60a9440085e91272057457e801908ea0b1c2de862d0aba016c10d81b481df09cc07940ed8e16206c00087aa81d7015411140e980b2093c0d981db03ba178a06fc21506250326236869881830d0c24f40bf911e01fa05ac1c100fd028e1c484210bae0c642da85f50aaa27b44f484d113b20e8c58f80a307da19743248029022e02d43108a0301f902be2da8af280e7183c46385511041011e2f683f503ed00fe238879b0f5e1eac45681e2806b03ac03f400980121c32017c5ff0de9002600486f4803b144c45a4009807a055401f85ff0e2200f4376801d04fa00243798799117e098c01a823918721eec01e817109fa07343648a1f0c1602540918245083a00bc0574035882221f2004c03d0dda00242ff8711006a1c0400e827d0dde00fc385822f148a1a9c37b827f00e601fc0648047121a0914450870702fa1b240d789db033a094c07080ed0e062324320815d15f501ce01e86ed0bfe1c4401a8701003a09fc140827d0dde00fc385822f148a1a9c133815d0c6618dc316869f18720814275801f033a094c039870708ca1ee40e880bf08c62ed2039c0890ac222da01fc5ff0e2203a401f86ec80db225403f403f82aa00f6039807f00da0144388803f0e1617b42008409007a1c0437684f50dea08a406f827d0b8a180c21c80c081bf01b402887110bda00f427a8a368183075c381407380da17b4299803c80db183c036403f807e01b638880518ab21bd201fc03d0aca184c2e28051007e181202ec439004f0f5c013404384c62344086853f062602540328196807b0fd401e403f80fe1bd414a86f304fa05d201ec405178900262d985b50b6e16e4388870300121c2c168803d0e1e183456480430df600fc38083910966102c5e2404385a218345648323093a117c29d8bc4807f16dc1cf82f709ca216c383403d8dea017438085b70b721c0c004870b0b6a1c44168803d00721bec2ee87b710b61a44383403d8b6e0d3c2da87110b721c0c004870b0dea165401e8beb0dda287c21e843f05361c1c2d780430b2e1bbc55b85e500fe09ac01f86f3172a168201ec5b70b6a1c44004870b0dea0b442ca82df0079019e30884390ad901762da8711006a1bb457a86f480730c8c250400d8a06145c243800b832a01fa004c5b50e2216e438180390872002c00485b70b662eac2b383c1077e00340d386c90dea1bbc37d85751776152c2a3815509d205fc37640398b6a1c4401c827d052a1bcc37a805d0e1e1bbc5d182690dda0074204405d8b6a1c4401c82950de61bd4135827d0c7500e62da87110b66182c37780090df6152c01c8bbb0de900e62db800b0b721c0c2d9803907c6094c1e185b0807b247c37940398b6a1c442a586ef0b721c0c02185950b6604cc38086070c1e1c3c37a822f17d6162c2be86ed00fe143c064890d0e0d002e00486fb0b721c0c2da8711008616dc2cb85b30b5e0a6c383800b007a00e402e860b00e60dbc30783c70e1e163c15e8b0480bb16d438885b30b6e16e4381800b007a1bd401c85af04fa0a54379824907a21bbc1b78ba30c0609ac442403d8b5e0b3c1558b3e8073002c2db829b0b6a1c442d9800d049200e41b7860a801716dc14d85b90e0616d43888439001600341e280398dea002437d85750b6e1bbc27485c905e900362da87110dea16dc55280f50de609f43778ba304d20072005c5b90e0616d43888439001600d437681550de9002e2db82cf001216bc2dc87030b660f7c12683cc801316e438185b50e2216dc2d982ef00ce002c01e81a9001216bc14f82ab055200e421f843d012a003402e82d300d900e625282510c1500262db85b90e0600243188067001600f4380819d0dde010c2cc86f5045e06bc0be8866801316dc033800b007a06a400485b30b6a1c442dc8703083a10e421f8095019e06fc01c40bb83320ca4477403980ce002c00480bb0072153412240bb80ce01742db85b90e060bbc1af830e80db0de418840678b6e16e438185b300ce1c1c218829b034e0302033c5b90e0602ec1eb85b30b6e16d438882ef0b2a019c14f85a101da1fec555870f00da1bd2033c5b90e0616cc03380c197561b22033c5b90e0616cc2db86ef05de010c00981a70dea0c2c117854b00cd02ee2d985b70b721c0c37782ef008611ac36485a10952069c18586f50652152c117870700cf))) (q (ReplayFast.packedGroup 6 0x6fc3c5421380ae0fcc0f6406f920a210a01dc1ed107e0cd41fc80fb03da091c2da803b09de12cc1728c08807707b4205828e8047015c07d84d509861364258829b0046088c01d87e9109e11a4314806e8077015c011822301f6130c14d803b086602ec109403b898613643f68497007615fa011c0570446015c07d84c305360cd403c83af09b212c411d897305e213bc0118a3504870e4c2d8423f8b9a2aea11dc433100a002a11ac1970fd908a6201892f02d309d4009407980ae03ec26a84cf0986136403c87e1105220940b4882d091a20140fd421f87f6004a0b4c05701f6130c2678079104a135426c87e1095e087a03cc05701f6130c19a84d5099e136411481ed0fca20fc1ea807900d605a2114c05704460e4407d84c30bf9088e07d821f8022190a01dc03b0536084e0c882b50acd07d6204840303e70c443d741ef8aea0d4c49940518812004c587805083db1e9c008881683af116c2858478839f1cec0008746832f065c0e780010079073e30984010049065e0cb81c5880a0b7a0d2c2fd0f35066e06683a6832f184c3234193865e1e8a0c7c22103ae1eaa09ac7ad009f013c39d40db81b6004a099c6ef02b61cea01ac2d507e600d208ec21300ad042e2018012817b1024009408182fa091403fc0db00ef053c009405d90e6004a02bc18f0e21014e1128513030e133c2b9857d0093144c0c3814715320e3c51581f50349004e00987350e3208fc02b872b00922cc4399805d08a9004e02480570e561c6418f87330026140c289872f0c1a17b2009c0570e56012400980710e25012602e86ed0e2601fc38b804904fa071c11f872507e608fc39283410e45012611f872500fe1c5c10d80490e621c6402987330dda020400985cd1672015c39580770a36142402e85b70e361aac0ab85f9083a254c39385cb07a60f2c55082490686098203fc0530e66020403f892e809308fc392871900a61ccc0408393057e012449740818e6a014c39980570e3208fc3928013010207bc047c393057d01de11f87250e621c64029873300ae1cac0098573123a05f438b8245001e065403b805312be1cca029c05d00a501de3cc873480af015c047810d0e6608fc3928175032e1c8c1c9850300ee1c64007891d0e2e09345be408f80ee015c11f8725011e002c1d58486811f01dc38c823f0e4a119c007407780ae07c2021c1c70b8a07140f3826307ba010c05e88e680c30dac181405d86321bb202bc71900c21c64029873304e6004c365872f00ee08fc39287350c22015c099820106fe017202bc731161a16dc11f87250e361c9c1de88790bca17a42cf85d10a42015c09a83b480ef1c6402988050e65015e39885b7047e1c9439383bd01221c7a029c23f08a9006e03b8057147d004e389805300360d3c009823f0e4a1c6404780cf06d20dec11d408f84e62d1c13e86ed02b60b84497873480a7006c1a7823f0e4a1c6407a81a7019205ec0ca80810475006e0098053003608fc392808f00da184c38c87170c1a1cd44da872707220d242ee84b30475023e2ee82150475014e38987330036004c38c8053010315bc38b40538dda08fc392800f042a086c35280530102157c391408184c608fc39282a9069a09140be83350e6202f4085825309b607240ce8095049e0df438f856706460aac2c64053847e1c9410d86a5052609240e4889104be14fc0e68722803708fc3928719001e1cc4389822100361ccc13982450dda05f4317815b0e3e00b439584cf011d006e376823f03da1c92009c23f0e4a1c6439780810026003c122823f0e4a1c4c00d8193056a17f200dc2290e6213540be81af047e006c0cc872b116e144c00e802109922a64515821f08f9004e38c872f01021b2c00987190e5e02040298717047e1c9439981f30656073a029c26700a61c4a040c7130e321cbc11f87250102066c122817d023a07c418e872a8337086c12180d7001e16840ca85c0823b1cbc040823f0e6611540f9819b044627e42f640818e321c5c029807f0e660474040872a823b08fc392829b0626043416982370756070435240818e2e1c64029807f0e6608bc39884d5047e0a8404082350b0604742da85d90bf2111c22a40818e2e01fc38c8731047e1c9404085b513c508d628285110e3208bc398871700a601fc39984d50e361aac08e85b50bb217dc2fc89e90aee0a0438f83ef046a254c1e788690c310a0639885b50bf2107411f87250c621c9c4528400823b1c6438b805300fe08fc39280818db601860ad86ec80a708bc39884d5047e1c9435582a713ea0a0c14086ed02b6055c030863d010212fc32e86510d3a1a0451f805900a61c7c08e802d0ac21cac18d84ed059211da19ecafd02ba186a007c0d701ba003c32a4279872215aa00cc4cf0002006211fc71900021bb209ac135096d060613c865f09cd000e22c8c130ebe2794515823f034206041c48901067a2684001852706421a4a053c273014d0d0e0ca86a482572bec56f83b30256269a1a0c3ff08161cc419fc15b009d0c660ad8718831f0c640ad87b081c7061c28e827711d1031e06380e2806b063c01a43198f6200040a7838110410c4e06b81f086231c3c000881e861f131456c42fd8df600043ef42f588da06a428042df87ea266208fc1f9038e048c08181c9023d0b4e005810d090d0b3e4ed847d08f6) (q (ReplayFast.packedGroup 6 0x9e214ec0790356092213cc2b305ad00c61868031062904fe13c813f0c61087610c877883b31eac0cb87ae83671eb40a387ab032e1ebc28e895e828f061c26785b501d6144c4838225028e007447681d913d228ea095c5b50516133c289822513c6028c30e41118aea04444fd85ec82231aec1b887ad099e276c0888a810f2e056416782c303661e8c1c389110256087450d41b382a204ee0e8803b04a2266414f823905ea2eac13582c50d8104463d685b30b3216d42db85b906a226bc3d1803b04a20e944cc80c5053e08e417a82451756305a028c887017a11442278051019a1e8c1d2834905de30c206fc1b3066607e4130813b022101ce03980de849f01d411f418b80ea015c0c582608433065410c810904c9015e03a8056827f04fc127426984a209a214cc05915290a5e08281f8813302642d84295853e08e41248287861600fc1784283825e05aa140c07504c509ae06c80d50d8106e613b81b881bf092406f824684d300ec4cc4267883a00fc25c87a284bf09744cc4127822e044a08ac115082d044608a81108027049c009425d880e004a12dc3f7002501a60348012824b049400940d981b2004a12ac40f0025035606a801284a7103400942518822004a084c1090025048e09180128207040c0094105820a004a127c5ef088509362f7857080af182c02b42498c06015a123c60700ad08fe3028056847b182402b423b8876015a11cc38300ad088e14b805684270a6402b41fb853a015a0fac56500ad07b6168805683c3183402b41d18696015a0dfc5c300ad06ae2e2805682ff175c128417993ee0fa2049c3b7012505be13a825a82d7168c31a401f89aa007a022c0450c4905a62df82fe82cb16d42fa415789aa13ca031c5bf00c504f62df830e80c3134c030401d89960072097c5bb08c1047e2e685f6812316e404840fb82f205aa05dc29b017502360ff808c815b11c405640118022008a07ac0230f41030620181690bd100b614d802d09e101ce21b805680cf183c02b40438bb216d454c82890bed00e60ad87ac80471994033803900e6008c02b80250c22183c076881f0d9608f414a804280cf008c02b80250c1e04f440f403980e60a6c01180570696019c05d80390b620a5404c84311756030204cc3f104c500e601c881f0046015c01286650c1d00e601c80ed0f0a01cc0338287013103060d386be8133174c2f1816d0a0609ea01cc78500ce01cc14d802300ae0b4401c8205060a22c444c881e80cf008c02b80c100ce026440f40678fbe0304011805700e6019c07687470e0220742698073050e2e8c096822f00b2055c09c81650412195a033c48f00ce0bc2060c7470fbe01cc14d80f5018203ec0ff84dd0f9e207c28182870bd103ee3ef80f5103a13640118057069603b41b5822f1262047c28c80fb035e078415388090891047e3ef80f5004a29c406080730536002c169894f00bd03d601180570a960b445dd80ec81830cdc40e84d9018203ec07a802481f7207426c80730536008c02b834b08e206740b7830b01da0b941b58bbb12620b3410584ed0cce18e42b040c180e6085c117822101da0c040ff80c10b1903d6039829b035e05f407a8a710a820d1c24340f58a6e1262039c81d00e6205c07d80ed0e8e03d4077881e81eb008c07a805681f71d1c03988170a26131c01188b7030e01262b9804880e701cc3804077923a09ac28d850913ea052c19e407380e601da07ac60d00490266307802480ef207c0118057004a056c3074073902e01cc076807715721e1203bc5dd004a29c404c826100ee2d8420381d08133008c03ac29500ad01ce012802300ae056c308402380e6008c03a8023050e24ba039c0230bba17bc01286150aea111408f812e80471d1c40f81ed0f0a03ec2f7802302fe205c01281bf03ea14ac01080990b061604281854b00e619cc0d983b88133207c0f6878501f617bc011817f102e02640df81f50a5600841098a470f7a1b340fd817d01e603d431781b50096015405881ab06e626dc23d41fb903e07b43c280fb02fe205c04c81f50a5600840fd42138a22160c0ec817d03f7091411c807683eb056c04c41bf903e00940df809883b30ce419d847c82ff207c01285ef02fe27e42048013029e00f20bfc1ed0f0a207c0cb853504ba05fc02581f5002608f420881d883eb207c0aa819682ff05fc0aa801283db09542ff8747103e1e14141802503da1e142f7802504d2004c0fd857513f207d20fdc81f004a056c46341ed854e06fe0ad822f118d04be0c28784823f03b4012861100ae065c40f85cd129a03b4012861100ae17fc076807707ee101c08f825880f3184402b406f87e60f6416a837f09c2301446c83ff056500fe21c8056804700fc01187ac807f008c02b84b109b2130c26a806f007e01e2056c12f14ba213a01fc29b0f5600fc3cd85dd05aa07ec20d88d913320fcc5c5813480f301bc26a84c309b2008c258879b0f421eac03c849d11b21e8c15c894280f30a6c3d5841b0176015c4cc80790f5e14d4069839b0d8101e614d80bb0baa17743d7892f12be021428181db01a61b02037c4cf00461e9a01dc3fd0025008e02b84b101f6130c26784d500f2008c41f80570076210c03781ed17c620140c280130f160854206825880df015c421806f0426111411f8be3100a152c0c28013015a) (ReplayFast.packedGroup 6 0x54412a4031812a01040a88013023a010404a803901ea133c01d8031075e029c13485eb09d602a40be824504d604940d4818c815305240ac85b7023a11643cb86bb099e04841b88573058601142bc8553036a0a4430d40a78276140c11683970ad202a41358a148063047400980950072010407a86bb099e15d41ed87a3014e080c0b482330f360944018894306b602ac19640a781ea00ec2f5891110ca044201dc5ed007608b201cc0950072010204ac01300ef06ac004404b81aa044a00fc5ed0076070a00cc7ab13e607942f64013802600640ad80408033004c02081510269004e377870f0dea004c020811d0dee1a9c38684cf014e055406d81c1048a03cc025818300ee1bca009c6ef0dea03d4020811d0e1a07cc00f80ef124229ac07686a70de6006413a8095043206dc0738012803f08bc2658a050a1e1c34152830714d6074c2f081df02ba15f420c85bd0c5a007c105855c809b03340264069899e143c03488e0814b098c01f80f080cf09ac087821c80b7073c377404180b61cec377814f0081016e02d804100ce053c084405b80ce0104071805b00f2053c385405b80ce047406884cf014e019c02d804101c6053c08e82750dee1a9c38580cb014a1bcc0a9814313ea2bf408340e381c60472068c0410fd6019a065c1ab00ea093c04781ed03ce062202dc0670082047407a80010212040c385870d00f2016c03380f50002047402081030e16042413a880105fa0dfc03c8027807e009a02dc275099e200400086a70dee0cbc48889430bca17a406580d1058611d42e885d30b9e106431f86f30c5a054c02d81b1049e06840f6410380020424071c27502cd019e08e804101c61ebc033840101e9019e0cb87ab00ce011c289803d00e22c3c3d182cf04720712071c0e300f2040a071c103023a010437a818101ea1eb426780e307fe0fcc14781f5053a07d411d844d024d040e3d5811d00821bd40c080f5023a0c7407f850f020617a406b80dd04de1b043bc819500ea09820c0c0cd009a1eac03c89110f4600fc3cb86bb06121e6c1eb804d0f561e5c35d830906aa1e6a081c11d142a0c72032c26f0ef1010602086ef0216073a020c11d00ca040c02080ef0212000405a40418082012605e87ae8083047408180650092042c03c851d099e061c07a807103a207b4020879b06fe0c8c2c8821708ad010628e8187008101260c787ab099e061c2c5851d0091042601e870e80cb047408480b5000201943858079073e096c12e825903ea0b3c1978943057a0bf41bf812704760a72089c0d900950196000839f007a07cc287891d0de6096c12e806504b1042605e811d0f5e042405a807904b60974012828f03ea0b3c3d18943057a1e6c1bf8113047607ec11e4109823a040c3d580b50a1e1e5c26780690bd1040e15480b5821603d204dc22f0135025605a8103012901a657c85e103a60b0c2e885d30301019603a81c6802701a40098109020a104c0e68065032a0c9208ec11d0f4d06262d8823f03ea0a8a08ec11d0e0d060e08282808207084c08140b5844602d2036c1e100d9040e0818262827f27a42e3413183da092208ec001012e03d2030c05900c1045e16b82cf05e10196032834d068a06240b840b5816a098203fc07f0bfd02ce05980fd08020042035c3d500d604fa07ec15b0bfd030612283ad02fa17ca04bc15b012d02ce387815b0e1e025c00840ad87562d12018c941006100960cb85750a0606ec01280b3018202b40f588430f5e0044085875504e2133c0c382210ae6054c0a18a87035e28ac32b40c1920a0092059c0250a06065c1f982a101e9008e0008022804b0aac1648024812f053c0854025812e02cc0608117032e140c07e80250566140c2a48226804b00141bf80790b22085c27b81170376065c0e882f3047e067413e811d099e0094421411d822e065c08e82071085047608b819700f2140c2f482cd010903f628181970eaa152439d40c18166045c0cb8097000a140c1918227018215243aa40c18a920aca059c34d051d025e1a68529051d00161a680050a520afc14740058556001406088170fca065c28181bb052a01e41678825012e12e420e829c812f01e41a681d1023a08fc3a68bc304fa045c012cb470f4d00160dd8005099a2e943a04005832e03041a682d10666251c08b84eb0376009403c82ab059e1f842dc87df128624442818295000a21dc4744005858600a403c82cf0fc20e1c36187b303060a7420e83b3016618fc00285d1012e192c2f3813104da03f2168c025069a0aac51a82c987ce0a72012c0c100f20b2415e80248593140c5598024852b1fb442182fb103d03060dd819700f20d3428183f301822e9416487ed147207ac42184f5030e0b3c41685b900e2074414a8249033a10740d889b308fa0be449342cf807e06fc12442c9859e042c13b82c8859f042c1f9834d022e0b2413a89988593140c2f440c181821cea162c1970ea903060cb80c10ea907be01f81bf0b59030628180c083770d340f782c5037613d41a982c9049f06ac12742cd83a2093a164c19710a60b145e487ad04e6140c42f8790858b0d4c15fc3e705560a72159c07110850aae27a8585069a140c0cb828f07e6096c01281f305562e6c37a42ab8a06169a150c02f00020a82154c70d00021eb2150c95f0f5d09e603c811d03a2)))) (q (q (ReplayFast.packedGroup 6 0x3fc045817682ff0d4c017813317160cfa0bbc2b502e9022e04580ab0165000e2d2800282eb17f4001406f80de000a0b8c593000500b6016800282d32da400141678626000a01ac03500050566169800282af07f4001410d821a000a005c00b000502fe05f8002828f08dc001414583ee000a09fc1dd0005020e0418002801b003400140bb8176000a09dc39d000504c65be80028257158c0014127969e000a092c3310005048e27c8002811b0234001412184f6000a08ec8d9000504662bf800282270a6c0014111893e000a083c2050005040e194800281ff07fc0014007800e000a07dc0fb000500ce019800281ef2934001402b8056000a078c6910005034e069800281df2fcc00140e797da000a072cbb50005038e16d800281bf078c00140d19652000a065c4970005031e55e80028183299400140b98836000a009c0130a4902d629780028167121400140ab8332000a054c1910005028e2708002812b0b64001409380260b2a048c1750005023e2a0800281170b7400140898902000a03ec487000501c6244800280d311fc001406588ce000a02ec465000501562ea800280a70c0400140518a6a000a026c2d50005011600181d1053607fc0f682d7019e16c4178839502ed010e0f8800280831de40b687aa8077000c005805c8043000c14d80ce802711c4001c013005e010c0a8801306a6000c07a82550042004c017815b008500860278042803b094c10f8bc48007010c0098045003a00841cf803b009a004c00887af0d761e5c2da811d008601042678053150201443bc85d90516015422c80030482187c0ac84d705122cda02ac013004216d408e8043073e01340208011003a1ebc3cb805300a21de414585d9099e0154032879b057a016453d897d06da0c0c176886906ca19c41448435119a17da032c013073e004402a87a3009a1ebc01d807101d90156009839f0022007402687af00421e5c021804100a616d408e80510ef217642678a81070e108c5f4875f16ce024c31182bd00b20db2028c06d043209a414b86c08077014c00980430aea01341cf8011003a1ebc4fd815100750086009839f004101362ee8013073e00440218049826a01160a8802e8087004c02280110f5a011407a80130092257c0098045002201240268043011203b400e85030432097412d828f038e0a5c0fc82930d82048c0e480f302e1010e009802f023a019426780450b6a2a0400886bb0f2e01343bc85d900920a9403480ed04ba096c2f081d3125e266c184828f085e1e6c23984750086022c028807d074218fc31085a904ae166c21583ed00aa2a3a045c6bb0f2e16d419a8323093a126c27787a3033a0b9456f808b12a501f600985d9023a133c2da81a10ebe2794045838913de185a034c013008a00443cb811d00ca1de402485d9009a0074034404980260114008804d009101b607980d90489019600980450061014648889d90c7e16f42ed404d808a004c008873b002600bc02280f5023a004402681d9003a1ebc02384c7019a2a041d283a90232083c35d879705ee0a0c028404d808a004c01780110e76011407a8013019a004435d87970b6a0474267804d1222257c07687a30a12146c5408309133627641d4879b055e16f431f82b90cde0ba403e404580260d4c0858095002601b42e68045003a023c1e983d9005e053c35d87ab0f461e6c02c83f307fe031c2f2828f01220854032409180b20474267801308b2018c48a8c030aae0684160862705760e342148090811f0254009806d023a00741f983ff04522a5c4cc87ab0ef208540fc808f018202e406f409580da022608e850f012901b600980b308021eba035c2350fd10116009811d008a1cec4ea80b280cb09d40324045802601b4114873a801f003c3604041802600c6008873a804300443d6401d8026010408e851312be007408e80410026028c0c38317005d00760208013008a047400e80a30212051c010401d814600c408e80410026022405987970d761e6c3d1801d00d603d2051c01301661cea018c11d008a01040098089030e15d411885b50a26108c47681650aaa229405489c2803b0104112811d030e004c02285750462144c0518031025628ac1c7847d0642055c115801d058e19642aa8aed037a051433a40a98456168c1d88425134d02564af801280830254009811d008209dc44d4041808202d4029839f0026047402080010366073a04ac04100db004c05981d88083010403687ab00262cc408e406d8082004c05987aa808301040a88052808301042ee811d00262cc409a4041802602cc3d7804104aa03d2020c01301661ebc022805301fe1aec3cb85b5023a010419a873b099e00c41b880eb03ae1e6c191806d0b620e1403887a317d205fc17580e51532186a038c49d04d101b614f8268808303fc35d8797008a004c2da811d08b212d42b9851f0a1603dc225873b01d6266c0204053805e004a022c3530025010602089e9027e1a1c211855b008901062eb864f0c7e11240d08b068063147c01840398432012c122403185862aca009c0130e7601040ad80948027004c020811d012a00e4018805302b627cc03680f50bda0fe44c0406d80322c3c3d181bf13e61eac2f68503130201c41f381308063025400980410062056c03687aa80630254020815b012a01040098031014f) (q (ReplayFast.packedGroup 6 0x1e8c173873b008a0ae400280010dea01bc3cd8003040207bc39d805903561e8c03c80c7002201a405480ab056a16c2008c0f7001e0912006c6f502a21eb412a804e801300243d586f50006003407a815103b201e45878a9703261de40df803f00ea091a006c0890f550026001800d0f5600ec00481f2801b27cc00f4003805e000c0a78001001a000c008802f06a61e5c35d87ab0aa212ec39d809f0f5e054420080f5019a04bc0cf8039002623c414c82ad135d004e000816b07490036001802f029e000c008802f0f561cec005801301ea033400d81f3017e27ec1d4800d0ce5006e1a981510035004e00087ab00661ebc2e6815113ba1074009804d07e6020c13f401380020d4c25d86bb0b7608043cd853900ce1e8a001c011005e000c009802301fa042a009c7ab0e76063c00987af012227ec05e401380020d4c25d85510b15000e008803b01ea004c0f9800b0005004e05e89fb017d0046000802f06a616ec2ba802d01ea00443cb86bb006207642e6805b098600dc0668163130605344ec895f074a09dc50080130b46155c0b28493023e04dc0d1828c806f00b402d8353002215d401881d9005e002401b8061034900de01680f5014600dc062804b00ca02a405982b9074e224c1c28171032500de016801101ea15d401881d9001217340cb80e7006e02142f240378146076c082803713320174131824b1756023201bc0b901f60992004c0f50016014c0678043002a01b4004810f009601f402f80370ef20654193813e806300bc0a8802d002203d402481f304d2017401881a500d6064c2e5892d17560e14487812a80d70d5c000403180ba014407a80a301de047406982b90a9a250c0188192809300b40088048805b00042ba802f06a601ec037808b088200b4035807100b201fc0218221010206d2016c08b100a00b4045c353005e01ec03781970f5e1e6c39d80610113002c0298043001e0eac07b407b81fa01ea016c00b005901ee03d802f014e1eba03dc02f02b601262ee804880e7000419980728007091406280d501b2000c0684071858a1d42033c00100b2154425e82e715ce019c575817304220d9a033c00106ee168c09e406192be01ec4974039941e15ea019c08b02ce086c00140318b962eaa010c0c301260a1200dc0010b9a26a4057895f026e141c28a80cd161e05e200bc0010356138a00ac0cf00ca01b415b40098016014c05180d300e20254158400780ba07a2000c02100020aa440e40018002001c00d802101ea05d41c283350012016c0d28015017a008407684d9022602b40c78a2500c1001e0008175070a0cd40898103002e001c15c802101ea0cd40cd8008800f022405980d7000d006e01080f502ea0e1419a89af0011005e010800101ea040c0ba8385066a002401180910bd60e8c15c8110802b25b4065400d85720392000c02103e600040068021022603d400a803301da075400580c901a10056010811500010036010811301ea07cc01780cd054224bc13b800b0181000600a802101ea07cc02d800d006603b400b81a500620004078822f0dee006a018c02100b600cc07681a509aa0cd408986f500ce01640c7858b02da04e42a58779033a0a1c02b40178042005402d800d03e600cc07684d501ea036c00b800101e2026c2f1817d0ba61bcc3658038802f040c010805b09aa0cd4089806702da063c3bc858b00ea152c04c400d804207cc07a8113026a000407885e90a0624e415c800d01690056010801103e600bc35d808f006200540d2801701da1984033c02100ab03d400580670489005e26c85cd0b6a0cd408980ff00aa03a40ce82e305e60b942a58045023e0ae410480b302fa028200ac02101ea07cc00a80ed01b60a8200ac0bb020600840f980f50226015405c80dd010a005405481a70f86096c00b40dd804224bc0f9408f8042023c0f9401b89aa0a9c5778afd174204b42ef83210c9a194c00d815e814316d431780a113d2058204ac09501e601c206dc5030a2e048206bcaa90275012e025826a819f035402140c9818a010a00ac0210022005433080ec802b03fc3608113011a076c1a4839904ba12cc00a408d8f46009406489428067044c0f680ff00f2033c1bf8033011a09e2067c1d1022607b403c811681930ae404440ad822605640ab8347015a010a05ac0ed01fe022204cc4a10131024e33580928123049c134408f925e023c5c582730269023e01080f5125e044c083800b035a034408d81348043008419a81130122023c05a85fb03d102460ba8395024a001c08c408b821a051c045815880c30dac03082250572263403e408b82ce0ac41d581c0808b136453b402180421ebc387814f024500b603f824480430084048802d0f5a1c340a780da805b044c06b80a9034e0324022802d0e161b2c37a402d8226069c19a808b01ba08e4067802c81bb035c1ff801681b7036c0b440c98192010206bc1130bf502460078245015605da007c0dd001d022e0998151067d0106071828f012201f2010c08b066a044c06b80a9034e05ec06f817f00821f0c0e58021049a00b206fc1a7015200bc01d80df019205441f9801681af00bc04580d70246053c04f87aa8247044c06d81230acd01060208185085a1e3a06bc21b0086003e06b800e82470e54095408b811603fc19a81130152090c091408b8226) (ReplayFast.packedGroup 4 0x34005801101ea033400987af110e101400a8073000e30f200ac0030355004e13b89828023002c0068009000a10040ea87ae80170024001800b0f5e221c023400b8002001437a801101ea0034066800b001215d40018a97161e03443bc81930b5600fc0c540118002002c00480050aea003c04e802b028a0fcc4cc400f801601341f983d9006a020c0078ac30081003600080090f5a001425d857500061cec05e87af001a063c0b6858b0ef2152c0d5807500ae029400b400d80760152004c6f502a200043d6800d01ea1bd400284bb0aea1aec3cb873b026a00240cf818f002205f405480ab01d606bc36081a3034202c430f814909ad0046001800d01ea06ac12280c500962db4098400980160054122812902b1001600087ab0f5a16dc37a86bb0f2e000c004800501ea00440ec8013019a00640d28201098224440c9848b037e00fc0a683a913b20e94290850d070a168c2de83d101c203e417c81410922125410584d6803303d437a80cd000601e41bf8911004e064a009c0010f56000c008800501ea00640d28267002607d414e4019800600941bf80a300f216240fa801384b6097a008c00501ea00243d586f50006004400981b90f5e01442f6401393e606e43d74011803204d2002c0010f561eb437a8003001a01bc100879b03de))) (q (ReplayFast.packedGroup 3 0x3c435386f701ea000c2f28939130603140148043004213040ae86ef168e052c0054007800200140088007007a03c408486a70b6e000c00786cb0e1601bc37d84c100121bbc60c815302860032007c001000a16dc0038011021200f407886a70dee000c007803b04021bec0f7870305ce1bbc0a98143002608440b74013800217942ce85cf00c602dc0d18086802300140a780098216001e00381550009001e003800904aa1c3a004c001000e1a9c01d80050b6e000c13986cb0e16002437d84c10dde05745a3814b001b1794005c0010b3a174c106835880130134051811d0039001e0ad8005800a15d437a80030012) (q (ReplayFast.packedGroup 2 0x1dc0f940018002001400380230d4e16dc001800d0dde130c5a3812d00122fac0a9800a8013001c00280230dde00340078b47025a177407880c30dee2bf458683210cc6177c3268009000604040af400f800a008c2ee80f11131003600380050046177407880f50192260a004c001000a16dc00380230bba) (ReplayFast.packedGroup 0 0x14000800300021c3404b80048007008c3864001800e001401180030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462740 : (runProg 6 (evenMask 217) (s2462740,get4 s2462740 0) p2462740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h44 h58 h64 h90 h91 h92 h94 h110 h122 h125 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u92 (R u91 (R u90 Z1421 90) 91) 92)
  have u84 := (R u92 (R u91 (R u90 Z1422 90) 91) 92)
  have u76 := (R u92 (R u91 (R u90 Z1423 90) 91) 92)
  have u124 := (R u92 (R u91 (R u90 Z1424 90) 91) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2462740 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4123,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1135 7),(R u110 Z2367 110),Z3257⟩,⟨(R u7 (R Z317 u5 5) 7),Z1556,(R Z2588 u122 122),Z3689⟩,⟨Z626,(R (R Z1843 u44 44) u164 164),(R Z2748 u125 125),(R Z3951 u76 76)⟩,⟨Z868,Z2057,(R (R Z2884 u64 64) u184 184),Z4054⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4139,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1193,Z2385,Z3321⟩,⟨(R u16 (R u7 Z342 7) 16),(R u16 Z1609 16),Z2636,Z3854⟩,⟨(R u110 Z685 110),(R u37 (R Z1888 u5 5) 37),Z2773,Z3969⟩,⟨Z921,Z2126,(R u57 Z2925 57),(R Z4070 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4155 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z1254 57),Z2430,Z3415⟩,⟨(R u65 Z431 65),Z1728,Z2655,Z3914⟩,⟨(R u16 Z759 16),(R u37 Z1915 37),Z2796,(R Z3987 u84 84)⟩,⟨Z1051,Z2209,(R u121 Z3036 121),Z4087⟩⟩,⟨⟨Z247,(R (R (R Z1495 u89 89) u94 94) u125 125),(R u57 Z2503 57),Z3610⟩,⟨Z493,Z1761,Z2685,(R Z3933 u124 124)⟩,⟨(R u16 Z782 16),(R u101 (R u71 Z2000 71) 101),Z2832,Z4005⟩,⟨Z1094,Z2276,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4127 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1146 7),(R u110 Z2371 110),(R Z3261 u125 125)⟩,⟨(R u71 Z322 71),Z1568,(R Z2593 u122 122),Z3752⟩,⟨Z635,Z1852,Z2758,(R Z3955 u76 76)⟩,⟨Z880,(R u57 Z2070 57),Z2906,Z4058⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4143,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1197,Z2394,Z3327⟩,⟨(R u71 Z366 71),(R u37 (R u1 Z1666 1) 37),Z2643,(R Z3896 u76 76)⟩,⟨Z705,(R u101 Z1892 101),Z2780,Z3973⟩,⟨(R u91 Z961 91),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z4074 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4159 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u92 (R u91 Z1373 91) 92),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3443⟩,⟨Z444,Z1734,Z2659,Z3919⟩,⟨(R u16 Z765 16),(R u101 Z1937 101),Z2800,(R Z3991 u84 84)⟩,⟨Z1058,Z2218,(R u121 (R u91 Z3040 91) 121),Z4091⟩⟩,⟨⟨Z287,Z1503,(R u121 Z2525 121),Z3633⟩,⟨(R Z519 u27 27),Z1787,(R (R Z2699 u84 84) u124 124),Z3937⟩,⟨(R u1 Z825 1),Z2025,Z2841,Z4009⟩,⟨(R Z1100 u150 150),(R u110 (R u101 Z2307 101) 110),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4131,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1169 71),(R u110 Z2375 110),Z3298⟩,⟨(R u71 Z331 71),(R u91 Z1590 91),(R Z2615 u179 179),Z3811⟩,⟨(R Z647 u69 69),Z1867,Z2765,(R Z3959 u76 76)⟩,⟨(R u90 Z899 90),(R u121 Z2093 121),Z2910,(R Z4062 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4147,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1202,Z2406,Z3373⟩,⟨Z387,(R u101 (R u65 Z1692 65) 101),Z2647,(R Z3900 u84 84)⟩,⟨(R u7 Z716 7),(R u101 Z1899 101),Z2786,(R Z3977 u124 124)⟩,⟨(R (R Z994 u28 28) u148 148),(R (R Z2191 u44 44) u171 171),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),(R Z4078 u96 96)⟩⟩,⟨⟨⟨Z141,Z4164,Z141,Z141⟩,(R u91 Z1384 91),(R u110 Z2473 110),Z3501⟩,⟨Z458,Z1750,Z2663,Z3923⟩,⟨(R u16 Z771 16),Z1958,Z2811,(R Z3995 u84 84)⟩,⟨(R Z1070 u69 69),Z2222,(R u57 Z3111 57),(R Z4097 u124 124)⟩⟩,⟨⟨Z293,Z1514,Z2541,Z3645⟩,⟨(R Z541 u76 76),Z1813,(R u37 Z2712 37),(R Z3941 u76 76)⟩,⟨(R u65 Z843 65),Z2031,Z2856,Z4013⟩,⟨Z1121,(R u101 Z2320 101),Z3225,Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4135,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1184,(R u110 Z2380 110),(R (R Z3315 u96 96) u124 124)⟩,⟨(R u7 Z335 7),Z1595,Z2621,Z3820⟩,⟨(R u16 Z663 16),(R u37 Z1875 37),Z2769,(R Z3965 u96 96)⟩,⟨(R u90 Z910 90),(R u121 Z2106 121),(R u57 Z2921 57),(R Z4066 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4151,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1230 u84 84) u96 96),Z2414,Z3385⟩,⟨(R u65 Z418 65),Z1712,Z2651,Z3908⟩,⟨(R u71 Z742 71),(R u37 Z1906 37),Z2792,(R Z3983 u84 84)⟩,⟨Z1028,Z2197,(R u57 Z3002 57),Z4083⟩⟩,⟨⟨Z161,(R Z1470 u157 157),(R u57 Z2490 57),Z3524⟩,⟨(R u90 Z483 90),Z1754,Z2667,Z3927⟩,⟨(R u16 Z776 16),(R u37 (R u7 Z1974 7) 37),Z2821,Z4001⟩,⟨Z1076,Z2260,(R u57 Z3118 57),Z4101⟩⟩,⟨⟨(R u7 Z306 7),(R Z1521 u26 26),(R (R Z2563 u58 58) u178 178),Z3665⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1822,(R u101 Z2736 101),(R Z3947 u76 76)⟩,⟨(R u65 Z856 65),Z2050,Z2863,(R Z4050 u96 96)⟩,⟨(R Z1127 u94 94),(R u110 Z2361 110),(R (R Z3234 u64 64) u191 191),Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4124,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1137 7),(R u110 Z2368 110),(R Z3258 u125 125)⟩,⟨(R u71 Z319 71),Z1557,(R Z2589 u122 122),Z3690⟩,⟨Z628,(R (R Z1844 u44 44) u164 164),Z2753,(R Z3952 u76 76)⟩,⟨Z871,Z2061,(R (R Z2885 u64 64) u184 184),Z4055⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4140,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1194,Z2388,Z3322⟩,⟨(R u16 (R u7 Z343 7) 16),(R u16 Z1614 16),Z2639,Z3866⟩,⟨(R u110 Z687 110),(R u101 Z1889 101),Z2774,Z3970⟩,⟨Z924,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u57 Z2926 57),(R Z4071 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4156,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u92 (R u90 Z1328 90) 92),Z2432,Z3424⟩,⟨(R Z436 u89 89),Z1729,Z2656,Z3915⟩,⟨(R u16 Z761 16),(R u101 Z1932 101),Z2797,(R Z3988 u84 84)⟩,⟨Z1053,Z2211,(R u121 Z3037 121),Z4088⟩⟩,⟨⟨(R Z269 u5 5),(R (R (R Z1496 u89 89) u94 94) u125 125),(R u121 Z2516 121),Z3611⟩,⟨Z497,Z1763,(R (R Z2695 u84 84) u124 124),(R Z3934 u124 124)⟩,⟨Z811,Z2011,Z2833,Z4006⟩,⟨(R Z1097 u150 150),(R u37 Z2291 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4128,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1148 7),(R u110 Z2372 110),(R Z3263 u125 125)⟩,⟨(R u71 Z327 71),Z1569,Z2594,Z3754⟩,⟨Z637,Z1854,Z2760,(R Z3956 u76 76)⟩,⟨(R Z889 u26 26),(R u57 Z2074 57),Z2907,Z4059⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4144 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1198,Z2398,Z3328⟩,⟨(R u71 Z367 71),(R u37 (R u1 Z1672 1) 37),Z2644,Z3897⟩,⟨(R u16 (R u7 Z710 7) 16),(R u101 Z1895 101),Z2781,Z3974⟩,⟨(R Z966 u84 84),(R u110 Z2161 110),(R u121 Z2936 121),(R Z4075 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4160,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u92 (R u91 Z1374 91) 92),(R u110 Z2462 110),Z3446⟩,⟨Z447,Z1735,Z2660,Z3920⟩,⟨(R u16 Z768 16),(R u101 Z1938 101),Z2806,(R Z3992 u84 84)⟩,⟨Z1060,Z2219,(R u121 (R u91 Z3041 91) 121),Z4092⟩⟩,⟨⟨Z289,Z1504,(R u121 Z2529 121),Z3635⟩,⟨(R u91 Z531 91),Z1788,Z2700,Z3938⟩,⟨(R u1 Z830 1),Z2028,Z2843,Z4010⟩,⟨(R Z1102 u150 150),(R u110 (R u101 Z2311 101) 110),(R u110 Z3198 110),(R Z4111 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4132,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1171 71),(R u110 Z2376 110),Z3304⟩,⟨(R u71 Z332 71),(R u91 Z1591 91),(R Z2616 u179 179),Z3816⟩,⟨(R Z651 u69 69),Z1868,Z2766,(R Z3960 u84 84)⟩,⟨(R u90 Z907 90),(R u121 Z2096 121),Z2911,Z4063⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4148,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1206,Z2408,Z3380⟩,⟨(R u1 Z389 1),(R u101 (R u65 Z1698 65) 101),Z2648,Z3901⟩,⟨(R u7 Z722 7),(R u101 Z1901 101),Z2788,Z3978⟩,⟨(R (R Z995 u28 28) u148 148),(R (R Z2193 u44 44) u171 171),Z2999,Z4079⟩⟩,⟨⟨⟨Z155,(R Z4165 u124 124),Z155,Z155⟩,(R u91 (R Z1393 u89 89) 91),(R u110 Z2475 110),Z3505⟩,⟨(R Z461 u26 26),Z1751,Z2664,Z3924⟩,⟨(R u16 Z772 16),(R u37 (R u7 Z1962 7) 37),Z2813,(R (R Z3996 u84 84) u124 124)⟩,⟨(R Z1072 u69 69),Z2250,(R u57 Z3112 57),(R Z4098 u124 124)⟩⟩,⟨⟨(R Z295 u69 69),Z1515,Z2547,Z3651⟩,⟨(R u16 Z547 16),Z1814,(R u37 Z2716 37),(R Z3944 u76 76)⟩,⟨(R u65 Z847 65),Z2033,Z2858,(R Z4014 u124 124)⟩,⟨(R Z1123 u94 94),(R u110 Z2356 110),Z3226,Z4115⟩⟩⟩,⟨⟨⟨⟨Z35,Z4136,Z35,Z35⟩,Z1187,(R u110 Z2381 110),(R (R Z3316 u96 96) u124 124)⟩,⟨(R u16 (R u7 Z339 7) 16),(R u91 Z1597 91),Z2624,Z3823⟩,⟨(R u16 Z664 16),(R u37 Z1876 37),Z2770,Z3966⟩,⟨(R Z913 u84 84),(R u121 Z2109 121),(R u57 Z2922 57),(R Z4067 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4152,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1233 u84 84) u96 96),Z2418,Z3386⟩,⟨(R u65 Z422 65),Z1724,Z2652,(R Z3909 u96 96)⟩,⟨(R u71 Z745 71),(R u37 Z1908 37),Z2793,(R (R Z3984 u84 84) u96 96)⟩,⟨(R Z1046 u5 5),Z2200,(R u57 Z3010 57),Z4084⟩⟩,⟨⟨Z163,(R Z1472 u157 157),(R u57 Z2493 57),Z3545⟩,⟨(R u90 Z485 90),Z1755,Z2674,Z3928⟩,⟨(R u16 Z777 16),(R u101 (R u71 Z1988 71) 101),Z2824,(R Z4002 u96 96)⟩,⟨Z1087,(R (R Z2272 u76 76) u124 124),(R u57 Z3124 57),Z4102⟩⟩,⟨⟨(R u7 Z314 7),(R Z1525 u26 26),(R (R Z2565 u58 58) u178 178),Z3666⟩,⟨Z599,Z1831,(R u101 Z2738 101),(R Z3948 u76 76)⟩,⟨(R Z859 u89 89),Z2051,(R (R Z2880 u64 64) u184 184),Z4051⟩,⟨(R Z1128 u94 94),(R u110 Z2362 110),(R (R Z3235 u64 64) u191 191),Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4125,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1139 7),(R u110 Z2369 110),(R Z3259 u125 125)⟩,⟨(R u71 Z320 71),Z1562,(R Z2591 u122 122),Z3691⟩,⟨Z631,Z1845,Z2754,(R Z3953 u76 76)⟩,⟨Z876,Z2064,Z2887,Z4056⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4141,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1195,Z2389,Z3323⟩,⟨(R u71 Z363 71),(R u16 Z1620 16),Z2641,Z3868⟩,⟨(R u110 Z696 110),(R u101 Z1890 101),Z2776,Z3971⟩,⟨(R Z943 u27 27),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R u57 Z2927 57),(R Z4072 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4157,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z2435,Z3425⟩,⟨Z440,Z1730,Z2657,Z3916⟩,⟨(R u16 Z762 16),(R u110 (R u101 Z1933 101) 110),Z2798,(R Z3989 u84 84)⟩,⟨Z1054,Z2214,(R u121 (R u91 Z3038 91) 121),Z4089⟩⟩,⟨⟨Z285,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u121 Z2519 121),Z3613⟩,⟨Z500,Z1765,(R (R Z2697 u84 84) u124 124),Z3935⟩,⟨(R u1 Z814 1),Z2022,Z2834,Z4007⟩,⟨(R Z1098 u150 150),(R (R Z2299 u46 46) u173 173),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4129,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1149 7),(R u110 Z2373 110),Z3292⟩,⟨(R u71 Z328 71),(R Z1574 u27 27),Z2606,Z3756⟩,⟨Z641,Z1865,Z2762,(R (R Z3957 u76 76) u124 124)⟩,⟨(R u90 Z895 90),(R u57 Z2076 57),Z2908,Z4060⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4145,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1199,Z2401,Z3353⟩,⟨(R u71 Z370 71),(R u37 (R u1 Z1677 1) 37),Z2645,Z3898⟩,⟨(R u16 (R u7 Z713 7) 16),(R u101 Z1896 101),Z2783,Z3975⟩,⟨(R (R Z991 u28 28) u148 148),(R Z2167 u122 122),(R u121 Z2937 121),(R (R Z4076 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4162 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u92 (R u91 Z1375 91) 92),(R u110 Z2463 110),Z3469⟩,⟨Z453,Z1737,Z2661,Z3921⟩,⟨(R u16 Z769 16),(R u110 (R u101 Z1939 101) 110),Z2807,(R Z3993 u84 84)⟩,⟨Z1064,Z2220,(R u57 Z3106 57),Z4094⟩⟩,⟨⟨Z290,Z1509,(R u121 Z2532 121),Z3639⟩,⟨(R u91 Z535 91),Z1791,(R u37 Z2703 37),(R Z3939 u76 76)⟩,⟨(R Z833 u145 145),Z2029,Z2850,Z4011⟩,⟨Z1108,(R u101 Z2313 101),(R (R (R Z3206 u94 94) u122 122) u125 125),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4133,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1175 71),(R u110 Z2377 110),(R (R Z3312 u96 96) u124 124)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u91 Z1592 91),(R Z2618 u179 179),Z3817⟩,⟨Z652,Z1869,Z2767,Z3961⟩,⟨(R u90 Z908 90),(R u121 Z2100 121),(R u57 Z2919 57),Z4064⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4149,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1212,Z2409,Z3382⟩,⟨(R u1 Z392 1),(R u101 (R u65 Z1703 65) 101),Z2649,Z3902⟩,⟨(R u7 Z723 7),(R u101 (R Z1904 u69 69) 101),Z2790,Z3979⟩,⟨(R (R Z996 u28 28) u148 148),(R (R Z2194 u44 44) u171 171),(R u57 Z3000 57),Z4080⟩⟩,⟨⟨⟨Z158,(R Z4166 u124 124),Z158,Z158⟩,Z1447,(R Z2486 u80 80),Z3506⟩,⟨(R u90 Z472 90),Z1752,Z2665,Z3925⟩,⟨(R u16 Z774 16),(R u37 (R u7 Z1971 7) 37),Z2815,(R Z3997 u84 84)⟩,⟨(R Z1074 u69 69),Z2251,(R u57 Z3116 57),Z4099⟩⟩,⟨⟨(R Z296 u69 69),Z1516,Z2560,Z3661⟩,⟨(R u16 Z551 16),Z1817,(R u101 Z2729 101),(R (R Z3945 u76 76) u96 96)⟩,⟨(R u65 Z849 65),Z2034,Z2859,Z4015⟩,⟨(R Z1124 u94 94),(R u110 Z2358 110),(R (R Z3232 u64 64) u191 191),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4137 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1189,Z2382,Z3318⟩,⟨(R u7 Z340 7),(R u91 Z1598 91),Z2632,Z3824⟩,⟨(R (R Z677 u46 46) u142 142),(R u37 Z1879 37),Z2771,Z3967⟩,⟨Z917,Z2112,(R u57 Z2923 57),(R Z4068 u96 96)⟩⟩,⟨⟨⟨Z87,Z4153,Z87,Z87⟩,(R (R Z1234 u84 84) u96 96),Z2420,Z3388⟩,⟨(R u65 Z424 65),Z1726,Z2653,(R Z3910 u96 96)⟩,⟨(R u71 Z746 71),(R u37 Z1911 37),Z2794,(R Z3985 u84 84)⟩,⟨(R Z1049 u5 5),Z2206,(R u57 Z3011 57),Z4085⟩⟩,⟨⟨Z180,(R Z1473 u157 157),(R u57 Z2497 57),Z3599⟩,⟨(R u90 Z486 90),Z1758,Z2676,Z3930⟩,⟨(R u16 Z778 16),(R u101 (R u71 Z1997 71) 101),Z2829,Z4003⟩,⟨Z1089,(R (R Z2274 u76 76) u124 124),Z3158,Z4103⟩⟩,⟨⟨(R u7 Z315 7),Z1553,(R (R Z2567 u58 58) u178 178),Z3668⟩,⟨(R Z620 u5 5),(R (R Z1839 u44 44) u164 164),(R u101 Z2742 101),(R Z3949 u76 76)⟩,⟨Z864,Z2053,(R (R Z2881 u64 64) u184 184),Z4052⟩,⟨Z1129,(R u110 Z2365 110),(R (R Z3236 u64 64) u191 191),Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4126 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u7 Z1143 7),(R u110 Z2370 110),(R Z3260 u125 125)⟩,⟨(R u71 Z321 71),Z1563,(R Z2592 u122 122),Z3696⟩,⟨Z632,Z1849,Z2755,(R Z3954 u76 76)⟩,⟨Z877,(R u57 Z2067 57),Z2896,Z4057⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4142,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1196,Z2392,Z3324⟩,⟨(R u71 Z364 71),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2642,(R Z3895 u76 76)⟩,⟨(R (R Z699 u80 80) u94 94),(R u101 Z1891 101),Z2777,Z3972⟩,⟨(R u91 Z958 91),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2928 57),(R Z4073 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4158,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u92 (R u91 Z1372 91) 92),(R u16 Z2444 16),Z3427⟩,⟨Z441,Z1732,Z2658,Z3918⟩,⟨(R u16 Z764 16),(R u110 (R u101 Z1936 101) 110),Z2799,(R Z3990 u84 84)⟩,⟨Z1056,Z2217,(R u121 Z3039 121),Z4090⟩⟩,⟨⟨Z286,Z1502,(R u121 Z2523 121),Z3632⟩,⟨(R Z514 u27 27),Z1773,(R (R Z2698 u84 84) u124 124),Z3936⟩,⟨(R u1 Z823 1),Z2023,Z2837,Z4008⟩,⟨(R Z1099 u150 150),(R u110 (R u101 Z2304 101) 110),(R (R (R Z3183 u46 46) u58 58) u190 190),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4130,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1167 71),(R u110 Z2374 110),Z3293⟩,⟨(R u71 Z330 71),(R Z1579 u27 27),Z2613,Z3757⟩,⟨Z644,Z1866,Z2764,(R Z3958 u76 76)⟩,⟨Z897,(R u57 Z2080 57),Z2909,Z4061⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4146,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1200,Z2404,Z3372⟩,⟨(R Z386 u80 80),(R u37 (R u1 Z1678 1) 37),Z2646,(R Z3899 u84 84)⟩,⟨(R u16 (R u7 Z714 7) 16),(R u101 Z1898 101),Z2784,Z3976⟩,⟨(R (R Z992 u28 28) u148 148),Z2170,(R u121 Z2942 121),(R Z4077 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4163,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u92 (R u91 Z1377 91) 92),(R u110 Z2464 110),Z3489⟩,⟨Z455,Z1749,Z2662,Z3922⟩,⟨(R u16 Z770 16),(R u110 (R u101 Z1940 101) 110),Z2808,(R Z3994 u84 84)⟩,⟨Z1067,Z2221,(R u57 Z3110 57),Z4096⟩⟩,⟨⟨Z292,Z1510,Z2537,Z3644⟩,⟨(R u91 Z538 91),Z1799,(R u37 Z2710 37),(R (R Z3940 u76 76) u84 84)⟩,⟨(R u65 Z840 65),Z2030,Z2855,Z4012⟩,⟨Z1114,(R u101 Z2317 101),Z3211,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4134,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1182,(R u110 Z2378 110),(R (R Z3313 u96 96) u124 124)⟩,⟨Z334,Z1594,(R Z2619 u179 179),Z3818⟩,⟨(R u16 Z653 16),(R u37 Z1873 37),Z2768,Z3964⟩,⟨Z909,(R u121 Z2102 121),(R u57 Z2920 57),(R Z4065 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4150 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1224,Z2411,Z3384⟩,⟨(R u65 Z415 65),(R u101 (R u65 Z1704 65) 101),Z2650,Z3907⟩,⟨(R u7 Z725 7),Z1905,Z2791,(R Z3980 u84 84)⟩,⟨Z1023,(R (R Z2195 u44 44) u171 171),(R u57 Z3001 57),Z4082⟩⟩,⟨⟨⟨Z160,Z4167,Z160,Z160⟩,Z1448,Z2488,Z3519⟩,⟨(R u90 Z476 90),Z1753,Z2666,Z3926⟩,⟨(R u16 Z775 16),(R u37 (R u7 Z1973 7) 37),Z2817,(R Z3998 u84 84)⟩,⟨(R Z1075 u69 69),Z2254,(R u57 Z3117 57),Z4100⟩⟩,⟨⟨(R u7 Z305 7),Z1520,(R (R Z2562 u58 58) u178 178),Z3663⟩,⟨(R u16 Z557 16),Z1818,(R u101 Z2732 101),(R Z3946 u76 76)⟩,⟨(R u65 Z853 65),Z2049,Z2862,Z4016⟩,⟨(R Z1126 u94 94),(R u110 Z2359 110),(R (R Z3233 u64 64) u191 191),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4138,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1191,Z2383,Z3319⟩,⟨(R u7 Z341 7),Z1608,Z2633,Z3825⟩,⟨Z683,(R u37 Z1880 37),Z2772,Z3968⟩,⟨Z918,Z2117,(R u57 Z2924 57),(R Z4069 u96 96)⟩⟩,⟨⟨⟨Z88,Z4154,Z88,Z88⟩,(R u57 Z1253 57),Z2427,Z3390⟩,⟨(R u65 Z428 65),Z1727,Z2654,Z3912⟩,⟨(R u71 Z749 71),(R u37 Z1912 37),Z2795,(R Z3986 u84 84)⟩,⟨Z1050,Z2207,(R u57 Z3013 57),Z4086⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z1487,(R u57 Z2499 57),Z3604⟩,⟨(R Z488 u76 76),Z1760,Z2679,Z3932⟩,⟨(R u16 Z780 16),(R u101 (R u71 Z1999 71) 101),Z2830,Z4004⟩,⟨Z1091,(R (R Z2275 u76 76) u124 124),Z3167,Z4105⟩⟩,⟨⟨(R u7 Z316 7),Z1555,Z2571,Z3670⟩,⟨(R Z621 u5 5),(R (R Z1842 u44 44) u164 164),(R u101 Z2745 101),(R Z3950 u76 76)⟩,⟨Z865,Z2054,(R (R Z2883 u64 64) u184 184),Z4053⟩,⟨(R u7 Z1132 7),(R u110 Z2366 110),Z3254,Z4121⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462740 ok2462740)
