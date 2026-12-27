import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2401384 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 1368103) (lf 120960574849172) (lf 69826438225983)) (node (lf 5570207763) (lf 3154468903) (lf 69825364451415) (lf 3359011)) (node (lf 963870386419859607) (lf 12282290327) (lf 13208364209916567371814) (lf 3391829)) (node (lf 1318945) (lf 14027382981) (lf 140203907735787) (lf 3441021))) (node (node (lf 10000375941) (lf 100617059360931) (lf 1549291054346977304) (lf 3227907)) (node (lf 29139004497941) (lf 62125695688749) (lf 1843297) (lf 3457325)) (node (lf 88520954912905) (lf 16980074669) (lf 109412288176133265261609002) (lf 3539291)) (node (lf 15100813469) (lf 1679437) (lf 111225898279995991999184976) (lf 117658213859356))) (node (node (lf 10268844169) (lf 89464347826474012186542088) (lf 68725987057749) (lf 3211529)) (node (lf 99516339658901) (lf 132503030833297) (lf 123709823778976) (lf 3359035)) (node (lf 981871590655615122) (lf 11732412989545260630046) (lf 68727060930605) (lf 3375461)) (node (lf 24741763391523) (lf 1712209) (lf 1007699) (lf 1490998))) (node (node (lf 1187857) (lf 32438747488291) (lf 139103322218709) (lf 3326231)) (node (lf 30238650343447) (lf 1387139475112869924) (lf 13134568226422340206660) (lf 3342663)) (node (lf 6375612447) (lf 55531042021381) (lf 139104127590605) (lf 3285391)) (node (lf 95119098552483) (lf 5704933395) (lf 8389615675) (lf 95119098552483)))) (node (node (node (lf 10872832132) (lf 56628003282983) (lf 52232775720983) (lf 14093889002892771967038)) (node (lf 10134659219) (lf 7449600047) (lf 12913288357382577635358) (lf 3375401)) (node (lf 31338296188951) (lf 31339772715033) (lf 16040911015) (lf 3539285)) (node (lf 18143888220177) (lf 13960265924) (lf 140203773485231) (lf 3359103))) (node (node (lf 1122313) (lf 31338833174565) (lf 6241869907) (lf 3293443)) (node (lf 46732801155093) (lf 62125695672337) (lf 70925010313249) (lf 3309873)) (node (lf 87971199107208) (lf 1417373) (lf 130857723322538) (lf 3277151)) (node (lf 15100813457) (lf 5167947789) (lf 111225898279995991730552880) (lf 1376296))) (node (node (lf 24740957921293) (lf 92919941079177) (lf 68725987057693) (lf 3244301)) (node (lf 117110136316053) (lf 16174686353) (lf 7181492323) (lf 3244351)) (node (lf 18143888236565) (lf 12819325087) (lf 59930162339885) (lf 3539301)) (node (lf 55528357404707) (lf 1513262256791060496) (lf 679987) (lf 131955623329876))) (node (node (lf 3288473609) (lf 1053937981860438178) (lf 139103322218653) (lf 3490073)) (node (lf 47832446984211) (lf 1387139475112755220) (lf 13134568226422339960868) (lf 3260747)) (node (lf 6375596055) (lf 15369609413) (lf 9298226494919463764140) (lf 3457393)) (node (lf 125906229436579) (lf 1744981) (lf 8255266875) (lf 125906229436579)))) (node (node (node (lf 4630618117) (lf 56628540203047) (lf 12617996333166656897046) (lf 70927023841393)) (node (lf 1220629) (lf 11745452199) (lf 140202833862871) (lf 3522857)) (node (lf 48930482233353) (lf 11585104751532957909034) (lf 57731273498665) (lf 3473751)) (node (lf 10625756950164884652048) (lf 13960265864) (lf 1144045712696983726) (lf 3473791))) (node (node (lf 22541666230281) (lf 57728185999399) (lf 122060556427418) (lf 3449251)) (node (lf 46732801122309) (lf 11216124826914795126800) (lf 106390194929471084095471648) (lf 3473717)) (node (lf 32437539397651) (lf 1564735) (lf 62129722712109) (lf 3408225)) (node (lf 2886000675) (lf 14832771277) (lf 132507057660081) (lf 116560312827956))) (node (node (lf 112711552966797) (lf 92919873962120) (lf 68725718491165) (lf 3260687)) (node (lf 7822122132367603810436) (lf 3557187619) (lf 57731139264581) (lf 3178821)) (node (lf 51129237069837) (lf 17114325167) (lf 132507057873069) (lf 3539303)) (node (lf 55528357437477) (lf 132506252353741) (lf 2089143) (lf 139652339056726))) (node (node (lf 82209907429036952849055752) (lf 59926672416811) (lf 9298167940976811278492) (lf 3277083)) (node (lf 87421443301523) (lf 34638307581975) (lf 129757741613220) (lf 3244369)) (node (lf 10805829783) (lf 125908377247941) (lf 69826572574823) (lf 3424627)) (node (lf 99517145063557) (lf 12544200349672429731860) (lf 1711438235534573676) (lf 99517145063557)))) (node (node (node (lf 78582687194285503361908741) (lf 100616656707747) (lf 53332287348821) (lf 1729453183866896480)) (node (lf 29139004465171) (lf 16040583343) (lf 1144037465621479638) (lf 3309867)) (node (lf 84628054252196339615170568) (lf 1532085) (lf 1621357445551783976) (lf 3227993)) (node (lf 123705863954585) (lf 1794253) (lf 62129856913489) (lf 116558433779736))) (node (node (lf 92919001325701) (lf 57728186064937) (lf 68725718605909) (lf 3514795)) (node (lf 99516339626131) (lf 16174686383) (lf 123709958095056) (lf 3408183)) (node (lf 10404369013426501156891) (lf 69823216705583) (lf 68727060930661) (lf 3539297)) (node (lf 11476967587) (lf 15906611405) (lf 1085498367919390896) (lf 102266795671606))) (node (node (lf 1302673) (lf 32438747504683) (lf 139103053766869) (lf 3358995)) (node (lf 1237015) (lf 3691405331) (lf 59930430971973) (lf 3162439)) (node (lf 121506572181645) (lf 12752126112) (lf 132507057823949) (lf 3359083)) (node (lf 29140078338053) (lf 132506252353681) (lf 139653413519542) (lf 1966192))) (node (node (lf 7674638256168252833928) (lf 15906218149) (lf 69825498701915) (lf 3440927)) (node (lf 118208171548823) (lf 11437260579666835849238) (lf 57731273482311) (lf 3227987)) (node (lf 14966579355) (lf 21878194247) (lf 13503521126143666995246) (lf 3219847)) (node (lf 125906229436549) (lf 121510330671253) (lf 16980484317) (lf 125906229436549))))) (node (node (node (node (lf 1204357) (lf 30239321546787) (lf 120960574849172) (lf 14093889002893577404510)) (node (lf 1812127763) (lf 7449468971) (lf 69825364418591) (lf 3457315)) (node (lf 963870386419851410) (lf 104465886920854) (lf 13208337187768711561254) (lf 3424597)) (node (lf 18144022470681) (lf 13356277897) (lf 140203907735783) (lf 3473789))) (node (node (lf 11074183301) (lf 1035923583082487970) (lf 1549291054346960920) (lf 3252619)) (node (lf 46731190542357) (lf 62125695688745) (lf 53332690051105) (lf 3522861)) (node (lf 720660063086346376) (lf 1482925) (lf 16040960235) (lf 3162463)) (node (lf 10805780625) (lf 5436448837) (lf 111225898279995991999184944) (lf 131951865233436))) (node (node (lf 11342585993) (lf 89464347826477860678582280) (lf 53332555767837) (lf 3227913)) (node (lf 117108525703317) (lf 11879653521) (lf 6913040483) (lf 3391803)) (node (lf 981886983952629915) (lf 11732696719070832476190) (lf 62129722466349) (lf 3391845)) (node (lf 29139809902627) (lf 62128917192781) (lf 1007667) (lf 116560715481146))) (node (node (lf 1140957193) (lf 10994736874783114616866) (lf 123709890928797) (lf 3375385)) (node (lf 47830836387863) (lf 1387139475112869908) (lf 13134568226422340206628) (lf 3162443)) (node (lf 2080595991) (lf 1459212463857246212) (lf 139104127590573) (lf 3309935)) (node (lf 99517145063587) (lf 6107619411) (lf 8523833451) (lf 99517145063587)))) (node (node (node (lf 1409359877) (lf 56628540153895) (lf 48934106488855) (lf 14093884496544365527102)) (node (lf 10403094675) (lf 11879702699) (lf 123710025195735) (lf 3408169)) (node (lf 48929945346057) (lf 31339638497305) (lf 131407143297191) (lf 3359063)) (node (lf 53328528777241) (lf 114362498449544) (lf 140203773452463) (lf 3383707))) (node (node (lf 13745036271621) (lf 22542605918217) (lf 104576584825608357357961242) (lf 3326211)) (node (lf 29139004465157) (lf 62125695639569) (lf 106390194929471084095537232) (lf 3375413)) (node (lf 87971199090824) (lf 2072749) (lf 1941613) (lf 3318163)) (node (lf 1335331) (lf 6241755149) (lf 111225898279994892218925104) (lf 131952938975276))) (node (node (lf 24740957888517) (lf 97318121824393) (lf 68725718556749) (lf 3162383)) (node (lf 117108525670533) (lf 8855234388183685070992) (lf 6913024035) (lf 3277119)) (node (lf 18143888236557) (lf 12819292335) (lf 68726792233005) (lf 3359079)) (node (lf 55528894275619) (lf 1513271052884082704) (lf 1666398938913718322) (lf 1736788))) (node (node (lf 5435957257) (lf 1053944578930204834) (lf 139103053717709) (lf 3522841)) (node (lf 47832447049751) (lf 12148048020) (lf 15839568068) (lf 3293515)) (node (lf 6375858207) (lf 15369674949) (lf 1957999) (lf 3482023)) (node (lf 99517413531813) (lf 48933972369477) (lf 8255135803) (lf 99517413531813)))) (node (node (node (lf 2483200005) (lf 10847144907794660253730) (lf 12617969311018801217558) (lf 70927023841377)) (node (lf 15944596496403) (lf 16040452267) (lf 123710025162911) (lf 3162411)) (node (lf 84626873552489231146975240) (lf 11585104751532957909018) (lf 62129454243881) (lf 3490135)) (node (lf 10625756950164884619280) (lf 13960249480) (lf 1974385) (lf 3506559))) (node (node (lf 1188963496839159812) (lf 57727112241161) (lf 1810525) (lf 3457285)) (node (lf 86321931657363) (lf 132503030849709) (lf 106390194929469984315408416) (lf 3506485)) (node (lf 50031738724379) (lf 34638576148527) (lf 68726792478821) (lf 3440993)) (node (lf 6644097059) (lf 15906513101) (lf 132507124990160) (lf 117659824472116))) (node (node (lf 918828892453707908) (lf 96768366002312) (lf 123709890978005) (lf 3293455)) (node (lf 7822230220957885309074) (lf 3557187603) (lf 59930162520133) (lf 3227973)) (node (lf 10478164982626875818004) (lf 17114325151) (lf 139104127639781) (lf 3178857)) (node (lf 29139809902597) (lf 16175079633) (lf 1892567) (lf 1835104))) (node (node (lf 10805715081) (lf 11068532859376786292772) (lf 9298154428528259072156) (lf 3326235)) (node (lf 100615582834835) (lf 11437260579666835947558) (lf 129757741613220) (lf 3293521)) (node (lf 14966595743) (lf 125908377182341) (lf 62129856897071) (lf 3252619)) (node (lf 125906229469349) (lf 12544182333624451366932) (lf 1711438235534573660) (lf 125906229469349)))) (node (node (node (lf 10000343173) (lf 127004935774371) (lf 48934106603545) (lf 3162371)) (node (lf 46731190509587) (lf 8781505959783715651750) (lf 1008928926708973726) (lf 3326251)) (node (lf 84628054252200188107210760) (lf 1532077) (lf 1925227) (lf 3342681)) (node (lf 15100813471) (lf 1925325) (lf 70926084202545) (lf 1245208))) (node (node (lf 10268778629) (lf 89462576903014139050622984) (lf 51133398294557) (lf 3522821)) (node (lf 117108525670547) (lf 11879686313) (lf 123709958095008) (lf 3424567)) (node (lf 10404369013426501148690) (lf 69823216705567) (lf 62129722662989) (lf 3228003)) (node (lf 11476983971) (lf 14832738445) (lf 132507124760752) (lf 116560447045686))) (node (node (lf 1433745) (lf 32438613270563) (lf 121510733455517) (lf 3490067)) (node (lf 17044108140563) (lf 3959840803) (lf 59930430971941) (lf 3211591)) (node (lf 14832345237) (lf 1613893) (lf 132507057823917) (lf 3441003)) (node (lf 55528894341157) (lf 1080987069898653840) (lf 8523849851) (lf 2064508))) (node (node (lf 1204243) (lf 3288719399) (lf 69825498701911) (lf 3522847)) (node (lf 118209782161559) (lf 11437260579116744491030) (lf 61029942616135) (lf 3277139)) (node (lf 14966579351) (lf 21878325319) (lf 13503584177088541573166) (lf 3375485)) (node (lf 6641602578041397330052) (lf 14765695172) (lf 16980476124) (lf 6641602578041397330052))))) (node (node (node (node (lf 1335429) (lf 56627600613411) (lf 1761367) (lf 14093889002893577404478)) (node (lf 5570224147) (lf 4228243495) (lf 12913153249393756520478) (lf 3211559)) (node (lf 1253401) (lf 31339772813353) (lf 13208364209916567142438) (lf 3473749)) (node (lf 53328528793629) (lf 14027382921) (lf 132507192058031) (lf 3506557))) (node (node (lf 13221666949) (lf 1035927981531652258) (lf 1794139) (lf 3260675)) (node (lf 29138736029701) (lf 26941055115281) (lf 53332690018337) (lf 3178801)) (node (lf 87971199107220) (lf 1482909) (lf 15906726059) (lf 3211615)) (node (lf 123705863905425) (lf 6241787981) (lf 111225344864161882050265136) (lf 1277980))) (node (node (lf 11342651529) (lf 89464347826477860678565896) (lf 68725987057741) (lf 3326217)) (node (lf 99516071190661) (lf 16174686377) (lf 7181475939) (lf 3440955)) (node (lf 981886983818403986) (lf 12819325111) (lf 68726792429645) (lf 3424613)) (node (lf 55528088969251) (lf 53331750395921) (lf 811091) (lf 1523770))) (node (node (lf 5435957261) (lf 10994736881380318601250) (lf 139103322218701) (lf 3408153)) (node (lf 47832447000599) (lf 11363446580124630417428) (lf 13134550210374361710628) (lf 3195211)) (node (lf 6375596059) (lf 1459221259950268420) (lf 130307497500845) (lf 3408241)) (node (lf 125905424130211) (lf 5839151123) (lf 8523833435) (lf 125905424130211)))) (node (node (node (lf 2483101701) (lf 30239724199971) (lf 52232641470487) (lf 17114587327)) (node (lf 10403111059) (lf 11879702695) (lf 140202833862875) (lf 3424553)) (node (lf 31338296188949) (lf 1531963) (lf 130857387475110) (lf 3408215)) (node (lf 53328528777233) (lf 114362498449544) (lf 1144046262788374758) (lf 3408255))) (node (node (lf 22541129293829) (lf 57727112241189) (lf 14967087323) (lf 3350935)) (node (lf 46731190509573) (lf 11215841098488869093392) (lf 106389051217826615441096736) (lf 3391797)) (node (lf 1269787) (lf 2072733) (lf 62129722712165) (lf 3342687)) (node (lf 2617548835) (lf 7315496973) (lf 132507192107217) (lf 1409068))) (node (node (lf 42334217805837) (lf 792726454291169416) (lf 51132995575837) (lf 3211535)) (node (lf 117110136283269) (lf 3691421747) (lf 13060772241828668530722) (lf 3350935)) (node (lf 51129505521691) (lf 12819292319) (lf 132507057873125) (lf 3408231)) (node (lf 29140078370853) (lf 15101206733) (lf 2089191) (lf 131955757547606))) (node (node (lf 5436088337) (lf 1417261) (lf 121510330736797) (lf 3162395)) (node (lf 10256777031044749778962) (lf 1499191) (lf 15839568036) (lf 3342667)) (node (lf 86441664369572614550798358) (lf 14295801989) (lf 62129856929895) (lf 3359091)) (node (lf 95119098552453) (lf 46734814781461) (lf 2072701) (lf 95119098552453)))) (node (node (node (lf 4630683653) (lf 10847144912193109418018) (lf 12617996333166656798742) (lf 70927023743073)) (node (lf 29138736029715) (lf 12819226791) (lf 140202833862815) (lf 3195179)) (node (lf 84628054144109948558278664) (lf 11585104749883086422042) (lf 62129454227497) (lf 3539287)) (node (lf 10805829789) (lf 745549) (lf 70926084202605) (lf 3539327))) (node (node (lf 1188972292932182020) (lf 57728185999397) (lf 53332555817045) (lf 3482023)) (node (lf 99516071190675) (lf 11879702697) (lf 123710025212113) (lf 3522869)) (node (lf 50029859659795) (lf 34638576148511) (lf 59930565189677) (lf 3490145)) (node (lf 87650737709102135901454371) (lf 14832738501) (lf 132507124990128) (lf 131953475846196))) (node (node (lf 385041) (lf 96768365985928) (lf 139103322218715) (lf 3326223)) (node (lf 7822230220957683957892) (lf 3959873587) (lf 59930162520101) (lf 3260741)) (node (lf 10478164980977407000588) (lf 1564849) (lf 130307900350637) (lf 3211625)) (node (lf 55528894308389) (lf 15101206673) (lf 1892535) (lf 1867876))) (node (node (lf 14026940553) (lf 11068532857727317475340) (lf 1826911) (lf 3490077)) (node (lf 118207768879251) (lf 11437260579666835947542) (lf 1892455) (lf 3342673)) (node (lf 10671579287) (lf 1026937276964839556) (lf 69826572574767) (lf 3449251)) (node (lf 125905424130181) (lf 12544200348022960848916) (lf 1711436586065690716) (lf 125905424130181)))) (node (node (node (lf 11074084997) (lf 100617059377319) (lf 53332287348761) (lf 3187075)) (node (lf 46732801122323) (lf 1450033) (lf 1144037465621446814) (lf 3375405)) (node (lf 84628054252200188107194376) (lf 1532061) (lf 7315742763) (lf 3359067)) (node (lf 10805813401) (lf 1925339) (lf 62129856716849) (lf 100066027552796))) (node (node (lf 11342520453) (lf 89464347826477860678582308) (lf 68725718605853) (lf 3547567)) (node (lf 117110136283283) (lf 132503030833321) (lf 1013431976714698912) (lf 3506487)) (node (lf 120407194820755) (lf 69823216672815) (lf 62129722662957) (lf 3309923)) (node (lf 93469629776035) (lf 15906480269) (lf 132506990543024) (lf 117659958689846))) (node (node (lf 1433759) (lf 58826892337187) (lf 139103053766813) (lf 3211543)) (node (lf 30238247673875) (lf 1482805) (lf 57731139018789) (lf 3227975)) (node (lf 2214846487) (lf 55531042086981) (lf 139104396091597) (lf 3457387)) (node (lf 55528357404677) (lf 5839167571) (lf 8389615723) (lf 2080894))) (node (node (lf 1543675923) (lf 4228259887) (lf 53332690001951) (lf 3178785)) (node (lf 100615985488019) (lf 105015642742935) (lf 61029808365639) (lf 3342675)) (node (lf 14966841503) (lf 15503909063) (lf 13503584176538450182190) (lf 3391869)) (node (lf 8412490009117514285188) (lf 14765695124) (lf 2089087) (lf 8412490009117514285188))))) (node (node (node (node (lf 1335443) (lf 30239724216359) (lf 52232775721031) (lf 14093889002893577273406)) (node (lf 82814444134824463330082835) (lf 7449468967) (lf 12913288357932669026334) (lf 3227943)) (node (lf 31337759301653) (lf 31339772813337) (lf 13208364209366475784230) (lf 3490133)) (node (lf 53328528793625) (lf 14027366537) (lf 140203907735727) (lf 3539325))) (node (node (lf 13221798021) (lf 1384489) (lf 6376104027) (lf 3285391)) (node (lf 46730922074117) (lf 62125695672361) (lf 70925010313305) (lf 3211569)) (node (lf 84122707067016) (lf 2072757) (lf 16040943787) (lf 3244383)) (node (lf 15100813465) (lf 6241755205) (lf 111225898279995991998988336) (lf 125355600674856))) (node (node (lf 756688309946753156) (lf 97318121824421) (lf 53332555702301) (lf 3178765)) (node (lf 117108257235077) (lf 132503030800529) (lf 6778806307) (lf 3522875)) (node (lf 1286173) (lf 12819325103) (lf 68726792429613) (lf 3457381)) (node (lf 29140078338083) (lf 62128917192721) (lf 811059) (lf 117661971955796))) (node (node (lf 2214731785) (lf 837765199746654370) (lf 123709890863261) (lf 3424537)) (node (lf 30238650327059) (lf 1387137825643986964) (lf 13134568224772871192612) (lf 3244363)) (node (lf 4228112407) (lf 14295867589) (lf 9298240007368015970476) (lf 3441009)) (node (lf 125905692565667) (lf 12470404365078758055954) (lf 8523833403) (lf 125905692565667)))) (node (node (node (lf 4630585349) (lf 56628540137507) (lf 12617996333166656897094) (lf 140203706269886)) (node (lf 84672462880915) (lf 16040468655) (lf 123710025195679) (lf 3457321)) (node (lf 48932092846101) (lf 34638576050203) (lf 62129454243941) (lf 3424599)) (node (lf 53328528744465) (lf 13289160840) (lf 1080995317913796782) (lf 3441023))) (node (node (lf 22541666164741) (lf 57727649128487) (lf 14832853147) (lf 3424517)) (node (lf 46732801187861) (lf 11216124826914795126824) (lf 106390194929471084095537184) (lf 3424565)) (node (lf 32437673631771) (lf 1135009372759752860) (lf 68727060930667) (lf 3375457)) (node (lf 2885984291) (lf 14027432133) (lf 132507192107185) (lf 100067638165556))) (node (node (lf 9887797112474236461060) (lf 96768366002340) (lf 68725718556701) (lf 3244303)) (node (lf 6641530511650192507012) (lf 3959857203) (lf 1876069) (lf 3547567)) (node (lf 15944730714125) (lf 17114325175) (lf 139104396091627) (lf 3457383)) (node (lf 24741763391493) (lf 16174948557) (lf 2089175) (lf 1753174))) (node (node (lf 5436219409) (lf 26941055131685) (lf 139103053717661) (lf 3195163)) (node (lf 10256777044239291965458) (lf 34638441930791) (lf 15369535652) (lf 3178833)) (node (lf 10805829787) (lf 15369543813) (lf 69826572574827) (lf 3391859)) (node (lf 125905692598437) (lf 12544200349672429731908) (lf 14020102025499227553884) (lf 125905692598437)))) (node (node (node (lf 4630814725) (lf 96218610196643) (lf 12617996332616565440534) (lf 70926889525345)) (node (lf 46730922074131) (lf 16040452263) (lf 140202699612375) (lf 3244331)) (node (lf 84628054252200188107210772) (lf 104466155389082) (lf 1621357445551800420) (lf 3211609)) (node (lf 10805829785) (lf 181426532859980) (lf 62129856946257) (lf 3211649))) (node (node (lf 1188972293469052932) (lf 57727112224777) (lf 53332555816989) (lf 3490053)) (node (lf 117108257235091) (lf 132503030849705) (lf 123710025212065) (lf 3359031)) (node (lf 10404368998033204142098) (lf 69823216705591) (lf 68726792478765) (lf 3514795)) (node (lf 11208532131) (lf 15906480325) (lf 1085498367919390896) (lf 1474612))) (node (node (lf 148437157003280) (lf 1400875) (lf 123709890977949) (lf 3490065)) (node (lf 7822230220957885309060) (lf 3691405347) (lf 55531981545509) (lf 3342661)) (node (lf 10478164982626875768844) (lf 1450145) (lf 139104396091621) (lf 3228009)) (node (lf 55528088969221) (lf 16174948497) (lf 1761463) (lf 1884262))) (node (node (lf 14027071633) (lf 11068532859376786243596) (lf 53332690034775) (lf 3522845)) (node (lf 100615985504407) (lf 11437233557518980268054) (lf 61029942616163) (lf 3195219)) (node (lf 12819095707) (lf 1630279) (lf 69826438324327) (lf 3187075)) (node (lf 125906229502117) (lf 12544200349672429617172) (lf 1711438235534458972) (lf 125906229502117)))) (node (node (node (lf 13221568645) (lf 127005338443943) (lf 53332287332377) (lf 3195139)) (node (lf 15944596496389) (lf 26941189365801) (lf 1144036915530088606) (lf 3440941)) (node (lf 88520954929289) (lf 2072763) (lf 7449960491) (lf 3490139)) (node (lf 10805813393) (lf 15705260236) (lf 62129722499121) (lf 102265050841116))) (node (node (lf 92919001391241) (lf 89464347790445215167578120) (lf 53332555767885) (lf 3178761)) (node (lf 86321931657349) (lf 16174686381) (lf 123709957996704) (lf 3522871)) (node (lf 837756402579759250) (lf 69823216672799) (lf 68727060930637) (lf 3342691)) (node (lf 1351717) (lf 8707854109071898083468) (lf 1007715) (lf 131953610063926))) (node (node (lf 11678236816) (lf 58827831877675) (lf 123709890928845) (lf 3277079)) (node (lf 47830433718291) (lf 31339638464533) (lf 59930162274341) (lf 3293511)) (node (lf 4228128799) (lf 55530505150469) (lf 132507057627309) (lf 3211631)) (node (lf 55528894275589) (lf 6107603027) (lf 8389615707) (lf 55528894275589))) (node (node (lf 1812111379) (lf 7449485359) (lf 69825498701855) (lf 3244321)) (node (lf 963857191877664914) (lf 12819292327) (lf 13208364209916567371846) (lf 3375445)) (node (lf 8191210140627843104918) (lf 15436792007) (lf 132507192090855) (lf 3416479)) (node (lf 8412526040113556504708) (lf 14295793812) (lf 70927023726655) (lf 8412526040113556504708))))))
set_option maxRecDepth 524288 in
private def p2401384 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf9a1cbc6eb072d06d634081b48ca71a0c0da416d8cf605b2327c67902d9021e32c80868c97196c04340718cae01c202bc65300ad18ee32580568c6f193c02b40198c760062317c62f003118ce31980188c5318dc00c40018c520002312c625000118ae31580008ff714443fd4935883624d2457c615115d225616a8894901f0a444074269852609a249dc5711273130c280493791de17ca49ac3dd01ca1042328c65100ad22ae00088ab0cb9228e22788a292670b4c16881d30c41187e30f800090d71e042f846c78d9e1b1a40dc3130d561b063c586c08e7f171c27142c18f16206a159c2c10566017a372c001099a18ac366873e87770e5c2bc86e50ef21d7a010c03f10d604ac1dd802100a5219e43382e29263161c2dc492f91c617ca496c045025524ae2418481108519f602b864b0eee19f2451c0af114524a62ed85f28d971874368434385460aac1a186cb00ad19463b08650924f0b344664473828e11ca492c5510b7103c6078812492470b94490c68f0479247e1ad809107e924761ee83f08d5f176c357491b8b7616f41dc8523073d246601180d487630ed41d88388922f0d341a5805e922b23e431882e08f4f076c0e687a692270b3440948638586218a488c0fb025121ae01f80788e0f1c1c43585f6921f0f7420948a385c61abe35788a30be509a62938268921b0b1c021825292170b3c173447787c611dc207461b8eee186c00046d38ee61b4a42cc04504a5190e3b986428e1f12bc42c870e824315742fd407380e6006c090804692130b8c483c82107e124162f08903889217ca376c6ed072d044e17188290225240620f80a91201209e0ea851504891ab620f80a90882047441386ac91b7130c28888c911b6138a480c11d10520b8a47fc2cd05ed23f622c843091f723c444b85f291f3170c2e385f511ef1d1c27148f5808a0e3a479c4c909961fa2478c44107e123be2e083f091db0b3417048eb81c2037431148e983aa1c0616682e48d5b1ab438088e785ca219e2e483f08d1f219c34748e58bea238e44b83f091c317c441d85aa8d4b039417a42ad855a1a9402b4873831612ca3a3c8730e8d19ae29c85f08ccf1dd4333463d8c7a19aa326c64d00ad237e414811c91bb1fc417346358c6a1a3a346c7750d191b9e373839691b71d0c34544a38946045a46cc4e50b8a0fca46bc4750959235605483f2823f047c12646e9839e0912313c3970c4e1ba2334c7370cd1234e1b784ee8c631abc35886310c6a1e043a388d18bea16fc27148cf859e204a466c20b05e5222e2f08611066e222c2f848cb89c616fc2f848c98a22082c11e46e387860f1c1cb804f0dc61ddc32348c788b21002462c0a905d11c2e3c5870a9187068c16183588d9719443b086ca918307d41b984ee917f153c2d948bd81ee017a411c8230d8122ee40188a68f131e243c586aa91731fe43bd42b7856e017a45bc54d09d522d606383fe916700ec1b6838e91630b2415c805e8c3b18743718396915f15c423d8608915b130c27148ab8ef2187a454c3c70b55229e2ed85f0914b0b3c17388030be1228e3ba878091430f74208489f8bce0c4244ec5c30c0d226e3f882e091331edc0ea87d4912f1e04381c7750e050d2615d8348912b0cdc17a48938b8617ca14ac29504a522461b584ea911f15c42d046758dca0e5a31cc6390ce90d260f0824c868f0d1c1a4488d88f6181a445c607111320dc3bd488786a20d4c02f488584a606dc12a48838c2e1104259488190420fca43fc2b704a521f641082e690f7155c2764879876e0ed42fd48778bb6151c2f848758bc217ca432c27710ca17c2439c76b0f0521c61b584ee90df1fc427243498692017a434c21d10d121b610c830290d71cdc3c2486986960c0a433c6350d6119de31e867690cb1e0c350c76b0d41218e15a805e90c31d943a1c77f0e85217e12a8253036e07fa42ec3270fb50ebe1c8838f075e0dd242dc0b5011d2166318873290af11240ab485587ba0fca429c44f0be919be32e87790cdd213e42786ae90a302f4047484f8eea1a7a41ec83d0e011eae15d82c50f551a563bc8694909b0f4c260484b86d60e3a3a2c7750e8921260648402908f0b142dd4845866e181a35bc6b70f16198a421c057072e19343bc86e490830d6c1ff47358e6e1cd241fc4af0efb1df441ec77f0e6120ee3fe87648d7f18f435f48398e8220de3c58788906b11ec25748338f1e1aee3ba86ba90631e3c417c7750e1d20b629583c10b491ad631e86b490570464414c6ad104f1dfc33248258a5617c23b6c5cb0be61db4411c78b0ef5208640086b2903f02dc1fe481d889e17ca40dc76d0b952066162819706b1205e02b80350c961ddc31f46558dc218b602b862d0ca9205622484ae90270734170481183b60b82407c1bb0449203629585f49017156c404c1f709d9201e0ea82e0900b0b3c2fa82e310071f9c3c048018c721c1a3ffc2cf05c51ff63bf877c8ff7130c0e8820b09c614043a0874b8f161d2a3fcc78b0d6d1fde163825500ea16f20fec003000e07f23fac15702a6012c098812f0c47000402b861f0ef21932310c0010c4618823f9c4e30fe31ac43f7c76b0e8d1fb616682e28fd71dfc38047e980020e5c31087730dcd1f9e31886ae8fcb17842f847e38efe1ab2352c64b0eee1a923f0c2110ae614023efc36b07f5) (ReplayFast.packedGroup 6 0x8ae1158118941710b448d4a09812e029c30f4a0781261882502c9b705ed280e41b89ae9403177c2f949078a720754413868b0fc61d0c39fc73f05c122b629c81d51159224e05488930f0e1e0435a870310cd224e05488930be61da42e0890693ff184445349fd8a2a075411e452f8a5e17742f849fb86d613ca4fcc5750ade210a499c2e912660b8a47dc3dd088223ea4fbc3dd015223c241fc83f0be527d600d802304a120560c5881493e710cc1fd493b8a1e24ea4f8c0c905d527be1c589ed86b613821dac3b506e9276635e86bb0dfa1e3c4ec483d907a12ba4f5c63b0c8e013a4f4c12b13cf022408149e18bc627824f2c3dd081d278e2b889410c12178c3bf49e18bca210a4efc45907f927762f28602916b0db445a475d878e1d724edc0e5083a1a942e48410851f16f42d9828f0b21254e0ea895293b310442e0888c911f14f42d14807859a201a06bc615111d034e069800301ad1ade17b86b70231275e22189d587ba0fc420789d38fd61c324e8c0a90e6d273e16086aa8cc710443318116939b062c08b49cb91720bda4e4c36b07fd050618b831d0281271e17b82f30c4a059c32f80ec938b107c16680a9060e23c441082e291c7028c22788e31039270e36d83789383077c17249bf801a003c4df49a58d4a269449a42b7858e0ada4dfc88105c926f61bc86dd0dcd195628084ff041219541bc49918a6a26424ddc3e307ca1fa2071c0e301be188a4dcc1d1054e14f446d49b785ae0b6430f470f883e1c3c49a49b5914e20ee41d85a28ccf199c39949b3934e151c4d8c7ef0f0617c24d7c47b0c0526b62f8883b0b4126ae2f8880305c120ce1848832932f028c2278997103925864b089a9900621d24d3c547129919ce18980830a3b0c44189851d026f04dc33986ec91c3150415388e0934b1bf435e4855883621524d1c41f0882265c2f749a188362472441c41f078e063c441499f825e060c0a94833866e0b544a388330d49267620f88f093370cd41998636933304cc4b449978f021c0c1fb49958f021c0c1f7499387c20fca4c8c4c5129905760ae8169095d15e63af8578903b178440e498585aa03844c2498f8dce131c310498d8386187a354c3370c090ac635482b0931715bc302498982c60c4a4c3c44b0a7e17ba4b9c97306c9071626381c48dd315b427f46d9805e1ba21dfc1c1040608f2028c051077d122636886d90911261619a82f492c725744b1853b0ce9260e29d852d09be1bb431583e1012e0fca4c0c5570bf525fe152824492fb00c40c4811c92f70b3c3b44979867e0cf432641c5838a138a4bbc18d0965250e2d58943078e19324bac23d001a090a21ac435095d0e961d283a307ed1c86376861d0c561b4416d872106c925ce0178017048925c61e1843f09550e9e1f883a707e525be1ef81330876109c215496d884e12124b5c3df0581109e1ef842707e125a61ef843508f210aa4b3c3dd07c222ae45580ee8cfb18ec32686d10c3e0f841f883f3074e0d920b0c15f02c2181a0c8c67d032125662f3847f12b1250e2d585a30786250a4b2c5e7067215d4302496392ba13a41ae867492c30b3c1858768909b1f4c42687d892bf15c4301495d8a5a1314271495b87be10d41f849598676181a325c36909d5036e0e6830b118a1ac435086b30ee209dc139804d009602a4167825b04b2097c37386ed0c4218b41f0813101b6192a4abc6d30c91255636e82d106f20b9427f86f98df21ac24a9c4c30a22138a4a8c3cb0c3a1bba4a7c5610aa60e7a4a6c1d109c5252e04480fe8cc71c2c331494990c2168a4a3c5e7111925162f38940928715bc33a49418ae2181249fc20b0a2224fa251c0e507ba107c35586b30e1619a440084a2927f130c28144a3926a128c1f8417782ee05f4218493d8e560b92452c32d0f491e2e19587ac8eff11e423f88428ef300c40c7811c8eef096c26581b48eeb00bc120477387c203740434771854a012413b476f87c20fc23b5c2070aea0bcc41986048ed302a4171476181b222523aec3c310851d6e28f875980021a64131466f810604dc33780ec8e7b0ccc39e475784b2188a209c6bd0dfa104a3a7c2a70b551cf616a820705e51cee0ba808d02051cde166871f05c61cae3f186b88e4701041eb807885a30b441698620876f0ee41db84008e43131c160471f859a0bd238ec2cd05e51b362f088a48c571b34315469b8d9a1a6a339c6cd0ce5198636686608c8b1b3432243978e560e5a02bc72b00ad000639580008de71cac37946df8e561b7a312c7610c491b563b086d48d031dcc34043e78ee60f9a38cc7730ead1c4e3b987188d0f1dcc34346dd8ee61b7232bc7790cad19d63bc86748c3f1de430f463b8eee18ea349c7770d2519b63bb866c8db31ddc39146cf8eee1b620b6c6cf02d9006636780188d231b3c34846a38d9e1a8a2e5c7750b9518be3ba862e8def1dfc37b46c38efe1b0a33cc7370cf1192e39b864a80e31cdc03846298e6e18a237ec7370e251a0e3b586828ca71dac32946338ed618ca37dc76b0ed11be63b5874e8dd71e2c375442b8f1610aa0dac78b0369021e3c580868b971dc42e546f78ede172a290c75b0a411bae3ac85208d071d7429044cd8e7a1332340c73b099910ae38e842a8cf71c8421546798e3e10aa1f3c6f907cd196e37e83e68cb31bec1f346578dee)) (q (ReplayFast.packedGroup 6 0x20dc28085bf12bd2ba606380088fe7170c2df87f29513059c2084a1795120b4c50b49a7898614444d34ae786d60e2221ac4790869275e05789d695cb01b43ed48678fc61fac43345638ac613c248ec443015e2472544ca731511279623d89e495132a241704a27816a031400449898bb6289a339c9890ce5033605e80cd00112b8e2aa84f09187230c02f4ae1863a1f1256fc543009a09da56ec2c90b7923de47b85f095b7068c0cb805e8abf1eb42af8551073d2b662ac854d073d2b5e07a812695ab07d40f28008800315f40008762816702fc059800895a711043e5843308920ff4568c0c30f492b3e4ca8928959b11042218ac89597113c48444ab879612aa1b8c371073d2b2645287da958f192c1cf4ac585920f5c48d446d88b611b41cf4ac391960b82560c36d08052afe22c87de8fe71fcc1704abd87f600941fe4abb86da0e22357c6af05c12ae641082e4956f14542714ab58fae174c3e749d988b211ac1cf468388f627622b7c56f0d0525de1e389768dc318ac3704ab3812a029431548938882224a403c0e5100d14fe29f85f6956314fc22885f6955f15042f8408d811a0c0a544ca8905d108563438214906720cc556c3190f892aae44b85ee9553131c0da4829823220a44744aa7839a0ba2552c0330c8618da545c2d51515236e18288da954707541828240924f0c144934aa180fa0bda54fc30512252a760ea889b12a5252629e8a630a1e252254dc167022d2a661058922952f14540eb83611519232e35887e70fde1e044654a95860a1f02473c0a90882107c2f787870f021ad438188e68c7f20a408b461b8066186c31f4a9381521e6a548c7d50fb214e43ed488d8bb622322b2c5550ac92a3e16686a48acb15941cf4a8d8a7213a2545c33705e52a2605582d0950f20a417448618152270443082e4950b02a41f84097812e1dba541c44112c1206e0ed881a950311041fb4a7f8a8e07444324a7d831e00c408d4a7b80ae1d8a510c7eb0ffa288253cc7eb11cd29de2f0890b100617d253ac6510cbe03ba539c1d3038618824f1c443015e0f7420c890893a3149418b49078a2a241a403c30713a11dce18288068dbb025c3b9406d8882184c2ed85f30ef620dc4d784190e160f7423d840f0f021c0c1f787850e6a223414488a102ce12bc255806d0c6e1b741bd83a30c761bbc2b883ca928718544a149bf8c2a278a115c309045526d605889be92df18444da45eb8bd625ba49ec307127929263088a4891f7106447d48ad8a2622b2506c611141920ae183882a93ef107c4fb48e9860a23a24ccc5eb13311dde16d87768ee70b643b949698bca25a2325c5590c95260e4c187a88dd30f7c1f0862b0dc21bb41bc86e8927b0b34054893d05ed29c6033881694df10b424f4a6b8c2e17da4c6c0e5083a27322cfc2e305c202ac4c6459d8e8e17d21edc52b0bed0ece2cf859c858729842eb8a610f6e0f6c3e289830f5229ac3ea84a10b261f3c23d85d50fae0dfc2b882c30f1a28e41c6c31f0fb50b0e3e783450fd629d416184eb07660e22161c2c300860e3403b835887b71edc53089830f5229ac3ea86150b26179c5378a710f9e17543eb837f12be1e343f587fd14ea0f6c021838e87b717541bf84a109d629cc1ed838894eb0d6c1b587cb01522152539c52b0ac2229c3ed4a718bae2982537ca2d14c129b6161875c94d728b430a85d50fae15c4535872f0e82298c3d685d70f9e1074194832b0f4a20543ed4a6b906e180c51c85e70fb629a618f87c4811b175c0464a67922e010c161825294cb1e2c3ed49bd88f611e44de498386161eda430c1cb1305035e29e8a6310c2035a531c1db0a7a28ea530c7b7060e1f0252fc1bf148122264448944946b28d43c64a398bb6184c301456d8b7a28e42dd45218ada097c2904a5d87ba113c05188e491bb14f40ed88dd1475296e0ed82e694b311d42584a5783c607c400440b981720baa3bec18b089212cc3be85f6936314e44d88a4094ab07b412a4109883a184c0844a2b807a0dbc1c6408d811a28aa529c2530086245a528c6010961293e01e88f183ea09521d9c3b307b50b7e22082df0bee225c478410988f60422526c337128d292629c89b48e0f028c227870707e10436051844f125d04261ee8a4d021a042452488f0949b107422084af0e5e1cc438587eb1142041c4d04a0d8a7228345204a4b883e11ec4fb8a4993a62282523c3fd017a0022522c3dd0146113c521c54711c9290629c8a3a947f25e43268a3d88fe181a1f6c5ef0f021d1427383ed0ed928ee261850f09c528e62918590946f11240c5883e946b1ff443b4a318ae21dec3a58a3094670b5419b82fa9463130c2878500945f011412a475d808609522cec75d0b3a1baa516c5d10bae1f7423d87ce945705d407f4375824a006c094401f803e0dd2514c44f13411e6605780a10f31289e224883e9207176c481481b859e178440d82e0944b15742a7839e9447022c218422b84560bda510c8ef0bdd260e26f898307be0fca4c7c4c5131d287e47b8876940310f45004a1d8c361b441b14a1b81ee04a250cc12b02e2049a343c6870c6d285e04c82e2942b072c310419f83aa13a20cac19f032a017a509c06900d616aa508c2bd0b69283e0c08358941b1d1c453482b8836039416680a910561da2243c725090d188e10382030c45) (q (ReplayFast.packedGroup 6 0x2df62c383510c1d2dee22780af12220b9c35987e710021e0457ac8ef0be924462e185c911c913d627a89108adb13d42b647d789ea2bd2293c4f50a4d15be2b787d6963b13d458e428f89ea0a3a10fc21f0fad142e28587d68437086c3eb437d86fa1f5a2c2c5850fad162e2c587d68aff15fc3eb45cd8b9a1f5a2e9c5d30fad203e27a880e844713d4111422589ea0892286c50d0fad163627a858c8b07160c3eb45098a121f5a1bfc4f506fd164627a85908bb313d42ec4829861220a23f8c8110fe2298a5bcc54d0b652a6e21c8a9a95c707dc5714b7790020fd25bac5470c6223e44094aaf8bc22aba488c2990b212036227880c81f7011407d891110d22b6a03fc2e10bce01fa5b9c44110e92dc60ce892c96df18dc4218a1512b92d164fc8b450b452ca62ef8b2896db0b3c1704b6b9042242a478c03911e10f6e04882e90fce13ac3c083da8e9f15043a74b69854e1b62422c5e710892d9e3fc873d0c6e18845b2c1310db92d8e0708183022d2d8635c86a4969b18541b34b2f8312055a439c44310e52b0e0e88b4c90630cec41848238626208c2f846e18aca13c206fc411081e037c3704a8f83162cba468c7430ffa23422b7c57f0b690a1602282508457179c12f856e801b039405482cd0dfe1c243fc86b50c7a2a3c17b82e50232045c0af8285045600345384a35859e179c160484f839a0a9c173884f04ed1d6e224861716b116762ce89a68eaf179c189889f025e04c43ab45d58c2628d42ea459d8a8e16720d7c5d50f1a1ff446d41ad8192049203fc2830026227c18986050a3e06bc03f875880fb0a0c0098337112a2a2c44f860500fa06b43ad4abd94c2039455e469b86c6099434d86d68753152413b83a909d123de56187f30b8e23da5afc57304121412354c5e70d512d760e6823c96b717841604b0b8c262c0a584c0a113191eae0df81db0f5609520d9c613036515b602d83d70ad9267619b873690df21bc173470f96162c220d9c4410bb611ec1ee836701ca1c3c49a833f067a063c38a870d0c9a1afc3f5899d014e06ca3a3c747134d26260c5898885570aac151884296b315042fb4b578da61bc249bc7eb0ffa24da5aac3d70b752d4e23d841492430734166830504162484170416586760c4c0b2860696a30b3c4084893883e224a584c0a313190a0e19c831105061812465c9b111962c225a7c2e70e8a171c55b4b4d831611242a385e10bea1e1c33b86a30ee21fd45a5c259053e09ca5a4c399073a15a25a3c2cd11452d16301860904fa278238fc1f910e103fe0b880fe82d305a438f4a7b94f615ea574c08907fd15562aa84ec8c7f18fc3f6437186e22ba25a1c87510061ffa5a0c4c306b6139a59ccb390fd928560ef8a14967f08140da4b0b8cca1fac514c0a314510eb60ab83ad0be910fe21f8b0a8f730b3416787b885eb178417a4879859e24222c7c8790ac213aa293c5270526163a54dc3df07e107060e082050eed057e0af8a9a836728244db81b30ded2cf61cf83a110852cee054876908362ce6072863e966f1aac3858934966315943d642b7856e2cc20d9c1b305ed2cd623a89348a7f112c29f4b178bbe2c5a599c2db04b6227a598c04300f1273e1438604829b05340a483f085eb0b3c4e787fe85e70bcc17a8211041e23aa41ac41d1069276e1bb838a8d0702f40fc438f962207e41b7800886cf039420e847b0d0501d61b3839e803b0dac1c7838900ea011c00e8870913b176c33548318bce04bc23f889d06251a0e34186a51062276a597c0a111bd2cb60df82e891bf237c1744b2b8a9614dc3764b2988720f7c4974a1f83b6287a574c55909d52af60508736948f2af45234a1f8a8e287a40fc0b715d10dce1b9881f0011088611083029583031c560437386e6031c2014027804e0022593c7730e56249a53ac511098613943a385f293cb058c0418a7493af20dc3fc816502c6227417a46e987ba1ba24c4c613131114862988520923b106448e4939883227922b1c1e70ac51dae19e876a8bd310644eb45218bd2148206bc50f01ad240e288893891b7184c481488d83aa236a2eac61311190b4e2ea87d6813b027416982e291ab11340268154912f225c46a4b258f1225ea3b4c2cd0ed12c8e29588a6964306c41094b1f86b60fd258ec5bb0b7a153c2c8401b803609323aec2b70eba0874127475d856e1d7402f4b1b81f204a258cc03f02552c5e21c85f2949315c42878a48962b15042b8896e9627295c3d4494d898614444a64b1183d213b2418c83111392c3e0538b0e95eb0a4c2c846ad8152107c2208a790e62063c57a86ac895718b43bf86f5095519161428500874b107c259811d00d60e941e580350c8a1bd2587c02f02392c361f082c096170d741fb4b098b860b9a53cc7e314f12be61698af88e5b18ac3964b0785a20b822f2c5e508f2181a582c0b505d52c0e408880310ed2c061008a329383049c06c8a32910302c41b0888113812bfe0588361138220841fb4af9813a2be24e0c0b11381264e04e8992929315c44a44afd816a03d4022812686df0dbc2794aeb8ae22baa57dc3dd07c203b23b7c09d0edd2be61f089089273082c49c4af784162a2a1d7c3af004e0e3a578c1d715e12bd603584b295e702bc3f646e18dc20dea578c36109c907e60fc81e900112bbe0ed82e895db10643e54aeb8e96) (ReplayFast.packedGroup 6 0xf616282bb10c60a7418080fd0fb61f6452487d515aa094401e84ed001213bc0de83690a4a159a45ec0cd05d521f63db82cf05ce02844524869857a09e42de4839923a02bc43e4487804e1ea2213c48d08aa12f2111c30304460b4a0acc16f011d00860d2803f00f204ac0108159098110461d384270cea121a17ec0451779092e099812f1085047e01c8a5481f70f6426040f3859e2372061c1a71259008601084c08167069c0954027804e067405980c3125902ce0138227023e03cc58987b715aa1f5416984c301f61f3c3e583dd049602cc0db81e1147a1eb43ec8a630e820bf41a783450fba28d43e242fd85a6089c08f80f316261edc56a87d5004e1f2c12580b303c21eb40db8a3d0fb2298c3a0870b01f61f3c1ee886d118603645768a2d0821092e5b88027844e047c0798b130f6e2b543ea82d3098603ec3e78045037e1e9401387c504961f2c1ee80af12161aac3598a3510021f7448e834f05f9092e113811f01e62c4c3db82cf15aa1f5416983e9049602445f981b703c228f43d688dd0fb1092e08f80f315aa1f541138b130f6e0b4c49688bd034e087451e87d9116a00242e881e10fba2fb451687ad0bce298c41c895e804f03cc08f824b004e0024434802307fd21a608f80f3068a1e941138b13008a246443489d3143717443ee486990d22b6c09149d381f61f3c3e583dd044e047c0798b130f6e03644618aed08f624744e984109187011417ec1a71435092e08f80f315aa1f540df82d3036e28f42e8831f0fb21f7450687da81e703cc4348adb1701047e08f82fd0252230c08f803f04962e0a5c0c04502510bf6461821d05f9230e5f5886306aa2e0217ec0f705fa230a08fcbd7023d286e1ac8a1b10c522f656d8b19117a04925fac42d09352fce40f87ca97e3113c49b4bef8fba18443ed4bed8fb218543ee4beb849a047c01f8b8297d3117c3ef4199834a066402f4be787aa017a5f2c3d509812f8e10080d911fd2f861e984bc97bf0f4c2604bdd967612f25edc3d30b652f6615c821f049d2f5e15a8ada91a707d44694b91910a2e425eac25f04b2210a5e9c1a706b1064608b819102312f460488a5a877b01e42de83bd00a523be0cd83588afb15f42d246318c621dca473c41f088202a447385c3157223ba3bac30b1125075e0eb8774979f001c52349ef851a08922cbc3c10b2e27ba5e6c3d3072521fe10f887e979711842fd4bc98c2e23da4fcc6fb0fde13a45ab85aa93d700b4122496f869a25ba164c2b9059222c4111891712df03f418144938336124c25f4757858e15b2300c2c5123510ae41b86c10bb6184429e81d1054e145447089b314fe26440e283a909d225bc2e385c500ca2594008816513f227ac3ab8bc5087a18042154bc790c60d625e2c13102661fa25e1c17b09750ace15985b89783066c5dfc1a900bd2ef61e9839097770f6425f4bb78c262eda5dcc5bb0b7a148c2c848058bc220125dbc4490d5d2ed61b58baf0c9622dc1cf4bb38bc216725d8c3d316752e961e9837d16762e9426083910762007a59dc1a903362cea5d7c4530fbd2eb6098809302a52eae0bd849e96f315fc5bc48c786d62e24463839e8d971b2c1b142e3859e0b8c35587f9130a128c35282b710560ccc0c8c06703212a4e0b983588f872a4c3e54223836e088a1e8c3d109811e7e17082e9059e1f0c057879e819f051c0674ba98336017a07cc045034e04a41ac80f910c52e9e1ea81a9097d2e961be838897470f4c1c44ba183e62c125cfc1a702492e761e980c9034e0494260817b08a62e6e458891a973310b41fd4b97843609425cac3d9110d2dd61e985bc96bf12e4260817303522cee02f88b10b0a16ea0d9c1a70981042608481b2801b0c1c0064abd85ba2af259cc1cd16e9208e2f088228507179c14141658bce0592584c307167118fe183863e86e30e641b8489d860e2c223e9c51316bd0ade1838b3a80b3016415b4769860e1da2250c611113911c625084708937128424d449d8942127224cc4a1093112fe25f87d2897b12f43e944bb89761f4a25cc4b90fa5130626087d2834b06943e941a983521f4a0ccc1990fa5066e0cd87d28917122c3e9445788ae1f4a22ac4550fa5114e22987d2834f069c3e943d987b21f4a1eac3d50fa50f4e1e987d2896f12dc3e944b5896a1f4a249c4930fa5125624a87d2891f123c3e9448d891a1f4a248c4910fa50f461e887d288bf117c3e9446788ce1f4a232c4650fa50f361e687d288c7118c3e9446988d21f4a230c4610fa506860d087d2917f15fc45f4b9383de13b237cc7730df2240a347c68f16b928f6162885882bf057c51e4b0787020ffa499c007000a033a47bc5390a2a075447b40b1926629cc0588b06971723e45c5411f95b6087408f886880fb0b3c2f0887516861abc3bd87f90d8220dc03e4b91852e08925abc3a306c62d5c1e4428584360a125adc2d516b52c660d18b18971f0a242bd4b8d86d621c40f281f5001202dc1ff4acb815e2b2a5c5c63105cd2aae1848af68e3f113c5558a28817b1c7c05e89c88a5315fc2944b898aa622425c3c2c50a9e15ba5c2cb330ead2e0e48b835896bb0a9c5ae4b8181ee0c0a552c20b060a0b3417b892702ce2324551827d00d22a924c4c47b1311273e4e7871c895f0c143f6416188fe058425749cd814227325bfc0a10fd9)))) (q (q (ReplayFast.packedGroup 6 0x1f7419387db0bb622f43e5841b07ba0c943d2810d14ba184429583590fb21fdc48b40618ba21f7400b84870bae1f3c23d83270fb6176c30983270fb61e6c3e7841d064a28dc3d240178ba21ea424382d3007a006c00b879b011a018400b87cb0bae0dfc4388249109501863e587b7043a08043ea80d30fb60cb4195831f0f4a1eb43e280a103b6242c35586b30eee18e4030856d163a01e41ac805f079e062c0b9816f11fa28941cf85fb0a3610cc0ab815301ff012c12340d3843a080403080790fba03fc3d280d30fb903fe30984c3063a0ca43e287ad059e21dc2a381db16061dec3c086cd0eee043c0838a350e8a029404a8ab30602139c32d83951439034e3ae841480b30f5c02c408d8f52121c169803d0036005c10e8201011a1f6c1958201043a005c04687db0fb21f740698bed065a0c7c3d687b70f4a1e6c05082c3002e1f2c3e285e701e61f54516895f0f2a1ad4596887081a7087417f8078811b1f643ee85db0c2202341a2831b0f5a15042f8877b106e257c2eb87cf08f601e2046c7d90fba1edc3cd87c501a61e9405080ff0ef61e1c35a87ff05862f0404640ff8fba1f6403b87d50c22176c3e585f1155e14ac3d681ef13f5034e3ee87d90c220654046877b155e02e619487ac811b1f643ee8611106e14941ac40779462128200bc7b70f36005c3ed80770fb217443ee8bef011a02e420d8414817302a459480b90f4a0ca43d68ae10a82176c054888901e62abc19d86cd0ef61e043c181d9038e20dc381895f01a6112c07f86e70fd21b4c1b2899281ff132411540d39342025c396896c8173176c08683dd082902363ec8bef0fba1f6c3db82c3112501de2e887dd002e1f6c3cd87b70152087403b841f0882184c0308359032a24dc3d2873110e60f045dc4077978201841ac401787d21edc10e8017065a034c03b8079069e018203bc5d100ed01ee41c87ce80ef0c7c3e2832b0f5a0cb43d2821d00c22c741ac807700be05c403d87d50aae13b40ac8ad480f70b3c0ed8839082901863ab8916802f29a42e887b7059e1f643cd80a9043208743ee85710bce01841988079083e2fb4161808d0012175c03d87cf07ba26bc3ca878d0d6a1fac37b82e512b60e9c42a801711e502360548a4f01fe1f52030c79b043a018203cc1ed17520d62030c7b70fba1f64030891700be09a447740618f6e02a40f187d5149e1f742f382cf0fb201840218a6d037e07bc3d6826905ce06a41ea86ab065a01e436087a500a60c4c44f8399073604cc097825904be2cf200dc03d05a6121c3d480b90f6e006c3e587c314ce0232134cbed05862c944a241e38fb21edc07fc0f30f1502363db879b060603642eb85d10f9e1f7420d83dd011a0c6c3e285e706561f6c52583290f4a2974471852b0c222dd43ec408d8bae1f3c1ee879b083617443ee808d0f6e1eb407f835903c606042198a85065a0c7c37f87090f4a1f1451a86b50cee132c264890b02ae054c0ec8247809a2f1207fc5d10fba1f6c2ed830301b21edc3cd85d70f9e292c04683590f5a1f6c3cd87cf083603fc0d080070f4a0cbc52e83170a56150413485b50fb1078e2eb85d106061edc1ac817101fe0c7c2fd82471302078a123c7c5000e1eb43ec80f30faa253c2a9843104d6163424e829b177d07fe0ed886e803702e43d4803d090e006c3ed8a530606175c1ac80ff049e0c0c044800700060cac0ff88910ac2231a0f6c1a906b1006e05c87a9007a0b4c243824700360cc448b834f068a18140f681a917c907b63d681ed089203f2302c345069e1eb4198843303da10cc1a787dd0bb60d143e28917069a0cc422f845303520e7c43488750ef620dc29286050fb215ac1ec892490d31f7430887d907b212fc2eb849e83db1f143ee861310ea1dec41b8947082903f619487a48037091c3d683030ba21f74194801b07fe094c1c3836b049e21a43ea81bf01f9006e4998089001207b400d475d883a2622123c2470faa21b41a283030eba093a436c7c510da0cc448b834f0fba225c444890d0fb122264448aae912f1f7430986110fb20f6443ec5bb0b7a148c27a486d848e1f5418188710ebb0dac5748ad48a4b0cc41a789450fb9091e12384158bae1f3a180c547098611ec50f88a70ef61c2c41b841509f628e2123c5d10f6e076c20284cf04da1f7450687d903c6243448b41e386060d6407f81710006001c0ff875c81fb28343ec40b98f520b4c2e887dd017206fc0f581f31626078c3d687d5098603f43e580cd06320c9c3e287db0bce151c12385f50f021d1442084e6848f10cc5e740fd8f5202e42eb87cf03e61f540f587ad0ba21f74243879b08360f7419287a5014603f209ec41b148903f618c83270f8a1f6c22785e7148502e601e824f0f5100f616984870f361ea416282bb10c61f643d6803d0602086412383270f6e02e43ea88d3001203f42768871129e04f4047832d01a505d60ba843086031ea424382d3007a218c1a682bb0f5a0b143ec879b12de0c0c0bd8175064e1edc05c87d515aa13b44a785f9086102e616e8a6303b61d2418f86b510fa1f1201eca1b0fb6218c1a682bb058a1f6414e879b0bb6184401e8303048e0c043ea85d701721f3a180c7db14921f6205cc34d10da1eb43ec87db0a8221c446984ef0f9600241ad841b07ba1c7c3d2831d01721f143db8897155d) (ReplayFast.packedGroup 6 0x4cc13b8549077506563e487dd00321f5428a87d9041608c402887db059a08cc0ca822b13c62292115c3d3034e22fc260845503d311941cf419587d21e6c3e180e5083620a2028c7d5059a176c58185471022184c3f383d30f022cec2fa8433098100663e487dd045e08b4118820b040601441cc839d03d217b42ed80190fb22fbc55a819504da15042b388910f9608ac3dd83b68457176c2278b47094a2ab43db41958fb217b45f787dd0f5a0c6c3e2832305aa133c3db8b6d04561f9c3e5878107ba14bc0ca408f859a2eda00cc1e900a2082c3e4822d04620da400c87c50c0a1f143ee85db011e2ebc3e583190f6e0b3417087e70f02214c060c31d0f49023e2c984250c0d00663e487dd03d2176c0288425046608bc116823104060b5419b80c10ef61e1c3fc86c10d6a1a8c44a8b6d01b21edc40587ad062604b4041871904ee14ac59584eb09da18ac1ad81f90032024404740c18f921f741b481e900a2082c117822d0462080c103856501821eb42ad82bf16e903063fc88950d820cdc16a85930bb6109426780c1113e0c4c3db825f02c62db435886a1081a152c13b83ab0be9103641b86e70776189c340860b0e5228d420684848acb1f243ee833705aa0da42c981e90bb60144212820b099e08bc11682310d3a1aac5b687b710161eb406088950d721b0c44f825f0e32159413b4719866e01843dd40c1956a0364072879b034e049406480c1144e1f2c3d2880d16210da62c987c90fba07a402884250416133c117822d04620da440587ad06321f1438c87ba8c0f133c30347198c26112425286078a6e15962a586e70e32145a252c3370bee11c63bd87870d821a8c22ec06104ed0da63db82cd176e1e94170842515c21f9c3c086ab0d821fe416686130bb60cdc43a87e5112a111433941e980a20e74105822d0fb607a419389810f6e276422a845d059a174c2b041e980a21f243ee823103d21f2c3ec87db04160bb4252831f06560c9c29587c50f5a1edc19682d5066e233c3d286ab015e1b04030884e83d32afc3ed405186d207a402887db129e22420f4cad91121014602887c90fba184c2ed8369045a08c43ec88910aca1eb40f483b78f6e0b343fb41e991220dac43885ed03d2033420083b7064a11c21b4c20b0f921f7402887cb06d211a60368ab486d31f6c1058051045a2ad419387b7059a10143df40518f921f74117822d0462082c10387cd0f961f4455a83dd00a21edc1b487db129e13ac2fd831f06b610cc23487a50f3e02bc5bb86b286d30b342ed86110fee2d1c178c0fd0f5906562ed82cd00fa2db42258439032a1aaa028cab500a20e7c28d83dd0fba0da4275880906b61eb41938319064a1f6c5f787c50f4a1504445844f05e2101c56743698a361f74100852b129e159429187db17de1eb428683770f760bc62ed83dd089e2d64432877b009a012438588371256105c178860680a310143ee83cd06d2163c3ed8bef0bb601443db84eb09de14ac1dc81f9064a1e9438f879b034e02d425e8bab024901461668b470f4a119c3fb87ad0aca01423fbc54113551f463ec8ac707a62de23e6c7c904621f345da87d88f9b1f7405e88910f6e253c16687db17de08aa0cac3970329079e0f387ac8f93082c2e647c793b21f7a3dfc32d0ac1129625285fa820f150408388ec8f7b26a45b647bb864a1e92341c6830f6d1ed640587ac8e2322740508a868cc720f448e44a3859e278a1d3c0a908f60f7420f8615169a039449a82cd001a128c19f86630e2220bc17283f3074e21844ad818f0df61e3c26e8b448f670a9c58a47af83de1eb23d1c88504491e8624a84be8a431324290479d88fa2a220ccc199097d1d5e16a8337113d1cb622085ee8cb70cfc4bc86231409191615f87ac8c0b0c6c3d6432186421eb22c6c61f12f10fbe20c83ee8adb18544d745618f6e1e9403dc07b0f9512962e685d306561eb419384ed037e13ac1ad831f08b2115422e84330f8a15842b687bd0fa21e843e387b305aa185419b80af05ce1aac35986c1106e18e44008061108a0fdc25281568adb0c9c27681bf063e116422a845d0ada1e743d787bb0f7220e22b6c32709da06fc22c845508ba0b543e587b710721e922b0c7a30f7e1ed43e487cd05aa20e22a9c4c306ba1ba2292c0a115dd03ae31080eb0c6d11e623c89dc890f0f7c3f4442b851219121f3c2d30f810f3e2f3831316662f121dec2a911510e560f2887086530b744c1879a86070b74180ca610f350bfe00d87c085b3205c19e82f2855b0f1c0c684b08537218c42c426b843e21620b6c187067e05b2134cbc10976130424a8be684931184123cbb117bd08ae4388891037e14ac45d82e082db03844eb847f02d908761b18015001e0472009c0c91259002e00580130481086616c8aa080df168c03785a083e30b6458641ed8342118c5ef406f80de0ab20f1cab11402285c29786e6838f2df45e084bc832b1334160417388ea11ec23083d30971056650a86e6821f082c47f410d88b20fea083c80314d5034e250877b0f0e1e0435187450855021604280e507cd0236308888880c3012c024803d85aa2e1200dc7a905a600f400d821d002e17443ee8061178202340df81eb049207cc0f887d510ba28341ac87d9122e0c941ec83bc811b1ea400d821d00c2174400b8219007a121c3cd8bc1082a)) (q (ReplayFast.packedGroup 6 0x171426184c70a52095c188831506720cec09981310e320fd42268151178a210c01686328e330d741b0872087d728d41f584e4814f029c534453f87a622fa213c6ab0d821d5a0acc2c516e9029e00b854f064e1edc0ac879b059e2f2c3e580af0a3617ec3c58433084e1f540ed82e70d561acc35888010fde0f4c05385eb11b21c644d0835d131e1f3c3f48ba504b606d430082050f51109e16780af0f42109c1734159802e153c5e587cb0f6e02bc0ac87d50a7e242c3d0c1bf10f514fe2a785fb0866109e359880107ee0fc61ad88b687431f0454a8af682b3005c2a78bcb0a361e2c26787b7059e1f2c05781db05ce1aac35986b110021fbc1e984710bd62364219860106ba0d8438c83f10f521b9c310898f07ba096c0da87cf040a2e9200bca25073e1194238846513021f5419387b7063e1f14167878b03b60cb43d283a100b61f743cd80a105ce1aac35986b10d8219a440087ef04962f2c3e58159014e17ac1e78675066e0ce419d87c10c9a005c185897c82b311943c589810faa076c16782e70d621fbc12586ab0742016c3ee815907a228d42618bb084d3006c530424b898a14d427141e986220c4c12c824a838f0cb441a87ec80b7016c0e3848d1449071e0f481c7172a221a0f4c05b08aa289202dc3d304d2016c0f44269857224c20f4c05f17821e8202dc3d30a7e016c0d48269084e07a2443c60f0b0316b42fd453f8b02225c307853f110d225e2c0854f112e16e424a88b0912f153c25a85fa911f02a420d83dd12222422329c36b175e194a445c8b117a51eb62f086c50f020c4418985f504b204cc09787ac91131104535487d8b9a1f721f9c5c509a20fca3bfc1db0efd21d635a890a87670e5c34c426f84de11fc1d9409d8d561dec04e4733805206fc11f466388f610642b88615123a198c0c686ff0e06061441b87330ada22bc4b8833d13c121be57087a490db082c5ae868b0fc62a7a005c305001501be0b5806e90d3130453784be83a71dec3c387f90d6a074a430c18f1426047242fc00f1545216600c81d288c7118c3d2483d8a1e14e4465483581421e92417c7fd013920a622780af1715078e3f181e290430a9c0e68ade902f06843d242878f8a07545b6427d87c6210a13dc2870b4609ec13e871c8a7f06a45dd41ef86d603241ff40c58ab613b2058c2bb03dd027604e8b170a7e14bc05886e68073031401c812a901b0b34581465583a2151c468465383ce1952106c20d0ca5202e59b876890130cdc59347758c261dd23e8c61315051f3630988928f932d9c4b347bf8152113c1fb88210ed11eb63168b2a85c702a418382e28f3f14ac52e460382ae01941e582830c051e762ad84ea8eff151c5bd400b8a22002a3acc7a304a51d4620e871f81422c22040c0810cb10ed643e8358804b0fe401283b48e330f8404d83f08e1f0c24387455386c2154a053c361014e2362333c18b106a199c4c646f58ffa1d0c261853913da178418dc9f30be907f60fe8b0483df07bc3d6426d86361eb208fc11f0f590086136802085670acc3d646ed97261eb2370ca110f591b0e1368b4883fb09b40fe45558aaa1eb22b1c5630f590d261a487ac8d3b09b442f405384da014a2b3c26d0acd15a6136856885770aec3d641fb84da07ea165c26d0595099e1368266865f09b419745518aa21eb213cc2790f5907860f087ac857b0af43d641eb83d61eb2347c99b0625196e018897e8c4729f4311865b05f106261ee80a305aa0bb45848abd105606240c18333136a205a331c44308f6198a340c1cb03be1d62143c28705121c720b4c16b02d1178e2f1898a8c0f0a9c1528a7a86570f7c57d86610dd9074e16681d303860b8210cc32b0c0e1a3c3d640898252022409541d3859a0b843f681d30431002e105890303aa1d4435a86bf0d2223a40058aa48cab1b843d6460983f20baa303c32b10261eb2158c0570561078e3fe81e28c0718b437a42198432271a2eac2a7111d13c6154827682b317141f583e107be056443741ff859e07fa0fbc52b0a8213c40fb87ac8b572b8c3d6455b8ab61eb22b2c5ab04fe1682020c3d700820e4a0ccc3d3033107be0f78a2e8827144c2b883c707861854385874b106e11e41dd8aeb0c12180c10485bf0b82178c4f084ff0cea1e744e143bb8a2615c41e383c308f611fc32a84c90efe26f43e942bf87a62cec118c471085a12fa116c0e508360462028c3370c1500663e4822d0462082c3ee80190faa14543ec80510f5a0afc1dd87b708261e6c19587db01fa0f4c0d38471141612fa07ec2cd0f5a2edc07e44138f6e0c6c2e984130f9d0c6e19b831a88270b3435286b90fc62db418dc31b0f890eee028832386461eb2115c3dd01ca1a9420d841280a300643ea85150fb21f24117822d0416014411583ba881b0cdc2ea43bb8f6e1f543ee83bb0f4a0c9c18c87db0f8a151c206879b08e2184c22484a488e30f4c0d9440d956a1d7412343bb864a1eda115c0510f6e08ac3dd43b78afe0e7a115c43300321f543e487dd045e08b411587c5066e0edc3ed854708e205ca1dbc05106d30c9c3db422b80a2065618c87b682e7176c2a385f480a3082c55a820b04621f243ee80190faa14543ec80510fb60b34117822d040e06543e5832d02e61e9418f88110f8a1aac35883370bce1b0441b86a10622182c189806104be) (q (ReplayFast.packedGroup 6 0xc7c3e285e7059e0b9435586b30cd218e4400877907e60b0419687a5088627340c58aff023a054c4cf87c9046627941308aa8825b089c05c87d503da1f0c19487dd0f82006447486ab0ff22a2c534410983f206f205cc10907421f0400c81ed0f9606443db8a95025a1e9419680b8825b2a543e087dd025a08d453440b9859a1f643ee87db17de02e20c8c32503221e9211aca8b0e562bca0c8c1090fb20e843e0801903da1f2c3ee83270fb62fbc1918541089e2d64153877b0ff20c643e28a8b046a1292096c7d90fba1f6c5f785db168d04261d087c1003204b426781ed0fba164c28b87530d9e0dec0848ab50f96098c0c887b7064e2b920c8c9390e2a1afc23d87c1152a17a4545886e821304b426785930a2e1d4c367837b0eaa1f741d087c1003207b43e5879b0612174c3e7841b046e03943db890f064e1c5438687db0c7a1afc3f5810905ee0be451482d7067e0cf45048190874304b416941bd837a002205cc30f01710b263dd87b685231f2c3cd87c316d6215211bc2cd00320c2c05480e5083624f411b86b68343122c25f412d8fba144c3ec81a1064e1f6c2ed81ed0f96089c09683d305221f042ec849311622dd42dd852b0a9a2b643eb84f5091612fc25c81a7086610bc3cd831706121f142fa88b915ed0a461e987dd064e1f6c2ed85d7064a1f3c3d28291076a22c41d084ed05920e3a1d0c3d315b2123c25f4291834e0d5c3cd8b7508361e7a096c1a1064e1f6c0f687cb0fba04b42eb806d0f9d04b63ee85130fb2068419387db0c261ed42ed81ed0f961f042ec8019080a04b42958ad90e5a10943bd87870ff220dc35183190f8a0b5419b8af714662aac4ac8823046a08e43378771052104b619387db071e2ab430985db16e61dec3fc86c10259088e1eb8adc825b0b5419b8a3315560c4c06c879b025a216a0d0c5130fb207b43e587dd0f6e06843ed80170f420c7c19687c50f4a0b3c057856105ce175c35587f9074106863db85130fb2089c0d083db07a6069c23884bf085a2b6448d84ed11620ae4249817d02f6088c2ec43db820a1f742ed81ed0f961104309806d0be61f3c3bd87870bae1fe435a87c1152a21620d0c7b703da144c3ec87cb0fba089c3cd83290f860f6c3e783dd08360fc41f587c5059e25ec17a8acb12121aac27c87a508661c2c20781a108ea2f821f8c41b0bb61104309847b13ee275437f84fb14050fae20d83eb0c8a073446286b3100228a406043eb96ea14ac2ad81cd16f603021edc7b7044e0ca43cd87dd0bb60f6c3e2877507a6124c18e88b10f4a16f4227852b0ab617d44018aa687b7089c194879b0bb625ec3f387810fa20f4c24988b10b7a14ac56c85f5091610cc25c43b38f360ca420f89cc86cf11b43d243458f6e260c29242fd86461eda124c3170f8907ee182834483db1f740fd85d305a61f0400c82fd0faa14543ec81ed04921f6c18f83270f8a1edc54a83458ee61cac54542498faa0b4c3e08ab50bb6184c1a2840d0a8e09243e24345956a0b4c3e082f10c260d1446d40938892184c23d841d061203943338367102a027c049833f0e5e1ce43fc863d0c450d163bd8837149a0c6e30287c484930c743d284490bde1e1c35a8a9f032907b63ee8bb107a607b41248bdf10d212fc3d287db0866114c22f817902fa176c48d839f053a19142bf854703a216cc2fa89d10ef61e1c3e286c10d460cdc22e42fd85a61f741b58871112206fc295831b017a2ebc4a782fd0fb50c6e3ee831b0fb62e243e3431b912221c41b582d30f822ad4309831b03de20cc3cd431b8a5606fc17e41fb8fba089c28885130faa1f641b5889110e214ac2ad855715b206fc3ed8baf0c260c6c0f787df07fe22d43db81fb086610bc04886cd03720f6c3e28a95068a0c5a18dcbaf10e206fc3ee82270f3627243ef801d08b60dfc3d285d70f820c240478682861f176c0e687f685fb1f042ed87b7152a23b43f3878106350a4613b8273009a2f52147c82509d909a615c82910b6e0e04286426387a62de432582bf073d095e4c887e882a312e41e6839e82430c44189826302660eca02dc42716d9005e02d87dd02a21e6c09087cb002e115419387b7014e0c7c3e2897b0d5626043ea83d309822ec42618a3507ba064c3e742538b0a16d20c9c48b0971055605180a10f61054600b845508e1048600b845508e2005c18f832d0f4a2f2c2958455064e1e2c4c0879b0faa1edc3e281db0142242c35887ef17be04345a08bb0814f0c2c134406787a60bf402285bb0a16094a016c25b04be1fa200bca2502b2289400b87a9005a14fc1cf8465024100b602d85110faa0f4c5ba831f064e2604147832d11621f143db843308c222dc3d087a5059e1f2c1ad80af05ce1acc40083f507ba124c3e74017865a1e9400b854f014e00b40ac87a8805b05443ea83f10a9e0c9c3db8bcb0f9602bc3c581cd063e1f1448586b10c6a1acc40086390d561b0416785fb0866146c02d87dd07ea17141ee83df07c21f3c0168067170a055419c833b11aa210a033c1cd054a01240ab8067048a175c54a4155825e1b043db82cf039a2e1419b8339061e1f0431b82d3167e1882016c04b0c6605540ab802f005a04bc0c984210e2619fa0a8c54f064e1edc5e587cb015e146c02d87dd03aa0c7c3e285e7059e242c35586b30d621b0440087ef07d6) (ReplayFast.packedGroup 6 0xd3c1a6842d04a7175c24f421f834e005c3ed843317a6222c32285b1097e10b424a8ad90bb605dc3ea41bb8a56005c0dd845308ae1e6c3d487cb06121f0450d81fb8bae033a0ddc3b9073e15442a683290866005c3ed87d50f6e1ea43cd83090f820c643e285e102ef167416941758a56033a0a2c7cf08361e6a067c7db0f9e1e6c2ed83ac803f21f40a2801f144a17ea00fc01f028a260419388a5063e033c4588b550b76017c169817504ce1434100821f0a9d05d60ba821f0a1a0e1443f4175802e15e41be850d0402153a067c145019e01740a28981114a1e2c18f81770ba605d42fd852b03f606ec1bb83fd0122094c00b87d506d21f143e787a90f36076c19482cf083a2a3c017826884cf0e04086425395b604341c1812883f7206412941bb803e1434100814513020c7c1b482d303f505d619388a5063e005c0ba82d30af105d619388a5063e005c16988190602128a067c17b02e9007e0a285810afe051419388a5002e06ec2ae85af003e099c067426983161e9c17488df0d561ac43ea87c50f9e1ea401886c10e161a843f78b8516a6065419c80e2819f0e7c4ef810d06da033c51185d3093a05dc5494267803e06ec2d7855d0b0a15fc0a288a50f162b0456d8053073e1c8c02f817706b1094e2e98145130222943c5801706d21f543e783e70f36076c1da401f837615740a28981003e005c452832706ee0df43e587b70f9e11ec2f441bb8bf605162fc81450572094a0a2c5830bf2088c3c5831f00be0514133832513b105160dd80170b0611642e9849908d617e4452831f000e0e7c0a28b870ade0b4c1aa835702fe0ffc06c80910f820c7c1b487c50f520c144ce41bb8b0611642fc878b063e01d41fc857f064a22fc1348b0704ce06ec2864583864e229418f80170b0621ec0df87cb0f8a1edc16788391569160e2e987cf064e22943c5831f002e1f543e587c50f6e0b3c0ed88388af3128c3d48a950f6d158611a87c4803f0e2400f839089471f2c3e787c509461eda0fdc7d50f521f140fd87c08a9f1f543d487c50f8207ec3db453f866e1b0441b82830eae2ccc354825f0c3e15e2294c2cd05cd14960ea889b033d145e0ea86308a172b44231840280df15c43bd87830e9620dc37d87e112be01bc4a044fb886619521f7c855090902fe1ee83ee807700ec05f812a89eb1dec3c386b500fd023619b808c865f125402f4147828e0cba068c14701a103560a380d480a7051c0294143828e050a09fc147027d05160a3814488cf119c3d2445788ae1e9205fc0bf0f49032e06587a482b7056c3d2419d833a1e92237c46f0f4902ee05d87a4893317f424c449d8bfa1272268c5fd0b21127e2fe849e892f183c3ee4495892a1f72248c5890fb90d4e1a987dc86a30d443ee448f892e1f72246c58b0fb90d3e1a787dc88ff18343ee446d8b0e1f72232c5830fb911762e787dc88b7143c37a418988360622226c1d515490e9e2e286e883a70c140e94307860e0e9a213c5990b2d0fce182886c87e3076c34043eb85da2af2187c611061d0f6e28987b2876b0c1c388427f84fe181a1d6c41b14b9003620d800c87430b3c3f8438d860e2dfa118c44304610dc628a85d486df107c43941f9861607e2087c305021d0b1e1638b54867f07cc517432d85ba029a192c54f0a5107d60fa836e86430a0459042918a261f043e587b7015e0a4218ec7e3105d0be622883ac85eb12343ee42e58f961f0c220880481ff10cc4ec815302ae146c07f42db8986139c1ad8ba285af076c476880302e50a461668a95039a0a9c54c407f906e1b04167807f0ffd08c6051818b02ad06e61e981a7046102e605c82d706d622dc438829111221e741cf852b0aae1f6c05c85d10b9e1f043e78019017a1f041b583e90f6e2a5448986ab0ff21c7447f833101ca1e6c1ff87df01222fcc219842f100a06e412442d78fb2144c2e6429187360dc211cc045145e08ce4318197163508be24887dc83f3028455341ed8f6e1f0453087ec837b0b540308b2f170906560e884c704b60b6c0e281b5045e09ca0c8c45307f90476288811c825b0b542e5411d8b9a02e605c87d5023a1edc18c87c50a220f9c00c812d0f4a07b43e587dd01721f5408e8191089e1edc19b832303a2151c0b9877b0f0e1fe436086a31516018411c8276823b04b43d2811d0f3602e43ea85150fb214440f687cb0fba02bc16987c1152a006447482350fce1f143c0819511b60e320cac01708e218143ed843302e504b605c87d50a220f9c19287b7063a1f1405c87d50fba00640fd411d823a065408e87b701721f5428a81ed0f961f743e2812d159a06443dd8613083e179c48288e3132e062c051877b0f0e172426c835d107e1b0441b86770efa11fc301419190ba1eda096c7dd0f8a179c08e87b701721f5428a87d90a2207b43e58017174a1f6c3e78325064604f43d2411d820a089c05c87d50a2a1f6428881ed0f960ca43e181d5023a005c5d287db0f9e0f7420d812d0f8a0bd42688290825b18143bf80c0823b089c3ee81ed0f9604143e187750fb604b41908329065a1e9455386b3100207b43e5891d023904b611380b90faa1f740f687cb020a1f0c20f81d506521f142f382cf05ca1aac359880107e60b041ee811d8f9e07b43e5841f01721f540ea81050f86089c19487dd080a1dd43ed812d05da))))) (q (q (q (ReplayFast.packedGroup 6 0x2d443e586b108c61fbc5ef87d9147621f20efc547044e0bfc3e283190f6e0b340ed88110d621fbc43e837f14c60b6c3ec41a9845e1f5402a81bb0f9e089c17f80e5092a0bd423a832305e21edc050880b059a0e3435586b10fce1fe43f7878105ee18143e285e10352017c43e84c3041e2d6c1f281d70fb22a442878a3b100a13840ef84511439075e2368356835306a41ea84c10866180454885f48377015450d849503762f1c0d3879a83771254117836d03520d1c3cd41ad8bbe1774365415188be0542081c45f07a101a638e823d04820cd403440558fb60ac402a82370faa1ea4184835110fa130c4dc89a7041614443a087490ff21a4417b81d70b8626dc4d987970c31015615887db0376015411b879b034e1f543d481d107d20bb415987b7035a03240fe806b025600a41aa868b020608fc0d2c20b10f9040e0d3829d054e0d643ec835306da040c11781a486ab151c0e8874309f613a41ad884885671f542a387a903a20b3418282b3153a0d521a8c0e506bd0ac611b87db06461edc3d488990faa0c143b986ab0d621fe43a58635070214e454883510986082c5938511021e23242158aa302ce01a603482b087031ea419187b70faa1dcc35887ef12a621f2159c7a90faa1dcc35887ef12a61aac385879b034e145455b895d0a2e1714219843d08a212ec33a8475045e1b6c38b87cf06f6108c20741bb80aa1ea43ed87cb056606ea1afc45d0f9d0ace22787d506460c643e285e10b3a21f20ddc7a90faa1edc44c80d1015e1f6415981bb13060ba435983d302f3200451487cf045e12e40bc84be85671f542a388290a220d420ddc79b034e1f6432282b303761f02159c7d508e20f4c02e8067056615ac005846485a31f64068c1d50a2a14e441440558f76015423183e905e2205c3ea87b70f521f6c1a7879b065221342a381db0a2a0a9c068817d120e1a7c018802f04ee0eac02786490da60b441b18524869f118c40b8ad10a1613041c380b280ab015411bca1b0f8101563dd82f10faa1edc0ed87a90fb61f2c1828a9f0d561acc35887f910021fbc22e87cf07ba015411b841b101602a41a74055860a0b342a38a9d00aa0d563ec835188ca0c9202aca9f0d621bec3f78305059a151c54e81db0a2a0a9c54b85170496241c21c896300a90d3e125816908210d3624a84ba869726542fa4347808a27a45c041a5834a2eea1a2c3d3068a2dd20ccc4650dc1047628f857a80d704743ea40558c821d7c019805500d615f202ec05d033100960128470868b019c25c432587a62f6c0338b5e833312540cc429395a224b2135c20f0eed0036054800d134109a645a80450d39099e5c885b4843f018411841fb834e12fa0f5c3331336281c3fa41bb869e0d620d0c00513ea27bc478417f84d62b6a01ec337007a0d7c0f4402197a6051c1a383d9004105f63f387450e7d05e65e0835102fd03460ed891480f31fb455382fe80cf005c3ed80670a5610cc1e980790f6e034456c8bb5085a10bc0dc87cb0f861e6c402888f0f8a1f3c0d08ba709262f041a388b10b760a4c18b40d1802e1f6c03c87b700ce14ac21980d108a61b0c0dc87c3100a0c6a068c7d5002e1f6c03c87b707a6019c1dc852b0866157c1cf81db0a4624541ab87a90b76144445885d317621f3c068879b111e1f2c2318345097e1f9c24a878102e503461e983b9073e148c2198067002e1f6c03c87b70abe16ec45882b906ae1ea40cc817d092a0b5c10f87c080f3011c0bc807901a105fe25b834b178101e603c854d077214ac00b83d3008e1f2c2dd82b917820d34239842d03420664067849682f30f4c03c83550b7503461dc801702f20c8a023c07901a20d5c1e985bb057222c45e0849306fe2aec023417587a6005c0d387bb097e099c2168b9a81a3034403c83b9002e0f4c2dd864502ea05e636184730f7505d606887cb0772005c2a6887d0ba6098c1cf817508ad034603c835710fa174c16980d10aa2153403c83d3176216ec25f88b1173a05f40bc89d10f521f0400b87db0f8a019c219817f00322a2c3ea86b90ffa05ca0bfc2d5066e019c3cd87d50f9e13ec5b0404788a60f4c56284bf07222e7402340d187720e0203cc0790f820ee4291839f08a61f2c22b842d00ce10cc06882690f35034629580170fb60c643e285e10a460e7c2d683ad0f9e03442368bc10341034629580170fb617841d685f50ef61fe416a8385066e1ea44668ab480f3005c1dc8523073e115c22987cb085a16bc295807902fe07ea033c3830b5e06ec00b83b90a46019c0f5824f052e0c941cf845308ae0e142328225000e001419185690c120cfc06843858a4616bc00b81eb049e0a5c268850880cf0e0c2d7832503760c045e98299147a01143d1806687070d5c0dd41eb83e615a40f5438188a60e7a1b6c35306a2017a1abc3d3108d0096022892d004a2f321a6c457073d01e61a7835900f212dc1a5c46d092d0c960dd82270035099e0d384bf085a05ec0d6847284a7069c48b83d9097e10b40d3834f122e0d341ec8253097d05fe1dc80170f7611cc2178267111603dc0bf4267834e2eec48b417f834e05fc44541bb8f52005c3ed81bb077210cc0d3826705da0c143db831906461f142f087bb04d210b456c8473035a1f540fe817b0b3a174c0814269834e0f4c25f42678f82087c1a58199043e) (ReplayFast.packedGroup 6 0x29ac3c287350f021d143bd874b0ff20bfc3e581bb0f960aec02280270302068c56d836d02fe185c2618a41037e093410082970a06140424b8377084e2962013c2bb125a06b401341bb80060aec3ea850f145e02540d6c1e1103d06a60d487d882531e6c001831b02ba004c3ea80030f5206a43ec82bb015e185c29c86cd037e28ba013c35906620db401f824d004e04a20d4c6450f52006c0228a2f10fa09e43ac817188da16d20aec15d0fb505be0ea83050e3a1cf400c82030a4a138c3f9835d098a04820aec0030f15051e00182f082872554373414185aa050c17d412f94362a5208ac2d31529037654f83e68003131c00040c781220256022892d1432218c0bf407b85261f2a001c00310f9002e063812a80071f5400980030016025403d80dd0fb204543ed87470eb504563dd800a81bb1f6455687bb0f36062c287853d09861f6c17f86170eb611242f082d50ef61e1c3c189b10e9619dc37d81c903ba1f845d683bd03d6187c411812f0c9901ee04a800b00261f543ed80dd0f7601ec55640dd80162ab400587d50026130c001879b012a1f6c3d482ff0f76051c3e584490a8e17842fa87870f0a1cd431e80dd00261ea416287bb03160bfc00d814108da1d64014804306da017c1ac817102de117442887cf1626039417580910229051e224818b0a8e17842fa87870cee2eb43c287350f021c0c3bd841f01462a6c5408231087e267c1b08049028200b4088856b0dd60ccc4214141858a0b1c2dd836d0782235c24b413d85aa266c17940dd802610741af4095864e002e00180130faa1edc0058511012a037411387db0652112459c40dd844e1f6c1948547153a0b3c437409580161edc00187d5114a144411381db0f360ca40fc86ab0d621fe431a87ef0cb626445318237164e1be4087828902ce29ea005c7d50006004c0058095009b1edc0ed84c30fb61e6c05285470892062c05086b30d621f9c31c88010fde1e040ab813d09ce17d4025804d07d206b2052c7b705fe006c18088ec812b1edc0ed84c30f360bfc3ed801b0602151c47686ab0d661ac43f3866910021fbc3c084e7027a0fa406e8095014a21bc2f085f5088a09ac50e40dd828221bc3f28b5b14ee10a422284a90c7e2c2410e80dd0daa19620a0c0c10f8a1f942f084a70be904f63e187cb083e110457a400b8006004c00587d482031edc17f83010f861c02005c7b703b61e6c17f88a5076a0d7a001c00300161eec00987d50f520c643e2885d00f711245d9400b80061f543db81050f5208dc0ed82cd0ee60c140058b270d561ac454e87f90c6a14d408788c902ce09fa013c0d90279000e3ea80030fb2143c29e801302ba009c26187c100f61edc1b487db0eb61dec3c0874b0e8a28ec27081bf039227c43e5855316b62ab203dc0270f82057402281db14c60b343a487450d6a1e04173875b012202bc3ed87cb125a2c641fe8a1915b60db44ec84910201000e3ea801302ba011401382c5147a054409f8759101e065c2368497058a16d40098003064e1b0c22e849a8007009c3e0846d092e0b142da8a2f037e011400987b70d3a0b34001807b028e1b0c0a0407b8bf22894560848f00f505764528027008a06740a887d90fb60b2430b81db107a02444964151858a04fc1ac414b84ea053c18a413f852a1d6209ec20105f5040624b845d17e901560ae847d1141004e3ea8013002e1f6419380550f160c7c3e28a1b14c2040202ac05500261f543cd831f114a1f140d3878b004e0da409f87cb08c204f425d413f802e1f6405780f310f904f65c0892d092a08bc4f340559436004c193805482031edc1d0887c81f31f143e787b70f820b8c3e5400d8f9e1edc3e0800d0f9501560098055002e1f543d487d90f821edc153853d111a21f202ac78b00271f6c02a82270faa040417f814b092e004c0dd845d0f9e03940d483230632151c3e285e1027a1f2c07c87d903be066c5e08491027e05441cf413f88a60644511813f0861077e24b856b06b212ec25f829d08660f042fa878310fa1bec28785a48353125c113801b05fe1edc53082cd01420e340d486ab0d62051c3fc87ef057623fc1ac820103022f04089848d08da00a43ec8a5f049906ee009814b00aa089c3ea801b05fe205c06083590f8a0aec16287bb05aa1f643db8a610fe221f20d4c22705fe0e3435887ef10fa03e43ec8a630c0903e616283448027052c02a82270faa040400d82ff0f36069c1ac82bb058a151c3ec80f90f9e06a40dd83190f8a077c00987ca83bf17841ee844f0bea1dec5ad84c310f906ee24b87b7028e0b3443e852714c60c5c3a4873b0d6a2f445cf41a9834e24b40ad84ba829704045d3836c82870c441898259064204bc34341118a8e0b542f080a3089e1eb42fa87030ef61e1c3c286c116ca19dc1888313133e096c12f82590fea07a4326814b06ba187c1fb81dd022218a2080ca1b0376041402a849510c60bd411787d5020211fc0d48359102e2f0425b87cf14c20c8c18c85470f8a050c2f083ad0f96214452b824f042e291a0d4c47f0376041424a822f0202015443182f50faa089c17f87cf01ca06a40ef830d0bc20b540fe813d02861f2c158885106b2295c5e081d710fa1f6422d86b905ee080412742b1861a051a0fec7d500aa08bc0dd81df044e0bfc2a387cf102e1eec3db82e303b6)) (q (ReplayFast.packedGroup 6 0x1b0435187450ee22644274803d07cd020e010805b88e2019c0ac40478042005c001835702b2011c361852300b5002e16a83370eae002c35440818c4e1fa433881390db90086010879b000601a40088081155a1f54000861310ee1e1c351854703a21dc43c087450cee1dec41b86c10892062c0ca8831175a2b0c04f861f16961932040c7d5000201a4309801110ee1e1c33b877b106e1b04010879b0eba11240c5800305fe031c18c87c5066e2eb42f280611666055c04f80830c4a130c0408b5a818f00043ea80690c26004443b87850e6a1e0438187870cee1dec41b8783089200843cd818b0bb6151c20f80a30e0e08c41b78435012e0584488843f0b8a012c02483cb12a21bc437786210c76072412e820c81071f1416a853e80d3217400140218fb200043ea801100421f6c2ed844900d20bfc0bb87c080d3004401087db0002184c3ea84490bb617cc3c087450f0e1a8c3bd86c10a8e000c03481d100d61dc427488f904962ab401ec001007a1f52034c0210fb6000c3d482c500021f5403487cb01920c643e2840d0f9e2bf458982ea80d3000403687cf008a28bc4428b13144e2b5a010c327000500463dd80028017147c1e7400380021f643db80030022002c04180210faa0b4c3e08a9500d102160d3810303720edc19240838042000446d87870d6a0372010c7d90002176c3ea89a70b3a1d2421984490d6a07e4238879a80171f6400080110faa000c3db81db05fe006c166800b00420c045db806985ae10cc123402180161edc001801105fe0b343ec87a9058a17b401080010faa236c3c386b5009b031c52d400b8faa1edc00180110002176c17f82cd00461f2c3d487d90bda002c026835702b2148c03386c300b701d41fd400b858a17b401087d509861edc00085db059a008c3e582c50a8e076c30988db08921dec3c387810f0a1fe43a586b50e8a1cd40228a3d14b6139c34e820101220d6c459800b024e0e4c1bb818101b20f042838a5105f5008e2a380af10a6200c52d401180221f6c3db80030fb2005c00f831f0f8a008c02d80690f8101ee3ea81db12a601ec43a874880d31f54288800109861f2c0ed806912160244055807b0a9214d442084e50e82070451a89bb082901ee04c80ab059e00042f387d503b6254c3a087490d820704351814b0c421dc412c8b85067618da034c7d50a220b3c00085e70986076c35586b30d621b040e08a350c721fbc4a6899109ca15241ad83ff07f6024407f8185031a07a42eb833904fa1f3a02dc00110121f52011c7b70fb60004008831f0f8a0b3c2f387d50fb2007c26187cb002e000c17f801b066e008c3cd83010142071c0c587370d561acc3608a350c721d5c030831304be055c0998447010a1b9a011c7d90f520b1413440118fb61edc00187d9002e007c0088a690faa144426180af03b6000448581ff0d561ac41ae8361038228d44cc87ef07c2095a008c7d50fb2005c3db80030002007c22180af03b61ea417f801b059a14a441c86ab0d661f3c3fc86690c7200443cd8a61083e2d8c1188aff151e012416c4011858a000418f8045147a08e43e2869d0402008c4e0400380221edc56480030fb21f2c02d8013902e004a02dc7d50002184c43b87870d6a2a7c3e087810e8a269c16940118f6e2b2400182270fb200443e0803500d2016c1948817000211c42e983d30372056c09284bf01ee127a02dc00100221f0401a88170bb61f542a3805b0d561acc35887e710021a843f787810bea10cc437870b0fb20fa43ea819508e2174c3cd87c30f9e05145f0885507ba11d41b080de80d300043ec87b700062b2400887c1006a176c3ea8227134e16743a484330d6a016c238832880b72d4443740358002176c3ea844102ed00463ec87d50a8e00041828a9f059a2c2c16b86ab153a205c21984710ba61c2c5f0879b166a1f3a001c7d90006205c00887cb0027118c5ef40118006205c3ec87b7114a1f6c17f87a900360044180892d0602056c238401180021f5416b8439089621bc3ea81db059a0b8435587f900020cdc44a805b1036097c0418163026d000e3db88a50fb6000417f82cd0f52006c3ea81db0c262c2c43b83010f0e067435a8a5b00f6024400086130bb61f542a3844107da130c04a400180060c8c3db800102ba000c00987d5028e00d41858bc90002051c050815d0026062c3ea8003006a0c2c18d801302ba1f540ea82e90d6618e442b844902a61f9c3c086b10fde1aac2f0880505f214cc094887d098613940088068806b112401a853914d61e1c35a838d05fd00d600d832d006901a63a582cf02662f1433a8205036a09843af811d0a0100d605087d90f521f040f686ab0d661f9c33486390f02227418d80a10316215c2248153059a17845d6880502660be42958533033219d431384c30c822d6c32c841f12022bfc0318034804f032c0044001804e1edc0a380690faa14540ae853903aa004c30b84490bee1e043a284e30b7e071454688ad1716026405588d10eca0344001862b0c0a1b5c3e28363078626b42b2800080d31edc0978a1b0f821edc001831b0252000c3ea87730d6218d435587f903aa1cf40d2806882531f54288887c804f051c3db879b0252000c0d487a900060c6c1678026800314e453b80990a7229dc4ae84e301560002013c15d0006004c22487d50a72) (q (ReplayFast.packedGroup 6 0x176c00185390a1e01bc3964021808a000c19187b705fe0b3422082bb0002184c3ea87d9147a28bc0db8929023e1eac004878701121ad4010819c806b086c1a4403380062992015c90b0f121aa2011c00305e1008605782e680230cdc2f386ab0d621b0441b86a100c22114305859b04ed000e00887d5000614f400080210bb6184433587870f021e0c35187450df6008c1f4802b03a20a9c28a80d3038a0dc453f8273132213a41d4857500961a6a015c02307d2008400085db00061f5400886110cd61e1c351877b106e1b043fc853d0f520bfc0198035005600e418c879b0f8a0cdc16a831312ca018459985d302621f3c072814114660aa410982770d0a077430f40358002176c00187d50c2219ac3c087450a7a15c4261850f136229244d684e103ba0aa45ab403385fe008400085db00061f54308866b006a00ac18c87c5081a2ad2015c0210f520bfc00d80010bb6000c3ea86110cd61e1c35a87b700ca0b340264023804200042ed80030faa0044308866b0f061bec3c087450f0e1a8c3bd853d0f96008c0e882a70a2a034c4708771152e07141b882730752092c2ba82650d2e1a6431086f300ae0e5c09a89690791008e00880210f9600042ed87d50f520bfc01980230f6e00f401c879b155a028c22780010bb6000c3ea86110cd61e1c33b877b0d821e0419b81bd022201840ee8361005618ba01cc1a7008a00e4044800914ae2e5a01ec0010bb6000c3ea86110cd61dec41b84c3136229244a081f103920774154858c80470b34011403385fe1f2c01080010bb6000c3ea86110cd601b401a8ab480431f6c19380210fb600443db803d07d200cc18f84610f8a011c04883fc808f0b3c3ea80030a2a0a9c0e8853d00020144485884f0d8a1d9c358804b00922e143f789f9033e17fc5ab85a48067008401e87b700060a9c3ea80010c2a252400883e907ce1f540018515054e074429e8305153e0b34019817d0a4a1ac405580990d3e18d441083bf143900f600887b700421f6c3e5804700d229a400880af00661f54001853d03a20a9c028869f04ee012c139877110421b1400085e7059e242c12c825f04b62e1435586b30d621ad45e2833b100218d410a88430c5a27f41ef843b0bd619ec38d830b09021082019c7d5000614f40e882a700a21a7c13b804b04e61dc441086c50a2a00041828a9f059a248c3f985250d561ac410382030ff218d43f78827132200f413286970d321a54321862100ae0e5c4bc803301ce04d40c181690c9d01a600187d50a7a1edc03d8a68808f000c01082a70faa074429e80110a2a1f6c000804714d101463f38b4e808f185405782cf12161aac35886c1106e266437d816512ca250a010c7db064e008400d82ff0f521f6c008800100061f543db82cd008e0c7c23087c5066e014403483eb156901a63cd81a70ba62e045e1834680a31fc407983010122030a023c0110f6e1f540ed82ff008e01441da8ab480a31ea417f87b7008e00040018615059a1f540ed879b0ba602543e7809105ce1aac41b8a4d14d1011e00080030c2a0b343ea80d71292298c3f883c707860a843a0874b106e24ec17789be80431f6c19387cb00360bfc3d487db0022000400187d50f6e076c16680af05ce1aac35887f90fde298c01080470602069c022831f125a2e0404487c501aa036458089f4808f00043d482ff008e1e6c0288ab4808f069c18f8b810ec21f12010c7a900061f543db801105fe0b340ed87cb015e0b9c35887ef14c6000441c87cf00420b0c0234051859a00043ea83dd1016201c41582b708362204241833d14e1011e3db87cb008e0142008c00100062b243ea806b00222b2417f801b00d204143dd80658006000430887d50f6e0c0440640118f961eec0008011102e000c56486110bb61f5429e87b703b619ac3c387810f061ad435187450df6020c1538515152e07144c8874f06e2034c4328273075215d4032804f04ca1a4c32340838f6e076c3d482ff014a0b345e8892c8023000c0008ac90faa0044035c0d310dd00460088ac905fe01a43dd800300021f543db82c3059a2c2a008c7bb002100d600087830df61e043a2877b106e1d2c00186110bb61f5429e85710986143c520895f0fc2168c2d0847904dd00463ea80030a7a000456486110bb61f2c39687810e8a1e1c35a87b714c601b43e7801111ee00d454a401186fa1f543db81db0f52004405240698f521e6c0ce829280a302a420f87d503b6000400186150a7a1c0435586b30d621fe441b866910021fbc37d895b09c6218413d89630b7e28fa023c7d50006143c28a80010f6e1f2c17f8307156900861be879b002308e402283ae80071f6401080110f96000c5d88247064a040c22983b6800701a401080110f96004c00180470f520f4c03581050002176c3ea85470bda16744d38433087a11443a08bdf09721d2c0cd8bc11162014424f86c3032216e4066894b0ad60a643fd82210f8101461e984b9080a0fec24580750a3619d436d83790bae24fc3e0401180420f4c0358105000201a42ed87d50a8e17b40018011089e033c2fa85d309261dec2ce88b1106e1ea417f834506ae11d418c856b00a21f12035c02100061e6c0d3806b0f96040c0ba847080d7000c04187bb00d21ea403587d503a20c643e280010bb6151c22781730b3a23e43bd87870f02) (ReplayFast.packedGroup 6 0xfc3e080fd004602dc3ec8023059a03440df808f02720bc203ac073018e01d201fc0fd00461f04009803f016f2a5403bc0330f5100fe01182cd0bb6184c01f81bf15a61aba01fc0c5026a1e1c35a8a9f0f520b1403b824f04aa2f6410d803f15b6002402f80b701e103f63ed80fd00460c0c06881bf0f820b3447687e70f0204e409b87d88273176c30887f6826f004c04b8613164503f63ed80fd00460c0c3ec87c10c220b3406881bf0d5e10cc03d40fd80461f6c0628013037e0c0c07e87c0800306840004135851e0002097cbe9000104260848000817302e4000412984c60002062c0c50001000e00186e4823f194c000411d8f5e0002058c0b10001045637680008227079c00041118b560002081c1f7000104064e4800081ff2b5400040fb872a000207bc33f000103ce5d7800081d72de400040e79742000206fcb8900010376469800081af22dc00040d38b1e0002068c8710001033656c8000819707d400040c996620002063c5550001007600e800081870e3c00040bd86e6000205dc84b000102ae5738000814b158c000409f929e000204cca2b0001025e4488000812b192c0004085800625ca041c0030cf9020600184cc80f71f7c000407791820002039c4ef000101c60f2800080df000c1b2406b8ab20002034c4eb00010196276800080af13cc000405180061462026c55b000101262ab8000808f07cc000403786d6000201ac1ef000100ce5c6800080471edc010c0bd0001004e5da80008007133c000c0210f96000c5328033006a000c00083230f6e006c009802311b61e1c35a86130faa075422485db14ea0d6c30287c5121602441ff403585a600ce3e087d500a21edc00080230026000c019830503aa023c532403380061e2c02887b700461f6c3ea80130002236c3c386b5071a1dec41b86c10f0a0b3422486130bb600cc261876d0042000c02487c5066e0a0c3ab89470d52250418985e50aee04c432b8659006a19043538a3f0c4e02ac0a4814f006e0abc1e2807080671f040018a650002008c009861311b61dec41b80490f8a293455a40218006299401983e90042004a019c00306461edc00984410002184c2ed87d500da17cc3e787870d6a1dcc012c5d70f81004e01280130f95009601280330006011c00d83230601011e012879b0066000c1138323130500960018a6500060c8c3db802505fe1ea401180af00921f14023805b0fb1011e0008337059a1f5430885390942208c3bd87870d8220dc35a87570506178c01a402580060c8c3db81a700661f5454a802505e100ce001860500060bc4001803306461f1402b87b7034e1f5414386ab0d621fe436087ef008e1f043c587db004b0b443228024808f015c00183230f6e0b3c3ea8001066e011c0b787db009a005c3ec405780060c8c3db82ff0f161f6c17880478faa02bc579844f0d56201436085330a8a011a019c00305e2000c30287d50f8a015c019844f00a21edc05780d1050e20143cd86ab0d661ac429585330a8a20043f78a2900021f540ea80030fb21f3c32285d307a6130c28885b915e228d42b583df0285015e3ea8033089e01443db80af0ffe201435585330a8a1b0402382fe80a3000c191404d8faa14ec2968047859e00042f38003066e08d43ab828100a1004e02381a70026000c532804d0fb2191401280470026000c532804d0fb20c8c44c87b7020a1f543e087730d561ac43fc86350fde021426185110416113442f84e480a306c4090404d8002000c19187b711321f543088a0d022a23da023c00305e2000c19187b7008e1f6400183230f6e004c3cd830b0faa075405082e90d621fbc355874b0c8a0f4c0268453123501361e981d5044e091c5ef84c30a22254c272852b06b616e4201856b00e6276c27f404980061812023c7d5002600cc11380010c220ca447b403d81d203aa01ac90b02620fc2009c7a9002600f4022800300021f540d3892d14ca207c01a8349040201da01ec013000600043ea879b05fe006c19187b714c2299429c86110c0a1f143f2833709e9009e05d80268027004c3d4402597a6245c12980fa80271f6400981a70049004e3ec8003057a0bfc00d879b06461edc53082cd07a6004c0ac83450142019c2af824717be122c0c087cf06fe03941c880290225008600080030066184c2ed80210faa1f2c17f801b0f36110420f80470a721cb43bd8785106e1cd40b082fd0f961e6c29c872d0f0a1cd4441841f08821e0438180970f061bec3a2877b0ff21f0c1668303087e256c01e827b16dd011e00182fd00421e6c17f87cb00661f0c196804700661f2c22087d500421e6c20f82ff059a2bfc0008613000601f42ed88a30f860b7400d89a3150214cc2a286ff0e121ad40b68101039613544b58080808f11043ea841f059a2bfc00086130bb6011c0e584df09ae1cb4510877b0f0e1e0435c86650e621e340f8816d0e060e9450a861f031e18dc4bc89ce808f107c00084410c26176c3ea88e714f214cc26986b90f1a011c19e89ce808f11043ea841f059a2bfc00086130bb60d7402381cb09be1cb43bd82c103e2121a023c41f0882184c2ed86ad14f21994398878d02be12aa01ec41f007a268c54084db157100f626e84d911cd00863d480330f96008417f80030002174c178826d035e1f3a010c2ff00421f5426180010c26)))) (q (q (ReplayFast.packedGroup 6 0x1ea440b801307a6056403380cd097a122c06080f8805b000c18587ff0fce1e043598801059e144c2ed861112c2027418e843908961b0441b868b02ca257c29782ab0dce19d43698725010a0fba00cc7bb00321f6c3db82f1005a01442eb87cf00da286a028c02d0f82014454a886f00062a7c35587f9124e043c0b3844100be1f9c3c086b10c6a1acc400870b020a17840e0873d0bea14dc2a5832b16b60d7c20c80bf01d221e402a8015054a00f202ac0030832082c0e682cd124208ec27c8477136a1fa2028c7c1005a11040ce87a9008a01f43ec80bd0ef61e1c3fc86b500a203043e2807f0832000c05e87810bc20f7409684cb0c2e23ec3818441017e00543c287350ef61c2c3b780550102188415482a10c6d01fe3d4804500fe1f3a040c419000602f43c085e107ba04b4265861711f61c0c22080bf002a1e0c37d85410ede02042d183bd0c4215cc31b40818006178405e87830df61e0438187870d461dec38585410c2e11041ee80bf11f604b416f8015099213e427b827708ee1b8c2d34051820e01443f6407f811203fc11c407d80061ea40228150805b00b43e5405f8006110410581050c26176c03681d30be5014604881bf02462f8c128402d95a2040200cc7bb0031007e458817100bd0066001801f0182006417682f10fb61e6c3db87c500361104054841f0616233c43c8af910ce201435583df07ba199429b854b165607043f48661005e2c3c08c818701dd006600180c1003e0fa418082f10fb61e6c3db87c50f821104054841f0f72224c2f082e512f60b8c3e689c510ce2be430b85370a961aac2e283df0d721d3430e83970cea1b044c287530ec61b6c28e8379171e13fc283801900a1007e3e587bb003e00b43ed879b0f6e006c4c182f1039a01fc03e886e80ff184c50d407d96da1f9c3c085e10be214ac04b402d8006007c180879b0f6e1f043d480b9041600b40d582f1153e073449086ab0d620a7c15287f90c6a043c120802f11d500b60138100803f089c00d87db0602007c01b87b7005a01f406b87d880fb03ec11382ff004e008c21980d1037e041a016c0fb004e0d9c011c0370801007e08e80d080070b4c001401185ea115c25d4003800621f2004c3050f51000e00f8003064e00240d3878b114a1edc01187cb015e1f0416680170fb200b43d48305039a204c00885d30d6610cc22a87cf1002027c1ee8039963e01a2008c8a50f160c7c2fd84bb0f8a14ac23a8010805b069c04040098f6e1e6c00187c100461f2c18f87c50ba60cdc40387ce80071f04004803906321f1419b82d5064600b43d487db0bb6008c3e5801f02521f642e986110a820a9c55787cf0f76208c3bd878107ba113c09886c1106e04b42528b330bc6073c00140398f8200e43e2833705aa00b43d4879b0612008c3e5807f012a01f42e987cf0902269203fc7c100721f1419b82d5005a1ea43cd83090fb6008c3e5801f084a01f43ec85d307a61f3c4d286a508ea1ae45ee87eb1452115a03ec7c100721f1419b82d5005a1ea43cd83090fb6176c01187cb0c22174c3e786a504561ae435d837b0ffa1e3c36d89870bc619d201cc319001100b6004801f005a00e43cd402d80121eec01187cb0fb6176c05b852b075a2ad2004c7db0bb6008c3e587c10f6e0b3400487a9060a031406587c5066e00b4308830f013a228c03e87f90d8201fc21c80fc805b1ea406e87c1066e0c1416685db00461f2c00f87d901be113c0578af3046a201435586b10fce006436086350eae0c4c0988133007607343d6854b04e227ac01640df803e1f641e9847101d6119c1cf40cb8f6e1f043d48305059a032c06280958fb2007c1e980eb012a0e7a062c7b70f821ea418282cd0bb6008c3e58425018a1f1419b80df0c220c3c04e88a300fa1fe4360807f01fb112c44a87e70ce621aa06fc7c5003e1f6415f80dd8f820cdc01187cb0f36201c55a40c58f6e1f043d48305059a0314065c30f0c09031600f87d9057e008c3e5879b0182113c2e9800c8013032c3ed80c50c22176c3ed801f01ba069c040800881bb1f043db80230f961e6c06e85410be2200c3b440dd81920452065c7db018a18443e087b7059a176c01187cb019602c43cd8301114618143e282e31569032e1ce8399018a164c3db80230f961f6c3e0801f0a82159c4ff80cb0f0e1ad43b4879b034e00240228071016503163db87d9058a007c3e080230f960f4c5ba805b00ce03343cd8bdd032611d440587ce8103008c06e8045125a01c604480d4809b080c0e1823c80770f4c322804d0b79002640b8045011200ec00480710509007e43e80c5064e037c3e087b7059a008c062801f0fb218543e580fd0f8a2ad42f3833707ba29343ca878d0f261b1c37b86fd0eae2ccc49c825f06f61b7c04040fd863e031206fc78b0189034e5a1831a818b031443e40c786b601ca062c7db004611a43e540bd8a82222205bc04700c9008e011808f806e034c06f810d073d008e43e82d3004501de0df805680eb004c3ec403f812e03cc04f40238fb603f4011803f0f82023c05b87d900460b3403a830f00ed01d63ec8611059a0d3c03a81bf02261abc21980bc80eb184416685db018a1ea43b580750122207c3f681ab0d561f9c36087810a5e2ac430287c5066e048203ac19100e9031615d8075049e064410d881e811f) (q (ReplayFast.packedGroup 6 0x6400f837e804b000c01b803300261ea43ec83db0043047c00ec81f07fd0006022892d000201c200cc00b002211c41e983b103f610b423940158022006400a87cb0f36007418c87c50bc200843e783ad0a820c8a010c02108b900760018011002a006400580210f961e6c05187d9003e0dfc3e78145003a28a41ee87a90dfe1c243fc863d004a18643cb8a1b0f820c24001820b01ca08b417b802f136d00964718aac803b002c0ac80670039008600a80210646008e00183db05fe0c6404687c48043000c00c87cb001600443ec83d3003e033c2958b750b660ae45e084d107360e742398bde803f0f4c24988b10b7a019c0c980cc802b006400880150f361edc3e58155089e007c3ec80a70f961edc22e87cf08360f7444788790a820c6a00fc0110f6e00643cd81550f96002c00a803b07a60cb403c81790d65007600583d3007600440eb815901322f040358053097a016419740158006006400580110bb6007c00e86110f361edc3e5815512521dec3c3874b106e1ad44a0895f002a0e340b58513061600b44518a170b8e1b242158340803b176c00c800b00221e6c3ec87b70f96055401d83d3065a01e435987e710021e0451488530f9e14ac249801c803f0064008844f0f9500764588b748033000c010837f003e006400e401f800600841bf801f044e007200fc00300420dfc00f807b0f52002c22f80f3006e02ec1c48043096a0db424b839f0a46025a00fc00b0026007a010c0030016004c079803700f604bc219845d0046008400c87a900ea15c42898103004a2d64153883a804b04441cf40218046176c080809100f610cc00f82270f6e0ca401040238c221f62010c5f316861e1c35a8aa70635007e03d843302021f64048861112521e1c35a80158f36006c0f6400b8fb6000c010837f001600443e78023006a1f2c0368a1b0006002c008802106fe1f3c01183190f8a00d43e5806d07ba2bb422487c1004a1ea401386170fb2000c10583190f8a0b542f080350f960f74191801f0a560d2c47285f506b6005404d877b0f0e01cc3fc86c103821a8c0df86210ee2052c4cd8259007a0bea00fc0c3044602d400f819701e1009e00182d50bc20f7422488fb103a1db4056809b0ef61e043c284cb0c56188436087030e6a1b5c05f806f074612cc0c6814d0d1d009618c87c50bc200d43e5804701ce030c29580c70695008e3db8023004a1f2c48e80af00da1c2435a84af046d00960128a1b0006112430985db125211ec0d7877b0f0a0cc441b873512be1f6404b80ab078216c450784b0804b1edc01180b9089204143e08a95059a009402087d90c2e000c166820b0892078c01386b90e9a1cc4087892702ce03a4204840b0fa6140c2df85f30f0e1ad42cf82ad0c99010601b80970156010406685ad06da2e6424b4027800611240f186b90d161cc4087892712ee059c074802705460d0c31b8a730f79009e001820b009a25d430d8242804b184c35781bf01a1008e3d482ff006602c416687cb107224740df8703145e1e04162875b0fb100863ed80250016008c0088105080a009c3e5832300421ea418c87c508ba000c16a820b0bc211243098929066e1dec3c387f90d8220dc0e089990d4628cc4188313050604c4076865d0cbe198430f86511656073c3b840238022002c3db80230f5200940018405020a082c0e988db06bd008e008800b004e1f2c3db80af044e08e417f81bf059a0b9c3f387810045009e0828033006a1ea43db85d7000610143e0820b03a6008e46d845c8043011411980f680171f6c0058011004600843cd87cb0f521f3c387804a8043008c010800b00221f3c3cd87a9004e012e3e0875d1435009e001841d031600dc22483090416039404980270c2e1f6418c87c505aa0bdc35e86690e6a046c014839307820f5c256836d08ea125c2d68096804f000c072820b06120c643e2890505aa272a011c02100160044023831900321e6c3e587cf0f8a17841d6852b00c900863ed800b00221e6c3db87cf031610743ae871f046d003e0c5875080171f6c2eb8021001e101400883190f361f043e587c50016184c22e400b8bc2028c20f818b089220744cb883f16522fc43bd87870e621e34360867706460dbc118899f0746012c005848900dd0086010800e8033011c068400f8bae000c0088449060200643db87990f361f043e5818b138a07b4166841f0f7e219c48085c107c20f7c35987e70c7e1ae400786390f02038411882f902a601bc03186d10da619b409e813a8033004422e810101220c043db88db0f0e1ad43f687c080231eec00180190046205c3ed87b7009e004401387d905e2014428982a7124208da028c45d102e1ea400d892d068e056c1a6404f8006205c178805107b61f6423881b907a607ec48d88b102f6013a028c0030f520bfc02d87d9011a21ba027c15b0249009e23883d300ba2e6a011c7bb000600643ed879b0f6e0bc4011830b039a009c3ec8541054e0f6c289845d0f9e01443e587c3118a223c35986b10896200431a86a110aa1b6432d8277010a255c027405188c601ea013c2f10f6e1e6c01181cd0616205c00983d30f961f0c46286b310021304219806713422dd43e784931161008e3db87a905fe006c02887d90a82008c3e587690fce1e044ff80c108ba03e2011c463004603ec01340518036) (ReplayFast.packedGroup 5 0x267c219843b0bf614ac06d40138106193408580870c3d004600187b70012003418f87c5059e22943c5800f0f96005c3ec879b02aa0c043e0829103da062435586b10fce1f3c3fc86c1106e2d94350852108ba2a2c4c285710bce0cdc108820f0c1601841898133090a1c9c39287290c4219d432881d90a8613c2007c03f00110036004832700121e2c452800f0f361edc3e58155088600443e7800d1342006c38486b503f10046008845c801f000c0048011114a1e2c005879b0f6e1f640c580a108ba1f3c20e800f05fe02e418581cd03f2237c35586b30d620c7c01780310cd218d43e2811716ba070410480e2802300240088013002a1f3c3cd87b70f96110c48e800d0e12006c35a81f90f15004e008840500260bb43cd87b700361f2c3e180150006110c0c5841f0616089c004878b063e2a9c0e687c510ce2be446f86ab0d66199401781c10c720ecc4cf88aa803f104c15385a880331e2c0044015914a0022009c301002200243c5831f114a1e6c3db87c10f961f140e383370d561acc3608639043d002e01b800b0011004604780088017012403440098fb6004c11b80030016002400a8013064600d422e837f00321f640d387cb0022113c3e783dd0a820c643e285e10bea1e04381801f0f520a9c28987870d22082c010835b07ea0244059873305d5008600180090016004c00a81a7063200d422e87c50f9e0c8c1bf80190fb2150400887cb089e17842fa878107ba04b4381801f0f52082c15385130f0e1a44010802303660e2c2398029077201dc11f40238006002c004801500260c8c01a845d06fe00643ec81a70f96004422787cf07ba150418c87c50bc217d43c08703003e1ea415385130f061bec3bd870b07820f341ea85a508e60db427e84bb06b211d4165828d0516105c06c812506ea02d40844021800600540048013006a11741bf801906460e641ce856700d1007e496891f11e9004e00a8009006a0c8c011801e8013005401287b70026286c3e080270012000c00a802500261f2c22e87cf07ba007c00887b70f82009c1668af30f522b2c35587e70a26082c3fc874b0f02043c20585050a0616fc451859510a5004e00a80250f6e002c01b803301e61ea450d87c1152a0b3400987e3153e0b8406480768027000c01987a90416004c3ec8513006e1a2c5ae8020804f000c00581a700020042012c0030016005400885db0f6e00943e5844f015e007c2b8861112521dec3c387810e9620dc35a870312be009c016837f0f9e0f741fa892f06b6101c47a87a90a2613fc28285c704520b9a016c1a7080a175c54a807e804f02bc227807901a5007e001800b0fb2))) (q (ReplayFast.packedGroup 4 0x16a429883c703d20cec19c8843086e04cc1f18678801700dc052801c800f001400d87b70012002c45285d70f160c7c3e587cf039a1f141678838800b000c3db80090f16004c01080050f520a44452400580061edc00f801300421f2c00487c1059a003402288a508ba1f3c41c81bf145e094443182b5044a065c003800501aa04aa010c00300121e2c3e0800d00661ea405c83f28027002400f87b70f820b3400687d900262294005845d0f521f2c3e78a9513c5007e00187c10f6e008430a85710032007c3d4851304162a541538b5d0d121a343a58aeb0ece0eec2d4401f80061edc01086150f82007c3e5800900461f3c33188a48047000c0068045044e00842b887c1003e1f2c202823900fe06fc07f819d15b6065c07a80af056a0a6c093802b027e203c04582488043000c3e0801f0f96003400480130f52229418f820b152a158200fc003001a002401b803300161ea408687d90172027c02b83f30226007200ac6fb0029004e00987d8802b000c2b8801e8027000c0048049008a0b141338a3c80232b442378402801b00241938003001a003c00488a50f161e6c00b81550f6e1f643e5831f0f8a0b3c008801b0616073428982a7154e086435586b30d621f9c10482050e9618e440086350d4214845b4865b048a20841d38bc50026) (q (ReplayFast.packedGroup 3 0x3c00488a50f161edc3e5831f015e1f1400085d700361f3c0e683dd12161acc4008003086617e401c400380061edc0048005114a003c3e580af063e1f143c580010036073448586b10df6005c3ec8a1b0ae2144c153800d036620b42fd40018006002400280170fb2003c452878b00020a443d440018006003400281a7001e002400088a4800b002419380051436000c002801b000e1f6428987b70012185400587cb0032175c3e78aed114a247437f80150e09002e00180070fb215c430a80050036144c3db800d001200dc2eb8011063e1f3c3e2847b059e179c2b687950f261e4436386a30df6002c15388210b46) (ReplayFast.packedGroup 0 0x48327000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2401384 : (runProg 6 (evenMask 217) (s2401384,get4 s2401384 0) p2401384).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h58 h60 h92 h94 h96 h100 h108 h116 h122 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R (R (R (R (R Z3104 u92 92) u108 108) u116 116) u122 122) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2401384 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z917,(R (R Z2168 u105 105) u122 122),Z3231⟩,⟨(R u1 Z396 1),(R u7 Z1141 7),Z2394,Z3477⟩,⟨(R Z544 u67 67),(R u123 Z1387 123),(R Z2616 u59 59),Z3708⟩,⟨Z758,(R u100 Z1845 100),Z2834,Z3876⟩⟩,⟨⟨(R u65 Z66 65),Z954,(R (R Z2248 u36 36) u60 60),Z3321⟩,⟨Z452,Z1186,Z2435,Z3531⟩,⟨Z583,(R u94 Z1535 94),Z2722,Z3741⟩,⟨(R u96 Z800 96),Z1905,Z2880,Z3972⟩⟩,⟨⟨(R u100 Z185 100),Z994,Z2341,Z3352⟩,⟨Z478,Z1224,(R (R Z2487 u108 108) u128 128),Z3589⟩,⟨(R Z647 u69 69),(R Z1574 u32 32),Z2768,Z3775⟩,⟨Z865,Z2011,(R u57 Z2924 57),(R (R Z4047 u60 60) u124 124)⟩⟩,⟨⟨Z334,Z1034,Z2367,Z3430⟩,⟨Z499,(R (R Z1310 u30 30) u58 58),(R Z2562 u58 58),Z3651⟩,⟨(R u7 Z714 7),Z1732,Z2796,Z3823⟩,⟨Z891,(R u57 Z2074 57),(R u57 Z3112 57),Z891⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z924,Z2177,(R Z3236 u59 59)⟩,⟨(R u65 Z415 65),(R u7 Z1149 7),(R Z2408 u39 39),Z3508⟩,⟨Z552,Z1402,(R u123 Z2638 123),Z3715⟩,⟨Z769,(R (R (R u100 Z1865 100) u108 108) u116 116),Z2847,Z3880⟩⟩,⟨⟨Z141,Z972,(R u37 Z2281 37),Z3325⟩,⟨Z456,Z1198,Z2451,Z3550⟩,⟨(R (R Z597 u92 92) u108 108),(R u96 (R u94 Z1540 94) 96),(R (R Z2748 u113 113) u125 125),Z3754⟩,⟨(R u96 Z804 96),(R u37 Z1912 37),Z2884,(R (R Z3996 u60 60) u124 124)⟩⟩,⟨⟨Z261,Z999,Z2345,Z3375⟩,⟨Z482,(R u96 Z1228 96),(R u57 Z2499 57),Z3609⟩,⟨Z653,(R u96 Z1582 96),Z2772,Z3783⟩,⟨Z871,(R (R Z2033 u36 36) u39 39),(R u57 Z2928 57),Z4136⟩⟩,⟨⟨(R u7 Z340 7),(R Z1072 u69 69),Z2371,Z3437⟩,⟨Z509,(R (R Z1314 u30 30) u58 58),(R Z2567 u58 58),Z3666⟩,⟨(R u7 Z723 7),(R u100 Z1750 100),Z2804,Z3829⟩,⟨Z899,Z2117,(R u57 Z3123 57),Z899⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z935,(R Z2193 u59 59),Z3266⟩,⟨Z440,(R u71 Z1167 71),Z2414,Z3515⟩,⟨Z564,(R Z1469 u30 30),Z2651,Z3721⟩,⟨(R Z782 u32 32),(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z2858 u103 103),Z3884⟩⟩,⟨⟨Z158,Z979,(R (R Z2325 u105 105) u125 125),Z3333⟩,⟨Z460,(R Z1206 u32 32),Z2459,Z3568⟩,⟨Z605,Z1553,Z2757,Z3759⟩,⟨(R u1 Z823 1),(R u101 Z1933 101),Z2901,Z4025⟩⟩,⟨⟨Z293,(R (R Z1020 u92 92) u116 116),Z2349,Z3386⟩,⟨Z488,(R u57 Z1244 57),Z2544,Z3632⟩,⟨Z661,(R u96 Z1588 96),Z2783,Z3792⟩,⟨Z877,Z2051,(R u123 (R u121 Z3038 121) 123),Z4146⟩⟩,⟨⟨Z360,Z1080,Z2379,Z3446⟩,⟨Z520,Z1358,(R (R Z2592 u113 113) u122 122),Z3691⟩,⟨(R u71 Z736 71),Z1755,Z2811,Z3837⟩,⟨Z904,(R Z2140 u58 58),(R (R Z3180 u30 30) u58 58),Z904⟩⟩⟩,⟨⟨⟨Z61,Z945,Z2224,(R (R Z3289 u32 32) u60 60)⟩,⟨Z446,(R u71 Z1175 71),(R Z2429 u103 103),Z3524⟩,⟨Z570,(R u96 (R u94 Z1527 94) 96),(R (R Z2673 u36 36) u60 60),Z3727⟩,⟨Z791,(R u101 Z1891 101),Z2865,Z3951⟩⟩,⟨⟨Z181,Z988,Z2335,Z3337⟩,⟨Z472,(R u96 Z1217 96),(R (R Z2482 u108 108) u128 128),Z3574⟩,⟨(R Z623 u5 5),Z1568,Z2764,Z3764⟩,⟨(R u65 Z843 65),(R u101 Z1939 101),(R Z2909 u128 128),Z4034⟩⟩,⟨⟨(R u71 Z320 71),Z1025,Z2361,Z3401⟩,⟨Z493,(R u57 Z1251 57),Z2553,Z3642⟩,⟨Z696,(R (R u96 (R Z1657 u92 92) 96) u128 128),Z2791,Z3801⟩,⟨Z881,Z2057,(R (R u123 Z3050 123) u124 124),(R (R Z4162 u60 60) u124 124)⟩⟩,⟨⟨Z386,(R u94 Z1120 94),Z2385,Z3463⟩,⟨Z526,(R Z1366 u59 59),Z2597,Z3701⟩,⟨(R u71 Z746 71),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R Z2829 u39 39),Z3868⟩,⟨Z910,Z2161,(R u94 Z3204 94),Z910⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z919,(R (R Z2169 u108 108) u122 122),(R Z3232 u59 59)⟩,⟨(R u1 Z398 1),(R u7 Z1145 7),Z2401,Z3483⟩,⟨(R Z545 u67 67),(R (R Z1388 u89 89) u92 92),(R Z2618 u59 59),Z3710⟩,⟨Z759,(R u100 Z1848 100),Z2837,Z3877⟩⟩,⟨⟨(R u65 Z69 65),(R Z966 u67 67),(R (R Z2249 u36 36) u60 60),Z3322⟩,⟨Z453,Z1189,Z2439,Z3534⟩,⟨(R Z593 u92 92),(R u96 (R u94 Z1537 94) 96),(R u101 Z2729 101),Z3750⟩,⟨(R u96 Z801 96),(R u37 Z1906 37),Z2881,Z3976⟩⟩,⟨⟨(R u100 Z186 100),Z995,Z2342,Z3353⟩,⟨Z479,(R u96 Z1225 96),(R u57 Z2490 57),Z3591⟩,⟨(R Z649 u69 69),(R Z1577 u32 32),Z2769,Z3776⟩,⟨Z866,Z2025,(R u57 Z2925 57),Z4056⟩⟩,⟨⟨(R u7 Z335 7),(R Z1046 u5 5),Z2368,Z3432⟩,⟨Z500,(R (R Z1311 u30 30) u58 58),(R Z2563 u58 58),Z3661⟩,⟨(R u7 Z716 7),(R (R Z1734 u33 33) u36 36),Z2797,Z3824⟩,⟨Z892,(R u57 Z2076 57),(R u57 Z3116 57),Z892⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z926,Z2179,(R Z3237 u59 59)⟩,⟨(R u65 Z418 65),(R u71 Z1158 71),Z2409,Z3509⟩,⟨Z555,Z1408,Z2639,Z3716⟩,⟨Z771,(R (R u100 Z1866 100) u108 108),Z2850,Z3881⟩⟩,⟨⟨Z152,Z973,Z2299,Z3327⟩,⟨Z457,Z1201,Z2456,Z3563⟩,⟨(R (R Z598 u92 92) u108 108),(R u96 (R u94 Z1541 94) 96),Z2753,Z3756⟩,⟨Z811,(R u37 Z1914 37),Z2885,Z4013⟩⟩,⟨⟨Z264,Z1002,Z2346,Z3382⟩,⟨Z484,Z1231,(R u57 Z2503 57),Z3610⟩,⟨Z654,(R u96 Z1584 96),Z2773,Z3784⟩,⟨Z873,(R (R Z2034 u36 36) u39 39),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z4137 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z341 7),(R Z1074 u69 69),Z2372,Z3439⟩,⟨Z512,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3668⟩,⟨(R u7 Z725 7),(R u100 Z1752 100),Z2806,Z3830⟩,⟨Z901,Z2119,(R u57 Z3124 57),Z901⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z940 u3 3),(R Z2194 u59 59),Z3267⟩,⟨Z441,(R u71 Z1171 71),Z2415,Z3517⟩,⟨Z567,(R Z1470 u30 30),Z2654,Z3722⟩,⟨(R Z783 u32 32),(R (R (R u100 Z1870 100) u108 108) u116 116),Z2859,Z3885⟩⟩,⟨⟨(R (R Z163 u3 3) u36 36),Z980,Z2329,Z3334⟩,⟨Z467,Z1212,Z2461,Z3569⟩,⟨Z609,Z1564,Z2758,Z3760⟩,⟨(R u1 Z827 1),(R u101 Z1934 101),(R (R Z2906 u116 116) u128 128),Z4026⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1021 u92 92) u116 116),Z2356,Z3388⟩,⟨Z489,(R u57 Z1245 57),Z2547,Z3635⟩,⟨(R Z675 u30 30),(R u96 Z1589 96),Z2784,Z3793⟩,⟨Z878,(R u100 Z2054 100),(R u123 (R u121 Z3039 121) 123),(R (R Z4150 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z365 71),(R Z1098 u30 30),Z2380,Z3449⟩,⟨Z522,(R Z1363 u59 59),(R (R Z2593 u116 116) u122 122),Z3694⟩,⟨(R u71 Z740 71),Z1758,Z2813,Z3854⟩,⟨Z905,(R Z2141 u58 58),(R (R Z3181 u30 30) u58 58),Z905⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z947,Z2227,Z3317⟩,⟨Z447,Z1177,(R Z2430 u103 103),Z3525⟩,⟨Z571,(R u96 (R u94 Z1528 94) 96),Z2700,Z3732⟩,⟨(R u96 Z794 96),(R u101 Z1892 101),Z2868,(R (R Z3957 u60 60) u124 124)⟩⟩,⟨⟨(R u100 Z182 100),Z991,Z2336,Z3338⟩,⟨Z473,(R u96 Z1219 96),(R (R Z2484 u108 108) u128 128),Z3575⟩,⟨(R Z625 u5 5),Z1569,Z2765,Z3769⟩,⟨(R u65 Z849 65),(R u101 Z1940 101),(R (R Z2910 u116 116) u128 128),Z4041⟩⟩,⟨⟨(R u71 Z321 71),Z1028,Z2362,Z3408⟩,⟨Z494,(R u57 Z1253 57),Z2554,Z3644⟩,⟨(R u94 Z697 94),Z1712,Z2792,Z3805⟩,⟨Z882,(R Z2061 u103 103),(R u57 Z3106 57),(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨Z387,(R u7 Z1135 7),Z2388,Z3467⟩,⟨Z529,(R Z1367 u59 59),Z2600,Z3703⟩,⟨(R u71 Z749 71),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R Z2830 u39 39),Z3873⟩,⟨Z911,(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R (R Z3205 u122 122) u125 125) u128 128),Z911⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z921,Z2170,(R Z3233 u59 59)⟩,⟨(R u1 Z402 1),(R u7 Z1146 7),(R Z2404 u39 39),Z3500⟩,⟨Z546,Z1396,(R Z2619 u59 59),Z3712⟩,⟨Z762,(R u100 Z1851 100),Z2839,Z3878⟩⟩,⟨⟨(R u65 Z70 65),(R Z969 u67 67),Z2276,Z3323⟩,⟨Z454,Z1194,Z2442,Z3545⟩,⟨(R (R Z595 u92 92) u108 108),(R u96 (R u94 Z1538 94) 96),(R u101 Z2736 101),Z3752⟩,⟨Z802,(R u37 Z1907 37),Z2882,(R (R Z3977 u60 60) u124 124)⟩⟩,⟨⟨(R u100 Z187 100),Z996,Z2343,Z3359⟩,⟨Z480,(R u96 Z1226 96),(R u57 Z2493 57),Z3593⟩,⟨(R Z650 u69 69),(R u96 Z1580 96),Z2770,Z3778⟩,⟨Z868,Z2026,(R u57 Z2926 57),(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z338 7),(R Z1049 u5 5),Z2369,Z3433⟩,⟨Z503,(R Z1312 u58 58),(R Z2565 u58 58),Z3663⟩,⟨(R u7 Z720 7),(R (R Z1735 u33 33) u36 36),Z2798,Z3827⟩,⟨Z894,(R u57 Z2080 57),(R u57 Z3117 57),Z894⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z928,Z2183,(R u123 Z3256 123)⟩,⟨(R u65 Z424 65),(R u71 Z1161 71),Z2411,Z3510⟩,⟨Z558,Z1447,(R (R Z2643 u113 113) u116 116),Z3718⟩,⟨Z773,(R (R u100 Z1867 100) u116 116),(R Z2853 u103 103),Z3882⟩⟩,⟨⟨Z153,Z974,(R u101 Z2304 101),Z3328⟩,⟨Z458,(R Z1203 u32 32),Z2457,Z3564⟩,⟨Z599,(R u96 (R u94 Z1542 94) 96),Z2754,Z3757⟩,⟨(R u1 Z814 1),(R u37 Z1915 37),Z2888,(R (R Z4014 u60 60) u124 124)⟩⟩,⟨⟨Z267,(R Z1017 u92 92),Z2347,Z3384⟩,⟨Z486,(R u57 Z1239 57),(R Z2511 u33 33),Z3613⟩,⟨Z656,(R u96 Z1585 96),Z2780,Z3786⟩,⟨Z875,(R u100 Z2048 100),(R u123 (R u121 Z3036 121) 123),Z4143⟩⟩,⟨⟨(R u7 Z343 7),Z1076,Z2373,Z3441⟩,⟨(R Z515 u3 3),Z1341,(R (R (R Z2589 u113 113) u116 116) u122 122),Z3670⟩,⟨Z728,(R u100 Z1753 100),Z2807,Z3833⟩,⟨Z902,Z2126,Z3158,Z902⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z943 u3 3),(R Z2195 u59 59),Z3272⟩,⟨Z443,(R u71 Z1172 71),Z2418,Z3519⟩,⟨Z568,(R Z1472 u30 30),Z2660,Z3724⟩,⟨(R u96 Z787 96),(R u37 Z1875 37),Z2861,Z3886⟩⟩,⟨⟨(R (R Z164 u3 3) u36 36),Z985,Z2330,Z3335⟩,⟨Z469,(R u96 Z1213 96),Z2463,Z3570⟩,⟨Z612,Z1565,Z2760,Z3762⟩,⟨Z833,(R u101 Z1936 101),(R (R Z2907 u116 116) u128 128),Z4030⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1022 u92 92) u116 116),Z2358,Z3390⟩,⟨Z491,(R u57 Z1248 57),Z2548,Z3637⟩,⟨(R Z677 u30 30),(R u96 (R u94 Z1634 94) 96),Z2786,Z3794⟩,⟨Z879,(R u100 Z2055 100),(R u123 (R u121 Z3040 121) 123),(R (R Z4155 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z367 71),(R Z1101 u30 30),Z2382,Z3456⟩,⟨Z523,(R Z1364 u59 59),Z2594,Z3696⟩,⟨(R u71 Z742 71),(R Z1763 u97 97),Z2815,Z3861⟩,⟨Z906,(R Z2142 u58 58),(R (R Z3183 u30 30) u58 58),Z906⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z948,Z2230,Z3318⟩,⟨Z450,Z1182,(R Z2433 u103 103),Z3527⟩,⟨Z572,(R u96 (R u94 Z1529 94) 96),(R u37 Z2710 37),Z3733⟩,⟨(R u96 Z796 96),(R u101 Z1901 101),Z2869,Z3963⟩⟩,⟨⟨(R u100 Z183 100),Z992,Z2339,Z3339⟩,⟨Z476,Z1221,(R Z2485 u128 128),Z3578⟩,⟨Z638,Z1571,Z2766,Z3773⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1941 101),(R (R Z2911 u116 116) u128 128),Z4042⟩⟩,⟨⟨(R u71 Z330 71),Z1030,Z2365,Z3424⟩,⟨Z496,Z1288,Z2557,Z3645⟩,⟨(R u7 Z710 7),Z1729,Z2793,Z3806⟩,⟨Z883,(R u57 Z2067 57),(R u57 Z3110 57),(R (R Z4166 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z389 1),(R u7 Z1137 7),Z2389,Z3469⟩,⟨Z531,Z1384,Z2606,Z3706⟩,⟨(R u71 Z751 71),(R u100 Z1799 100),(R Z2832 u39 39),Z3874⟩,⟨Z913,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3211,Z913⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z922,Z2175,(R Z3234 u59 59)⟩,⟨Z410,(R u7 Z1148 7),(R Z2406 u39 39),Z3501⟩,⟨Z549,Z1397,(R Z2620 u59 59),Z3713⟩,⟨Z765,(R u100 Z1857 100),Z2841,Z3879⟩⟩,⟨⟨(R u65 Z71 65),Z970,(R u37 Z2278 37),Z3324⟩,⟨Z455,Z1195,Z2447,Z3546⟩,⟨(R (R Z596 u92 92) u108 108),(R u96 (R u94 Z1539 94) 96),(R u101 Z2742 101),Z3753⟩,⟨(R u96 Z803 96),(R u37 Z1910 37),Z2883,Z3993⟩⟩,⟨⟨(R Z188 u67 67),Z997,Z2344,Z3372⟩,⟨Z481,Z1227,(R u57 Z2497 57),Z3596⟩,⟨Z652,(R u96 Z1581 96),Z2771,Z3780⟩,⟨Z869,Z2031,(R u57 Z2927 57),Z4132⟩⟩,⟨⟨(R u7 Z339 7),(R Z1070 u69 69),Z2370,Z3434⟩,⟨Z505,(R (R Z1313 u30 30) u58 58),(R Z2566 u58 58),Z3665⟩,⟨(R u7 Z722 7),(R u100 Z1749 100),Z2803,Z3828⟩,⟨Z897,(R Z2086 u33 33),(R u57 Z3118 57),Z897⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z932,(R Z2191 u59 59),(R (R Z3261 u125 125) u128 128)⟩,⟨(R (R Z436 u89 89) u105 105),(R u71 Z1165 71),Z2412,Z3512⟩,⟨Z562,Z1461,Z2648,Z3719⟩,⟨Z776,(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z2855 u103 103),Z3883⟩⟩,⟨⟨Z155,Z977,(R u101 Z2311 101),Z3332⟩,⟨Z459,(R Z1204 u32 32),Z2458,Z3566⟩,⟨Z602,(R u94 Z1551 94),Z2755,Z3758⟩,⟨(R u1 Z817 1),(R u101 Z1932 101),Z2889,Z4017⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1018 u92 92) u116 116),Z2348,Z3385⟩,⟨Z487,(R u57 Z1242 57),Z2541,Z3620⟩,⟨Z657,(R u96 Z1586 96),Z2781,Z3789⟩,⟨Z876,(R u100 Z2049 100),(R u123 (R u121 Z3037 121) 123),(R (R Z4144 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z344 7),Z1077,Z2374,Z3443⟩,⟨(R Z519 u3 3),Z1346,(R (R (R Z2591 u113 113) u116 116) u122 122),Z3689⟩,⟨(R u71 Z733 71),(R u100 Z1754 100),Z2808,Z3835⟩,⟨Z903,(R Z2138 u58 58),(R Z3179 u58 58),Z903⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z944,(R Z2196 u59 59),Z3278⟩,⟨Z444,(R u71 Z1174 71),Z2420,Z3521⟩,⟨Z569,(R (R Z1499 u89 89) u125 125),(R (R Z2668 u36 36) u60 60),Z3726⟩,⟨(R u96 Z790 96),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2862,Z3888⟩⟩,⟨⟨(R (R Z165 u3 3) u36 36),Z986,Z2333,Z3336⟩,⟨Z470,Z1215,Z2465,Z3572⟩,⟨(R Z621 u5 5),Z1566,Z2762,Z3763⟩,⟨(R u65 Z840 65),(R u101 Z1937 101),(R Z2908 u116 116),(R (R Z4031 u60 60) u124 124)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1023,Z2359,Z3397⟩,⟨Z492,(R u57 Z1250 57),Z2551,Z3641⟩,⟨(R Z678 u30 30),(R u96 (R u94 Z1646 94) 96),Z2790,Z3795⟩,⟨Z880,(R u100 Z2056 100),(R u123 (R u121 Z3041 121) 123),(R (R Z4159 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z369 71),(R Z1102 u30 30),Z2383,Z3458⟩,⟨Z525,(R Z1365 u59 59),Z2595,Z3699⟩,⟨(R u71 Z745 71),Z1765,Z2817,Z3866⟩,⟨Z908,(R Z2143 u58 58),(R (R Z3184 u30 30) u58 58),Z908⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z950,Z2236,Z3319⟩,⟨Z451,Z1183,(R Z2434 u103 103),Z3530⟩,⟨Z577,(R u96 (R u94 Z1530 94) 96),(R u37 Z2716 37),Z3739⟩,⟨(R u96 Z798 96),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2875,Z3964⟩⟩,⟨⟨Z184,Z993,Z2340,Z3351⟩,⟨Z477,(R u96 Z1223 96),(R (R Z2486 u108 108) u128 128),Z3579⟩,⟨(R Z646 u69 69),Z1572,Z2767,Z3774⟩,⟨Z864,Z1957,(R u57 Z2923 57),Z4046⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1032,Z2366,Z3427⟩,⟨Z497,Z1302,Z2560,Z3649⟩,⟨(R u7 Z713 7),Z1731,Z2795,Z3820⟩,⟨Z884,(R u57 Z2070 57),(R u57 Z3111 57),Z884⟩⟩,⟨⟨(R u1 Z392 1),(R u7 Z1139 7),Z2392,Z3471⟩,⟨(R Z541 u67 67),(R u123 Z1385 123),(R Z2615 u59 59),Z3707⟩,⟨Z754,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2833,Z3875⟩,⟨Z915,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3220,Z915⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2401384 ok2401384)
