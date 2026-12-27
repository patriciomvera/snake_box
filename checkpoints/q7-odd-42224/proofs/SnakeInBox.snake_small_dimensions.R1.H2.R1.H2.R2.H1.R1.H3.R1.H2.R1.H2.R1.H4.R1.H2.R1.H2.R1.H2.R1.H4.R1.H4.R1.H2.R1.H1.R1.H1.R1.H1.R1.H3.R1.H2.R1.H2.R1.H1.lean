import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s1724140 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 1387139474911428628) (lf 139103322218653) (lf 3375425)) (node (lf 5704425491) (lf 139101174472877) (lf 108203214782563847118569510) (lf 3441023)) (node (lf 2080595991) (lf 1884359) (lf 130857723297968) (lf 123159664394326)) (node (lf 126456052433063) (lf 990910679573102740) (lf 140204511707358) (lf 126456052433063))) (node (node (lf 13221666949) (lf 1515577) (lf 123710025162911) (lf 3391829)) (node (lf 47830433718291) (lf 69823216672799) (lf 16040960235) (lf 117658213859356)) (node (lf 35736342732825) (lf 7315529805) (lf 2056371) (lf 35736342732825)) (node (lf 103915728511141) (lf 48934106603545) (lf 3449251) (lf 103915728511141))) (node (node (lf 112711552966797) (lf 105016045559963) (lf 1013431976714764448) (lf 3408225)) (node (lf 84628054252200188107194376) (lf 140200551833775) (lf 16980484331) (lf 2080894)) (node (lf 123708011454617) (lf 6510223377) (lf 8523849851) (lf 123708011454617)) (node (lf 12819243183) (lf 1794139) (lf 3473689) (lf 12819243183))) (node (node (lf 14026940557) (lf 33539064438813) (lf 1876069) (lf 3285391)) (node (lf 837756402579759250) (lf 869299194305052832) (lf 1648386740300103726) (lf 125356540198966)) (node (lf 55528357404677) (lf 14698602707) (lf 2072701) (lf 55528357404677)) (node (lf 11879686289) (lf 53332555767885) (lf 3375413) (lf 11879686289)))) (node (node (node (lf 10872832132) (lf 34638307581975) (lf 139103053652125) (lf 3375433)) (node (lf 1677893637) (lf 1135011022429847708) (lf 1071984270166999238) (lf 105563317338136)) (node (lf 10805829783) (lf 7046995977) (lf 974947) (lf 139652339056726)) (node (lf 10994736874783114616866) (lf 103367511432038939215151126) (lf 8523849825) (lf 10994736874783114616866))) (node (node (lf 1677795333) (lf 4362543129) (lf 140202699579551) (lf 3539285)) (node (lf 47832446984211) (lf 106115691405471) (lf 16040943787) (lf 138548935098396)) (node (lf 53330676293657) (lf 14027432133) (lf 8523800679) (lf 53330676293657)) (node (lf 8707655931444491223180) (lf 6510288981) (lf 3293449) (lf 8707655931444491223180))) (node (node (lf 148437157003280) (lf 7010609527555859234970) (lf 1859683) (lf 3391845)) (node (lf 119309428007061) (lf 9371806279240076607646) (lf 16980484325) (lf 116559775957036)) (node (lf 2885984291) (lf 14027432081) (lf 8255266875) (lf 2885984291)) (node (lf 16040452267) (lf 6107586587) (lf 3244315) (lf 16040452267))) (node (node (lf 14027071633) (lf 35738221912093) (lf 13134550210374361710628) (lf 3391859)) (node (lf 85837127663781805736230924) (lf 6778626117) (lf 17114718383) (lf 105565599039546)) (node (lf 94569074278532) (lf 1744981) (lf 139105000063196) (lf 94569074278532)) (node (lf 483379) (lf 68725718556701) (lf 3506485) (lf 483379)))) (node (node (node (lf 2483200005) (lf 105015777091763) (lf 1826911) (lf 3195211)) (node (lf 117108525670547) (lf 35738356244511) (lf 1908841) (lf 125354526933016)) (node (lf 12819095707) (lf 12101532535098593296392) (lf 1007699) (lf 139653010145376)) (node (lf 129204227498147) (lf 122610110881943) (lf 3162371) (lf 129204227498147))) (node (node (lf 9664798852) (lf 12953526425) (lf 53332690051153) (lf 3473751)) (node (lf 963857191877664914) (lf 140200686117047) (lf 1941613) (lf 1523770)) (node (lf 106113677910169) (lf 15906480325) (lf 7986798647) (lf 106113677910169)) (node (lf 1433647) (lf 123709622509781) (lf 3244303) (lf 1433647))) (node (node (lf 11678236816) (lf 9224218816401005428890) (lf 7181459491) (lf 3539301)) (node (lf 7969822190145161576584) (lf 96716463925156082222497824) (lf 16980484269) (lf 126455380754476)) (node (lf 11476983971) (lf 5839167571) (lf 16980599003) (lf 11476983971)) (node (lf 1450033) (lf 14832853147) (lf 3178785) (lf 1450033))) (node (node (lf 10134659219) (lf 8389107741) (lf 1062977070778040484) (lf 3539315)) (node (lf 103914386137229) (lf 55531042086981) (lf 16040960233) (lf 125357211287616)) (node (lf 1368103) (lf 12544182333624451366932) (lf 139104060407996) (lf 1368103)) (node (lf 3959840803) (lf 123709890977949) (lf 3473719) (lf 3959840803)))) (node (node (node (lf 11074084997) (lf 855785096552530070) (lf 12913288357932669026334) (lf 3342667)) (node (lf 702645114753925252) (lf 34638576148527) (lf 1908967) (lf 94568469331996)) (node (lf 14966841503) (lf 1925325) (lf 679987) (lf 139653412798566)) (node (lf 1417261) (lf 999917328870719638) (lf 3285391) (lf 1417261))) (node (node (lf 95118293082253) (lf 94905178124558541550665770) (lf 123710025179345) (lf 3211615)) (node (lf 48930482233367) (lf 105015911309471) (lf 68726792429613) (lf 1835104)) (node (lf 123705863938193) (lf 15906480269) (lf 1900728) (lf 123705863938193)) (node (lf 7449468971) (lf 15101272277) (lf 3211543) (lf 7449468971))) (node (node (lf 3288473609) (lf 68723839311931) (lf 15772475619) (lf 3506535)) (node (lf 102815008792731) (lf 106115557171377) (lf 139104127393965) (lf 105565330604086)) (node (lf 1351717) (lf 5839151123) (lf 17114816699) (lf 1351717)) (node (lf 11879702701) (lf 9224371956933029675162) (lf 3309863) (lf 11879702701))) (node (node (lf 14161207443) (lf 103916399599773) (lf 57731273252903) (lf 3219847)) (node (lf 8117414157133615939724) (lf 125358017388676) (lf 16040730801) (lf 117661971955796)) (node (lf 1324114368627269666) (lf 990910679573217476) (lf 140204578824415) (lf 1324114368627269666)) (node (lf 12550824099) (lf 139103322218709) (lf 3391803) (lf 12550824099))))) (node (node (node (node (lf 1204357) (lf 1387141673934684180) (lf 139103053717709) (lf 3408193)) (node (lf 15944596496389) (lf 139101174472861) (lf 108203214782563297027211302) (lf 3473791)) (node (lf 4228112407) (lf 4765294601) (lf 130857723101360) (lf 125358687682646)) (node (lf 1400875) (lf 1761367) (lf 140204511707326) (lf 1400875))) (node (node (lf 13221798021) (lf 4362543159) (lf 140202833862815) (lf 3424597)) (node (lf 30238650343447) (lf 96114251522628260181950494) (lf 15906726115) (lf 123155772080156)) (node (lf 53328528777241) (lf 6241755205) (lf 1859795) (lf 53328528777241)) (node (lf 130303739076749) (lf 6510288983) (lf 3514795) (lf 130303739076749))) (node (node (lf 918820095555379332) (lf 105015911211163) (lf 1013431976714698912) (lf 3490145)) (node (lf 101715094462613) (lf 140200551833759) (lf 15906726061) (lf 100067101294636)) (node (lf 123708011454609) (lf 1513262256791060496) (lf 8389615723) (lf 123708011454609)) (node (lf 16040468655) (lf 6376104027) (lf 3490073) (lf 16040468655))) (node (node (lf 11879456905) (lf 4362575917) (lf 59930162520101) (lf 3309935)) (node (lf 981871590655615122) (lf 869299194036617376) (lf 16040943847) (lf 126456051843126)) (node (lf 6778298373) (lf 14430134419) (lf 8389501021) (lf 6778298373)) (node (lf 12953460881) (lf 68725987057749) (lf 3391797) (lf 12953460881)))) (node (node (node (lf 1409359877) (lf 93696104730989123407855654) (lf 9298167940976811344028) (lf 3408201)) (node (lf 5704458261) (lf 1564735) (lf 1071984270166999206) (lf 116558433779736)) (node (lf 12819112095) (lf 12101532535098593296452) (lf 974931) (lf 125359358771296)) (node (lf 102816082665643) (lf 103367511405016791359471638) (lf 8523849793) (lf 102816082665643))) (node (node (lf 1677860873) (lf 106115288719513) (lf 1008928926708973726) (lf 3359063)) (node (lf 10256777044239291965458) (lf 140200686117051) (lf 15772442795) (lf 139648446742556)) (node (lf 87046201075363972919820304) (lf 14832771277) (lf 8523800663) (lf 87046201075363972919820304)) (node (lf 8707709976289488486540) (lf 53332287332377) (lf 3326217) (lf 8707709976289488486540))) (node (node (lf 1302673) (lf 9224227824150620029098) (lf 6913040483) (lf 3424613)) (node (lf 6789122479188201341064) (lf 1581121) (lf 15906676941) (lf 117659287601196)) (node (lf 87650737709102135901454371) (lf 15101206673) (lf 8255135803) (lf 87650737709102135901454371)) (node (lf 12819226791) (lf 14967087323) (lf 3277083) (lf 12819226791))) (node (node (lf 7674638256168252833928) (lf 68723839311917) (lf 13134568224772871192612) (lf 3424627)) (node (lf 121506840682651) (lf 6778691653) (lf 140203773485287) (lf 116561118134336)) (node (lf 125355869642914) (lf 51132995625029) (lf 139105000063164) (lf 125355869642914)) (node (lf 417827) (lf 105181121531399715726917660) (lf 3522869) (lf 417827)))) (node (node (node (lf 4630814725) (lf 105015777091751) (lf 53332690034775) (lf 3244363)) (node (lf 117108525703317) (lf 35738356211759) (lf 7047274597) (lf 126454038577176)) (node (lf 14966579355) (lf 12101532535098593280008) (lf 1007667) (lf 138553766936676)) (node (lf 129205167038635) (lf 999917878962176198) (lf 3195139) (lf 129205167038635))) (node (node (lf 10201669764) (lf 105565532897432) (lf 53332690051105) (lf 3490135)) (node (lf 963870386419851410) (lf 140200686117039) (lf 68726792478821) (lf 1572928)) (node (lf 123705863954585) (lf 13758931085) (lf 7986667575) (lf 123705863954585)) (node (lf 3288719403) (lf 14564384981) (lf 3260687) (lf 3288719403))) (node (node (lf 1187857) (lf 9224227823600260169882) (lf 15504023779) (lf 3359079)) (node (lf 7969822190145161560200) (lf 106115691421881) (lf 15906480301) (lf 138550008840236)) (node (lf 15235080355) (lf 6107603027) (lf 16980598971) (lf 15235080355)) (node (lf 35737416622125) (lf 14967070931) (lf 3522851) (lf 35737416622125))) (node (node (lf 10403094675) (lf 106115557187757) (lf 1044961022799544484) (lf 3252619)) (node (lf 6936696433977169445004) (lf 125908377247941) (lf 16040960209) (lf 126456722931776)) (node (lf 56628540137507) (lf 12544200349672429617172) (lf 2089087) (lf 56628540137507)) (node (lf 12550856883) (lf 139103053766869) (lf 3506487) (lf 12550856883)))) (node (node (node (lf 10000375941) (lf 828762948696850582) (lf 123710025195735) (lf 3178833)) (node (lf 954848892909928580) (lf 34638576148511) (lf 1908965) (lf 100066027552796)) (node (lf 1318945) (lf 1925339) (lf 13651140118577370775602) (lf 139654889193596)) (node (lf 97318390292645) (lf 1777753) (lf 3293443) (lf 97318390292645))) (node (node (lf 112711552868493) (lf 94905178124558541550665754) (lf 123710025113761) (lf 3244383)) (node (lf 84628054252200188107210772) (lf 140200551866551) (lf 59930162339885) (lf 1867876)) (node (lf 123708011454621) (lf 8707854109071898083468) (lf 1769656) (lf 123708011454621)) (node (lf 4228243495) (lf 14564368537) (lf 3277079) (lf 4228243495))) (node (node (lf 5435957257) (lf 4094124077) (lf 15504007331) (lf 3539303)) (node (lf 120407194837147) (lf 106115288670369) (lf 1957999) (lf 116560447045686)) (node (lf 3020202019) (lf 14430150867) (lf 16846250171) (lf 3020202019)) (node (lf 12953460911) (lf 1810525) (lf 3244331) (lf 12953460911))) (node (node (lf 14161240211) (lf 139100906021037) (lf 108203214782563847118798918) (lf 3416479)) (node (lf 8117414155484147122316) (lf 125358554259588) (lf 15906709713) (lf 123159530176596)) (node (lf 127005875298467) (lf 990910679573217428) (lf 140204578824383) (lf 127005875298467)) (node (lf 12550824083) (lf 123709890928797) (lf 3440955) (lf 12550824083))))) (node (node (node (node (lf 1335429) (lf 1387141674337337364) (lf 121510330736797) (lf 3440961)) (node (lf 1946361877) (lf 139100905906333) (lf 131407277777095) (lf 1245208)) (node (lf 6375596055) (lf 5436399625) (lf 130857454665904) (lf 126458199326806)) (node (lf 32438747504683) (lf 52232641470487) (lf 140204511576254) (lf 32438747504683))) (node (node (lf 7231862348606289805445) (lf 3825655833) (lf 140202699612375) (lf 3473749)) (node (lf 47830836387863) (lf 106115691405495) (lf 15906726059) (lf 125354795368476)) (node (lf 35736342700049) (lf 7315497029) (lf 1728691) (lf 35736342700049)) (node (lf 6936768500368374268044) (lf 53332287348761) (lf 3522821) (lf 6936768500368374268044))) (node (node (lf 918828891648401540) (lf 138001528610987) (lf 1013431976446263456) (lf 3514795)) (node (lf 101715631349911) (lf 7084410014100092207262) (lf 139104127639781) (lf 102266124582956)) (node (lf 7084274890716363292816) (lf 15101206733) (lf 8389615675) (lf 7084274890716363292816)) (node (lf 11745452199) (lf 6241869851) (lf 3522841) (lf 11745452199))) (node (node (lf 14026940553) (lf 4362575901) (lf 13134568226422340206660) (lf 3482023)) (node (lf 1286173) (lf 869298094524989600) (lf 17114718443) (lf 138550679928886)) (node (lf 10773348923200854310916) (lf 14698569875) (lf 14020088513050138345532) (lf 10773348923200854310916)) (node (lf 1466419) (lf 53332555767837) (lf 3424565) (lf 1466419)))) (node (node (node (lf 2483101701) (lf 93696104730989123407855638) (lf 9298154428528259072156) (lf 3457353)) (node (lf 5704491029) (lf 35738356244535) (lf 1044962122311188646) (lf 117657945423896)) (node (lf 14966595743) (lf 12101460473105837752328) (lf 974899) (lf 126458870415456)) (node (lf 129204361732267) (lf 103367511432038939215052822) (lf 8523620417) (lf 129204361732267))) (node (node (lf 1188963496839159812) (lf 12953526455) (lf 1144036915530088606) (lf 3408215)) (node (lf 118209782210711) (lf 106115691372719) (lf 16846250155) (lf 1409068)) (node (lf 106113677910173) (lf 15906513101) (lf 8523800631) (lf 106113677910173)) (node (lf 8707709974640019669132) (lf 5973385241) (lf 3162383) (lf 8707709974640019669132))) (node (node (lf 1433745) (lf 9224227824150620029082) (lf 7181492323) (lf 3457381)) (node (lf 7969822190145161576596) (lf 4362592317) (lf 15906676909) (lf 123156845821996)) (node (lf 11208532131) (lf 123159329734800) (lf 17114833147) (lf 11208532131)) (node (lf 16040452263) (lf 14832853203) (lf 3490077) (lf 16040452263))) (node (node (lf 1543675923) (lf 4094009373) (lf 13134568226422339960868) (lf 3473779)) (node (lf 121506572230805) (lf 5704818693) (lf 140203773452463) (lf 117660629778496)) (node (lf 125355399856260) (lf 12544200349672429731908) (lf 139104999932092) (lf 125355399856260)) (node (lf 417811) (lf 123709890978005) (lf 3359031) (lf 417811)))) (node (node (node (lf 78582687194285503361908741) (lf 105015777091735) (lf 69825498701911) (lf 3260747)) (node (lf 117108257235077) (lf 35738356211743) (lf 15638257893) (lf 139648178307096)) (node (lf 12819095703) (lf 181426532859980) (lf 811091) (lf 139653278580836)) (node (lf 1053937981860438178) (lf 972895731106496662) (lf 3227907) (lf 1053937981860438178))) (node (node (lf 24740957888517) (lf 1531963) (lf 106389051217826615441096736) (lf 3539287)) (node (lf 1253401) (lf 140200686117023) (lf 59930565189677) (lf 1736788)) (node (lf 123708011454623) (lf 15906611405) (lf 15638143161) (lf 123708011454623)) (node (lf 3288719399) (lf 15101272279) (lf 3293455) (lf 3288719399))) (node (node (lf 1140957193) (lf 1548349) (lf 15772459235) (lf 3408231)) (node (lf 10404368998033204142098) (lf 106115691389105) (lf 139104127590605) (lf 139649520484396)) (node (lf 15235113123) (lf 5704933395) (lf 17114816747) (lf 15235113123)) (node (lf 1369121227842879504) (lf 14967070875) (lf 3178789) (lf 1369121227842879504))) (node (node (lf 10403111059) (lf 106115557187741) (lf 1062977070777794724) (lf 3449251)) (node (lf 8117288054694580748428) (lf 117111747289221) (lf 16040927441) (lf 138551351017536)) (node (lf 56628540203047) (lf 119311307530437) (lf 8523604031) (lf 56628540203047)) (node (lf 12282388643) (lf 139103053766813) (lf 3522871) (lf 12282388643)))) (node (node (node (lf 13221601413) (lf 855785096552431766) (lf 140202833862875) (lf 3342673)) (node (lf 1237015) (lf 69823216705591) (lf 1925227) (lf 102265050841116)) (node (lf 35736342749209) (lf 15705260236) (lf 2056419) (lf 35736342749209)) (node (lf 103915460059301) (lf 53332287348821) (lf 3326211) (lf 103915460059301))) (node (node (lf 95118293049477) (lf 94905178124558541550600218) (lf 123709890961617) (lf 3318163)) (node (lf 84628054252196339615170568) (lf 140200551866543) (lf 13429720636300764741676) (lf 1884262)) (node (lf 106113677861009) (lf 1712209) (lf 15571026104) (lf 106113677861009)) (node (lf 7449468967) (lf 15101272217) (lf 3375385) (lf 7449468967))) (node (node (lf 9731940489) (lf 4094124061) (lf 15772442787) (lf 3309933)) (node (lf 102814874558611) (lf 869299194305118384) (lf 69826438324327) (lf 117659958689846)) (node (lf 6778298403) (lf 14698586323) (lf 16846119099) (lf 6778298403)) (node (lf 106114751766673) (lf 53332555817045) (lf 3178801) (lf 106114751766673))) (node (node (lf 1220629) (lf 139100906021021) (lf 108203214782563847118798886) (lf 3441021)) (node (lf 8117414157133615890572) (lf 6912925767) (lf 15638077617) (lf 126458065109076)) (node (lf 100067236438178) (lf 972894631594852500) (lf 140204578693311) (lf 100067236438178)) (node (lf 1387141674337452068) (lf 139103322218701) (lf 3277119) (lf 1387141674337452068))))) (node (node (node (node (lf 1335443) (lf 1499191) (lf 139103053717661) (lf 3547567)) (node (lf 46731190542357) (lf 864795044787617948) (lf 131407143526567) (lf 100065759117336)) (node (lf 6375858207) (lf 7047012361) (lf 129757943038128) (lf 138552827412566)) (node (lf 32438613270563) (lf 103367511432038939215151174) (lf 140203706269886) (lf 32438613270563))) (node (node (lf 1122313) (lf 35737953558553) (lf 140202699612319) (lf 3490133)) (node (lf 47832447000599) (lf 106115691405487) (lf 16040943843) (lf 126454307012636)) (node (lf 53328528744465) (lf 7315628109) (lf 137454121795762) (lf 53328528744465)) (node (lf 8707709976289488486564) (lf 5973401625) (lf 3547567) (lf 8707709976289488486564))) (node (node (lf 385055) (lf 138001260044443) (lf 1013430876934635680) (lf 3375461)) (node (lf 101715631349909) (lf 9371810785588483047582) (lf 139104127639725) (lf 105564659515436)) (node (lf 2617548835) (lf 123709085556881) (lf 8523833403) (lf 2617548835)) (node (lf 12819226795) (lf 6376087579) (lf 3195163) (lf 12819226795))) (node (node (lf 11879587985) (lf 8389140541) (lf 13134568226422340206628) (lf 3359091)) (node (lf 85837127663781805736280084) (lf 1613893) (lf 17114718439) (lf 139650191573046)) (node (lf 125905692565637) (lf 981902380739747986) (lf 139104127525053) (lf 125905692565637)) (node (lf 450611) (lf 68725718556749) (lf 3473717) (lf 450611)))) (node (node (node (lf 4630585349) (lf 93696104703966975552176150) (lf 9298167940976408625308) (lf 3490121)) (node (lf 117108257235091) (lf 35738356244527) (lf 1071984270166769830) (lf 123155503644696)) (node (lf 10671579287) (lf 12101532535097922191368) (lf 1007715) (lf 138553498501216)) (node (lf 102815948431523) (lf 122610110881991) (lf 8389402689) (lf 102815948431523))) (node (node (lf 84122371432581) (lf 12416639129) (lf 1843297) (lf 3424599)) (node (lf 819742003801809042) (lf 106115691372703) (lf 9224444023324234498218) (lf 1490998)) (node (lf 123705863954589) (lf 14832738501) (lf 7986798679) (lf 123705863954589)) (node (lf 8707709976289488437388) (lf 6510288921) (lf 3211535) (lf 8707709976289488437388))) (node (node (lf 1433759) (lf 9224227824150619963546) (lf 6913024035) (lf 3506533)) (node (lf 7969822186296669536392) (lf 4362592289) (lf 16980484301) (lf 125355869110316)) (node (lf 11476967587) (lf 1728595) (lf 16980599019) (lf 11476967587)) (node (lf 16040583343) (lf 16846135515) (lf 3522845) (lf 16040583343))) (node (node (lf 1812127763) (lf 8389107757) (lf 1062977070778040516) (lf 3506547)) (node (lf 103914654638229) (lf 6778560517) (lf 1144045712696983726) (lf 123158187999296)) (node (lf 125355869642884) (lf 12544200349672429731860) (lf 1139548160517701820) (lf 125355869642884)) (node (lf 3959873587) (lf 139103322218715) (lf 3408183) (lf 3959873587)))) (node (node (node (lf 10000343173) (lf 855785096552530086) (lf 53332690001951) (lf 3293515)) (node (lf 117108525670533) (lf 69823350956087) (lf 15638257893) (lf 1277980)) (node (lf 14966579351) (lf 1794253) (lf 811059) (lf 138553901154406)) (node (lf 1053944579064422562) (lf 999917878962077846) (lf 3252619) (lf 1053944579064422562))) (node (node (lf 95117487743109) (lf 94902964506261946789871642) (lf 123710025212113) (lf 3277149)) (node (lf 18143619768329) (lf 105015911309487) (lf 68726792429645) (lf 1753174)) (node (lf 106113677893777) (lf 14832738445) (lf 1900760) (lf 106113677893777)) (node (lf 7449485359) (lf 14564384921) (lf 3326223) (lf 7449485359))) (node (node (lf 2214731785) (lf 4362575931) (lf 15369789603) (lf 3457383)) (node (lf 10404369013426501148690) (lf 106115691389089) (lf 139104127590573) (lf 102266795671606)) (node (lf 8338730055520019054755) (lf 6107619411) (lf 17114816731) (lf 8338730055520019054755)) (node (lf 106114751783085) (lf 14698569883) (lf 3211559) (lf 106114751783085))) (node (node (lf 12013723795) (lf 139101174472891) (lf 1892455) (lf 3187075)) (node (lf 8117414157133615939732) (lf 116561924366468) (lf 16040927409) (lf 139650862661696)) (node (lf 1324087980348203042) (lf 121510599237829) (lf 115457101795695841518534718) (lf 1324087980348203042)) (node (lf 12282388627) (lf 123709890928845) (lf 3359035) (lf 12282388627)))) (node (node (node (lf 11074183301) (lf 855784546461073558) (lf 140202833862871) (lf 3375445)) (node (lf 30238247673875) (lf 69823216705583) (lf 7449960491) (lf 105563585773596)) (node (lf 18143888220177) (lf 1679437) (lf 2056403) (lf 18143888220177)) (node (lf 130303739125925) (lf 5973401685) (lf 3350935) (lf 130303739125925))) (node (node (lf 112710479093893) (lf 94905178124557991190806554) (lf 1013431976714764496) (lf 3342687)) (node (lf 84628054252200188107210760) (lf 140200551866527) (lf 15906726117) (lf 2064508)) (node (lf 123705863905425) (lf 6510223437) (lf 2056315) (lf 123705863905425)) (node (lf 11879702695) (lf 1008925627905638552) (lf 3408153) (lf 11879702695))) (node (node (lf 10805715085) (lf 8389107771) (lf 1053968771944571042) (lf 3244399)) (node (lf 120409073885339) (lf 869299194305118368) (lf 69826438291503) (lf 123157516910646)) (node (lf 6778363941) (lf 14295916691) (lf 9372081034554964132026) (lf 6778363941)) (node (lf 12953460909) (lf 68725718605909) (lf 3244337) (lf 12953460909))) (node (node (lf 1677893651) (lf 106115557073053) (lf 108203214755541699262988326) (lf 3383707)) (node (lf 4228128799) (lf 1753287) (lf 130857723298000) (lf 139652204838996)) (node (lf 126455515504802) (lf 990909030104334484) (lf 140203773386943) (lf 126455515504802)) (node (lf 1387141674337452052) (lf 123709890863261) (lf 3350935) (lf 1387141674337452052))))))
set_option maxRecDepth 524288 in
private def p1724140 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xaec2ac824a8cd315643bd41d784e6075c0ee82a700a20364124466583f2094232bc51f06f91916292837e8bab079c106459183ce082a0b2c5910b2e175430984b702c918f60d5861189860c72303c2790c2117fe299867e8b3b17fc2ce45ab8bfe16aa18ac63d0629012631e8048800318f400045a98c7a16a22d1c6790b45164e33c85928b4b19dc2d2414b8c0e052a00ac607002916c633a85b08b5b19ec2d645f98cf617e2319c6450c65183e322860e8c2f199432b460d8cca183228dc66d0a35174e337851a8b6b19c428d45b18cd6146a2d6c6690a350c5630b83148297174c0a540498b6a01222d2c5ad0091166e2d88048802b169400a40018b3600022cec59d00011ec642087b08c2307cc308467f874219fa3a9c3f70ea521060ef8824835b131c0d642b783e60ada405c1c9101520fe15882e2907b107c220467f86a2029c1c445b38b6601222c9c593000117de33f85f68217019c08546678cfe199a41dc1e103b2014241cc18f049520de2ad824a8b9303542cac0010b2a172241ac0ad043120ce2908584879f0f3c1e585848fcb1f940ff4831866a0cdc0d5482f8a46147c257482d83e620ae2ad8193049520a6272858280c70cac19a8502804b018c01248238ab612842c147b184ea208c2ac82ab04ea076c3d680d9049209340fc880b0b05198627385008ba301242d686770ba10b26026804b059116ce33085b2849f139c3d888048493093c290824887a30f3c1e8824c904f134c281482584e6208e15582e0904313942618502903f1e4c02881d705c120761a8836e9037007c04d43cd879a0f2c1c94819813a0e2240bc2af055a014240ac15f0d751d663ac869690270b0416180508bcb0c642f2440f86a20e2a205c40f062e102a408c50d0a161ff2407c45310092036229845509dd202e2548194901307a412f820288270d5c20983868b2319dc2c88000900f02741c5480589ce1222108c5210422160a401c4cf0ad1200638c85310dcd1ffe38485330dcd1ff60ff875106dd1fee13386f68c33186418a47f98756022c3fa47f782e2087a3fac0c10fe7178c0ff47f183d2095c0ff47ef86820c42226c44d089e19ca3a0c3e306dd089e113828d03de0b443a087e08fdb14441b745fd83ce17f23f5c0a3013e1cf23f4c1e704011d2612f87488fcf05c410d47d985d61f623f2c51906dd1f8e1da853a8fc3029c299820c8fbf0bf423f47dd83ba075c02845dd8bba01222e2c3b90a75169e2d385c48b5f16bc02447db84621d123a9c51f088e0ca41bc46138c260c52310c7530c411f662258464886710cc05d47d7875604a405d47d5811a1f423e9c4690a2a0dc23e8c3e50f970ea43e547cf868a111a3e6c2eb0ee91f2e17583728f93153436047c784621f161db853a8f8708bc3e0c3bd0a751efe0ac82008f7b022c1b8461589b215c22ccc3150b3218522e1c6450b851eee28e84550e531ca42b441ad84f6064c0d6446d892211b40af86ac8e9b09fc16e82e5056a1d323cbc7970ad60cbc3cc47b9893614e23dbc3f907720e023dac08b040918ae33f862a82df07cc152824c82d705ac002816e8bfb09bc0fe44e387a2038a151c049054616cc33085fc88b3138c22c84888f67106c1b083928f6314742c147af8a9a1e0a3d6c1e303b601423d5c067038601423d4c1e904ae07f2070c11101c11e5e2b8856d0982133c3cb47a786a20e223d2c30f00b60c2a3d1c08b075a07fc28c83708c4719d43114611856e014406c82b904990ade0c582b68b9b163c35c45a38c220c5215bc2b704950afe2d185cc857b0af415f80508f43107c2c2479f831e0942154c5530ab21c6a153c2a705511e7613e856c8f3715342b647998a9e1e5e2a8831c8f2b101c141856c8d8b098c12b86c48f270acc15a80508f231d441b8478f84c6099c369478d8ea2080a3c5c1fb03f200223c4c2310a75051621f8447021a05123c3c2c304311e16198832f0ad11e0e27385828f0315342b442538ab2094a3bfc2b10b051df639c8468867306940d3833900850aa615480508c9b193433286248217070408580508b9f169c2e746498cf619223bdc2ab04991de6268856a8eef0d741bd47318a9e1cc23bac35106e11dce13883e90ac916e62dc85c78cf2171a3b8c4d70ad5192e33a864a8edf15342c0476d892e14da3b5c11301c51da61d9853a8bdb02ec2f6867f0b791d9e02483150b5e19e4308476587f60dea3b1c49b0a6d1d86203856c8ebf0fe41bd475d892e14e2321c6450c851d6e1ad83948beb169c2fa4681821e01d4057462f8d0219d4317475987fe0fc418e45eb8b4e17aa3abc35b07251d5627984428bc7178c3a9c67b0b7d1d4631385e8811f023c1af837a8e9f08c429c46678cce146a2dbc039035d167e024859f0b6d1d3609b80508e97168433e46278b46189a3a4c1e903fd053e0d781ab029e065a3a3c22f0e8b0eec29d47438696110a329c67f0ca51d06300873f8cfe17b239ec0010092164c33c85ae8b2f00042cac5970b291cee23387398bce1cde332864c8e6b0d841cc473383ce07fa398c3f30e5f100c18e472d85620aec143472b8cf61882394c3ef07fa0c72393c04b009a0b12339c001062a165433986128e4b0fe42b445e5863610322d0c5a10bc91c8e33d85e28bbb16b433b85dc8e4304e409780508e3f0fd438ec4090639) (q (ReplayFast.packedGroup 6 0x22d61f2808d06a20e743fe467581be19d2459c52308dd225e3e483f30ad10d0604383408387132c0e1431180560c420a2c225028910ce11284328ba308a42e8475f86b61d7a0cec5330339009e297802686230ebc1884895874e22523eec27f0fb917b611285ec8cbb088c32e4865874e2342407c495101d19ee0fc867a847f0e7c45a41f183e208fa3ecc4930fb11ba613386e88b6f09fc2db462189a221920e5c55b039505460a8817e8b831f842fa85b486830fa431040cf88960d4417e839f05d611fc4598370804f0e7c17e83510896124c17584690c8e193c315860f0c4e0e2c1878371013a009c03e80ce86230d0409383110b8202fa32ec257051a19da233c4c70ad5067e05383a5112d067610788bb0be20e2c30b865c83370bbc0b1846881d70e9c3f940e38896124c2334019806e000c0118019033a066c0cf824d00d60cec07580e2854b0bac1b8416f854a154c0b74835902e20d4028416f84ee07cc0b780750431239e14184090ae123960d781a904e6065a471c2250d5d238604387d08bff124c2ff484f8926213a3efc49308961f7a46ec2e905de19ca468c44b09260bac45a88dd08d11bee37d88d091bf0e2c2e9c6330ba52376319864e912b14c417e80a7112a11ea437c1a90511192e2b2867d0c46192c43748db84de057c10148d9871e160246bc119085523464688686821f0df41bd832f05f101d603a810e91ab0acc27485829033104440c48d184461a2237dc22911a21b62345c68b11a61bec1d286f891a70eac1d087008d171a2c347839d0d1923461128688919f16cc2e5876701aa152411d410f821e02c2466c089005203023afc3b10ebd232e20e85570b09033601880d0802f033400b80d091931acc1148684918f000c003816c910b09c413286f486cb0d6c1d883f91109072e2ae831c838f071c0e5815680e70d9403983d88b2b0ac416e446586e2145423243c7878e165406b44ed89da0acc2c148c586f60de403e82e70efa08120dbc41f072506d60db81b508f920ce0ae85968adf1024267856e825b04dc09680508f570ac416f82dd10661eaa461c41f0b0123061ad83b306f522fe08b80ae82cf077c266846f08e2141c0b3832905ed22f61738378910f14c405383a705fa22ec1c585190a2a083c443847e917714c431a86310bea185c107851708fd22e624c880486c7107c1c983970a3e0d8c05781150b092016273824f100a123c22d81cb02f922de28c838a916b14c405382fd081d182e232860b061522ce30b862490ef104443b48b185621eb427b87878efe161c29081170f0d20ce084810d10651f7609b812d102e1f72419c8330431225644a838c8fbb1f7416e45ed8bda1752457c3950726045c03880ae914f229c23747e783ca1f9a456c351070d22ae1c3851508f522a61f9837a89ff0a2c16841c3893611bc194850709fe070c27748a780460bda3f9c7f3017510ce0f3808b08662122452c3bf0a75228e1f288a186a20dbc1c3872b0c59227e31985e8913b0ee429b4145811619da077c64d06d90266077814501320a1c0268067000e065c0b681a8913710fc44cc10d08591886090836f0c4202ea2dec6670bc10e261c485bd0175225e09180ba8f2f13242b587970a3a11ba44ac6330cb121de43b858091271f2443448918ea207fa3fcc12904521fe2374c25f0dd11e461d98756832b072c009c1cd0b05003e0e28194801b022400680c10b7e1c8c395820100261ef2006c00d001e1e4241cc1f91071223e0fd80dd04990a5e2968223011a0a5a0cac1510329223629b84990601222e1d68087024208a413280bb0f4616fa14bc265052e19da3d1c7230e561e8a3c8c79104012226116853a910f185c2f8488586f20dec441c02105f122061fb87ce90ff01dc059487d87da107422046578cae0cbc3bd423f830e08fa43dc0a501421cf2413c1e10692209a43cc41f0ead21de26d847a90e3077c13f82e0901f203c273887090eb123424481cd02f921ce1da853690e30e3c2c3486f88ca14541b6477587421dd2436c3a110391d0611682b105bd166e1d5874085330a6c14c859a8b6f07742db486b86aa0dc232ec51508fd12f627285550b010c5625e83150cb9127e1588218847f040c080823e8313127c0c44869899215a2433c3450885219626486ce90c70a2c2c145998b320c8e1b7832306e116662cc863707d5218608e810501750f0e1a983c306dd174604587f08257174409546838d06185c23d485f85061a5a1eec35307ba0dba157c22d05ca0b7c15787dc90bb08b429c485b861e2166234860b8c92182a42bc65108d1086e0b882170436045403880b090ab04a409086a290a70d441d587d7071216f631585bc90a30eac04383e506dd18be3178386909f112c17584688867029c1a883ab0bc217a431585c30c4e10ca2ffc44b08fd10ce2ff843306dd21361408844907b0ed441e484b899e0c72424c08b03fd211e28e85808b8318342e048458ada15c42a7855109b20c72421c4990a7121063f085ff051610442c24473892e114c239847106620bda41bc4990a6d20ae296820a8ef7147c1bd467f8696111a31fc2790b6d167e2cf863e8cf7063c41b831c8cf307ec415831c8cef079c2ea81ff0e4617ba33ac55d07b119c622a852684a707cc15d82528cdf07ac0f685968cdb0ccc1bf466b83e6) (ReplayFast.packedGroup 6 0xc720d2c2cb11ea02d411981a50a6a0ecc17f81ad049d0b0624986bc856f132420183f306ee11bc22a831c834b23d448382cb016a08cc35f854d0a6e0adc41b81a50602160c10a82c10eb6091c1fc87250ada13ec26884470e421cb215bc90711ea0b2c05a82330d7e15342178763106e0adc18081a50eb608542c142b78a9a06942c18581058610ac1f982a986ba1e12127c6bd0a5e1ada123c70d0a5e1c02121c35d06390446298811083af1b8c2998704835b093c2738213091d03f607e870683571b2c29786d0834b14dc2a684e509e215a444b872e822314bc36e40fd8a5e1c5a057c35b015e0e5207cc8150d59037e45f839281bb040c15140d98e7607f2020c54d0ab2008201ec2550ef100de36c85310de5009634d85310d4d006648380b5035a00641198025006600dc12f826f0d621b0c2ac82ab0a62160c27386d0806f241c01986e50da614c412d87170d621564155878280671b54137871a804b06b401286b104be1afa012c0b5003208cc12a8907004a1564154855b0aba09c418e86ab0bc6010401e82d705aa09141538037006500f62ae855b063a010401e82470c7900f606c8248804b02d400c8233035a09544838025007a0aac16b82d50e3609c415386ab0072178c0198037048603e40798335003e16da019c00900660374035832b01f100f60128019035a095406f85830d7e09c401e869b0a62139c353403d816a08cc01e818b01db04b43d840df84aa009405a8019046606b4483871b04e21aac01e80d9831604b4438403d8082199201bc041034a20c400f80fc804b02d400c8233035a241c01282ab0d81009612a88f50b0a00941ea8425079e109c124818b006e09c401e812d103d00f634d85330d4100de37285330e0d00962c18255004a09c401b869b063a14c427586a6806f19e441c8009063a00f40c9882303ae06aa012c6e5063a14c42758716803306b4116802100321e3c37a826f0d8d008635886e904ae1bd200cc1ad045a1a7c48387bf04aa07cc2ac82bb0cd60444126888f0c0e037c06c8009006e20b401080ed065e0cd41958019004a18fa010c255035a08b434f8111120e07cc3df82bb0ab2093406f882d111e0024303803701b20adc110850b0a1a16143fd88850dea1bac04584d3068e08042f486270b360084377434782b220ec31f40218e420d1c07e80210675221613386be8ff7025c46087fb077210aa3fdc09705eb0bd41c0469f910a1aa4133869e8f7f1fec38d41ad8f7e06b4358825b0d5906b612a8907016a06b411987c90ad6217c2b688f50556208c25248f5920e1b023dfc255120e1f243bc44a5879e0c720d6c56104aa241c11684a504c6099412b81ad0d620aa4308c56d10be15ac30883ef063a131c34c44a584aa1bdc2a688f70ada15ac3df831d098e1294363866b04b61ac23dfc3cf07ea0aec34f83d184ba1ac20d6c56104aa241c13182570d620aa40d686d5057315b442f856b057619ac1e784a5063906b6483856104ae1ac4154826504aa088415b83d105760ae4355871100a200e448686ff075615b404589070d56142c28683db121e0fd447a831d0c5206b42f587be921b1aac203890c87a3095c35881f30ac20aa412a88390ac20954131826504ae1ac4154824b121a0f44487882d1016160c36a482d905a0c72487c8f708121aaa486c561055215b2485c3ad1107220c42447d7811608a43eb48838ea21ef21bdc37900420dea3c2c37906f61e144414907920e14b435749078a521af4483852b12160ed435b490b8d72126442e89098b1a1aca483c5290ceb20dc35e45b986c219d2055c06f01aa16e40554905893621ca481c5530d61188631084cd0da51ef617587bc920309dc2b548fd814e0512415c2fd070d07be0f7882a91770ac42c3479d8a460e623c5c5530f391846200856c84a309f4128427983ce088c0fe41a3876a0bfa0c7c103017504463088279031e068c088866583ae1992088c78b04f2068c088861111fa1acc0f082bd117523f60c786648f17184413c818f0346092406c883b0ccb134c0d5461184f200143c5818f03460c7433280d911fa00143c586109177162c360463d83ae18f22f1c279000a1e2c0c781d7034618f20e5c5e3017504460d1818f000a1e2c13c88bb0356075c41d811101b2154c0e582a904921bd408580f907fe163438745098a2e1424105467b880a03f20d1c0050f1609e402081a30cf509462a98760822307e40c782790496094408881a3000a1e2c41d863c858f079c3f041a3831e00143c5827903f2010401c831d054e0af422e86650ab6044430382c7038e073c0d184ae8c7b06ac269863c91ff162435f48fd907606aa47dc739040923e61db82fe91ef153442fc56b066a15b2022c0f701f6017c022482b853a20aa3cfc6b90d7e0f9442f478b84f2037c2ae878b0f3d207e13f80f90072207a47ac08b06dd23ce00e8044865b1414196850091e3156446a45bb87c616ea477c3e306e523b6273858691d7012433148e985ca0b7c0f18792905314742c2464b89720bac32548098aaa20a23abc34d0a0516ee13784b902be16ea332c55b0cc91d2e25f84708b771514404874b0ac915be2b784ed87ea130418e44898b6616ec055417d891e122428e845b0efe13b40be40af86b61d5c4578117021e000c05748d189d2140245dc4d30c21))) (q (q (ReplayFast.packedGroup 6 0x176c1f581890d0a1f0c35783bd0d7620dc44686bd08960b04175869f102a03e40bd86b103421a5c14285c68343151c1f587c30d5e079c1de85ff052e023404e87f10bc2199c1a78351072a1ada0bdc55304f6142c0bd84c7047a15b20bdc3fd0c2905a6343849b099224143dd82ff08e211bc01182f706320d140e1850708a606840bd81688bb7095c481825504ca098c308423d87de0c720dcc4010f1506262c586be82c30c640e140358b2e17242ed823d0372062200ac03502c200a400a88568c0f0ff42b445ff87d6088416587c111910f26329844b0bfe1f9c333433786a20e7c41540cf8926033a06bc3c906aa035a0e4c831066e018c0e4814e8b3316643f6436b86d611aa2e3c6970c7a1ab22dcc3f50b7116be26785708b5716ac30e458d8b8e16ba0f0c60703c218fa06ac35306aa03521f5c58d0d710f1619183c507d517762ee81d485e30bc41b944ed89da15b2344c1ed0d11020604088910d1d1a7e3be82788d270a143bc417986ba22a20a3c14702f11a2604086888d1f0204435436d8c3e0db2346c285108913b6276856a88a70bfc229468986aa1ff2343c49b0f2d19ae0468732892f007417c4453892e114a239c9090d71114e2298875091a00140a684728baf135c2854513821e008c1be450f83d219aa06cc5130a1e03621ebc3d706cd01b61ac806d0715164e04688a288d3164c2eb817681df112c17580ef08d11436359850d0d7119ae2de87a88cc70a1431ec77909a2153c2a8871d0ae115be2a9827d0ad615bc2b6450d8b1a1b02285c5530cc50716391872b0fc905460e2815089ab105c1c6445b84ca1a62187c3e5011a2072127c7a90d6105ee22d817a805b0c3c3d2802c80cf16142148050804b04f409880508033019c00c8687004a0edc127403784621ee2012c78900330064343866b0a1a08b426a850b006e009429c450b80321a1c444850c89ab18f428584d48d0f12643a786888c7b08c4116863c8a6b155c21285808a1b1a1c298869280cf14d428680668cc709ec2b540018002198a286c50d0a6a1a2434683b7106d1a3608882ff11711a2600c86848cf315342c1417b82f61232338c3b50a760c042cd452d893214b20d6c1ad0a7114d629a824f00321994342466b8d1a14bc3494535893214d2332c22f0f8914d600c85350a71156e1d483a30df114b62ad85388a1b143433288010a5214b437146658932006431e8665076e14da332c7ff0a5a14ac36e463d8d2a14b4343450d8a1a006431e87e30a760ef434a852b0d1918f600c8535845e1a12285c7c50a15143628685390a7614d41db84990a15143600c822f0a1914d600c850d8d2a1a242c6868e8a1718f4294852b0e09135634a85290d2502ae08080aa86ef22bc1be42f38aaa19c2157c73908d5086615d81f3043d06fe1fe81be83af0bcc18e41cd880606fe26a8780836f139c46141ab8ab207cc29340fd8982212a033c1d70d7900ce1da81b6804313a40284019920e006429c853b0a16008434f850d00ce1f8c377870d0a621b7c01b8025808215340df40218a16006429d85390d3e0094010824f11ea1acc0e688e280430094010869f0a16006429d839b0a72019c3b480fd035600cc0e6c037037f0ac402085210ab2086410b83910b0e073441a817f02a2078c0a684f1107e04dc02f886e806719e4019866483571bd401986ea81fb241c38d80330dfd019e34f824e8067022c1f18810804b23d448387c90d3e006429d8033004a238c020824e804b00cc47a89070f92008434f842f003214ec1cd80b50db614d41df828300821994012808b07ca2042020c2b10b0a0e4410c821d03ea06540bf40338a161aca010c69f0a16006448386d1006603f448380190a1600cc12a8539004200dc33c825f0d621564155858309ee0b7201bc2b10e820b7403380370a42085c0df8834806f1eac3bf402184aa00dc010804103e60aec33582170b0607240a840fd84aa0ddc07e825f04de1ac40d582ab03be0b72019c2550dee1c6c38c803304e214c435586e70fba0aba36cc4a106391b4612a85348c9b1f6432685b68a6b241c3e480190a721ba447a450d8e221c641da85348a17006429c86d911ea1b6c37682290a16143436846ed8596095413380410d7e1ba62b5856d09e2130442583cb0b011b6e34f80190a760ecc12746d980321ee234fc019108518f638c85358a5e1c22123c4250e6906961fa831c8033069447a8019044202d4285850d0c7a0e6c29a869f04660b2c12386b510e6022c3fe86b907b60f8c35f879f0f351b4e38685310dbd1a7e31e839b034a0064110850b0a1a1a7c35a88830d751b4635a890b0d751b1e2f486270b6d1a7e116863d0a6a0e6c0d280190442241c285850d0d3e1acc35a824f01161ff443983db0d72163c44986be8d3f114c31e853511ea06b427382ff0916084c40746798e2e14c437246658db614c437e463d8a6e069400c82210a16143435a88490bd2189c24d85e38d7616de1d687bc8b37107c1c983970a3e08543d0455d850a1dc20d2c1a50aba0ecc123455d834a20dc35986bd045a075e29886ae822304440eb43778dda14bc37942478d661adc11685330d5d06961bb83b9076614d40d288f50aba163c123455d859602d4119855b85fe06b21bbc1a511ea163c41b8301049e0d1e1ad839305af107c35c42c38aae) (ReplayFast.packedGroup 6 0x1e0435b828b0cf21284212884a80b71a2421a805b0911035e04987c901ae114438040d781261f243d086b8801f01ec00680930f92022c114828b06d202d40f9837104aa09f418f800f0d161c0435083e5038a16fc3eb809d0f5e0652007c28b001a01ec06783ab01261f242c28429084a0dc413d827d04aa19e404582290f5e13a4272831d099e15a41ed81c50b7e1f5c04e8219001e05fc129800709c5033e145800d063e1ae203dc2cd00f61ac414686ae80f70034049828b0f92033c03d86ae819f048409480cf10aa1c04081827d11ee15ac411831c819f1e8417b407b84520a54149800d075a024c3e4828b063e022c0f387f5047a17a43218627057e08d41458585082219e4272807b0e02035c13e80cf0d41035e47b84a50ad901ee145867909ca1ebc11e85e90b86022c05d8209013e079c3fa85e10c86189c15f8653046a104426d842500f609f41e783dd060e033e1f28851019e10d406b805b0b190c1e00c831d060e1a9a1e7c08b03ce1fd4386802b089d0c7e33c84e506dd003600686be860f233418f844d060d0e2626784090f0106562c28195043d0dc62c181b18ada0f3c42f81b0832b06540bf8367800e054c29383d306cd0dbe465831d099e0ff43c0430386a60dba0d8c6d90ad5041e35483ff0e1d040e21285b8819f0f94073407b8b0a160c42f842509ca0c72006c093001a1b02019c0930d8100362e6828b003208a40458267059e01ec29f85590d6217440f485e10bd218ac2e1862700660d441d0886d0eea11ac00683230fea0f7c1d080bb0142113435e88ed08220c0c456403380f60a2c35b851f006501ee067828b059e022c114801906d21e842c28583082211441a883a10712027408181b1051e1ac410c84e702a205fc129815300f5040e14580cf04ce114411485850822006404582cf07420d441c4809d0206108c0498107054717440f485e10bd21fd43158627115a0c0c1b84107840e1ac4151821900a606540284033883e21cc0198587090a0c02081c1070205063e129807b80f606aa07fc0ff031d11463d086b6819f0b2c05a86fb0516033c12c8545051e0a44146850f0032022c2e881e90bd2232c2e18627059e19742aa81a3063a0d8c18f83ad119a1b7405d80c106a221b4015846b07be1d9c228887a819f0b34067850f052a0a4c3588559059602d437d828b0b1e0b3c2c2858309b613a427381e7047a1c342f0873f0c562104380842900a2014c1d6844f847a17a42e185e10ca6079c04580190fea02ec104809f060e1454227800d0e790c1e241830708f9040e07f8103071119762c184e70b0a104432e86e310921aac2f041cb811608f41d080dd814e072a067c6b10ab2033c1d680dc819f0a2c2c184e7059602d40dd82930cba1b8c04582330f72033c37040dd85161ac42ac87a10b06139c088858508220b3c16580b50df6024c368865d011600841a8838900a60372368c28b0f42160c27381110b0a104416580b50df61adc1a880a701160e22363c05300410d8e1da8362804316142c1842300411aae31583368d330f543b5400f8952003a347c09d0b0a10443d3465d8f421b722dec6ab0d461a9c0db86a088e7229c238446b83d216f43a443eb8aa20fbc434420b841608341b2c17502e61faa199c51708d5090e1198768834300ac43d418986a21b1c2e841698e021c2c36f86630fc21b342f7815f0e4609e204cc3b30ec5024e049816905962414239409382d2024c0c483eb016a0b2c1da801903421ad4121835b0ebe0d941fc878506f60de418c875306620ccc19480990ae105a60c4865d059611cc2b981690cef0ee43b1465d831215cc00c81a10d6a0fac21783b907f2186c2a78551063a0d1444d87528487154c121461b8d72090e1dc83f90e4a1e1426784c10485176e3bc86988b4b0e6434083d88b27169430d83428b17132c2374455814e1cfc31584548a1f163c36f44ab846617120bdc17b0d79115645b87e082f70ee441b40af876602ba0bcc4550e950556011800881271a14049857305960406080876281271aec34285730596040433a858b0d0a05542b982cb0a1a040422587470d7e1abc2ed83f902f612ac392856d099e1344260831d050e024c0bc44ab87f2153c2a8877b0b8a0c74063888087af143c1a788c482f70fe40bd855301f21c9413c84b1099e13042f3831d0e6e0d7445e846a82ab00640d086b482030ef428640918122025c004406f820201bc24440838956055422f407b80f60f5a00ac083002903be24980ee873b00642c9430f873a0c3a2e0c5330b81005617780148a1f00642874593873a164a2f6c0190bd918fe00c8676810307b4040463d8a6623f2310c0190cb9033e29780ce828b00640a243378a5e0cda30ec52f0fbd175600c85d48b2300642c8461588c2188224bc5531201068e0d1888c86670ccc24b461183da07fa2ffc0ad00a1166609080870175142e2888598898f022c1d686dd0f9a18a42f585d10f6a1ac40af86c30793134428542f783721a8214bc3510f9a187c17e862b100e0f2211ec1e71091070e1cf87cc83430fac2b98369031205a41f581890bfe1aec0d0808b038617a42f386270e6e0eb417585b70f9a0dcc1a786b707b60ed4439888d09220e5423287d3013a12c407c888b0ae20a1434b41c38bb617443da86b102f603e20d0c3eb0312)) (q (ReplayFast.packedGroup 6 0xda41658179013e01ec02a84c9093602863dd847280ab048400680550142131c37040a1801a18f202ac111010e1b7438280e90cd500a605a805b02f2068c1b186bf0222021c090800d07d200a41a8818f10da0d0431480a5014201bc3fe82fd0b4e173c0f588a1119a0f1c02a402982221b7438281e70fea07142f780288043204c010409f8f42107c3b781cf097a06dc03d809f058a0454180839906c20c7204fc07b083e12f43d0831d07de0d841ec82410ad901ee267860680b708a434b807b01261f2404f80db00b61ac405186930ba217a431388d30bc2168430285c30bee07a4045800d0d7204a43eb87f907ba0b4402c86b706a202840528323119e074c35640a38ba217a431385c30bc217dc0f48207011615840068383075a028c1ed87fd0fda0d4c11d80ab0fae02ec33186cd023a049406a40db84fa0ae2051c3ad0f161ac42e885e90c4e170c2f085f703d20e0c103808b001a024c44986b90fae0f74055823b0a22178a02dc09f0116024c03d87c906d202d4051805b07b60ff41f7831d01b61a8403a8351074201bc34e40db80f6107c3b784eb0ce1016e04580930f920da416580b50ada1e0406d86a100ea1a7414385d109ae17a402d86a480eb0aec03a40db8f42107c1da883d102601a421f40d583d2036c11c823b030a16cc2e5863701aa0f143fe40a380f6028c04f40db8a92152c28540a388021e042608389063a0dbc409841d02721d0a04fc01900f60034049809f0d36079c11e863d0bc2179c350873f0e6e16440b881e103621a8c35380290ff1027e049807b0f920b2c097809f08120fd4051831d09ca12f446b858281470b2c04987c9025e0fd4204856f063a139426084bd0b0610a40e0409f8596003403d80930f9204bc045856d0f160a1435882350ba217842f485a10bee170c313860501b6234c449816902521fe43eb83dd05a2016404f863d0eea0bac370409f801a1b7436587030146027c0e988cf07c20bc206dc07b01261f24165878b0f020e24260831d0a6a0d8421283d909d2161406d82c4825f10043c081b907121304105831d025e107446582c509d21dba11ac1e703d21b5a105c4010f020e24260831d083a1d543b741c18e4e0b140e0875684130d8421285a483cb14cc22a41e1885e1f2435085bd083e12f40f086a50fb212c439441e1837e0fac18e407b80f61afa0e5c70f0032003421981e7047a1c1c3fc85e10e7e16440b881b100521c5a03dc07b0b99065635882bb0ab207cc10540b98a8a11aa05bc4270b0901ee05b83690346070c0d680190d6e0e8403d86010c0618ac39188490ba20794358855905761a3c0ca407b8346070c35b83a106a2022c00c81a3035a1af434b82fd0396046c03d8411083a228419b85630c6a18b432685eb0f461aec3da82e70936056405c407b8d2e01ec25e8759063a1d0c40988ca8397006404583a1085e003404982d103a2082400c87b50ba2072c0ac86b10936156415d80f90b0613c40f0420b8b0a20640ca41ad893206b20e1c7e3076a166a05bc0b702f2039e006850f047a18f42f080e70e7e16440b881b1906e1264273848f09160e3c4234179834622e205bc00d016e143c1d6858f0da61c3404581e7028a08f4051809f0bc217a439f860f0c4e00a42c887f502e605d4092873d05da08d205bc301001a024c05a842f06c604440d8811d024a02dc34d86e30dba022c1d6835105fa05e42f085e90c56189c19b840f0eea0c8c1e1841901420bb4226863b0c7219bc2d185430ccd05e61d6808b0f6a17440ac86b1019e104420e88ad0c5a1cac3d181c305ce1b8424d80b982f211d4265831c816f10bc04581e7028a08f431e80b7017217842f487050e7e183c313820b0b220bb40ba823586e60f9c2c9831308f20c320d8c0b506020d8c088800d03621aba104c5e10bd2082431585c310c20cda104c2fd06a20eb404585e10bd218ac32985c30c4e0cdc20788cd01821dd419183c3014200ac184844d083206d42cf41cb8a6e0bf41d6808b1092174428b86b1019e104421c88ad0a0a18d4316863109b6169c3d1861708f60c2406040cf8ab2033a0d8c08b03ce08f40e585e10bd21c1439f85c3075a2334060802b0415063e31e86e2820708f4074c1e70bc21fd439f8029805600a410540cf8b02161427482bd0e42033a073c58f0e01035e41b849909ce236440240cf819e0fc43a140cf8b02139418e807b87fe219a037c1e90ff90156090808701cd00360068032801f021c2d380c1010e04842d385cf0b32039c074805500dd0036145809306d202d400c8229011600343e485850822003c1c183510742033c094807b00ea035a03dc00f0452024c145800d0f92161420880190116033c09483a106a219e40d8825500f60a8c358407b801e08a4049828b001a1f242c284110032022c0678853014e19e408184a100f61a6c187862906e217ac13d85670f6a224c361815f0dc1040e11480930f9216142088019011604a41d0856907b6071445085bf0c820304182843480f71c7c3c540758b0a19e403d837100ea045c13d82530162001c40540d78d62095c151407b8b0a19e40f9821906e20d9c13d81951016121c0c7405b8c4e070a007c2cf001e1ac42e885e90c86170c0f48291051e095c03d820701260a2c00687c90b0a104411480d707561fe43eb805b07b6) (ReplayFast.packedGroup 6 0x51e2ac8582827315642c185850272202c125824903f61a6209cc00703f21a641264095812a0bd209bc1d911a104be0e784ee82530a0423341278052184a092c2e505be077415341218aa609dc2b6411d83d2097c0fe411184ea047409b812d054e044208ec2df05ca078c15340678f26019a088c1db05b9042603f861081930d841c987b3084a1432061c0c901860e52024c0a70116079c00c861f0c521cfc31585eb0b4e0b1c107840f040202f405d80ff0376015c02482fd0bb2051a082c01903d2151c33340fd81fa15dc28a862e819b1f6c35a4017802e0332081c49909ce05f207ec6830aed03e6140877881d708d40fe40e785fa067206ec4170b9102fe0158127017d0366042819e81ab0a7431f40cf815e0ecc44640c188aa15d41c640b9913e08fa05ac77d040502c620a838c810f07a40af825b03f9003604986ff001a1a52037c5530ad9016e08480b080b3155c1ec4047853604142ea402191d61382007c00d016a011c00786b50a9a15cc26887810e4a225c201831d09ca12f433c81190856039c06b400f8d7e016435880210d2e02143a485a10c0a17a42e185e10ca604840f4801900de003c35b82590182011c0cc82ff074e06b43fa80bb0d7a00ac2c7809d014a0bf435c83b90b8a14dc3b184910d76112c30e847b02e2136c0de82110bba13fc10f40218d7e00842e6403586ea22ca010c0e500de003c35b86bf00b21ac42a282590182011c0cc83b90a6e0fec248805b0d76021c0bd844b07ae058c0ae802100fa00d408d887d019d00861fd83b90eca1dec1ae80210272033a01ac2fd074e07a400c85450e9202e407585e10bd60d641ab80a5070a17dc01a80a2819f1f3c33f831d0aaa0082043c05b0d7603041dc853709220fec02c86b103d21afc00786b70a8a0964145828f05220b3c0bd844b07ae0e9c0b1815d010e03ac0d087f4810f01f403f877b0d8e1cf202dc6770181003e35f80d90182003c18080870b990166037805b0d6e016435d8019057615642c285830822136c27384e9074e1af416082fd089611ec32c8633071a0e1c04e834f043206ac0a9817e80b3016435f40a38c6a196c455405b80de0aec2ac86bf0f421732023c0c1019e011c165805b0d2e1ab4090826901ba1afc04280a301f208142f085e90bce194c2e187370d7603e434b80850a9a1adc06a861b05fe12c41d281ad0ad602ec35e872d050e027430e81f30fed028e2a682cb014607341fc83f3063a13142b5872d050e19e42c284a90856044c12940dd819e030402386970d5a09a4042858f01ba03a61dc86b880b70304067805b0d7e039e2a6876906b60ecc007876306021e143ad840307e6085418e84e50cf1016e02380cf01821a5c042805b0766037635687630d7603e425c88fb01a9036e0eb858a819f011c16580b50d5e1a5c356812104d2036435b8233019e14ea06cc00d0d6a0b2c05a824281af0ecc3b18837060202ba067c1e7010a029c1cd87f280eb160c03a8584808f003402380cf0a9a036c35886c50d6a101c0f485690962028c35d80f903fa179c39b80d581c61af4007852c819f1ab402386bf00b203e42e680590d7612e4135800d0d6a227424880d907f60ee400c81a302f6070c22580e30d6e23141eb8647074e0bf41a786b10c560e1c20880ce80b3003435a849b113a1732023c0e5001a01bc2a680d70d921b0c20382510d8a079c2b486b109620a3406e86cf01aa1b2c05382c70c4217bc2f9807d011201fc39185f90c92170c13c815d0b2e177c07386cd02520e9411380fd017e01640ea83c1008e06cc2e4823681cf22743db82e708d903762b0861481af098c357806f059602d4060840704a21ac414680a30d7608cc05587690bc21adc39f82c681ab0ecc1ad87848183003435a40ab82be09e2051c54d10d101be03780a18b1e1afa04fc15f01c5021e1d8887880df003416580b500dd01ee39c80e280eb104426d889480df1ad425586b8807b0374399402982c620ca006c0930052003413186d505961efc3e4803c80b7098c22d4029812600a43e4800d04aa099413185db001a095447b80930f92003412a84ec80ab029c2f64029910a0036019822900521ae40148055016a0da4006858f01260efc35f87630f9201d435b400d80aa0034007c499035a20dc0d884e70a720e3c1098586801b0154103802900b6021c090800d075a1ae41f2858f0d7e003c16881c50c05003e1f28087038a16fc2cc809d0c8219540e883e506020e0c049808702420da435e801900de01ec35d844b0fa20b04007407b91261324283833d065610d423984110f3901be1f280870242124424d86bb0896003c3e8405580520da405a806f00aa0efc41b405580de00a404980e700aa1f2406b406f80520da416580b500de08cc452406f8052016c16580b5070608cc3dc86bd075a00640438121001a01bc1f281c50c0619542df82d10b320304466802b00f61b8422587d10926003e0da800f0c5101ee04383e5038a17bc1b2859080df006408186de80ab00a40e586e480530eb40148055034606b202ac055070600a40498369016a01ec03787c900eb01d435881890d7501be014806f00a901ee02a802906d2126c03784c9037e0282037c01900b6021c1a8838306d21afc1f481c500de18b40ca40558052068c0e186b68053024c01487c900b6)))) (q (q (ReplayFast.packedGroup 6 0x8b405687ad107e16540a884e909e217fc096805f0299054611688bb072214ea0a6c2b1045a0534020c0410a7505362908559042e0a040a8814d0351016e158822d05fe080c08184e9039a05fc02d829482ff0ac40bf41cd800e07dc0e641198aaa0462180c4cb065a141c274834900a1080e1588787040502be1d980ae832311740c884ae85ef0d4422582eb03720db20a9c52f0b5a0b0432a841102a611ea17ac54f02510726198833506f106160c286ac83330724356402380461ab2022c1990089089e11386ac824b049435640ed833203b20e1c1c30d5904a609486ac826f04dc35640f981f21ab2179c3c90d590bc634686ac85db175c35642e98ef21ab2170c55d0d590b7e41c86ac82cf059c35642dd90e21ab2168c84d0d590b3e41886ac859b209435642c790761ab2162c8210d590ab63a686ac85130ce4356403980721ab20c6c18d0d59064e0c986ac832306443564285850a1ab20a7c14f0d5906a60d486ac82d706640b541a7834e1ab20d7c1af0d590a060cc828884ff130c356425989a61ab2112c4d10d59025e13f86ac807f025c01f867a840b1e4c170418b8a8a0fa41b986290c4617ac33e818b0375077e04282250c7d062e0c584630ee5062e311867d0c3e05740b180190a8a07a43b98667096612dc15640d383161ab2068c4cf04b101c6068807101a506de01282e2826b04d446a81b7040a06f20e4c4d90502077c0e4884c851b0cfc14642c18ba60e1a15fc44b0fb20af60dc864685770c740f58580829707a40a5429f904e1ab212ec4cd0d5908fe201878084131c5404986f081ef09b445a40f581d204ec0ea823f046a0e043bb8329085a012c08980f701ea09fc47941d983d2097445a4107801e1a1207fc31d03b2041a02bc0ff00ad075e298873f0ca6120423f84db10c614220dcc52f05fa18ac3298877066d02be444820906b61d6c0dc80af053e01dc17981d682ff05fc24f41878b0e061c2c142b983be1ab2139c403100504c613986ac822f012c0988117002d089e2618226856f0a04356425781d214ea016c3430b5600b20bbc60d0c2e05da052c2fd04ae0e341ab80a50ecd0ab61aa83530ce505de0bb802d0b52176208cc4e5023212f2154c85d0d5d04f635a813d05061aca09ec761080e16bc3cc41198b060464125406b827a078c03542a382760b92120c1b7026a09020dec57903e61eb4281417788f611fc0de8176853f1da41d9835b045a0dda024c0490b6d0a5e1168295907e0a4e458853885230fcc2a882a884070ac43bf8587030f155c125414b84b6057c05a409f8bd2179c313873708c90236187808d0f1901b630e86590c661954324865b0bd6124c17e844b02be07a404f819b040612ec25a806d0c3216740c3814a851f06f4270428d85d212ec30541bb83d206ea143c3cb0495085610a8346827f0c94190830a826704fc0998050817b066414340bb82820b8a02bc0bb00ae02f213dc25505be0aac13cc25f0d6108de074871b0f92074c23082370a6e13ec2b4423781d2074c3c28235046e0d741ad88988413155c1e6820884eb0b5c0e78392844f139425e81f31076140a09ac135028601420fac1cf0a6d05fe10e81f502fd00ee458883e804700ec19d82fb0046001447241b38276089c120419f84e200f2092c273024a0b740a182a681f7050c0f182e0808b011433680fa825703a429b405780ae04aa0c2c2810d0d05ee0cf81cf036505862a78551063a09d4264854d0a3a05840bd818508de0cbc194857105b2141a13ac7c901261aca0a6c14d02fd070604e8144837f07040df426b83ba08d2134c1e103ba08da132c2d7097909660ec8570845714bc14b4049844a012207ec52f01f900f6112803c81b70c5c06d40a38a5e028a076c2ab01d9070611581c080570ebc01542578a5e20aa06cc22501b102c629580b0817f0ebc05f4253844a0b1a055c263015508f6112823c84a310bc1df424d885e0d32125c42f08550926217840a8487111435c424188861ae211fc4410d7108de21f86b8846b111c35c413f827e1ae20a1c1430d7104ce09986b8826b04d435c423388361ae2113c3f10d71087e1f786b884330fb435c414182821ae210ac3b10d71084e21c86b8842310f435c420b86961ae2102c43b0d7107ee21b86b883f3108435c41f388461ae20f5c41d0d7107861a286b883bb0fdc35c41d987fa1ae20eac3fb0d71074e1fc86b883a30ef435c41cf876a1ae209dc13b0d7106b63d888f10259068e3b1889309360ada093c127062904e60d188f9035902de2ab80b68003000427040ed91e203b409c41cd82fe085a0e5c8e905ba04f43c941c5832a160a0e0c1c102621eb205bc793016e01420e1c28109a22134398856a838306fc16e82ad004906fe11582df05ca078c40b41a38cea23e40d141bb84ba080a07ec547053e137c07e402b80561fba0dcc3b301bf037c1ca41b789d20acc2c3412f88ee04ba041c4770105040e08186bc835b06b435e41b588b21af20d9c4530d7906c642186bc835711dc160404188ee01020a8c47702a1068e45c86bc82c311dc0b041a18cc21af20cfc76d0d79060623b818082ff11dc0bf419d891a1af20cac4e70d79063e23b845e831311dc1804185892a1af20bec4990d7905ee3ae86bc82f30aac2ac8584828f0aac0a3416987be0c0a0a9c4db0b0d) (q (ReplayFast.packedGroup 6 0x6e415f83270c121e94016830a803f0bac1cf8221001e099c040815d02c6124c175844b073e0d4417e8221003215cc00f853f0ab21ac40f4851b0b5a0b0430687370c2e05dc2f780470f4a1f6430e847b096605d4010401f82ba057c0b18493073e0bdc15f83df09660592009c53b000a1acc0e888c9001e00460e88684800b004c01a86bb0936001408181950342009417f84bf0a6a0c72002c04104621a1411686af002600d435d849b03120044145879305a61a1c35f8059003e12f4017850704160d24002803f063900be00f84bd00b20a2c34284cb063a155c2c084f3007e00bc00281b2807f02bc12381c10d69007e24d87630afe14142808213097e00fc0024011808208c4342822d0d5e004c01a86bb09361d8c4048045007e004435b818504ba1afc09b850700b2084c00f805c808b20242c288290aae0c742658507065211ba008c041045a1abc0f382310d0a004c01a86bb0ec60e6c24d822100320b2c208803f0d6e0bf4053838d0c6a17ac2d385f504a6083c0ba80110d6a094411e808b04da015a008c0130d7615cc0d180110d7d00fe214842506020c72008c26f008208c4342822d0d5e004c35d87630736088400c83b301d21adc17e80a700ba0e340d686350d6217ac2d385f502121ccc2fe80bf04a600440ad8597053100d60208231045a088400982db05aa078c3d682b905b2076c40480b701da1ac412d86bb0d0e1d8c24d86af0d0a1afc18e84cb009e10a40f981130d6e094402e803f006a036c202804508ae0242027c4cb0ec60e6c24d88090b0e20a427c847101b611bc0ac86b505ce0cbc08e808b048217a431388ee8083004c00dc7b90d75004e009801a804f213c327860f0c8e18ac17582fd004e0e7c1a8833703a20c2c21880ee8027004c11686af002608b411880d70d6a0bac230804f05aa1eb415c82d9085203b42c386b1032a112c0d586850116052a009c4610ed206c435a844b035601042a687c700261abc0348052808306c423088d500ce078c02780410d5d00a63a8866a80370bfc35b810300521abc116801b0d0a016c12b82970d6a04d41a884b10c99006e01486af045a0a4c00d402985fe040c0d5844b0d6e0bf40f380290d0a1f6c00d86b503c60ae41a8839f0f26057c0a9884f0a7e0af2014c2070356112c17e801911c6029c1d3802905160aac3c9825303ca1ac42f885f30bc2185c319808708f60e3426d8411053e12f416185808053012435a83a703ce06ac22582fd101201d428f853f0a9a15642ab81530d7e1ac418e835900b200a4074826903c207240de4029874e06ac0f380a7040e238c073817502e6112c17e831100be0a6c14c873d0052022417780b480930e9c1a8804880371adc17f810303561f6c118801b0d6a072c1cf853b03a2001435f854d05060bdc1f28696809f1f1c342806b04421aec10380d70d6a022c039844b0926019435f854d009d01ce0ca817d034200940a38535063a1ac4132827f098216ec35f406b840e035c35a86bb00a606c422581ab00d31a1447180658116079c1d682eb00b2020439980b50bd2027c40a8627096612dc0b4812680a71a1410380d70d6a238c04586bf0a9a06c4027c0f902be00ee42787390fd100960ca817d0659006e118801b0176013c27487c7030d006e11881b6800b1adc15586b104be1514012828b0ae60b2c01d81e7040e00641d182fd000a1aec3dc822104621a1401780a704a60794072863f0bde17cc2f0808900fe17e431980eb047208ec1c6841302920372002c6b705561ac412f85450f26009402982b3051615cc165803b08c2112c0d5805f0d0a006c25884b90009017e17e83a303ce081c00c88e3014e094c2e088870c7e17cc1ac817302ea022431984d50e79009617f810280371f6c11881b1004a1ad4171827b07c60aac35885450aca19f40a883510d6d00162c786b30572162401d800500be08c401282e30f26018400d405f8b1e1acc15c85890076001402f86b70d0a163c2c4803b0d66016402e405f825a025c01c820480b309c412f8697035a1ac200fc12d05b9001615c80050ab206b4155817902620b340e2810d05be06bc08d802500a2092c14388c702da055402c806907aa007c28386690922191435a855b07c60bdc35b40058572008c358814f04be025c00286b70d0a017602e81230d2d01761d2803d010a1a5a02cc7030d4a1a441d28085033d00be34286970d6e029c0ef400580460ae40a78097040e1f6c118802505c60ad43c9800500ca006e283801b0a05008e18d8118800b053405980cb0136206c00280ac80371f6c35a83e30ab608c40be84910ac2139427484f709e213d401281cb04f60b8c15582b50f2615fc2bd86b10a8a01e400d806b011a00bc292805f05f60ab40a6824901c20cec02c831c8037009402e80cb01e2006c1248281004601ca046c17d04621f6c35a855b07c6009417182ab0f2615141458207030212440f3856100d600bc17d805f055a092419d831d029a038400480590a460d3c0a885fb0472060c0ab815901de1c0c04686a482a3079c00c85b108961aea0a6c007118e02b60cb81a880e7026c039831c80f3081c43f80b3000e01e40c7852680bf192c35d403b8d661584357822d0d82004c101805b09d22174012803a802721740be82b1045a017c24f821d02fe1484009405f90ba) (ReplayFast.packedGroup 6 0x12011c015102a007400782210016000401186b5019e1b0435b86af074e0bf401285fc8047205413787b50bce1cdc42786ba802b003c24d80150d6608b401380290d7e09bc011402989360054359800f02c21e5c264886905b2141c1088762804f04ac0bd4023801e0054359822d093607d400e822100021abc36086b7074e0bf401186b5004a1ccc03e808501ea1a5a012c0a70032178431580c0804702e411e401580160004006849b025500461b585b4801f007400880150b12003c011401b86f60be418b81e104d2226411a400f802a006c007802189720bac045815f004216dc28c8515055e236a010c15f097218a431285eb0e6e0ccc46d400f80360bac00786b3075a005415c8021024a022c34b818b0d61008e12b86b48043003c35982b9012e0a8a00ac53b03621afc010800f0d66005407486b5039e0e6c00d800b00021a140b786c10d6e1ac42a3808b0455008600a80e90d6a073c00d800b0d0a1adc00fc0490d5d005600d8011003a007c35f800f0d661ad43b486b7082a0e940d885290896002c0d582fd00421abc0b7813d0d621a5c2a380fd004600541f9831d093a153c094808502be0a340dd85e10bd218ac307802b014900561d282fd082a03f42a3852908960b44130808502be07a414682c1002a06ec1ac83570bc217a42f5806d0bee18ac30780a308d202c401584dd03e21d9a011c00f0d661da4005816f0d6206c435b82fd08960c6420182730332148428f8261010a07a4160814b06ae0b9c036821b06fd00861d280a7016218d42d38023099e239c01040238f321e54010c0d90d2d007e35f801d001e1acc00f82f301f20bd42a881990639007e04581b10896003c359815f0a721244175884f0296193c35886270222238434b401d80161a12007c0010065002e000800f0202002a007c0370017003c00586bf002f1624008c0010d81003e00487db0d76002435a87c7046206c40058001035608c435b86c1082a0bf4013839d102a1a5c04b85c68017000400281d10016081c0008231028214f40be800f01760b943ed801104160b241218235022209dc1e585e5081a04bc03140118462074429e800f01760504008800b040e005c00e87c701650076001803100e1002e00581d1001208c429e800f0176007400581d1001208c40a0853d001e02ec00880010416090c11a83cb0f8e10b200ec8170d5d00460258115002d003e0a087ad09fa045c121400b8002002c00786b301261b9c11781b0801f002c11881b0801700243578231000206fc33280cd0d821aec35b858903561afc0138815056d0026000800580661aca000c00900020014359800b0d7600442a6801f089606ac01082eb001e088c34f815f05d20a1434b80290fa9003e004800100220ea400586bb003e06ac2a6800f0d5e007411786b705ee009c1ed83e502be0bc434b402184aa098c174401f801e04e433a401d801e1994357400b8016004600286b301420002005c0010012003c3dc82210ec60edc00586b1000a1acc24d80110a9a0b8435b81d90d2d004601180a10a9a21a43cb80bd07120692005c00f0f7208bc357800f0ec60edc3dc82210012126c00080050d661adc00581e701ee1a5c2c786bf04fa1e5a005c2ed0141002600786b5077614dc01086b50012003c1dd867503121d1411087630e8e000400286b30d5e1adc1ad80c30f220324460875b0a26043c1be8429013a0074197831d10120a2c2ea85ef0e4602ac16382c504fe06a412681930e4d002635a800f077619d43b187470002001435983830046002c30e865b0bd61abc0558008801700041c180230016003c1dd86750ec61d1c00286b30d5e004440a84b500f602aa008c00f07761d8c000800500121aca005c00f077600041c180230ec60014359800b102a0026050822505220022005c00f0e8e0eec33a801305fa00041d1844b003214dc2488745044200143598573001600440f683590d5e02a41c586350bd61ea40fe80ab0d620bcc442401185fa112c2cb80110cbe038c3238653003d002e177819b10b6194400585eb0fd21aba008c2fd0746112c2cb80110cbe104c3188617003f0a3c23d401382e61aba008c67311ba216409f400f800a1acc3428229020d002611f831c800300440c4801304420014359800f003e1a1411781d1004a06ac35786b50ec6085429b86b70002202401685830b0a002427481eb026609ac18e402d8aae0c740f081dd0cae031c11a4001805e00042aa85570afa00b2000c28b0002002401a8581048613a4099403583d615fc18e81dd039208d40858502801313d40f082ba8003127427284bd0002089c13f81fb03220dec0478008805f0a2c29185250a3e0d741af802f03e615fc01a831d093a0004113827f041620bc0c6805080030bf40f3844b003215cc131815f01561a7c2f082ef0e7e194c0eb820d08f605cc0ba80a9000100d60f081dd012a08d400481330216071c281816b04b100be1ae84bd005b09a418e40118026088400286b3001e004433a401f8026088400286b3001e062400f868503a21adc13a82d70a3e16041cb853709ea0314121401f8026088400286b3001e007c342802583a21d8c35d402189361aea00fc2210896124c00f884f0c8e19440dc85eb0ab2093a00fc221001e058c00f80210a9a1afa010c49305d6112c1cf82fd05ee))) (q (q (ReplayFast.packedGroup 4 0xc74068855e8043003c004822d0d5e1ad4006801d01ca04ec04b82dd01e6171c14580390d7e05141538278803f0ae4041818f0946129c0d48319034e140c03080970085006e00486b5001a006400e834f0a3e16dc07c861f0d7e15043334015803a002400986b5001e08b435b801f0d75004e012801303561aea009c00b001e00241168025001a070c06786bf01d2006400e822100021b0435d86af0d6e150422581e7074e0bf444380a7002605d446f834f06ae0d6400a821903ba075418e8697093a09c404281df033e237405a82a1023e058c39e401580360de2006c00b0002005401080230d66082404982370019008e0158023002a003c40a822d003a088400586bb0d5e1adc06786b5011600ea015c023002a003c40a822d0596008400e822100021afc36086bb0d5e219405386b5027a074c34b812104da021406a86b08047003c1168015003a000401286b50cea073c015800f0042009435a801d02fa08b400a82ff036a1adc016802304aa096c13686b100de087c07f402d804a1ad4007801d0442005440a87b50bd2189c2f0873f011605f4116802106a221b41ed802302421ac40828449033a05c40f782a880471b9402487128043008c00e8015004a1ad401086ba80571b9c38a80490e11009607486748047003c0008023045a) (ReplayFast.packedGroup 3 0x17a42f385eb0c4e1cdc3e587d5054a0f6c34b85110a2a0b4414188150ae212c4008400d801e001c35f800b0d0a022c11686af03ce088410081ff102a09542e3800985e60f42003c0170007000c24d812b0012000c24d800f045a009c0fa86b705fa00741d386af014e00340f380290d7e0004360854100321ad40b383510892237a001c00d001e002411686af03ce1aec00086c1002a073c00986b5003a002c33a81890896006c1ca8393115e037c04e80770d0207e41198003000e231c00f85270042008c12a8131028a0a7435840238572008c0a1820b01f60b2411a82f3048a0b3c20640238572014414480d3095a)) (q (ReplayFast.packedGroup 2 0x1afc26481610f2e125c2b482d905061ac428385010d2e0a741958123010a093402a804d0d6e203404c847280130004360800311fe003c00686b5001608b406786b70d0a000c1d786af0022048c042803d04da0022008c2cb027a1a5a006c00f0d76002c3428003075e08b435781e70032022c00386bf001a) (ReplayFast.packedGroup 0 0x1000a003c11680030016000436086850d5e0ebc004849b000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724140 : (runProg 6 (evenMask 217) (s1724140,get4 s1724140 0) p1724140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h36 h56 h58 h64 h84 h90 h100 h120 h122 h123 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3899 u20 20) u84 84)
  have u67 := (R (R Z3900 u20 20) u84 84)
  have u26 := (R (R (R Z3981 u20 20) u84 84) u90 90)
  have u33 := (R (R Z3985 u20 20) u84 84)
  have u97 := (R (R Z3986 u20 20) u84 84)
  have u39 := (R (R Z3988 u20 20) u84 84)
  have u103 := (R (R Z3989 u20 20) u84 84)
  have good : Claims4 f s1724140 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R u26 Z1312 26) u58 58),Z2371,Z3614⟩,⟨(R u26 Z450 26),Z1541,Z2619,Z3883⟩,⟨(R u7 Z716 7),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R (R u120 Z2907 120) u128 128),Z4140⟩,⟨(R (R Z968 u67 67) u84 84),(R Z2169 u122 122),(R (R Z3258 u123 123) u128 128),(R (R Z968 u67 67) u84 84)⟩⟩,⟨⟨(R u65 Z70 65),Z1394,Z2415,Z3708⟩,⟨Z497,Z1572,(R u101 Z2729 101),Z3972⟩,⟨Z770,(R u37 Z1908 37),(R u121 Z2941 121),Z770⟩,⟨Z1113,Z2227,Z3333,Z1113⟩⟩,⟨⟨Z293,Z1476,(R Z2484 u128 128),Z3759⟩,⟨Z572,Z1597,(R u120 Z2781 120),(R (R Z3998 u20 20) u84 84)⟩,⟨Z803,(R u36 Z2029 36),(R u57 Z3106 57),Z803⟩,⟨(R u71 Z1163 71),Z2276,Z3436,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z364 71),Z1508,Z2541,Z3823⟩,⟨(R Z646 u69 69),(R Z1656 u128 128),(R (R Z2830 u39 39) u56 56),Z4044⟩,⟨Z883,(R u121 Z2102 121),Z3158,Z883⟩,⟨(R u120 Z1224 120),Z2340,Z3563,(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1358,Z2375,Z3652⟩,⟨(R u26 Z454 26),(R Z1551 u90 90),(R Z2641 u123 123),Z3945⟩,⟨(R u71 Z736 71),(R u36 Z1834 36),(R u57 Z2920 57),Z4146⟩,⟨(R Z1046 u5 5),Z2193,(R u64 Z3267 64),(R Z1046 u5 5)⟩⟩,⟨⟨(R u36 Z156 36),(R u26 Z1406 26),Z2427,Z3715⟩,⟨Z509,Z1582,(R u101 Z2742 101),Z3978⟩,⟨Z777,(R u101 Z1932 101),(R u57 Z3010 57),Z777⟩,⟨Z1125,(R u36 Z2234 36),Z3357,Z1125⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1494,Z2488,Z3776⟩,⟨Z588,Z1605,(R u120 Z2790 120),Z4008⟩,⟨(R u1 Z817 1),(R u120 Z2053 120),(R u57 Z3123 57),(R u1 Z817 1)⟩,⟨(R u71 Z1171 71),(R u37 Z2294 37),Z3445,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z369 71),Z1514,(R Z2565 u58 58),Z3835⟩,⟨Z678,(R u36 Z1724 36),(R u120 Z2841 120),Z4050⟩,⟨(R (R Z911 u84 84) u90 90),Z2117,(R (R Z3205 u122 122) u128 128),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2348,Z3569,(R u57 (R u26 Z1242 26) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1368,Z2382,Z3663⟩,⟨Z473,Z1556,Z2647,Z3954⟩,⟨(R u71 Z745 71),(R u36 Z1843 36),(R u57 Z2924 57),Z4152⟩,⟨Z1056,Z2203,Z3317,Z1056⟩⟩,⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R u124 Z1439 124),Z2437,Z3721⟩,⟨(R Z541 u67 67),Z1586,Z2753,(R (R Z3983 u20 20) u84 84)⟩,⟨Z790,(R u101 Z1937 101),(R u57 Z3014 57),Z790⟩,⟨Z1129,Z2250,Z3385,Z1129⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1498,(R u57 Z2506 57),Z3783⟩,⟨Z597,Z1627,(R u120 Z2794 120),Z4012⟩,⟨(R u65 Z849 65),(R u57 Z2067 57),(R u121 Z3137 121),(R u65 Z849 65)⟩,⟨Z1182,(R u101 Z2311 101),Z3469,Z1182⟩⟩,⟨⟨(R u65 Z415 65),(R u26 Z1519 26),(R Z2589 u122 122),Z3841⟩,⟨Z695,Z1729,(R u120 Z2886 120),Z4073⟩,⟨Z917,(R Z2141 u58 58),(R (R Z3210 u122 122) u128 128),Z917⟩,⟨(R u57 Z1253 57),Z2359,Z3577,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1390 u123 123),(R Z2406 u39 39),Z3670⟩,⟨(R Z487 u90 90),Z1564,(R u124 (R u120 Z2678 120) 124),Z3961⟩,⟨(R u71 Z751 71),(R u101 Z1892 101),(R u57 Z2928 57),Z4161⟩,⟨Z1076,(R Z2222 u123 123),Z3324,Z1076⟩⟩,⟨⟨Z287,Z1469,Z2466,Z3752⟩,⟨Z553,Z1591,Z2771,(R (R Z3992 u20 20) u84 84)⟩,⟨Z799,(R u101 Z1941 101),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z799⟩,⟨(R u7 Z1145 7),(R u124 Z2261 124),Z3424,(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z340 7),Z1504,(R u121 Z2525 121),Z3791⟩,⟨Z628,Z1643,Z2799,Z4035⟩,⟨Z864,(R u57 Z2080 57),(R u121 Z3144 121),Z864⟩,⟨(R u120 Z1212 120),Z2325,Z3505,(R u120 Z1212 120)⟩⟩,⟨⟨(R u65 Z428 65),Z1534,Z2604,Z3868⟩,⟨Z702,(R (R Z1761 u97 97) u100 100),(R u120 Z2895 120),Z4132⟩,⟨(R (R Z940 u3 3) u20 20),(R Z2164 u122 122),Z3251,(R (R Z940 u3 3) u20 20)⟩,⟨(R u121 Z1279 121),Z2367,Z3591,(R u121 Z1279 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u26 Z1313 26) u58 58),Z2372,Z3615⟩,⟨Z451,Z1542,Z2620,Z3884⟩,⟨(R u7 Z722 7),(R u36 Z1822 36),(R (R u120 Z2909 120) u128 128),Z4141⟩,⟨Z1023,Z2170,(R (R Z3259 u123 123) u128 128),Z1023⟩⟩,⟨⟨(R u65 Z71 65),(R u26 Z1395 26),Z2418,Z3710⟩,⟨Z499,Z1579,(R u101 Z2732 101),Z3973⟩,⟨Z771,(R u37 Z1910 37),(R u121 Z2942 121),Z771⟩,⟨Z1121,(R u36 Z2228 36),Z3337,Z1121⟩⟩,⟨⟨(R Z295 u69 69),Z1487,(R Z2485 u128 128),Z3762⟩,⟨Z575,Z1598,(R u120 Z2783 120),Z4000⟩,⟨Z804,(R (R Z2035 u39 39) u56 56),(R u57 Z3110 57),Z804⟩,⟨(R u71 Z1165 71),(R u37 Z2278 37),Z3437,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z366 71),(R u26 Z1511 26),Z2548,Z3824⟩,⟨(R Z647 u69 69),(R Z1657 u128 128),(R u120 Z2833 120),Z4045⟩,⟨(R u26 Z884 26),(R u121 Z2106 121),(R u64 Z3172 64),(R u26 Z884 26)⟩,⟨(R u120 Z1228 120),Z2341,Z3564,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1363,Z2378,Z3653⟩,⟨(R u26 Z456 26),Z1553,(R Z2642 u123 123),Z3951⟩,⟨(R u71 Z739 71),(R u36 Z1839 36),(R u57 Z2921 57),Z4147⟩,⟨Z1051,Z2194,(R u64 Z3268 64),Z1051⟩⟩,⟨⟨(R u36 Z159 36),Z1426,(R Z2430 u103 103),Z3716⟩,⟨(R Z519 u3 3),Z1583,(R u101 Z2745 101),Z3979⟩,⟨Z782,(R u101 Z1933 101),(R u57 Z3011 57),Z782⟩,⟨Z1126,Z2236,Z3359,Z1126⟩⟩,⟨⟨(R u71 Z320 71),Z1495,(R u57 Z2490 57),Z3778⟩,⟨Z593,Z1606,(R u120 Z2791 120),Z4009⟩,⟨Z833,(R u120 Z2057 120),(R u57 Z3124 57),Z833⟩,⟨(R u71 Z1172 71),(R u101 Z2304 101),Z3446,(R u71 Z1172 71)⟩⟩,⟨⟨Z386,Z1515,(R Z2566 u58 58),Z3837⟩,⟨Z682,(R u36 Z1726 36),Z2843,Z4070⟩,⟨(R (R Z912 u84 84) u90 90),Z2122,(R (R Z3206 u122 122) u128 128),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z2353,Z3570,(R u57 (R u26 Z1244 26) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1372,Z2383,Z3665⟩,⟨Z479,Z1558,(R u36 Z2650 36),Z3955⟩,⟨(R u71 Z746 71),(R u36 Z1844 36),(R u57 Z2925 57),Z4156⟩,⟨Z1058,(R Z2217 u123 123),Z3319,Z1058⟩⟩,⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),(R (R Z1441 u84 84) u90 90),Z2439,Z3722⟩,⟨(R Z545 u67 67),Z1588,Z2758,(R (R Z3984 u20 20) u84 84)⟩,⟨Z791,(R u101 Z1938 101),(R u57 Z3015 57),Z791⟩,⟨(R u7 Z1132 7),(R u124 Z2252 124),Z3386,(R u7 Z1132 7)⟩⟩,⟨⟨Z334,Z1499,(R u121 Z2516 121),Z3784⟩,⟨Z598,Z1633,(R u120 Z2795 120),Z4015⟩,⟨(R u65 Z853 65),(R u57 Z2070 57),(R u121 Z3138 121),(R u65 Z853 65)⟩,⟨Z1184,(R u101 Z2313 101),Z3486,Z1184⟩⟩,⟨⟨(R u65 Z418 65),Z1528,(R Z2591 u122 122),Z3854⟩,⟨Z699,Z1755,(R u120 Z2888 120),Z4074⟩,⟨Z932,(R Z2143 u58 58),Z3211,Z932⟩,⟨(R u121 Z1274 121),Z2361,Z3578,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1391 u123 123),Z2409,Z3689⟩,⟨(R Z491 u90 90),Z1565,(R u124 (R u120 Z2684 120) 124),Z3963⟩,⟨Z758,(R u101 Z1901 101),(R (R u57 Z2929 57) u58 58),Z4167⟩,⟨Z1103,Z2223,Z3325,Z1103⟩⟩,⟨⟨Z289,Z1470,Z2470,Z3753⟩,⟨Z569,Z1592,Z2772,(R (R Z3993 u20 20) u84 84)⟩,⟨Z800,Z1957,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z800⟩,⟨(R u7 Z1146 7),(R u124 Z2265 124),Z3427,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z341 7),(R u26 Z1505 26),(R u121 Z2529 121),Z3792⟩,⟨Z629,Z1649,Z2806,Z4041⟩,⟨(R u26 Z869 26),(R u121 Z2093 121),(R u121 Z3149 121),(R u26 Z869 26)⟩,⟨(R u120 Z1217 120),Z2329,Z3521,(R u120 Z1217 120)⟩⟩,⟨⟨(R u65 Z431 65),Z1535,Z2615,Z3875⟩,⟨Z703,(R (R Z1762 u97 97) u100 100),(R u120 Z2897 120),Z4133⟩,⟨Z958,(R Z2166 u122 122),Z3252,Z958⟩,⟨(R u121 Z1280 121),Z2368,Z3593,(R u121 Z1280 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u26 Z1314 26) u58 58),Z2373,Z3616⟩,⟨(R u26 Z452 26),Z1546,Z2626,(R (R Z3940 u20 20) u84 84)⟩,⟨(R u7 Z723 7),(R u36 Z1825 36),(R (R u120 Z2910 120) u128 128),Z4142⟩,⟨Z1025,Z2183,(R (R Z3260 u123 123) u128 128),Z1025⟩⟩,⟨⟨Z87,(R u26 Z1397 26),Z2420,Z3712⟩,⟨Z500,Z1580,(R u101 Z2736 101),Z3974⟩,⟨Z775,(R u37 Z1911 37),(R u121 Z2944 121),Z775⟩,⟨Z1123,Z2230,Z3338,Z1123⟩⟩,⟨⟨(R Z296 u69 69),Z1488,(R Z2486 u128 128),Z3763⟩,⟨Z578,Z1600,Z2784,Z4001⟩,⟨Z805,(R u120 Z2051 120),(R u57 Z3112 57),Z805⟩,⟨(R u71 Z1167 71),(R u37 Z2285 37),Z3439,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z367 71),(R u26 Z1512 26),(R Z2562 u58 58),Z3830⟩,⟨Z652,(R Z1658 u128 128),(R u120 Z2834 120),Z4048⟩,⟨(R Z887 u20 20),(R u121 Z2109 121),(R Z3183 u58 58),(R Z887 u20 20)⟩,⟨Z1235,Z2342,Z3566,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1364,Z2380,Z3656⟩,⟨(R u26 Z459 26),Z1554,(R Z2644 u123 123),Z3952⟩,⟨(R u71 Z740 71),(R u36 Z1840 36),(R u57 Z2922 57),Z4148⟩,⟨Z1053,Z2195,(R u64 Z3274 64),Z1053⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R u124 Z1427 124),(R Z2434 u103 103),Z3718⟩,⟨Z538,Z1584,(R u101 Z2746 101),(R (R Z3980 u20 20) u84 84)⟩,⟨Z787,(R u101 Z1934 101),(R u57 Z3012 57),Z787⟩,⟨Z1127,(R u36 Z2238 36),Z3382,Z1127⟩⟩,⟨⟨(R u71 Z321 71),Z1496,(R u57 Z2499 57),Z3780⟩,⟨Z595,(R u64 Z1610 64),(R u120 Z2792 120),Z4010⟩,⟨(R u65 Z840 65),(R (R Z2059 u100 100) u103 103),(R u121 Z3132 121),(R u65 Z840 65)⟩,⟨(R u71 Z1174 71),(R u101 Z2307 101),Z3456,(R u71 Z1174 71)⟩⟩,⟨⟨(R u1 Z389 1),(R u26 Z1517 26),(R Z2567 u58 58),Z3839⟩,⟨Z685,(R u36 Z1727 36),Z2850,Z4071⟩,⟨(R (R Z914 u84 84) u90 90),(R Z2138 u58 58),(R (R Z3207 u122 122) u128 128),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2356,Z3572,(R u57 (R u26 Z1245 26) 57)⟩⟩⟩,⟨⟨⟨Z61,Z1373,Z2388,Z3666⟩,⟨Z481,Z1559,(R u120 Z2674 120),Z3959⟩,⟨(R u71 Z748 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2926 57),Z4157⟩,⟨(R Z1072 u69 69),(R Z2220 u123 123),Z3321,(R Z1072 u69 69)⟩⟩,⟨⟨Z264,Z1447,Z2457,Z3724⟩,⟨Z546,Z1589,Z2760,(R (R Z3990 u20 20) u84 84)⟩,⟨Z794,(R u101 Z1939 101),(R u124 Z3098 124),Z794⟩,⟨(R u7 Z1135 7),(R u124 Z2255 124),Z3388,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z335 7),Z1500,(R u121 Z2519 121),Z3786⟩,⟨(R Z621 u5 5),Z1637,Z2796,Z4016⟩,⟨(R u65 Z856 65),(R u57 Z2074 57),(R u121 Z3142 121),(R u65 Z856 65)⟩,⟨(R (R Z1205 u20 20) u56 56),(R u101 Z2317 101),Z3488,(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z424 65),Z1529,(R Z2593 u122 122),Z3861⟩,⟨Z700,Z1756,(R u120 Z2891 120),Z4077⟩,⟨Z935,Z2145,(R u64 Z3221 64),Z935⟩,⟨(R u121 Z1276 121),Z2365,Z3579,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1392 u123 123),Z2411,Z3696⟩,⟨Z493,Z1566,Z2700,Z3964⟩,⟨Z764,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2939 121),Z764⟩,⟨Z1107,Z2224,Z3327,Z1107⟩⟩,⟨⟨Z290,Z1471,Z2472,Z3756⟩,⟨Z570,Z1594,(R Z2776 u56 56),(R (R Z3994 u20 20) u84 84)⟩,⟨Z801,Z2011,(R (R u124 (R Z3103 u123 123) 124) u128 128),Z801⟩,⟨(R u7 Z1148 7),(R u124 Z2268 124),Z3432,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z361 71),(R u26 Z1506 26),(R u121 Z2532 121),Z3816⟩,⟨Z631,(R Z1654 u128 128),Z2817,Z4042⟩,⟨(R u26 Z873 26),(R u121 Z2096 121),(R u121 Z3150 121),(R u26 Z873 26)⟩,⟨Z1222,Z2330,Z3545,Z1222⟩⟩,⟨⟨Z440,Z1536,Z2616,Z3876⟩,⟨Z704,(R u36 Z1773 36),(R u120 Z2904 120),Z4135⟩,⟨(R (R Z964 u67 67) u84 84),(R Z2167 u122 122),Z3253,(R (R Z964 u67 67) u84 84)⟩,⟨(R (R u26 Z1310 26) u58 58),Z2369,Z3610,(R (R u26 Z1310 26) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1341,Z2374,Z3620⟩,⟨Z453,(R Z1547 u90 90),Z2633,Z3943⟩,⟨(R u7 Z725 7),(R u36 Z1828 36),(R (R u120 Z2911 120) u128 128),Z4145⟩,⟨Z1028,Z2191,(R (R Z3262 u123 123) u128 128),Z1028⟩⟩,⟨⟨Z141,Z1400,Z2424,Z3713⟩,⟨Z503,Z1581,(R u101 Z2738 101),Z3975⟩,⟨Z776,(R u37 Z1913 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z776⟩,⟨Z1124,(R u36 Z2232 36),Z3339,Z1124⟩⟩,⟨⟨(R u7 Z314 7),Z1493,(R Z2487 u128 128),Z3775⟩,⟨Z584,Z1604,Z2788,Z4002⟩,⟨(R u1 Z814 1),Z2052,(R u57 Z3118 57),(R u1 Z814 1)⟩,⟨(R u71 Z1169 71),(R u37 Z2291 37),Z3443,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z368 71),(R u26 Z1513 26),(R Z2563 u58 58),Z3833⟩,⟨Z675,Z1712,(R u120 Z2837 120),Z4049⟩,⟨Z909,(R Z2112 u97 97),Z3204,Z909⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2346,Z3568,(R u57 (R u26 Z1239 26) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1365,Z2381,Z3658⟩,⟨Z470,Z1555,(R Z2645 u123 123),Z3953⟩,⟨(R u71 Z742 71),(R u36 Z1842 36),(R u57 Z2923 57),Z4151⟩,⟨Z1054,Z2201,(R u64 Z3280 64),Z1054⟩⟩,⟨⟨Z178,(R u124 Z1430 124),Z2435,Z3719⟩,⟨(R Z540 u67 67),Z1585,Z2748,(R (R Z3982 u20 20) u84 84)⟩,⟨Z788,(R u101 Z1936 101),(R u57 Z3013 57),Z788⟩,⟨Z1128,(R u36 Z2241 36),Z3384,Z1128⟩⟩,⟨⟨(R u71 Z330 71),Z1497,(R u57 Z2503 57),Z3782⟩,⟨Z596,(R u64 Z1616 64),(R u120 Z2793 120),Z4011⟩,⟨(R u65 Z843 65),Z2064,(R u121 Z3136 121),(R u65 Z843 65)⟩,⟨(R u71 Z1175 71),(R u101 Z2310 101),Z3458,(R u71 Z1175 71)⟩⟩,⟨⟨(R u1 Z398 1),(R u26 Z1518 26),(R Z2588 u122 122),Z3840⟩,⟨Z690,(R u36 Z1728 36),(R Z2858 u103 103),Z4072⟩,⟨(R (R Z916 u84 84) u90 90),(R Z2140 u58 58),(R Z3209 u122 122),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z1248 57),Z2358,Z3574,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1389 u123 123),Z2389,Z3668⟩,⟨Z484,Z1560,(R u124 Z2675 124),(R (R Z3960 u20 20) u84 84)⟩,⟨(R u71 Z749 71),(R u101 Z1891 101),(R u57 Z2927 57),Z4160⟩,⟨(R Z1075 u69 69),(R Z2221 u123 123),Z3322,(R Z1075 u69 69)⟩⟩,⟨⟨Z285,Z1468,Z2463,Z3746⟩,⟨Z551,Z1590,Z2770,(R (R Z3991 u20 20) u84 84)⟩,⟨Z798,(R u101 Z1940 101),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z798⟩,⟨(R u7 Z1139 7),(R u124 Z2259 124),Z3390,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z339 7),(R u26 Z1501 26),(R u121 Z2523 121),Z3789⟩,⟨(R Z625 u5 5),Z1638,Z2797,Z4034⟩,⟨Z859,(R u57 Z2076 57),(R u121 Z3143 121),Z859⟩,⟨Z1210,(R u101 Z2320 101),Z3500,Z1210⟩⟩,⟨⟨(R u65 Z427 65),Z1530,Z2594,Z3866⟩,⟨Z701,(R (R Z1760 u97 97) u100 100),(R u120 Z2892 120),Z4078⟩,⟨(R (R Z938 u3 3) u20 20),Z2154,Z3237,(R (R Z938 u3 3) u20 20)⟩,⟨(R u121 Z1277 121),Z2366,Z3589,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1393 u123 123),Z2414,Z3707⟩,⟨Z496,Z1568,(R u37 Z2716 37),Z3965⟩,⟨Z769,Z1905,(R u121 Z2940 121),Z769⟩,⟨Z1109,(R u36 Z2225 36),Z3328,Z1109⟩⟩,⟨⟨Z291,Z1473,(R Z2482 u128 128),Z3757⟩,⟨Z571,Z1595,(R u120 Z2780 120),(R (R Z3997 u20 20) u84 84)⟩,⟨Z802,(R u36 Z2022 36),Z3105,Z802⟩,⟨(R u71 Z1161 71),(R Z2271 u100 100),Z3433,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z362 71),(R u26 Z1507 26),(R Z2537 u97 97),Z3821⟩,⟨Z635,(R Z1655 u128 128),Z2824,Z4043⟩,⟨(R u26 Z882 26),(R u121 Z2100 121),Z3155,(R u26 Z882 26)⟩,⟨(R u120 Z1223 120),Z2335,Z3547,(R u120 Z1223 120)⟩⟩,⟨⟨(R u26 Z443 26),Z1540,Z2618,Z3881⟩,⟨(R u7 Z713 7),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R u120 Z2906 120) u128 128),Z4139⟩,⟨(R (R Z966 u67 67) u84 84),(R Z2168 u122 122),Z3257,(R (R Z966 u67 67) u84 84)⟩,⟨(R (R u26 Z1311 26) u58 58),Z2370,Z3613,(R (R u26 Z1311 26) u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724140 ok1724140)
