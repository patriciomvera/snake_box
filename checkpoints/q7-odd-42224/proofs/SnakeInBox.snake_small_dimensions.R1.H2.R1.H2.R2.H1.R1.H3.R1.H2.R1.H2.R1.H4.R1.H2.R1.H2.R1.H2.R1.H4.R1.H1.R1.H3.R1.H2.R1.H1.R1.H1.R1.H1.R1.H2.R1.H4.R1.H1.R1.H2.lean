import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2287668 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139652339056726) (lf 155653) (lf 155653)) (lf 35737416605713) (lf 53332555767885) (lf 3162443)) (node (lf 7674638256168252833928) (lf 11585104751532957909034) (lf 7315742763) (lf 10200743943)) (node (lf 1279072873654468628) (lf 46734412161093) (lf 1777849) (lf 117658213859356)) (node (lf 127005875298467) (lf 53331750363153) (lf 3326217) (lf 12482797626))) (node (node (lf 1122439) (lf 106114751733905) (lf 139103053717661) (lf 3424599)) (node (lf 46732801155093) (lf 103916399599773) (lf 7584194605) (lf 1105987)) (node (lf 10805829783) (lf 44535120453641) (lf 1711436586065690716) (lf 117659019165736)) (node (lf 58827026571307) (lf 12544200348022960848916) (lf 3293463) (lf 117660629778496))) (node (node (lf 24740957921293) (lf 103366442524836) (lf 53332690051153) (lf 3359079)) (node (lf 10256777031044682629126) (lf 35738356244511) (lf 62129856929895) (lf 16912449543)) (node (lf 11208532131) (lf 1925327) (lf 2089213) (lf 126455380754476)) (node (lf 59926672416805) (lf 118761685827734) (lf 3424553) (lf 13893173320))) (node (node (lf 927837191354318982) (lf 106115288719513) (lf 13208400242012120989734) (lf 3252619)) (node (lf 6789122479188201341064) (lf 140200551833759) (lf 62129856716849) (lf 117657945423896)) (node (lf 3557105701) (lf 15906480269) (lf 3195139) (lf 138550545711156)) (node (lf 7449468971) (lf 6376104027) (lf 3506491) (lf 16107044943)))) (node (node (node (node (lf 1327238) (lf 139653010145376) (lf 1327238) (lf 1327238)) (lf 62126769446929) (lf 53332555702301) (lf 3293515)) (node (lf 1812127763) (lf 94905178124557991190806554) (lf 15906726059) (lf 11274616839)) (node (lf 88521223348365) (lf 13691846853) (lf 8389615707) (lf 138548935098396)) (node (lf 1384489) (lf 8855446076609906966672) (lf 3326221) (lf 116560715481146))) (node (node (lf 1122313) (lf 3557187619) (lf 53332690034775) (lf 3277149)) (node (lf 99516339658901) (lf 106115557138589) (lf 8389501005) (lf 1105999)) (node (lf 14966579355) (lf 12101424440460528091144) (lf 139104060407996) (lf 138549740404776)) (node (lf 10994736874783114616866) (lf 120960776315028) (lf 3424537) (lf 138551351017536))) (node (node (lf 9887797121271134789636) (lf 105015642742935) (lf 193520556818512) (lf 3539307)) (node (lf 819742003801809030) (lf 69823216705583) (lf 69826572574767) (lf 85772107743256)) (node (lf 1368227) (lf 6241787981) (lf 17114734817) (lf 12215287860)) (node (lf 11068532859376786243596) (lf 14564384969) (lf 3457325) (lf 126457259802696))) (node (node (lf 5435957261) (lf 12416639129) (lf 925799) (lf 3375485)) (node (lf 7969822190145161560200) (lf 175926223028272) (lf 16175194289) (lf 138548666662936)) (node (lf 88253503491431971867082756) (lf 647239) (lf 3285391) (lf 1491011)) (node (lf 11745452199) (lf 104576584825608357357961242) (lf 3309887) (lf 17046683727)))) (node (node (node (node (lf 4630585349) (lf 138554572243056) (lf 4630585349) (lf 4630585349)) (lf 132503030849709) (lf 68725718556701) (lf 3342673)) (node (lf 46730922074131) (lf 103366643761306) (lf 7584194667) (lf 12080021511)) (node (lf 8117414157133615890572) (lf 98531217785703672605851654) (lf 8523833403) (lf 12215189544)) (node (lf 92919941079177) (lf 6107619411) (lf 3260687) (lf 131953878499386))) (node (node (lf 40133852274697) (lf 1482805) (lf 69825498701855) (lf 3342687)) (node (lf 98966516727957) (lf 139100905971885) (lf 139104127639725) (lf 14362001415)) (node (lf 106113677910169) (lf 972888033719779464) (lf 14093884496544902529118) (lf 105564659515436)) (node (lf 102815948431523) (lf 65427317907479) (lf 3277083) (lf 14227767363))) (node (node (lf 253969) (lf 101167352037526) (lf 1925283) (lf 3342703)) (node (lf 1261021641035644936) (lf 106115691372719) (lf 110620845065368920025317422) (lf 12215058456)) (node (lf 29139809902627) (lf 7315497029) (lf 2072769) (lf 109963242962996)) (node (lf 8707709976289488486564) (lf 14564368585) (lf 3375413) (lf 14227767375))) (node (node (lf 10035389090457605734408) (lf 12416622761) (lf 7584145449) (lf 3506557)) (node (lf 10404368998033204142098) (lf 175926223028272) (lf 974899) (lf 98966515908636)) (node (lf 99517413531813) (lf 1695943) (lf 3350935) (lf 14228570196)) (node (lf 16040583343) (lf 122060556427418) (lf 3440961) (lf 126458065109076)))) (node (node (node (lf 1105927) (lf 97318390276241) (lf 121510733455517) (lf 3490133)) (node (lf 29139004497941) (lf 106115557187741) (lf 7315742765) (lf 12482723847)) (node (lf 4228112407) (lf 1035945575865442438) (lf 1711436586065690716) (lf 109962437656616)) (node (lf 828755251310133384) (lf 51132995624981) (lf 3358995) (lf 109964048269376))) (node (node (lf 110511187435657) (lf 1387137825643986964) (lf 140202699612375) (lf 3490145)) (node (lf 1237015) (lf 9298023808194401632412) (lf 1135039063399416012) (lf 15435874311)) (node (lf 106113677861009) (lf 1695949) (lf 14093884494345342271550) (lf 13892943916)) (node (lf 129205167022243) (lf 12618104422856248573974) (lf 3490077) (lf 16107044931))) (node (node (lf 1433745) (lf 101717107974313) (lf 565285) (lf 3391859)) (node (lf 153933305774088) (lf 140200551866551) (lf 9372026984762365821102) (lf 109961363914776)) (node (lf 29140078370853) (lf 14027432133) (lf 1843393) (lf 117659824472116)) (node (lf 1433647) (lf 15101272217) (lf 3506485) (lf 15033172047))) (node (node (lf 10805715081) (lf 12953526425) (lf 598057) (lf 3408255)) (node (lf 119857371906203) (lf 565315) (lf 1666398940255895602) (lf 10469531676)) (node (lf 127004935774371) (lf 53331750395977) (lf 3547567) (lf 16107618416)) (node (lf 62126769446959) (lf 53332555816989) (lf 3547567) (lf 123159664394326))))) (node (node (node (node (node (lf 548883) (lf 126458870415456) (lf 548883) (lf 548883)) (lf 62126769446957) (lf 68725987057749) (lf 3195211)) (node (lf 1543675923) (lf 11585104751532957909018) (lf 7449960491) (lf 10201653272)) (node (lf 1279072873654468620) (lf 5704851525) (lf 1769656) (lf 123155772080156)) (node (lf 127005875364007) (lf 62128917192721) (lf 3178765) (lf 109963645616186))) (node (node (lf 1237127) (lf 132503030800529) (lf 139103053652125) (lf 3490135)) (node (lf 29139004465157) (lf 139100906021037) (lf 68727060930637) (lf 13422362631)) (node (lf 12819112095) (lf 44535120437257) (lf 208915598770268) (lf 123156577386536)) (node (lf 32438613270563) (lf 1531274456545656852) (lf 3326231) (lf 123158187999296))) (node (node (lf 24740957888517) (lf 103366442524820) (lf 1585320401457348688) (lf 3424615)) (node (lf 100615985504407) (lf 69823350956091) (lf 69826572574827) (lf 16912539772)) (node (lf 11476967587) (lf 1925339) (lf 2089201) (lf 131952938975276)) (node (lf 11068262641749675245580) (lf 119311441764553) (lf 3244331) (lf 116561655005256))) (node (node (lf 1187857) (lf 12953526455) (lf 16040911047) (lf 3449251)) (node (lf 7969822190145161576596) (lf 9371810785588751483038) (lf 7584194641) (lf 123155503644696)) (node (lf 29140078338053) (lf 8707854109071898083468) (lf 3227907) (lf 139650057355316)) (node (lf 7449600047) (lf 6241869907) (lf 3522875) (lf 16107823216)))) (node (node (node (node (lf 872488965) (lf 131956831289446) (lf 872488965) (lf 872488965)) (lf 91882494582086001678942224) (lf 68725987057693) (lf 3342667)) (node (lf 82814444134824463330082835) (lf 104466222637226) (lf 16040943787) (lf 11275395112)) (node (lf 6936696433977169445004) (lf 14228750533) (lf 8389615675) (lf 139648446742556)) (node (lf 26940786647049) (lf 5839167571) (lf 3162383) (lf 117660227125306))) (node (node (lf 13745036271621) (lf 3557187603) (lf 69825498701915) (lf 3211615)) (node (lf 117108525703317) (lf 139101174472885) (lf 8389500973) (lf 1695879)) (node (lf 12819095703) (lf 119310502125765) (lf 2089087) (lf 139649252048936)) (node (lf 10994736881380318601250) (lf 118761551593620) (lf 3490073) (lf 139650862661696))) (node (node (lf 95118293082253) (lf 855785096552431766) (lf 193520556802128) (lf 3211631)) (node (lf 963857191877664902) (lf 69823216705567) (lf 69826438324327) (lf 92369177608216)) (node (lf 1400995) (lf 7315529805) (lf 17114734785) (lf 102266661453876)) (node (lf 130303739125925) (lf 119311441666201) (lf 3522861) (lf 131954818023496))) (node (node (lf 3288473609) (lf 106115288703145) (lf 843849) (lf 3391869)) (node (lf 1269787) (lf 175926223028272) (lf 1085498367919390896) (lf 139648178307096)) (node (lf 95119098552483) (lf 778319) (lf 3293443) (lf 13423263816)) (node (lf 16040452267) (lf 14967087323) (lf 3350935) (lf 17047347326)))) (node (node (node (node (lf 2483134469) (lf 139654083887216) (lf 2483134469) (lf 2483134469)) (lf 106114751783081) (lf 105180088500219139439820828) (lf 3277139)) (node (lf 29139004465171) (lf 104466155389082) (lf 68727060930667) (lf 12080701492)) (node (lf 2080595991) (lf 127008023060679) (lf 8255266875) (lf 102265856147496)) (node (lf 6789194545579406164104) (lf 5839151123) (lf 3293455) (lf 138550948364346))) (node (node (lf 40134926082057) (lf 29140480991253) (lf 69825364451415) (lf 3375457)) (node (lf 116558702772373) (lf 139100905971869) (lf 139104396091565) (lf 14362402902)) (node (lf 88521223381137) (lf 972891882211819656) (lf 14093884496544902529086) (lf 11543273516)) (node (lf 129204227498147) (lf 12618104422856248672326) (lf 3326235) (lf 14362001475))) (node (node (lf 385055) (lf 855785096552431766) (lf 15705358498) (lf 3457393)) (node (lf 153933305790484) (lf 106115691372703) (lf 132507192058031) (lf 102264782405656)) (node (lf 29140078338083) (lf 5167947789) (lf 16980517057) (lf 12080242740)) (node (lf 8707709976289488486540) (lf 119311307448473) (lf 3391797) (lf 14228774996))) (node (node (lf 9731940489) (lf 12416622745) (lf 6912811049) (lf 3539325)) (node (lf 10404369013426501148690) (lf 21475369008) (lf 1007699) (lf 12215091228)) (node (lf 94569275629730) (lf 1827023) (lf 3416479) (lf 14362787926)) (node (lf 1450033) (lf 1810525) (lf 3473729) (lf 131955623329876)))) (node (node (node (lf 73735) (lf 132503030833321) (lf 139103053766813) (lf 3539285)) (node (lf 46731190542357) (lf 103916399665325) (lf 68726792478765) (lf 12483354682)) (node (lf 6375596055) (lf 1646665) (lf 208915598884972) (lf 11274936360)) (node (lf 828759099802173576) (lf 1531274456545771588) (lf 3211543) (lf 12885549120))) (node (node (lf 110512261177481) (lf 1387137825643986964) (lf 8265145767599913156766) (lf 3514795)) (node (lf 47830433718291) (lf 9298023808193998979228) (lf 1080994218401956012) (lf 15436144742)) (node (lf 8265006124671624741008) (lf 1794253) (lf 17114718399) (lf 116559775957036)) (node (lf 1053937981860438178) (lf 119311441649815) (lf 3522845) (lf 16912449603))) (node (node (lf 1302663) (lf 101717107974297) (lf 7315431461) (lf 3424627)) (node (lf 119307280507029) (lf 140200551866543) (lf 1974385) (lf 10201194520)) (node (lf 24741763391493) (lf 15906513101) (lf 1144052859925168320) (lf 123157382692916)) (node (lf 4228259887) (lf 14564270233) (lf 3522869) (lf 15034081376))) (node (node (lf 11879456905) (lf 12416524441) (lf 7583899689) (lf 3441023)) (node (lf 1286173) (lf 581699) (lf 8523800679) (lf 109961632350236)) (node (lf 100617059377319) (lf 62128917192781) (lf 3178761) (lf 16912924796)) (node (lf 35737416605737) (lf 68725718605909) (lf 3227975) (lf 126458199326806))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131956428636256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 35737416572945) (lf 53332555767837) (lf 3244363)) (node (lf 1812111379) (lf 11585104751532957843482) (lf 13355992209000642732074) (lf 10469212167)) (node (lf 1279072873654419468) (lf 5704884293) (lf 8523849851) (lf 126454307012636)) (node (lf 6715398561535624495238) (lf 101553901283135817486237712) (lf 3195149) (lf 12482895930))) (node (node (lf 1368199) (lf 8855301943827497320592) (lf 9298167940976811278492) (lf 3539287)) (node (lf 46732801187861) (lf 139100906021021) (lf 68727060930605) (lf 13422878792)) (node (lf 10671579287) (lf 4899512329) (lf 16980484285) (lf 126455112319016)) (node (lf 58826892337187) (lf 121510599237781) (lf 3375385) (lf 126456722931776))) (node (node (lf 9887797112474236461060) (lf 101167217803412) (lf 193520556818524) (lf 3359083)) (node (lf 118209782161559) (lf 69823350956079) (lf 62129856929839) (lf 17046683655)) (node (lf 1351843) (lf 128657491869900) (lf 2089185) (lf 138550008840236)) (node (lf 11068532859376786292772) (lf 14564384981) (lf 3309867) (lf 117661166649416))) (node (node (lf 1140957193) (lf 101717107875993) (lf 16040911015) (lf 3187075)) (node (lf 7969822186296669536392) (lf 9371810785588483047582) (lf 7583965233) (lf 126454038577176)) (node (lf 3557138469) (lf 1695823) (lf 3252619) (lf 12483739706)) (node (lf 12819243183) (lf 6241869851) (lf 3244351) (lf 16912449615)))) (node (node (node (node (lf 1409359877) (lf 138553901154406) (lf 1409359877) (lf 1409359877)) (lf 97318524526761) (lf 68725718556749) (lf 3178833)) (node (lf 1220629) (lf 104466222637210) (lf 1925291) (lf 11543085063)) (node (lf 8117414157133615939732) (lf 1630279) (lf 8523833451) (lf 94569274638376)) (node (lf 3288670217) (lf 6107603027) (lf 3211535) (lf 123157785346106))) (node (node (lf 40133852209157) (lf 3959840803) (lf 69825498701911) (lf 3277151)) (node (lf 117110136316053) (lf 106115557073053) (lf 68726792233005) (lf 14227767303)) (node (lf 14966579351) (lf 972891882211819716) (lf 69826975096895) (lf 98967589650476)) (node (lf 96218878664867) (lf 120960574849172) (lf 3522841) (lf 13422362691))) (node (node (lf 112711552966797) (lf 104465954168998) (lf 1925351) (lf 3285391)) (node (lf 1253401) (lf 11732696719070832476190) (lf 69826438324271) (lf 94568200896536)) (node (lf 1351717) (lf 5436448781) (lf 2072817) (lf 105565196386356)) (node (lf 130303739125901) (lf 14564384921) (lf 3178801) (lf 138551887888456))) (node (node (lf 5435957257) (lf 12953526453) (lf 843817) (lf 3416479)) (node (lf 17044376608787) (lf 21475369022) (lf 1007735) (lf 92369446043676)) (node (lf 99517145063587) (lf 909391) (lf 3318163) (lf 1491023)) (node (lf 12819226791) (lf 14832853147) (lf 3375425) (lf 117661971955796)))) (node (node (node (node (lf 4630618117) (lf 139654889193596) (lf 4630618117) (lf 4630618117)) (lf 132503030849705) (lf 105181121517887267174711324) (lf 3391829)) (node (lf 46732801122323) (lf 106115557187765) (lf 62129722712109) (lf 1490951)) (node (lf 4228112411) (lf 963883583378350214) (lf 8255135803) (lf 105564391079976)) (node (lf 828759099802173604) (lf 102157552558725185994768402) (lf 3326223) (lf 139650460008506))) (node (node (lf 79791760605864921497911300) (lf 169328347856932) (lf 69825364418591) (lf 3408225)) (node (lf 116560313385109) (lf 139100905906333) (lf 132507057627309) (lf 15033171975)) (node (lf 106113677893785) (lf 972891882211803272) (lf 14093884496544902398014) (lf 109962706092076)) (node (lf 129205167038635) (lf 12618104422856248672278) (lf 3391773) (lf 15033172035))) (node (node (lf 9961593105864873607174) (lf 104465886920854) (lf 892997) (lf 3482023)) (node (lf 1261021641035644936) (lf 105015911309487) (lf 140203773452463) (lf 105563317338136)) (node (lf 3020202019) (lf 7315628109) (lf 1974497) (lf 13893009460)) (node (lf 8707709974640019669132) (lf 14564368537) (lf 3424565) (lf 14362001487))) (node (node (lf 10805715085) (lf 106115288604825) (lf 925769) (lf 3359103)) (node (lf 102815008792731) (lf 12953575585) (lf 1007667) (lf 102265050841116)) (node (lf 1368103) (lf 1958095) (lf 3449251) (lf 15033876576)) (node (lf 35737416622125) (lf 53332555817045) (lf 3506497) (lf 138552693194836)))) (node (node (node (lf 188423) (lf 106114751766673) (lf 139103053717709) (lf 3359063)) (node (lf 29138736029701) (lf 103916399665309) (lf 8389533805) (lf 12885426183)) (node (lf 6375858207) (lf 44535120453701) (lf 208915598884956) (lf 13892911144)) (node (lf 828759099802157192) (lf 1531274456545771540) (lf 3227927) (lf 13893107776))) (node (node (lf 110512261243017) (lf 169328347742228) (lf 9371954918371161129118) (lf 3539297)) (node (lf 47830836387863) (lf 1564735) (lf 1135037413930401964) (lf 16107044871)) (node (lf 1335331) (lf 1925325) (lf 17114587327) (lf 117659287601196)) (node (lf 1417261) (lf 122060287959238) (lf 3522847) (lf 17046683715))) (node (node (lf 1433735) (lf 12416639157) (lf 195720318058532) (lf 3506547)) (node (lf 119307280507017) (lf 140200551866527) (lf 62129856946257) (lf 13892780056)) (node (lf 3020234789) (lf 14832738501) (lf 3162371) (lf 126455917625396)) (node (lf 7449485359) (lf 8265118743802991411352) (lf 3359035) (lf 15435874383))) (node (node (lf 14026940553) (lf 7084382990303170461848) (lf 1925227) (lf 3506559)) (node (lf 51129237069845) (lf 680003) (lf 8523800663) (lf 10469629980)) (node (lf 127005875314855) (lf 53331750395921) (lf 3211529) (lf 17047142526)) (node (lf 26941055115281) (lf 51133398294557) (lf 3342663) (lf 131955757547606))))) (node (node (node (node (node (lf 1335431) (lf 138553498501216) (lf 1335431) (lf 1335431)) (lf 62126769446953) (lf 68725987057741) (lf 3260747)) (node (lf 3422724115) (lf 11585104749883086422042) (lf 1941739) (lf 10470088732)) (node (lf 121506572230805) (lf 117111747322053) (lf 8389615723) (lf 131951865233436)) (node (lf 8486285992611741450374) (lf 132505178579145) (lf 3244301) (lf 13893058618))) (node (node (lf 1630343) (lf 3959857203) (lf 1826911) (lf 3359067)) (node (lf 46732801122309) (lf 106115557138605) (lf 62129722466349) (lf 1695751)) (node (lf 12819095707) (lf 5436416009) (lf 16980353213) (lf 131952670539816)) (node (lf 58827831877675) (lf 120960776315076) (lf 3408153) (lf 131954281152576))) (node (node (lf 9887797121270329483268) (lf 103366241058964) (lf 1585320401457348688) (lf 3391851)) (node (lf 118209782210711) (lf 69823350956063) (lf 69826572574823) (lf 17046757502)) (node (lf 11476983971) (lf 5436448837) (lf 2089153) (lf 139649520484396)) (node (lf 11068532857727317475340) (lf 15101272279) (lf 3391789) (lf 123158724870216))) (node (node (lf 3288473613) (lf 12416639145) (lf 130857387475110) (lf 3219847)) (node (lf 7969822190145161576584) (lf 1581121) (lf 13577312605488510795824) (lf 131951596797976)) (node (lf 3557072901) (lf 663631) (lf 3260675) (lf 12886392896)) (node (lf 16040468655) (lf 6376087579) (lf 3277119) (lf 16913129596)))) (node (node (node (node (lf 2483101701) (lf 139653412798566) (lf 2483101701) (lf 2483101701)) (lf 106114751783085) (lf 51132995575837) (lf 3211601)) (node (lf 29138736029715) (lf 855787295844155546) (lf 1941613) (lf 11543830572)) (node (lf 8117414155484147122316) (lf 56630687899719) (lf 8523833435) (lf 98967321215016)) (node (lf 10920688686960707141640) (lf 5704933395) (lf 3244303) (lf 126456320278586))) (node (node (lf 22541666230281) (lf 3959840787) (lf 53332690001951) (lf 3318163)) (node (lf 117110136348821) (lf 103915996946589) (lf 132507057873069) (lf 14228185172)) (node (lf 106113677910173) (lf 936859236700815496) (lf 69826438225983) (lf 12215222316)) (node (lf 102816082665643) (lf 1761367) (lf 3195163) (lf 1695811))) (node (node (lf 112160656195725) (lf 104465954168982) (lf 1892515) (lf 3309935)) (node (lf 1261021641035644936) (lf 106115691405495) (lf 69826438291503) (lf 98966247473176)) (node (lf 24741763391523) (lf 6241755205) (lf 2072801) (lf 12080144436)) (node (lf 6936768500368374268044) (lf 15101272277) (lf 3309873) (lf 139651399532616))) (node (node (lf 5436219409) (lf 101716973658265) (lf 7584145481) (lf 3441021)) (node (lf 50031738724379) (lf 175926223028272) (lf 974931) (lf 94568469331996)) (node (lf 99517413499043) (lf 1712335) (lf 3326211) (lf 1695926)) (node (lf 16040452263) (lf 14967070875) (lf 3408193) (lf 123159530176596)))) (node (node (node (lf 4630814725) (lf 106114751766697) (lf 139103053766869) (lf 3424597)) (node (lf 15944596496389) (lf 106115557187757) (lf 8389501035) (lf 1491079)) (node (lf 6375596059) (lf 1035941177416278150) (lf 2072701) (lf 11274838056)) (node (lf 792726454291169416) (lf 1744981) (lf 3457297) (lf 12885450816))) (node (node (lf 92919001391241) (lf 169328347856916) (lf 105785658223678075989245982) (lf 3440993)) (node (lf 116560313417877) (lf 9298023808194401697964) (lf 139104127393965) (lf 15033491552)) (node (lf 106113677893777) (lf 12175328519692063703106) (lf 14093884496544365527102) (lf 11543371820)) (node (lf 129205167055019) (lf 12618104419007622332438) (lf 3440925) (lf 15435874371))) (node (node (lf 1187975) (lf 106115288719541) (lf 892965) (lf 3359091)) (node (lf 153933305790472) (lf 105015911309471) (lf 8855513644349823500462) (lf 10201096216)) (node (lf 3557072931) (lf 7315496973) (lf 1974465) (lf 116560312827956)) (node (lf 8707709976289488437388) (lf 15101272265) (lf 3473717) (lf 14362992726))) (node (node (lf 11879456909) (lf 12953526441) (lf 925737) (lf 3383707)) (node (lf 120409073885339) (lf 7121298999747529801888) (lf 679987) (lf 105563585773596)) (node (lf 100616656707747) (lf 1712209) (lf 3514795) (lf 15436529766)) (node (lf 35737416622121) (lf 68725987057755) (lf 3522881) (lf 139652204838996)))) (node (node (node (lf 581639) (lf 132503030833297) (lf 121510330736797) (lf 3408215)) (node (lf 46730922074117) (lf 139100906021045) (lf 7584194637) (lf 12886007872)) (node (lf 10551960982613777399830) (lf 40136939708425) (lf 1711436586065690716) (lf 116559507521576)) (node (lf 1400875) (lf 1531270608053633044) (lf 3277079) (lf 116561118134336))) (node (node (lf 900803498022609030) (lf 103916265447573) (lf 1843297) (lf 3424613)) (node (lf 10256524826167014998022) (lf 35738356244527) (lf 1957999) (lf 16107233392)) (node (lf 2885984291) (lf 1794255) (lf 140203706269886) (lf 123156845821996)) (node (lf 26941055082509) (lf 122060287959190) (lf 3309861) (lf 13422420040))) (node (node (lf 1695919) (lf 106115288719529) (lf 1892455) (lf 3539315)) (node (lf 119307280490633) (lf 140200551833775) (lf 7584210993) (lf 116558433779736)) (node (lf 29139809902597) (lf 15906480325) (lf 3187075) (lf 131953475846196)) (node (lf 4228243499) (lf 1794139) (lf 3391803) (lf 15436734566))) (node (node (lf 11879587985) (lf 1531963) (lf 7449976939) (lf 3539327)) (node (lf 1279038238836817932) (lf 1613893) (lf 7986798679) (lf 116558702215196)) (node (lf 100617059360931) (lf 62128917192777) (lf 3227913) (lf 105565599039546)) (node (lf 62125695672361) (lf 68725718605853) (lf 3424585) (lf 138552827412566))))))
set_option maxRecDepth 524288 in
private def p2287668 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14862ea85d90cc618ec337861908ab0e741d184f308aa14824f0c2a113bf06d414549dd87160e724edc37506e2119a4ecc6bb001126f628289bc93af0af405c825293ab0b4c168806093a7009401384669197088446549d191ba0932170c2df05c20182073c0c501cd020601b8080939f0b844e249cd8a3a13cc1cd49cb804600224e4c4ed0a39271e126817b00c22716061824e938705f412849c1937a08da4dfc69b00c126f62ea89410a3926ee05c8427077d26e60b581b1039d00ee01d819a936f19bc28c49b58a0a14d2467c04b026604422aec6650aba00122bfc6610afd0cd61ed803d0669188622285758aea1882335c25f119d16862d0866a936708dc4d8c861073926be2fb82ec935b142c4d5c40b0a39182e305833690c702842d545d38142100c06c88630ba526a612e824e934f035c4d2c83905e516ae2d580d8934703442d5c5ab0c76176411b48d584a2093c0f688d49343266c4cfc9350a39267631b844a9337100c1ce499989e60e7230ac2af0481174e2e98615132f08e44cac4f70739264e2908991926a0e7210ec177112d083e10e820f00c1236646c85aa8b5b127428d45a98cc616a22bcc5790b59263e2f782ec8b1b163402a486590ca03624c6c0ad0485262e0578242931301340ea498782fa09322e0c6630b81261604d89689307223c22549818a9e20224bfc37f089518163028336917322e44b9497d90c618524bdc267049d25e61e6850292ef10144b94975840e0bca4b9c303074525c610182f292df0314127496d857a09324b5c38b100125a601980d892cf0994127496581420e7a4b1c1770499181e3148569866e15a43034961809a075a4afc63b0b552576128824d01720af44adc0d312b30ba441cc8390b51255e113885692ab0314128488189ea13c444049539126146a4a8c0a10479187633b861c929f0b3c146494d80aa0b342c8864d0bcd19d633a86770ba1085610a80608c03113c004455f8abe180419b494b898e10b429b49498cce15824a3c28d07de14fa4a2c5050a35250e113823b109a146a4a0c6630cdd24fe03582f0927b04a41f7843c92770e2c1da4539814208dc27b839e8a6f14e427685369273144414041ef89e213d429a41e783de079c0cd493790820bba49ac66f0c2f198c30b493383620a2a498c4f50a3924be2dc8061125b03d416b828c8b7306bc2dc492b891e14a2494c603066d249e14d828c8b730b5414545778aee16e2492c2b30485248e113823a85b70b6c16e8060924303d4148491f83620a4247fc0ab11fd24762168534841b08340304919923208f248dc17b05aa092a48cc82f0b6d245e2558522922b070c0e484810355244e1eb882292230af4177490f857a093a486c8790cd106760cd81410339242e201844a92130b3c127490790c20e7a482c1b103a1240e152828c92030b6412748ff88420ea247ec451068923ee430823a91f30ac447bc16f048d22c60b788b08b6b19b42da48f5916608f2479c21b033923c60b888b091df08f42b9c5730ba523b618983c08ae715cc44148eb8a0a23a6255851a91cf1044472c50b0a39238e279851c91c318d422448df87a2140a46ec1770011013e0e781d106c2013a46dc0250011233e0bd88ce91b318ec33848d783ca2356091806091a70024468c17704a1233e168824a919b084c0bd819a8b7715e42dd45c98caa1722465c21300c123260b68240918f200c23488048b4315cc31a844a8adb09bc19943598ada1682199c3db0a050cc6199833106b20c2a462c405117115d62ba86369187102c08248c187b622fe13c8502917b166c2d7c6670b5d171e33685c68d7f1afc00448bb8d3e209245cc44b110b221430a48b787e60ea245ac693001122ce41585ee8d1f1a3c00448b185620902422c8450b6922be35787d300c122b634f800891571a6c004463f8aea185c1d1445d8aea18fc22e48a98e9a15443b048a78fde15143fb488191020baa452c8790c65228e1ae83089143002444fc145048122760a080089137015419b858d0cce180a44cc3430849225e12682510256032a44ac5f705e5224e42082f291231114447c5f50c7318ec31c488d84e6222e1ea850291131114443c66b110b19b431a48838bde0bca440c8690a6521fe178886990d219d2321c6630c8521f6202844490f7149c12148798cee19d243bc6430cc619ea43ac14b001121ce09280c890e310b4222486f82fa0934233844d03e21362436c67b10d7198c31048698cee17b2433c5790bb521962e988638cda169a32bc4f90a3a195c33b866890c3212c2ec485f8822147242ec65709f1216e02a80350b1619942bd4595815e091a2b8c0550ae2165242cc40b0889215e0ac823490ab059411a4853844e21460b08234909f0f343e2484d905e19ba425c5770c3121261138236908f210417648458cda17ba421c2ed0a3a21062f7883f8cda19aa41ec16f0011190633b86409077051422948398cc617c22b2c00500aa1584333858c8ac700142b28562906f089c11a45f78af217da41ac5ef106719b430a4831800a0cdc2b186610c0920be2ba85d4905b142c28d456f800a15c42b7482b8cda174a414c0550416162c33285cc904f05c4120482582da0022411c2710a0520863c18789103f0c0c1cd481d8286002240dc37b0812112a40cc3f90852111240bc20305d5) (q (ReplayFast.packedGroup 6 0xb0c568ca9d10d321a41764acd9022155c3d4881101422b32567c38508912b362a18a57102922e61bf88b895970f5c2814ac98e8a05bc32e4ac782821972562c0b9057a26a2561c20715552b0622484e10a6d2aee05c80d2942f0e341fa839c85970b2c29a41ed83da1e243b88a1715761d5a55fc8b304692af616182ec957715442a6879f0fe62aa610382f3144b17bc4158852942f1e2412e85510a9e15042a6879f0fde1fdc3f982c3040e0bc42f68879153a1fb453a8a1683db07b45548a249573098c1284ab781720942558c80315621fea1ddc3bb04a12ad605c825495671e741a24ab187162a3a557c4790f8d035600e801b01a92ab623a8782955715cc4244aa9814215442a0854d08ee204c3c887a714af0b0c52b40c7818e0f0250cca1901a52a9e2f688790a6d2a960ac88ee95470b14163856a954311b43ae4a9f870a157c3064a9d8a220b0c48e4a9b8eaa0d1254cc24d04a204ac0654a358ede0d12512c1ed0aa2153c2a0854d08ee1e443bc87a70ebe204c402825d0a220b0c51a87fd123a19fc2fb8a24946b1e9c40982c3146a1f2c3af8a9784ba29d251ac75f146a0acc17687070be216a44c24a358ebe0974121808d12d2257c2fa8a25946a289254ac0d3076a2a4e30e85a4952311ec3c1443d830222aa063c0c7087a0ef2547c09b080a0e72546c51112392a2e12e8502951314445394a7f84ba09020f6c6d314fe07b2543c53110da0eca542c4790db12a0e1fa84010c152a0628882c305d621a45394a7f8aa215042a686d50dd61b9c161820705d617bc41589e9106d07b60f686ce94fb0e0453bc37914d507b6368825d0da615442a785410daa1b8c3758511058629dc37084fd085a14d433e8613127602e4127825103da29f422f81870282090412282b3016529f636886e50302196a53dc4c90ad529e60ae86cc9307260c1774a7784ba153453a86d908f61b9a48ec4fd123929d61e4850294e713ec263853294e311e43e64a6f8552090a50dc47b1436140a536c47b0f9929ae2158431113529a601780d894cf11b440141fd83fa01040e44a658a9a2012531c38f073929862a88a5f8a821eaa52ec4010895296e23b86e694b3028452bca49109129562a6874294a72874528c5ef1056215a527c0a1046d29362a68706949708dc524c82b131d291e4068a45889e1972521c65d148305bc1204a3f900e28f62aa8a3b88ee204251cc6e5089e196a51bc47b0db128d63af88b10d7d28ce23b8804946311dc4094a2f86f6226a516c4790f9528ae23d8a298a9a1d7a513c47b0e85289650e87431447081c1784a21862e287e2278626943b07ec1754a1b87921f3250cc9bb0889285e23d87c2942b11ec4084a138aa2153c3d14a118aa21cc24cec5a91339283e3d3826d0ebd28362028870941720e406c4a0988960dfc37349c5881604024a1c71b0e2e1592494c1f90926226a357c5710c611aae0b5817704a2093406182d500c200dc10c8192841f0b3c14b826105ee271410746a5845208ac2b14687885610b42b4839510b919de24e87268cdb0fb4148466782c21bb2332c1b10ca9198e2b184a90c09198628589428cbf1adc004465d8d86002232dc6830011196634b80088cab1abc00446538d660022326c6870011192636380088c8f1a2c00446458d4a002231dc6ab068918be00c80088c4f009c00446238d42002218cc37106310c561b88314862f0dc418b45eb8d560022188c36905f60c422d9c5eb0b65168e2f585a28b1317ac2c445818bd6160219bc62f066d01563178054800b18bc00245678c9a159a2cec6610b3917ee33085fa8bf3199c49445618cce15822c2c6670b09162e332858a823f17e408f45cb8bf2172a2ccc6630b3117fe33185fe8b2f19b42cb458f8cda163a2efc66d0bbd184e31d862280e3195403846098caa194a242c67709090fa633b83e8811719dc04544f98cba13e22dec65f09f1166632d84f88b2f196427c44858c8a12122c9c6490909163e323848487d3189c1f443958c260e5219bc609066d047e2de811e8117166404540718b2e01c202ac59300a9162e2c580548ad7163c02a40058ad600122b3c567000921be12c886e8c070db4301485b8036216a503c3c911d9233612f88cc817f007405f439585fa0e521c2c367070913461b684d0886f0dac21b4035803600d2188c01f0621030600e80c092930b6429f403f804200fa1c4c36f0711032e01180ca8193008c0644187804a061a26bc37509ad06160128184887b0dcc21e44d986ea136221dc373087524f61b9893c90e7008c43945918b2201522cdc0051292166a4e0c41113812816201851c940708ac114815f0ac5280605088488ac3158400248d791ca03ac33982830bc717e42f144b986760d0c25c45dd8cee177203fc07f11ad27fe0b08714843f02d40884211843e084403049fd909227ee2e8885d8cee21724fcc69f0c9705140044603866e134430186670c9527de21383bc93eb031c1274995932a08da4f9c84d047927c6011802504a9271e13289c693df264428e49ed8d3e27424f5c0610046009412549bf8f0e26fa4a0c6730bb717e42ed88508bab25042ea49e982c21b2a4f3c181001124be150892e93cb10d4219889a863b110c18e83b2938302944e049e38a0a14722c8c64d0b2125064a088e48c331e343ca842d0f15) (ReplayFast.packedGroup 6 0x9cc1994bcd84d209425e5c42d085e25325e4c49d12892f1e056824497830a9c12b4bbf83020952578c37f089104b61e0812d077913962728af10e26099c3b24af18a9a249623b8790825b04b406444e189c228bc28685329223223c22448ab82ee22aa2fdc58b0b060112272c5410f2a15343c885510efe153c3c68503122224942fd82c708622ab422484e5178217b41784aad8c6618f443c85f70a6e137e26f82f0924b140c2a7854d0a821e444928bc30c3124962a7878d0a9a1e441bd84490a0615343c889250f120f4455649258c6a20cc281854f0a9a1e443c68bc30f160e2c578834f0f0602341ed86d3151e028437a89250e952446281854f0aa21dfc2a685410f2a1e443c6842b122211243198bbf0f162f0e1e48aac977f0e4427e842b0a1e187443c83b5123a02e415e824f0ec92446215837f17821e0c31983d115fe1e222fdc5030a9e15443bf854d0a821e543c8878d17861e0c1e483d10f1618643c484fd0bf6131c5df850d16e219fc33e85f70c2618e449d844901721d942728911049d2efe34c87810f0a17e45df84490c7a17dc5dd858d178b08241794bbf8d321e043c28bc1145e17b45dd45fb8f060f443c483c90f160e2c34c87810f0a2f1430285fb06222efc312861d0bee18cc5dd8a2f08912f1627e850d09862dc4543867f0cfa0c442fb86390bf62eec22483830ad52f0e2a684750f212e561788b9509cd2bc6200830115e22216442839a97830dfc3c183c90f1613f41e8878907b61b4c1bd83830d321e043c2861d10f22efc49d80bd17820c44263894b16e20b145dac50d17692f062fe85fb0ae22a8c2648536977f0f241e8878b0f1213f45dec38b07652eee16281f905e12ee60a68a7e976f131c53985370a1a29aa5dac50f11352ece20b83a8945f0e0c5174bb189ee08da5d7c88f05e12eb605282f3175722cc11b4ba990660e725d3c38b073a0ecc419861e974b20ac5274ba38142059411e4ba189620d124bec39d12fa034a410c38b072e20825cfc25904392e760a48b9b8a0606540cc83d100f600fa5ccc25d10f5228e45183a8972f1d94285877a8b3316643374b958c1217ca4c8c09b082226444734b939082146a5c8cb590e612e3e1e283bc971b09c45c24a0b813a23bc179800f1415088e0f48222970302745c080d90b4e20ac41982391717005c4b24b8982ce08e25c0c00f00222e025c3c9330cb9088e0a381ba842b088c10a4b8582e20a6c1204b83905620cc29c4b81920e08e25bfc101020a045402385850b1928664af863914312df618483a68acb096c128439387220e4c41840bb817a02ec2b248939126148a5bdc61b10ce293a5bcc5a90c6d2dde24e852296eb0abc53f8b7382de19525b8c4fd085a14c25b7c49d02c2146c4268234969f12745a74b6d84ba035c06c80b9011a09445b08175029a063a5b5c3a3142e0c0444d4b698baa28025b3cb1f0e7e29fc5b2c16f0cbd2d8e1408283090203c42d9860a871b0e341fd8b490a392d6e1c584030a3219bc33886170c720e745ad80a10ec518fe201863f0a312d8612e824496b30abc5ac4b5d91ce221c5ae4b5f8706242a5aec37f12152d4e2018b5296b7100c4384b5994fe2d5e0b788ac96ab29fc0b786be9087100c4214b538a16081c5a8c8930a392d3e285820712a52d3607783e88c7f18fc3374b4b907e14725a4c66f0c2e0e6a591c7d916452d1e3e383130ff12d160fd895296732c8459c48e98a1623a25a1c11b08892d060a781c2967f08b42cb4b3d82c208f259dc1fb05e52ce659a889b166f0b1c1764b3583ee2cce16282ea966311fc4a241d188fe226a0d6c1ad03a12cbe06080d6965b125c28d4b2b907e20b2594c4cd0a652c9e36287bd11352c9635e87b911352c8e35a87b511352c8610282f2963f1c0c157873e8c0f20fc2d644138c0e104a58ec36706d6110a577c2fd05f20e6a089c11902260a2206ac0d515de226a58dc7370d1a1ccc44d451384061c3224fc03101b1124627985130a2a0d3c3054363809a0d8a22dc49f0922116c305856f071e02441cf4b198fce0d1258bc4270a692c561618a2296271f4c1a24b1182c22542259c4b3096e1f8c1a24b0f8172093a586c6a50c09095e12b8240961708a41158b0982be2c1e2b18aa2960b03ec0594b0382820932580c2c314392bfe1fa844495fb17dc55e4afb803a006c06b4af986920d1c1d14af785620acc3774af58c1615bc116885c95e70d9c1b5844895e30dec2008442869f0e741a7839e95df0bf417c839e95db0b041764aeb8236034a1f4c38d07ea10ac1f4459b8b360302574c36d06d614c2573c2fd10b90b2e288843105952b9628882c9099214ca4c2c38f10b907b60f68729130a1c42571c71d06892b862cc867a95bf028452b4985930a2b5e2a68726930b1c4c4c2870f0e3e097438985510a9e150438a87230e562b5c56d8add88ea1c6256dca750e412b66234872495af09741c58a9d085a13f433e86130c720ed422280b9080a094437682b314fe050432349858e3e1b2c0508551130a1c52566c2c3151126162a08a570e5507b60f6877b0fea1ba43c9847710222b343b085570f52097456b87cd0066150c40a82c305da17c42d485c112d2261406b808d0e1202e4122824304a2053415781750e8a07ec0c74ad78aaa140c40385430792205456ac7ff15a7))) (q (q (ReplayFast.packedGroup 6 0x26c61fb84070bf1190e11b86430a39267624e8892924b100c22248a58a6a2294222490d878a04b2483c091013e158205fc0bf0ec922de13d83328c2b05c430a48ab84f6140a43bc3f710cb142428e47918946148a3c2c51d0a360d541fb86048f0720cc1cd43eb87d6110a3c0c42f0852226a37ac08d029a2d8234dc0990d33219411e4643811a22da30cc23d046a17fe04e86a489cb16342b585610d4a023c11b443d933a0362194c4a50a450c46201818f8142063c339866f10ce185c4ca418f814224c428e8a4f09e626c205fc0bf0f1a0c443c183d7031d0c9e483823c86230c4438988ab0d350c4605f878d0aaa11ec3c8430d879e140a0c7c555121a1e4205fcbe9031e1dfc1318beb017e1b4c188808d061a1e24050809b0e9629bc37a430d831e1dfc2ab879117c61c4c5ef8a90831f2fac1938175087e0c341d780bf0da613943c986990f021e1449283f307ee100c1888789011a2f6c3c885430f2a186428284fd031e1c4c133817d11be1e3c3c1830f065210f42658b7110ee118221ec5f9087a17c41768457858a0b1c44d443d89fa21ac32183b9017a1184267858c86530e0401884490c6e17fc19482ff0759063e1868bdb0f22150c3ca84fd087e0ebc30c8beb09ca1e4c49283f7064e05d434c87810f0a2f74224843d167217b42f785f110f220fc2e089b5128a0b14163889b040a01b422b818e887b13943c9850517c22514334887916e2132c21e4be189ca125c3c94bdd8a0a18cc31e863510f217dc41f8bdd16e12f6e492832709ca1e4c201878917b611c421e4bdb8e26099c0be88df0f1e11bc3c14925817e1b4c272879317d60c3434c87810f0a2f6c3c88be10a3a148c27684f30a122fb4319863d0c3a17dc17982091252249405e83b497db13943c98be10a462f6c3c884e389c6112a5f0cbdb0f2219cc33885f70c720bcc1048be097d713943c9840717b61e44251837b0b421394291879297d30c34272879307ee14242148bd886230c445f1871297cb124c5f24be783f224a444d8be58a0e146a492c2ed124a0bca5f1c8ab064d2f865ed8791061a1a643c282ed05e61114492c1f917950c4618887950a8624925efc26311bd2f5626484c311350c462728793061a1414188877f0aae1e4405f86d30d321e043c28bd51791280e11e8a03046d2f5621684fd0cd219cc33888790af218e429880d30892132426180bd145d26861c5882188062682188c30d085a13f427287930a0a14ac21f83af017e1b4c34c87810f0a0b9c2ad8be117b6036420180330f121e0c1e88a8b0e962cf42e8882f10f20c442f885310f1e132c59c4327887e0c341d784e50f261a643c087850d361c4c193826304ba14043bf874b10421e442a18bdb0f2a18641f9840707ee100c28284fd0f122f5459e85d1105e21e42f8866f17bd2f8628285a50b4e16a443c883f0be22f7e2988bdd928a11fc59c482190420c9a5edc43f061a0ebc27287930a861e5430c850517b3222428e49d78bee15e417689d701ad2f4e433823496ef0bb441c80d69617221c28e478b8052066a34dc267064d10f621e878e864f02fc18683af0d36225a186cbd30f0613943c98b770f22150c3ca85050aae1dfc05f86d30aaa1e343c586990f0a0c341e287890806210c28e82c70ce619c42fb85790c720bcc225806f154616741938a7781b2035c04880c0861b140c5e9878316ee1e442ab877f017e1b4c2aa84e50f26150c3ca878b0d321e043c2826704ba1404389874b00660c342d580d90b4e16a441585f1047a0bb45908b0a861b1e343ca850517b61e2401987870d321e043c2808d01320ea41d586f507e60d7420c82ff0a3a031c1a286730cde19c4186847d0bee17fc31c8329166a2c8453b844497a713943c98b770f22150c3ca85050aae1dfc05f86d30aaa1e343c586990f021e141e48a8b0a061d2c133871317b61e245ec808d013a0ea41f9851d0ce605842fb886717a608d417686a515452f6628286990f021e145ec840707ee058411e882f0be219bc59c849712892f6e20180a117b314745ebca190ce12f0e1318ba9878a140a5becba90c692dde3c58b770efe098c5e1850296ef13943c9849d16ee1e345be83c9078a1e0c3c4837f0806242c443852296fb13943c9849d0a062a2c133874b0e26081c0b082f312a617bc27a882b04692dde1e3890d8a06208613384770e2515d64868944817f09a405f83d90a0502fe27287930f1a15d41ea878908060f343c583db0f062df42a18791017e19bc5bb40bf88062082041c083017d208630b882096fb1e2c1c5878d08061e5430c850509fa1474334866f0ce2187430b831d8c720c741cd457584d2140a1f5c57507650cee19d83eb16f92f5604683a897a7081459088ef0bde02345e8c83f158b0ea41f9851c8bfb146c28e857107ee0d5424b860a86232b143a5878d09ca1e4c3ca850510f21e2c30c891d16e22f4427287930a0a21e448e8b7103c60af427e861d0636117c34c87810f0a0ed41d980b902320c4412785fd10ba099c13182690ae208a411587130efe1b4c1028a0b0add2f460f184e50f26141434c87810f0a13dc1c8850304ce098c389877f058e21442ec882f0c7217c4337844508922c8428d834903a12b163c684e50f261e5428288790c3a2a2c1e483d10f1618643c4838b123a13f456283b4979f) (ReplayFast.packedGroup 6 0x2472664c1b105420a420e7c8fd03620a840a281ce91fb247c47e4cc788d21fea5d0c7a70f3211bc3d24ad9896e2e8247ec04d11f916560b7859491331c6444c872493131d7c539875c86130c24236847710150c2656c8726820f06c415088a306120e9c0838290861306c4150830906be05144c44cc588ee28b2661c307083e0e9a660c09911dd32fe1e683db062932f62a28746997713b428d4cb98d8a151435a4cb78f5615143d14cb58efa32ce2a2877492631b8c2a286ea913311bc393441d905620fc4988236867b0cf444c4417882e107451a4cb181461a9248fc2a101ee247a657c0a1073932b60488a62993332641204b6988062da2655c26d048106e60dc8a349953058c3524ca7905e19bc4754ca58a6a078c2984ca398061dca650c4790ed506e614581b90cb1327e4198996993b052c32c4c99828a196264bc0f705191226244828a927b16442cf80c090eb0f045c78023127a21d41494789992e058406687b10fa21ab427a850b0a0e142411a87890bb220bc2bb85f10cde0bcc59081f703f61cec64c889b193712a4203852299330af408a8c990816225c0804c9782c20af43d887d10d5a17fc2f782f3164207dc0fd873b193620bc33788650a361474254840b07ee1bfc44d82c1192e1e2264dc161057a033411e8837112e1e2464cc6ff192f0a84332c665051532562828865128a147425483f7113517fe415883f047a08d42ff8c6699270bb42f685ef10f220ac29984f10469324612e8c610c0131360548c4c991f057c0a88562991b01e40cb4b19896a12bc58c4c8b84ce1ca2644c405014a0e2c4d94c8782ca1d1a077c50b01dd1a1e573868689c30d9c270497d813625f25cfc007173d1aae00386aa9807100c28288898a3a10b4444468786d61a1a5f3c20917cd2dae6018b6a97df2bcc5f74b9d828a2e7258bc4ef162d29f61b58a7c97970dac5e54bd586da2f52517c367145d1e061b587808177007405d49e586d62792543c4fd150d29ae1b58a6a824b097c0924b8785422e1a1c9c2fd07252c9e3f48b26964b1f845924bf7831207b2355c2650d55250e344894291ab318446a4b5584ce2fda10ec0070439258625a8960969b0abc5aa438d8a120e3228ac51516993216133850283e3099c0f843e98a1e0fa2607cc21181d320e0578654990302a432d44b3896212ca63fc73906891e1e3c383448633009c18c4317804e0c5a0a3c147030d25f6208897c98fb11bc3a84c7b8efa099c63d8a75100131ee13380cd0d8e0ebc10e864898f323243244c7793be114a63ac023004e0f02359c6b3043a194a466c17d15310c56013831480b31aec10e89d8807f016401f88cc98e70b3c126417b82f60b54126433b971e0cec063451f8a3e19e2274c17d08ce13a40ca4c71867a0c22637cc61001131b60b689d897ef2fdc2814c6b8702112a634c3810891319e432878498cb258c32d412b84a204ac1264c59853a316227cc3b70c2613e24c9c38b0822026c4c94c63919219722d0c37f0b412736419883f1399316662c851a9147228c1d54c618046009412845a188161682112c19500f6089226ac17d08ce13544e94c5f89aa14ea618c96311692376126802511b9253e252894484430bfc1bb8029065d04961678299049e09340bd8c3104420184092894e98bb13ec16284cf0a65316e24784e687130d6c1c44b7d880a2df262cc50b017d315e464865e98ab2dd439d4c0d981a0932629c16d0ca5314653a8c44989f05b43474c4d853a090a625c16d0c9121fe14f80bf153a0b0c43f4c498de60acc120816d0cb1311e22e866e988b1b0c5cf865c980f301c1264c4394ca201a620c16d0cbd30fe53a8772987b20442a088129877153435f430b86be0c2a61cc7f50a9a1fca61bcc35040629843d44c358e8a15043a34c338f3e080c39d4c31853204bc17b4c2f82fa2762616c19d11592fd60be8bf5033530ae61485570aa22042614c7a70a9a1ea2613cc11184b1eac611c5430f4d30862aa85590f4d307e4058c1d8aae1e9260dc7a10aae1ff260cc79f0aa21fd260bc4a90c15284e5098806982b10c429a4c1384061b9a5becb7d088930462a385571025303e3d18557100930360bb8652981705dc32f4c09880a2292603c1770cb924a646c80d08a3f20fc475437186720dbc1b8830b065903be10481010a3e03bc4944c0584061b32601c2fd05f20e82600c12501952ffe0c0825097f310444ee407b832a01ec0cc41f182fa2fe40f8824c912f029404c86de83e3140c44b81f113a705f429d8bf509d2066a44bc17d08ce274c18a83db112d2ff62058bd897f714144d54bf98a062fdc0be81e797ea066c0f384e902fa14ee226824d0a7613625fbc17d0776119a5fac0210c012fce011860097e322142214b1789e62c5c1f8463b8c7600222cac2af0b292cb60b0822b011e08e2432c50716590e561fc842b0889094e30283950a1a2172109c2750442084c4ea80610186094a1ffc3ff10c92fbe0ed844b088a01bc08e856a97db055c0b386a50ac2024e0498236826f055c2b1412f826e04ba4b0c21b12c104be097806097d701b422445a18b42148a5f4c4c309cd2f8e1bf885a97c307cc0cd4bdd878a0ea25edc5070936146a316c62d086d0c16182863e95230f1c28148e3907e20cc20188e3133521a643489b494df0824494c4a31251)) (q (ReplayFast.packedGroup 6 0x1f6c0958c390ffa30ac5d58be195be02fa095c0cd020e0c2c133817d0fb6154427e8b2f02560f245d580bf178611d43cc4bc3814213c41618a4a9757099c5aa817b13a504ae02f84fd020e0c2c1338551019a05f43ed8b2f09e21e845fa8adf168602fc39e817b043231840958060965f1fb41e484750f851f6e1e28a988617041c06384fd09de13c439083c507922cbc38f410789e2041c3ed87710616153c3bd8a4f105e19bc4a2849d16f715543bc430b820e1f6c3b880a109de13b43ba830b10421dea185c1070fb61dc43ba84fb0eee13f43b9876d0a9a15443bc87670fae2b7c1f98405017e1bcc152852906162d1e23a876a9687080c4edc573149d0c2e189830a8fb713ec4ed80c70fb52cbe597871893b713f406389db07be041c642871f0e322ce627784f1165f2dec3aa47d789de32bc30b86370c3615e42fb80a1018e13c45dd80d30fae2e0406c844b168608245f1410789f6041c55fc777147f113c32c47db990a1c92083c4fb018e13f44ed8a3f06362afc2788c850e361c5c34487270aaa15342ab87230e521c543ed83f30816101c1fb8bdd0dda023452b85ab149608dc323871300620b14163882f020e226c3378bdb0e192c661338ba8957f13ec27e80c713b6033423a8a3f0eee1dac528c313025928fe51f87250f92099c46f4a3f990a1dbc38c49db8e4232143b940c793b6031c51f8a51129213f45e18c1a94a313f427d87a50f421dbc5284ab789e226f64de8234947f1f044ed80c709fa28fc6148abf165e2ea251fc4fd018e276c27d8a3f08ea2ada51fca3f0f492ade58c88df156e2cbe2a882630ef52c663cc85510f992afe2a887fe956f1e843b78798947f154440649db88ee031c4ed8a3f0f3d294623c8798947f1e9c2a687a9014213bc2788161047217642aa884b13361e8a4edc0c709f6307c27e85570ffa11e41ef87ca9293155c3bc48bd88f21f22444c08901e222f406047af8f822012063c47911121ebc27d80c71006155449ac7c110150f7e5f98a06818f22243d784fd0a5613c40b087c1046a20bc2f8866f128a219425489350ff21ad43da87d90eea1f1c5a38b3907920f7c06349358aaa23b622786be91131ebc51f87af0a9e214243ac4790f89214623b8a648fd7113c32f47e789e202645d589748c4f189c43a47e389e221423d7c1610f5d1f7e3fd8bdd0fe11f5e2778caf0c36185c2fb86370fad1f6e2768bd90a3a14b442347af8f5e1f4a3ebc4450a5a0bc23e9c4f1157e0bca3e0c4ed09e22dba3d7c7af09e208d42ec882f0c7217c4176852d069311141a484488f5f081410381f709fa13c411a85d9105e257c31c85f115f62bcc17682c70a5a2a8c2c584490b3a18341c289690066023c597479d8af217dc128824d01720af406b82f100522f823c3c579156e034a3b7c44f0786272c47647558606259239cc27b11150ef61e683bc8e3b0acc25946dd82ae13922dfcbc509c905a6007885a80bf017c6464005800a16fc0b446a784e209122f5c1f909c9168e24e8cba89d7168c54144bd996208f2259c0a906e50dd664786a5012a08da1b8c38b085a2df202fc46900bd0dbe181849d073624d428c43658f0a023c647433f910229441754339894e0d7a02fc339067e1b7413d826900be1c7219fc365067e1c721b2c33904ce1dba19fc339067e1d5412e876e867f0dc43ce87e30aaa1f6c19f836f06ea13ac0f985430fd615343f385050f5e1a9c1b281610bfe220a1b8c5570fc50ce63f183390aae1e7219cc33f0fc60dbc1ba833909d607cc10d854d0a861ce43f387eb095614144a943398fc612f43b7871d067211e43e0433986721f8c2aa88df06e2150c3ed87d307921fac20188890fad0e2612d824486e7096c12141438286091a1a0c29f0485061658780d280bf017c23687de80bf017c4ed844f03090cfe19f846d19190cfe3f1833f0e3a0e242598b190aaa150c3ed87eb06821dbc0be82670fbe17ac1b987d68bd7300c3e988df19c90dce53a8ce48683086c3b7835b02d617aa19cc33f06820dcc19c83750a1614143c389490fd5339623587c0991b1f7c22785ea973b080444d44bd8a9a1f9a1c4c38906820ce425e43898a9a1f8a1afc1fb02b207121adc26703290cd64208944865b113c674832d0aa211a43d2432d99d2113c03f430b86160cb4198807d071101fe03f84690fbd01fe03f845119d501fe1528ce50846153c294836106be0d6c0a4814502960a2c14880f500fe0e9c28083d5173901fe1738cf1000e0cd405a8111027601fc6464cf188d233b2677c46b0ea133b623a87c899d70a941a280f702960a42674c44f19cf11a44064ce5853a335a671cba911be0c52670c3d7078e0c5266fc403112533761758cdb908223aa66cc2731899335e13888c899ab04640694ccf8fe61d7c373831110092b6611e80a70d49265e3bc84690eed247e0b0875c91fb028420185190ce619bc4338617132d083627e875883cb23f40d8891f0542083466781e49243098c639420d8542247c0d888fd12422b6451d820c99a711e43e7495584d22552668caef012a1582667cad9163124860d888fd05420792106c7291242001c4dc82190419333639381610ebd33263af82070e1d073e15081cf126508463918207100907960a281d4839f073c0038cc9024e08440f280610432113c1844ccb8a0a) (ReplayFast.packedGroup 6 0x33d45c7853d13d90c3618585450a8603342fe80c7046213b4278830d199e1acc3c3cbc3114d1ace06683650616199c2a185fd0a8a08c41868ccf06221acc23487f08d6713b40be849d1976254c33981f30f16275a186c30d09fe0334333836517521aca186c667175203341b287db00b10c2e2fe83650cce031c06684ef09da0c343d589ab19ca0c2c3fb46af8fa6203a186c5fd018e13b4278830d0fee0c445278809105e155433785ad10250c362fe80c70fd21ef436283650cce13b418688130aaa338c5d48809100213fc407817d09d205342ff824d0bde0af4176430d8cce17f4173851709b60c342ad45fd8d5e2ce42fe86af818e260467b8cff06ca199c3c385430a82151c61e86c10f521f9463d880d09fe1ffc53a87cd0142031c27784f110c608dc4d980310bb220bc1fa895f0c7217c40958af105e6046c21b81f90d5d31ee0f883648f0f031c63d87cf0f0e11ac4074787814213bc0be87870c361d5267bc0c719ee2ce43be4cf7819a031c333836519ca15043ed880d09fe1ffc46f8317171e14f46034ce59752200427f880f0fb732140be87da96df339428149ab8ab2151c40447af900a1f0439145fd818e1df21b2c4ed09e21ebc1b285fd0a8615144028b6f0e4517f61b287af018e13b4278872b101215544d543658bfa150c1b28c1f998a2d0e56e87268bfb1ebc1b280c70bfa1caa3e9c4ff100117f606387cf006613b427885fd16de309a2fec0c70fd21ef436284ed02c217f42ff87d30bde169c1028c1e8f5f0d940638b430a82150c39487cd08f630f21b2c667018e0d9468083971302145c67b85470a8615143d78cb699ef1cac40485551461260667b89811029340606388df114d33de2a088218a8a201a1b2c4ef09da0d94050882106ca0e5c0638b430a82150c61e854719ee1ea25a1c0c70e5620545a18a6086cb199c6808517087e199c06388df0fee151c2a183650f3d340606388df19ff1fdc2a087f499fb11e43e14cfb87ae1dd267cc7f109fe1fb267bc4db087e0d9267ac7a109fe1e92679c7c909fe1f12678c80b09fe1ff2675c80309fe1fe2488c91105d9324e64987fe99d333143934ce5879e1dd2649c4ff10192fd60b281610e192f0e52787e7905e2fd2333c66704ce1f9c2a387670cce099c3f3854317861de24fbc31313ed2f0e5e1866704ce13c4649882f046a08dc0478099013a13b43b687690d2a1bcc24e885502ae254c65d872f0ac208240fc86730b1a17dc57680bf1963073c32c4c9389da2fd633785ac9787199c13387e7167315043bd49db88ea1f321b2c36513b52b3e06384ef09da32dc3d4830b0f3d1ebe3d7872313b71ca4188871e8f5f13c41b287ef0422276a1b2c0cd046213b427887af199e0c4410387d10d5a1ec44a982f30fa6124c2f7882b107e0d9411b47af90221fd410389da8ccf1f9c2a38541018e13b427886670e2a309c5b787a88ccf1f9c2a1854109da13c43d7871b0e2e1a2439387290cee254c65d8209040607e4339870d0bee219c11b8235013a0264333815709ca2bb4465c0bf0fc7073c32347af8fce15142a185410fc61ebc40347e38fce150c2a084ed11961f8c2ec882f159e257c31c85f10cde00cc59082f305da147457d8af301ae07dc103840707ee04643dc886511352b3e3f385410a86232c27685d9105e18e42f8866f16420bcc176851d03ee081c20383f70fc21ee443285f9164a183c08e8ace91972ce440847e7818e2f0c06387e70e8e1cac46581590f5607ec3e947e7818e1f9c5e1c2670ef91f9e46587e693572dbc40948cb818e1cac27684f10aa230445b788148fcf031c5e188150f561cac27684f111961c2c04c87e7046e204c41785550cde26ac40448cb818e2f0c39580c7102a2fd44654c8d839e1922465c0c7102a1eac3638809185217f405f405f80be232a0f2c05f03c9073e02f81ce8427017c109412580be0492097c05f025d085602f82148d57017c355434580be0d12107c05f041d275602f89d485c3017c17042db80be0b6a4e3c05f138d27ae02f89ea91ab017c46a492f80be24ba437c05f10dd018602f80609853017c0e780088bfb031c3f487bd0d8a13b40b088370bfe1f4c41785ef03ee08143378aed0bf9307e0fb82ed01ae04644a64bf58aaa2f8e3e088129787031c3d5872b1687031c2a688131673081c0b087d2965f017c0e788ac86df13bc276840306dd233602f81cf0cb92186407844f0c911f5e23b87788a7727c4004412b8142034a083c8610ea9031e063810709fa1dcc1e2877107922ce43b540c7820e13f427d80c70ff60f141e387f11006028429d812b101914ee27784ed104104ae02f84fb018e041c27e87fb078e200c1e287f10fba13c42a887a50a9a202c56f8b430fae02fc3a083f3080a0a8c29487050962073c22940c7820e031c27e80cd02560f1c3908267119904ae59780a117c6099c09581070a5603345fa83c916aa2eac05f8bc30a76136c6078c2b1092100c290453b82fa156c01f853a97eb028427e84ef09da1fe441087fe965f041c59783c517e7113c32a4b2f819a041c5f18b2f04ce05f427e84ed0fda306c3fe8ce309d2119c0a684bf049a0af46494b2f84ce05f427e87db165d2f8e0958107018e13f427784ed0e421c8c39483c50e3e0c2e05088208257041c27e80cd0a2e0c2c133817d0a9a)))) (q (q (ReplayFast.packedGroup 6 0x279c2b244b3896602a41578b61142b113c0b9490f90ea1c82359cc030f990c9e6018a150e51021e04381e784ca05f40f34087879a09a41ea8087064e1d6c3a687630eb21d5c378842d080a1114319863d0c3a21e42fb893b0172093c15e8ccb0ec2153466482ee864f021c1ea83db0d661cac40087cf0fee0c9c38546b387aa0f6c35987f90e461f1c3f78703064f0e2c052816106060c9a359c3d507b61acc4878875085a300c68286fe921f0f54681854d121d340e3ff87f5063a1c2256ac7c5063a1bea487c3db07aa3314359c7210e3e1bb418ec42d1a05021e1ea83db04d2021c48786b30eb60c743b1490f8f561e8438a87a30f3e1e646018d130f511ace3aa86b3121e341c557c72118061c7a487caaf121e02fc684854d15a9243e15282a10ffe243c3a24aaf8e32342c394408787b61d54043872307b62aba68acca50c0614c258ac475100928ae58a8783916620da043c3d507b6021c18ec7590eae300c3a8870f14561d82043c3d507b609a404387a10e2a1e7c3cc842d071634543d48403063a332c15e824f017224ec30f83030f050c761c586790cfa20cc309831c9a2b1e64689c54d08f61e9a043c3d507b6021c390871f1a22300c3944d118e32342e2a684750e4d176e2618a82810f0f6c04380bf044e0b0c684854d15aa21d466585db0cfd34265698a278ffa289458a48cd95fa19fa043c26918c20f541ed8d09010e342c4668c290e6a153451348cd919a1d12685c42d037a07ec68582bd1a1f0bac2f68d0d8bde21e441581ef10ad243e21687f5167617b42f7861d10f220ac49d88570172243c0f7408784d21ffc043873d039e194a043c92d0fda1ecc3ea86b118c206f40fd81591a160af416a82eb067e01842f685ef00c621e44158857047a021c11481ef014e1584218858d099215343fe4d0b849a0a2c22682229a130f541ed8d0790ea300c67e4d058a0a2ff2681c38b19852c1e0ac81fb0ba217b442b823d05d6021c11480a7160d2a960fd8aa4960305645804d01854202fa67cc5050806147433988670cd221e411a823d010e08a405385610ac61634551843113692c0641b88b3160114b62768403108614b45ec4cf38fee13f43f64cf18f9e13f43e24ceb8c9213f4329420d80f608343b14ce5818a23444ec4cc3814a2df251aca350a5132fe1d483f3088904e621c853e826304e409880609927204c27e87fc98bf031448449c7901213f43fc4935902a13f43ff47af802a2dfa063c27b14e901ee3d7807b126a031c368827b11161dc44e3876b0a821dec29581991969271e06388b70da1267e2a187269263150c2a288048f5f24d403d87ae8f8311dc38847af8e2215043bd87c10b47150c3bc44f184ca13c21b7c2a119c901ee49a87af00f6330c2a0854300f614ac06386e912621b9c063826717521b7c1b784ff94ea1b6203dc54500f506662768403133e340203dc07b19d6031c27f85430a8233c4649819907b60f54679836f19f113c663082e1138d066603d85411926150c06384ff04ce33c46758319111633e41b78cf3007a0cc203dc07b02fa099c2a18c85197e317c233407b818e099c2a086e902fa13c42a186e70b4619cc4338235029a066403d802105c209323d7c9350a8a1eba27fc6e109fe1b9251bc26912f11ebe49a85430f5d00e601c8a3699d300e40304a37826603a23d7c9350a82340c51b826911161e1c3d78ce90f0e34143e0836f0e3d341638c87c10f99340e51b8269066528de06386cb146e1ba267dc4770d9524d649a8cfa9a0313bc40f4cfb947e33de3be84fb0eed2ade3be84fd0ee524d655b893499eb0f646424be383e21aba55bc0c7156e2f8c661c3cd19092f8e06381f115092ade13386af02fa296c64281e7997e079c2334941889e22b249ac9410aaa10fc49a872b17c6260249ac941156e155427d8cc3101a24d43924cc392822adc2aa84fd19860f7c5a18941156e155427e8cc307be3312661c7fd0ffe1f043904ab78a9e250252dc6eb09fa1b8251bc7c10dcd28c63d584fd0f4125065188a5b09da13c451b888b156e1fdc3958809102a100c4a0851c956f296c5188a3712f22ada5a4cb4913c52ade27e888b0ffe1c843fc87ed0806058455b4a37818e1b8c37586e909fa1b845d48cc29463153452d8a3712f2153467a8a310e5533d627e872108ee1ff251bc0c70d961bac37384fd0dc229d451b4ce5919e24ba357c6af09f613f43fd4a858dd613ec3724a5b818e09a437586e314b61ba45428cc38dbe100c4f48ab6950b031c13486eb09fa1b8427d86e50d961dbc5424a5b818e09a4365854d14b532ee0f2865a896f12dc211852898f7258c4ec4c738fd6200a5e1c11d129928d620d84231469049612f8125004a31ca195c3a906560eb220bc44d082d2dbe07b8344959f0b6412a49d7821a043c090807502750f0e1e18cc293570e1422147db827a00223e9c18115311e2e0e78c6e8f0f29c439447558cce1f3a359caaf0e45199e23c872a8bfb11ac4014365935632da185c5431015031e2fe84f106ca031c333830b16de229c52785d9109613bc2818cfb0eaa1f3c2a187ca8bfb17f427684f106ca031c333830b16de1e1a1b2c5fd06160c443b8830b018e1df42a187790616199c46f8b46861b046406b430b8bfa145c1b286670616151c1868acf0a8e033446f87db062e) (q (ReplayFast.packedGroup 6 0x1fc06e880e81c3101438540dd87b6036e23587ce80ff01fc0a88265010e200c08f83db0f8e1adc13280c301ba036c10a846f1009036e0ce865e80ff0f541ed8151010e01fc07080db0f4a1e643cf846f160d036e06d8b6101da31b206dc26518c2036c46940ed87aa0f6c5b0817101da03f41ed886d0a9a11a40b6c46b0f9503b638e8cd9181202fc39d84b30fe903861e6826501c2036c468865281c30f346298b6080ff0544132808700fe036c46889d907aa0f6c070842d011a1954322846f061e1afc5d3854d08061972070c3cd0ca501fe1ed815104ca021c07080230186037403f8ba1042a30b203fc0e107aa0f340a8808700fe0b5c05c83d507b60f340c4839502da066c3e187d10d5a1ec407686fe8337300c0cd854d1a05066e216838b15aa330c237870680ff038405c83d5079a0544043819b0fe21fec1c588cf085a0ed4435867b153a02fc2a6880b00fe27620cdc0e101ba030c01183d507b60544132816d03361f0c23786b283370f6c132819b12c6300c322846f0d7e153432e419b84ca02e4216893b0c4a17dc06e82bd0492066c0f982ee82db037406183cd04ca30340118249033608540b640e182a2099446880e111590e563ac87510eae1bc42168620847731f43af40e182a2099446883d5079a038411d42d78eba1fc43fd831d0e0908ee45a86530caa0c7432640e182a20994468808713b2054407080bf04ca23441ea83db079a194c32a8645153a0c3c33e8613121d05b623487fc81c30994070891b12ce0b5c6308060823f234432f40fd82da1952076c30f085a0ee4435867b085a11bc18783b90c4a1874319839518d211141a480ed058e21d2076c8670bee14d40f7853705de14342678337113618142e7811f01da082c07e823b02a6058c2b14875858a226c5da84cb16e11ace3f98215033a1952070c037026603822b2c53318ba132c5354151810e226404381510f4a0f6c235879887671414502415182a21c8c04389fb100505460a880870aca1c941e683db07aa1c8438c871f085a0e2c18783b310d619ec54e80bf18de2aba2b2c151010e0f6c1ea86b307b6159443a842d1812300c40687cd0e12188618784050c42243a604c25b189a02fc54e8c030cfa20343e68613061e243a43ac3db079a21d22b2c3db0e3a31bc05f8511058615942168a9d0cfa184c4878c091a15159663780bf0586144438e83db079a1ac43d987fb0f8a1c0420288a50aca0ac439e81fb05de17b42fa88790c723174299844b099629f22b2c3cd04b6090c12080db0ca605042b24c6f84b60a7c121824101b615940a08c6e82a3021c0a887150f4a0f6c2398798960f300c6154151810e0544401872313f70f6c23987c6830f27ec41b4151810e05443ae83db19dd0546043818702a222624cac0a5191213d44d0415182a20f6c1ea871f0d671fc423987c282a30e5c1e68aaf07b60f340a888cf08e61aca467cc031019054635887d50f661f143ff87fb0a0a100c4f186690ce619bc33888790bee185c31c8c5d166e31ac67c858d0ad605440af8c8f19a20e3c4cd4187810e061c44cc72b101e0f6c23987ce830f021c0c383db0a9a22620c3c517010e061c46783db07aa1fc43e1846f1871233e13483cd07b62b544ca8701119e0294570ca57017d2656216838b198611cc38248cf8e021014052881f0bde0bb467482bd0546051a40fc82b106626520c3c087079a061c43f82d510fe10b41528269103e051c15e81e890ff0f543f64187879a021c1ed818685ab2b4c05f41e983f6343a0c3c187017e07a456987fa83d3344c1138511153a0e2c5704187830e1ae423986a2830f09a463082a5125a051c16a806100c60af40c387b70fba1fec467842d16763434583418784d23184152892d028e0b540308063057a061c0de81fb05d60cfc2f685ef099e21e4415885709ea07bc48e843110fd051e145824d03d2051a0c3c2a5030d207e1ea881e919f1d04134878a830f09a4689818708e61cd20c3c42d18c2073c2dc892f030e094405c80db1276233c30e83f30c661112689c4730f89342e382830f0df5007e00e801f077133a659d873c84970b5412581e9051500860108ce8821b106c0864aaf955e1ca2637c25b18dd342620280a513b9341e22788b497e308145514bbd991e12f256ccad90f192c5639f8ad9839e197a4f3c6110709243e2168bbc90ff1ecc3ea873d0ad6056456c8856903f147c39d44bd897a08d23aac7ff153a1e4a28fc1cf0ca90c9e43c8a9c810f079c19380868967147c54e432789660c9c2a683d507b60f343aa88090ff21f1c3f78703100e0e2c28284110a3a19bc30b881e8eab0f6c3aa854d07aa0f3443f87ed0dfe1fd4442c42d1a0921fe1ed83cd121e21b6216838b18061c243e6840506062214222432789660f541ed83cd064e1eac3d087a30f3e1e6437b87a7085a0e2c202830306fe2fc2193c3db09660c9c58a87c6864f0f6c1ea83cd064e20043e787f70e16204c1c58405060622144bf432787aa0f6c1e6825b064e1f143e187190df61f2c216838b080a081c5be8445011a18d4121883f10fe278c3e6432787b60f541938cc50e3d0c9e1e689e710da0c9c23c872090db096c121829f017e0b0c68380b910da1c8423d87fc90db10b4546886d1275341e12d824305622d842b2818102e5279e12d8c6101b6) (ReplayFast.packedGroup 6 0x1fc36680dd039b0734369441b94e614cc372828f897e2d520e6cb010d9606ac2888203102e2a042f686e510f22a3429986e1097e2d54368410f912e0c7420286b30dc21b4436582670a9a29d43738baf0db1037603f810f0d92225c20280dd05d9043e366854d0dce205c2f7882b04061a0436b86db021e207c11b823d045208ac44081630ade176a087c6cd02ca029c08741ab8a9a1b9a091c203102e17bc41582350d4a29ec440410f84fe1a0436b82ed11a617b42f785f5085621e42e3882b106618e411a84f509ee08a435285330b86043c294854d091e1b9c10184c3099206ac0e2410f8dae1b6c1f984230836112c1cd8345068e11f4302410d81ee0434087804b039a04ec091828e993f20ac64f4d0d8bda21e40f7462981a611145f7842d0b3a173e06084e18456173a266c4e10a65105668684150c5215a428685350a6610c426685909977145c65d4d0d8a1e10ac29a42fd85fa0be43d889650dad342e00e86ad02561a022b9c85703f615ca683c3d5075123fe10288fe991b32343a348ff83ee2c9a03fc07f11fe1df2681c54d032f11d4409417982d605e40cb4cef99ae197a5d0c203150123fe5d088fe994f329c42a4ba197421ce40204bed8412040a2c1c7770ef211bc3b544bd82ca234a081c58d0ad62fb425e40a388962fbc03784bd0b22162c2d8858301e6040408180a3069a06fc0234cd182c6328e0a9856097432e8403f8770974f12ac62388ea97432e9c03f8cd1079a328c3bd49418a9a25045d04ce98eb229d43a84cdd8df629d43804cd191560102650c54d18df11d43af4c4d88621112270c2f10896077427045cf812a173a5f4c2f100de112a5c4c0a717112ebe1018baf12fd19d641b867515392f461b6836b0a6d0436152810c974f010413d807f0a060f6c3b584751819037e06f824496cb1a940a98234960f2d941204041808223fe03f87748ca311d43e340418082111e38a8417915a113c637404180fe010438840f985361022020c041160e01fc6264041808201fc07c86950ed21db43bd886d0de503e6020807f01f227ec3bd8cb108131cbc66d840882a319bc64a40f981f205440558041160e01fc3bd87730a0a332c5e8867881f305440558041160e01fc5ee8c7507e603e44fd877b0a0a147433985f71852102659d872e81f305440558bdd008201fc07c43f998ea30a207cc3f317321dea020c07f0e22105c0a8807f008203e405f89fb15a222343ac40f98e9202b45d34093851603e41484041882e0544583807f0ee610b432888ff0de632842f785f30bea182431c854d0ef2081c41589fb05861db43b4869501262a8c02083830e5e111c15183f307f210242948605091e2fa2650c2f310f7081c60646518ee610b4328441782a2105c056827310f62f7220bc07f0e9201fc0a8816108da1ddc2a68779040e23bc046841717b919460b088d286fb28bc26886030ca20df42b84c89828a191a63ec66f17f505460a8807f0ecd2ed638a869f08e22ed2637c46d0f492ed630087a482a301fc0a8871096fb101445284f316f92eb65ea8bb50a652c2629b85350a1e2f524d7c9af0c79298e04a8a6285df25fc3a8415182a22c1c03f86950ed21db43b88b09085610c4177877b10da3132177c4050d2e2eb43a482730a9a1de410388a1017e27ec28887690d2a0bbc2f685f510f218e42998ae518db130c517844a91430a7c45040f9824e03e25d6c4050ed21a540528a570a9a1de41038bad11de0bcc114822b02be17bc2b385b50b6203cc0804b0980fe2c1c5848d050ef52c265848c4c954f081c2638aa705e12c26202876d0ed21a54052886b0c7a19fc223854d0ef2081c1c18bad11de08a41158b0903dd31a63a18c5d839e1afa629c2b3056a1cb20e5c54d03961d7a310c72d039e22d20e5c4710c41054603f87710de601fc0e58150989b1d24616c2730a0505463bd84030a0a14743398afd02a10dd628284030a3a19cc2fb8b3510ce15ac1ba8cf8981b15343bc4a358b8618140d5833882a302fc0a88a04839715343eb41b5854a06d40e58a348b9f0e3c4d944e180de015427085cf041524160b7890497e72fcc3f84c0980da112a5f8c72f126619625dec411173122c64588008974f09cc1a04b7d8a222df405f808d06812e6642389e296af07ec66e4b0780fe1c4403f8b0695ff2bfc3394b0787b632823f1c7e30e192bfe2fb8a1c821b03dc0864ad588f21c52557c73116ae091a502ccb10e5d27ee1618764936326c42c6491584d2222a412c265104a00f448a4825815a039412280231049259e18c8330927711ac3e3491b8de234143b0423b84761d720c3c227030d245605688a291ab02b45cc83a891a70bb42f685ef10f220ac0f78234919f1a94633407f84d201fc281489990ce0eac046823c90eb04641da486d97f619cc435c5f710ce184a020c5c31056171c0fd815903d2215c1628aa30452010448a46b382b223d450e467b901a19ec35947838e962a743ac471d85361d12359c67317f519ee43385f70d721edc3ee86128c9b073c4ec46219a0e1d72309c4cf01272ef41158092899f0bb45f882f2872b102c20e42d78692206444d4249908e2fea10ac29f048101e606280e501c601e446a419b80de11220a8c505023f100c28e86730bee2cea076c42b15fd037640f85ee810f1e0c55e407f810e))) (q (q (ReplayFast.packedGroup 6 0x1b7c06e813b017e14441618abd0bda21e429984bf0246073437f412385862af42f68879159a0ad4091873a82770a8c152813b0e7630cc37f82bd12e2330404c87710be205642d4871f0377099c0c240dd800601fc06e86ff0376073405f41bb8dfe1b7c09d82bd0cca1cec619823882771bfc04c82ed0bde20ac11e81610e3e1dc417685ef105617b443c81f1027608da06ec0dd03760af416185c9017d06ee00187ef037602fc2888abd0bda21e45468acd0a661fb43f884bf15521c7c5aa877083770374001851e836f17d431c85ed10f20d2420a844481bb000c3f7807f0dbe145c39d8c3312e217d431c80dd057a0b0c16382c50ee202fc496828d051603dc0db871f065a099c0bd824f037630042448a750a521f0c1f9897e836f067c4b885ef0b8e03ec3e886ad02b22a941af83390386027424785fb0a52018c21188af036e2c4a06ec0030e7625c42f688791866037405f8511150214cc25f81238ee21fbc4b885ed10f22a343f687f116aa2c0438f40dd80061dc413f807f00061b7c3f7892d01ba1c7c133817b115e018c133873b12e217b443c8c331416048c4ae8a4b02fa04ee27a8a730fe1048e39d89710bde20ac2f688790fa21ec4356808f027608cc0f78431024504ee43c873b1866136c3e887b10d5a08d40a68153044a158c2b387f1098e29cc4a5850f04a6129c1bd8b9481bb1cec3f789710bde20ac2e38c330fa21ec43568159067e130c2648a5303d21864114842b1469000e28b807f00061b8c09d8c43043e0a8c3c682c301b9087e39f8203043e02fc152870304730594660421f94020b0c41785f1102d04ee0018a6500fe000c3718239057a0b0c3ba80bf051a0a2c075819f043e172438184db01421ad43da87d9027617bc2d382f301a6084405c897a827702842da882b103e03fc527895107e60ff4207801309ea08a411585290ac6123c09d421f8e7e080c39f821f11050c765278ca912a108e603f80030dc6037617687750bda17bc43c882b149e254427a8a73100607c40b08722800701fc06e80a115be02fc2e182c700060a8c152823906c217bc2d3863505e6342c06980d915e601ac551859d063a29321b0c0a11056207c4a8840502ca1bba11cc2c5058e0af405082390bde169c31a8bc512e2342c0698af315461bbc17ec59d063908e6050882b1066207c527895105fa101411486850dfa1bcc377897102c617c427285a906c1000e2e182c7057a037456f80bf014201fc001823905f6207c2f785a70c6a0bcc685862885f71014526423981420bec552821f0b4e034c05c8c0d049e099c56b421f90562e8a001c5c3058e0af406e8adf017e028403f8003043e17bc2d3863505e62f1468580d315e6081c55180b90b3a0c7411c86f2863b0c7420285ce843f02844158833103e293c4a882fd142e0fcc202840109ea13dc29486850dfa0a2c4b2848f033e005c352813b843e1812001c5c3058a0b1c15e80dd15be02fc050807f027617bc30f85a70c6a2f144b88d0b01a603640768af3154602e42ce80030b1d04ee06e882b174604ea17dc5c914a9000e17d8003121e03022c7c5c90b1d14be1c18beb0a5e112a2ebc47508ee216a2c7c72f049e0954145826704461c3423e802f163628bc52e452f87e614bc62d852886c3034c53480b9047325ec376413b8b860af406e8adf017e04ec2e4868c8277037456f80bf0b860af403f883305fa08e403183830b9204ea10fc4c30b1d04ee050872f125a0a2c09d821f06c20fcc2948489044609341338bf486c3112c31e8579091a034c1118ab4843f240c07b80a10462327c1f98529091231fc1b0821e84732b7c05f82bd058a0b1c11c85c9896e073c4f0890301ee18ea11ccadf017e20cc05085170e6e1cbc2b8828b125a067c11c81610e1a0cb4133817b049e06ec065847d14ea2a0c5b58734847320cc50b882b193e08e41f98401150613d42948bd5091e163a2e1c0dd00fe16de05082ed149617b42f785f109ea13dc114822b10f220ac41985a9123a14d44b2895105fa342c0698431002e166a24ac40106f6112a1adc17d06b50fa65ea8bad07d22c22112c26702fa089220dc4c7176e14dc1f4c1f908822e521d0cbbb05e22eb42188ac0821f10c45ea40dd80fe037436882c3017e043c15182a50d9a1b2444b831d080a2a9437086cb04ce153453a86e70db225fc40f8634821f1b4416180bf057a1a0436b86db051a03ac08789df0a9a1b9c1d086c9112e0c7420281010dc216dc2da882f0bde18d4309897f0d961b641338a74874312dc5b7410f858602fc15e828d01d61b3408786c9112e101408085b50bde0bcc2a68c12821f1b3415e86d1058602fc14585170a9a1b9c08786cb04ce05ec196848d0375043e15e828d01f603ac145819f0d021b5c36d810f014e2a92087c1590406043c5e285ed0bde0fa42e3882b038a0ce411a84951619043e0ac8203058a0b1c55186a510ae175c2e481c3067217ea06ec07f01ba1b4c08781aa839b225c52b410f821e27a457e867f0da21444546841b0dc1043e2888675106e28ac37085d10d9621e420d86d081bb01fc34086d70db6153437380dd0d92225c20282ed0bda17bc43c85b5105620cc082823d046e004c27a84f7045208ac0f78533074215bc21584c306a6182a06ec07f197601fc366810f0d92037415281cc81bb) (ReplayFast.packedGroup 6 0x31342258127070601b406c8291811a06d60f78c0c824f112c0768afb03b2023404d812703de091c0da828a83b32bec5e880d90746266457c82f90645049e0768bd1011a026c0f7824715de049c60684951759049e0ec82e5024e0a440dac72f036a1bca20ac25904850ed600585fa86c30bcc4228100869709644784323864602d41b04347868e0d2c22e4361870a183c30685f90b16143459442fd81ea000c3ad82fd0e1e0d8408782bd05861d2405f8267054a0a8c2a6824f0de21cb43af80b9051f026c10189a501a5043e387828f0de2043c3af89af06f9043e202809b09b60bb42f785f10bea16d441985a90c72041408783a2851f1c3c1528c53017e14442a6875f040625c454085ed0e921d7443c8533051e1e0a1b0c00305fa1c3c03f854d0ebe0d8415e82c30e9202fc133824f051a300413383af08ea33a21bec405141a25fc1ba436180061d6c17e870f0a9a1d7c3a9874f0d22103c20083f506c218cc31e88790bee0bc45dd8209175a10c4556436180061d6c07a82fd0e1e153420783f5082a1d443ad875f0ea61d3c34882ed0bda187443c846906c21d64216838b076a24742248537017a1434264837c86c30d8453a441580063282207c75f135e0ff6222897f074310b41bacce906c3099c3a4410f802a043a006c00d10b50d7e178820907410cfe3a880bf0f06144416183c9131227dc29a43398136169c2d485b5106617c408283a305e60bb459a8b21002a0d4c0fd8b7e85fb000c0e540f580fe06ac03f86e300061b3c17e80f5080a1b2467d81fd856607f40e6431d990211c422786e485fb0af416186d1017e0974126829f0482050432d42538d9611c452886e481eb000c03f86e30d9e1a0436b86db01ea023423b86cb04e207f43648b7d085610c421686e114ea1b644bf86330c7a18d443c85f710660bc45dd83a304120c045d641fd8566335c64040f5800601fc37186cf01ea1b2c1388341017e2b4423a84ff0dc10736138824281eb1a0436b81cd05660ac414f80f50d921b3405f85ed0bde17d428a84a10a2221e42e38639103607f405a41cd848e073447c865a83df097412141cd831211c450a86e481eb0ac460282ea8007000c3cf80f500fe1e8c36a83110f5105ee0508403193e18d460485d2827715c453586111355048e224842d0f4103d607a8517000630aa07ac0f5057a000c23b87150ece099c4f640f58a2e000c07a8c2a821f0e8c22580d900da2be41918385006a160430840f580fe000c3d1813b0daa1e7c0b0871501ea1dfc50085d110f205ea07ac7150246028434e87970f36207c2d386350cf2043c30d8867149e13d411481ef0ece14cc21880f509921c540af81cc8247101437b85170245086e18187988277000c3cf8517185611dc38a87a300fe1b5405089510bb218e42e888791096043c20286f70a2e04ec0bdc51101ea1d9a09dc77f02470cb4456410f942e1a743cb839d09e614d42998431099231b207ac91d0a6629cc3d084bf16aa1e9205ac533021e14d2001c07f000604ec36f87ef0fea086c15e82c30ee202fc09187f3016a0534129871f01ea059439d40f584ce093c05c88f3005203d437f809912522fea07ac9e10542258464b8b12816b1b7c3f782310fea086c3b882c3017e0b1416382bd0fa21ec435682530e3e099c0bd824f01720bf441785f10cde0bcc5fd89e30dfe0fcc20383f7063a02d407a431d97b62e7207ac7d10d5a1cec41482a100c6275c07a89ea85fb1dc415e86df0fde1f443d886ad0c3208d455184f700c627ac4fa87ed085a0ed4312861d0af218cc5f580d684a71e243fa42338a0a186411e8587154602745908205005e17b42f785f312a621e441f89e30f0a101c5ed847f009214c4220807082a320bc0a8421b8a0a1f443d886ad05da21a42f685ef085621e4415883f0a6625144f1847f06aa181430c860502ae059c0eec6630d4a023c525413b8006048c09d80a103ba1f643da86b5100e201410d82bd05861dd405f8233029a05843918267049e02e4129873f02c6063c20682fd0b4e034a17ec83f17b6087a129c267049e02e405088f30052094c3818411019e10742d34253854227844b08c97068908ce3ba82bd014225442ec882f12be17c41198b2111de1c8c0358267161e033a119c82f0cde278c208870307f625141aa82c3017e0b141638b2317b62c5210dc8050d6a1ed43ec80a104661c8c5248951029a1dd4129873f04360d6c40182ed0a0a17b42f78879083a14cc20684cb02ce087a129ca490d6a1ed43ec831d031e0fec2068605108e2f6a119ca491621082e5de870283bb000c091813b00fe0c442db82bd0ef607743948267180d077616383110fca1b0405081dd0e12101440f85ef0b4e133c17e812a83bb0c440508aa50e8a0c4415e8adf170e02fa09dc07f0dc61ba40ee82bd058e0b14368813b04ce319209dc40313c619cc2fb86810dae1b6c3658b210275077620189e30ce218e433786170ce617dc33488790a0a1a0436b86db136a14cc218823303120bac5318be903ba33e42c6858b0b9a334410542338806278c3348879136a10c433886390ce617dc34086d70db61b2c59a8be9027508962348802843f20ac20e823707f62c320e6ca6909c904ee09d8cf8838711a4372413b82be0dd2091c00301bb136c2ad40038a2e000c61c800300fe)) (q (ReplayFast.packedGroup 6 0x79405f82c3136a100c4f1866910f214141618533085619c431c8c6b0cde185c2ee899b074613dc1808939016a15940f084830c05079620189e30ce218e4626866f0c2e19cc2dd85f70db61a040a6827f048a0904046829b053a266c36686c9071e271407981050b6206fc5998590834b14ac1738397034a16dc29582e7072e01b40d281e50e5201fc3748567017e144416182ed0bda17c42fa88790b5218e43aa8a9d059603b453a87cd0c26100429984bf0a6a1f943dd86c10ef62d5440684cb0aca15a4018859f14ed184e161851105da17b443c8533097e17d431c85350f761b042258c6b06f215944068b550ef5159e29582e7072e01b40d281e50e5201fc00185670dd2189438486130369189614e8c628c27069429582e7072e01b40f28729057a301c3bd41e58a560b9c03f839700da000c2b381a50dd2079405f82850e12184c31187448c27184c50e81fb0bda17c43bd88790b5217043aa8b6d14ea00cc3e64623855e290a2cec2af107a09020f2c52b05ce0e5c03680030ace069403f86e90c2616742028709053a174c121808d0cba07943a281fb12b602e4128877a8b3b14ac1738397000601b42b381a500fe1ba430989af0a560b9c1cb806d034a1672309c2bd05861e4c3bd824f049a02e42e98709013610140698b790b39174e14e8ac704811676222842d0ffe29d4538443d803a24f20d2c52b05ce0e5c001806d0ace01fc26682bd034a10f4368834784e231920d2c52b05ce0e5c26684030a0a000c03685670ba60ecc22581a500de2d420d2c925085a100c2258af3058e0b1428283470a3a19cc33785f70af2172c30b82f315f62bbc65681fb154616342bf859d0182034c06b809b013e241c01a837914fa0ed424d81a5038d0d1e16180bf057a0d1c308870d0e5e258c347461185362e14120860d82de191a1a3c925085a0af42018505068e1cf4397824f017229d439a803301ae2d2c2d34347858602fc14d824102de188c23b82c3017e0a6c120816f15e60b1c162862f068d174e2e983b38c6a20fc1d945db858630a405f45d3880614145a8825d0eda1da434a82710e220b1c1628205040e0d1a2e7cc690e0d173639986f9039e188a2dbc00300da159c2c3c25d0ef510f6001806d0ace01fc37486cb0806161c15e82c30da202fc12e824d13c619cc2fb85b705e607ec366829b087916de14e81ef14fe0504640458780da000c2b3807f0dd2100c12486c90b6e161c2e1c25d0da1161e12486c90b0e1b422dbc6e9055e278c57f86cc8b0f09040f78c8102de2d5c36645678ace1d2415e807f0d9e161c2c7c2671861161e3b084030a0a2c2c38787610806278c339866f0af2185c65685870bee2c822c3c925085a0b1416387530e9e1a443498aa30b1a167406080d30fb6241a2b3c4cd0ec10d1e2b8861108061414076844b068e226c1c284970a6f0c0c6238518868f12a41a389b6899b141442142fd989a1332036c06d05fa13ae3ba81f10a9a231a26ec0bf073b0a7c1ce44a781f6035421ec0b303dd0e76287828a868311dc39142fd90a21c8a07ac25918ad01b617e80f500fe01b414f80bf045e0a16202809b0586069a117c2b30de60a7c05f8af7056603542a681f10e0e2e8438240d5853e145c0f6406d81ea0bf403680d5057a0b0c05f828b0a1e327206ac0d5036b026c20281a785da10f40ec40d5868202fc28882ed0bda17bc2f885f50bba21e441985a90c722f441658a8d01da035412e81ef14fe023406980b9111209441418285028213dc11781a70c460e7427580c081ab303417685f50c7203b42f885a90a2217b443c853305962f442f7883315ca125426181b501aa0bec3888271189106d617685f50c72125410185f10b522bec2f785c70bda027c0da82f9089617ec26e81c886830d042b38c0d094e023456b81fb05e217c42d480d3017214da2b3c341011a080c17885f10b52034c05c841b05f20e0c17d83f30a52123c5ca84c70ace335c13889d9138619622b3c5370e21106e04685f10b52034c05c85f50c7212540768afb0bda21e45e881d907e614a4247856719ae09c43118c49083630bc128456787e614a424780b917a214dc3b4871108e20fa423d8777017a1dac50387728a6f097453f825118c222720ecc5f50c7211040ec434183de30341a0827103de1f02036c2fd00da0af416180bf0a2b0a2c5f8850f84ba29fc630881c894f335c61d42fb94d208144ac41b587ea1004046809f01220e640f7876915e901b607a82fd00da101417d84a704e206d462444a784fe145c03f81ec81ab130c06a42fb817e15342538c6905f5129e05f8405094e1014267c72f099332c437944a784ba06d423b86ed0f161c3223fc54d0fc10a463f186ec80db01b4148843d127e11fc5f4443d8be217d42d4863918120362148c29105f308241c1898280230be4008820717aa0c0401a41b599ae0d2c347406d80da06d2172c64b14fd06d605f82ed0a22229421885ed0bde17c42fa8879106616a431c8afb03b202340da81278a222294215849515de02d2036c06d024e1104172806f00d610f223fcb7901b111062188c4d114a18d4211c83313310c8e66b8b8d0d1d0b9603689af024e0bb40ecc44b01da17b42f785f110f220cc2d481d8824f02340f7824304e221ec388406d85e217b42f785f10bea21e441985a90c72) (ReplayFast.packedGroup 6 0x2512129c2bd0e2209a412681810c8d08be1ec8c2c843f0bcc2f78a0b03c908563268704841711c440641fd8e1a0abc036824083e7236406941e5907e2f9410f41d992ea070e420885e837f30a438441a799ce20420d2c1c30dcd065615781cc830b2b2c322416982fa32141e38a9882b73214670886e82ab0fec28e414f8e260a74376412781520912087c29f0e3901b603680f782e2313a036c60d0e19001600280f7100e01b4275872281ef00143ba80050a560b9c1cb80030eb6043c07b873f19b614ac1738397000600143ad810f00fe1b8c0368723024e0bac0f98c4104e2302c0ca41278e460af4161878d0eea0a7c14e8259100e1c0c2828411013614743398579030903de14d80f705861e32087c00500da1c8c29582e7072e000c677875a816b33bc391406d800a0b9c295807f072e000c3ad806d031202d440382b30e06129c3ba40b58a560b9c1cb8003000a1d6c05a806d01ee2d5c39f40f785620abc105880680db0b9c2958005072e000c3ad806d029a03da036c52b05ce0e5c00280b500da201c5ab80050cbe001439f852b05ce0e5c001875b02de03de53f8774816b0b9c2958005072e000c3ad82c30f1a03dc14f829b053a201c39f87030a0a02d207bc2e70a5600141cb80030eb60af4076c0110ee902d60fd841116a1004612e8a7f049a050432f400585ce14ac03f8397000605a436787530e9e1a440f28761034a053c0ad870f021e15343af82ed0bda17c42fa88790b5218e4076849507fa0fcc495800501b2003c008803107422faa008c0b507d21434218855f15e215ec01a400585ce14ac03f8397000605a4367809f012207940d28761029e056c387854d0ebe001417685f50c720ff42f9860904061d4c3a7869101ee0e0c27384c3002103de173852b00fe0e5c00181690d9e027c04881e5034a1d840a7815b0e1e15343af800505da17b42fa863907fa125407688790ea61d3c34880b50a1a004654181550add00160b4852b05ce0e5c001807f03ca1d84367815b034a053c2a6875f0ea61d3c348800501ee02fc288801107ea100409385ed0be221e42d4833f093e02d2093c5110e1e1d4c3a7869105e22eec10480b50cfe19f42bc863901a6036400785d7086202f45788374821b099c67440118882004207bc00502d214ac173839700061cb40d2807f0d9e07943b0814f02b6043c2a6875f037e1bc425b81a707e614a42588a9b01ee0bb42f685ef10f220cc58b8459073d00160b4852b05ce0e5c001872d034a01fc36781e50ec2053c0ad854d0ebe06fc3a9874f0d220234048809f021a02fc288812707ea10041cc8005167e17bc31a867906bd049e17c81d90bda17bc2fa8879106618e409341d98a222294215843105f202445dd858d0b5e241c078822d027e0a242f085df0c7219e417e410d82d214ac17383970006069403f86cf03ca1d840a7815b021e15343af81bf0de212dc0ec83f30a5212c40868a9a83b3079429582e7072e000c0b48761034a01fc0a7815b0e1e153420741bf8e1e1d4c3a78691013610141be84410c6a108c008415b82d214ac1738397000607940e58760829f1b3c0a78749057a163c387414f85861d2c16382c50ea61d3c34881bf054a0a8c378872d0136101419c815b03f6053c1b08a6901a6022405d843c837f057415e82c30e961cb449988b4836b0974388416983fa097413881b50e21004617c81d91776162c2bd82f1114a10ac0b486330c7a18d443c8579106614cc06c8011074505a617c81d9177625fc24a835f0cfe15e40b480d8836b08540fe825d037e0794173852b00fe0e5c11781b5017e0a1424141b5853e06d2117c21503fa06fc0d2814d048e023417d822f04ba0bb40ec840508363032117c1e50b0e07f210ac1fd04e207940d282e70a5601fc37486cb071e0b9c295807f03fa09c436581e5034a053410a86c9048e1ba42a6831d0dcd0856173852b00fe07f413881e50dd209740d2814d048e1534373808d080a0b9c295807f11720dc436c86e10792094a0fec1a5029a09040d2814d03ca06fc10a80bf07660b9c295807f03fa12fc1428397045d12fe394877b16c2023432e82ed11a217c405c85a901a507f637486cb03fa1b241768ad1080a17d4370863914ea153450486d8876708541d94483845e1dea1d9c1e505ce14ac03f839717ed0e3e1588a78842b06fc0f281a5029a0b9c295807f042a090437481b5853a06d438441bf83ca069429582e700fe06fa180c63915e506fe16182bd017e06fc138825d0ef61c4414f82bd02ba14520dfc14d048a0904046829f05360a74374877b0e8a1c244d484050172034c2d385a90b6a17c408281bf05e50796282884303ca14ac173839700061d2416382c506021d4c03f86cf034a099c1c7870e8603133429582e7072e000c0f28749057a09340d2807f0d9e0c04387817d0eba300c2358ce886030b1c1628753071d079618081e5034a1414138825d10860b14163876d0e220e3e2018c0313c619cc33785f70af2185c59082f3195a062c21e80d686030794173852b00fe170a0f2c505034a05340f288430806141416282c70766091457989250896023421688e313de17bc2d3838f05e6034c037843c83cb100c0d2814d0a560b9c03f86810dae300c4f186e10cd219bc3388a7510f2185c31c86d918d61b445b0808d142e))))) (q (q (q (ReplayFast.packedGroup 6 0xc0c20184ef09f60e6c3ae87490c3605f4133879c8053132c1e38041019a14ac173802909f6208c1ee84d30fe21dc425b815a89a713ec08684d3101a1dec25b881089a7172408684fb0a5a201440184b796aa0df626984b68053132c002858f0f861fd43b88041000a09c42df873b02e223cc014837c8b7f09c400288eb0ce61e740be846b0fe1132e1e385bf0996170e3a884790e1d132e27685c30fea1c7c3b8856709961cea2e1c5c30f0d172629687748b8713bc2e187190e460c0c2018b488b8711e429687c68b7f00143e184790e3d16de0028cfc8acf12ac5a244cb80821f0c38f80330acd0f1e2aa84cb0b1e06641e388230eae04343af458f800a162e3e1858788ea1fca265c5550995159e5b9837d808229fc5b0829b011a02fc1be80d88acb073c64144cb89961d7c39382850ef1132e086834b88ee1c7a0ccc52b19e6043464940418996066439c804084a7258c35f40418082132c0cc856500f614ac173807f04a615542b389150695159e23b88ed1015094e02084cb0332159403d852b05ce01fc2aa82528397072c3874565922a1d2228ac5550ebd0666265819900f600143b8807b000a14ac173807f19ea155438f84770fe5066602081990ead137e1e683d9041a01fa265c04109ce132c3688c850d95132e367807b000a1b7c1e284e70d961b44133821d0cb50106265804086971ce438840418696222c118819900821dc21a5c0410da106ae5908c94808308c40cc81ab0082223429582e70e3e079c3f884fb00fe15541a541ab808208c40cc86df0d962a2c1e28b9f0cb501060d581890462066429582e70a2a153c02084df07aa235226fc4df19e5145611881990a2a06ac44687f4835714543748a39035631841038a8111421b4a28ac1890462066417384e70a2a14ac2aa804109fa159454545158a2e14ac17385150ab515961e6887e8a2b139c2368231033214541ec80ad1596228a28acc910fe1139e2368a38899b0d545b1434b88d21fca0d2c45f0349066600284fd021a14ac0cc8a2909960d2c2a684cc8333001429581990a2a1b3a0ccc199099709cc2e14199800a13f4086852b069613342738555151606640f38bcf079a1c8423c8cf083331ba437181990995139e2738a84899b1b9c26f87fc86971b444bc8ab6821b04342b38be1099904361a5800509fa1d242b284750219159e1a5852b000a01ec27d820d0e921d745d5800500f615961a5855f88ee1c3a289c9750a260bca275c259130d0eee145848d0296114a1a5c34b08ee13ac266800509de13f43888271189230fc2a7876b0aca1dd21a5c47709d6133426d852b000a097427784fb09fa13742a7855f06960acc2b38a7515ba05f464283bb10dd159e3928cd713b10d2e12e834b14ea07c438c87230dda15961bf88c5151d0d2e12e872510061c141a58a75080a1d045d787c88abf2f8c39044dd857a0b0c26e453998022efc46d82548a6b24cc63b44eb899a033426d852b05ce001403d84fb09d61d243ae84770e1e05a42ad44eb89b6001429582e709d62adc23b871104e22a442ad44eb89b6001427e852b05ce0974275853502b61c8453a8b428a6b097400284fb0a561abc53a8cec89d714ac26d82e7050a156a266c52b000a01ec26684eb0a2b1d2451b820c89d71334002852b09d62adc1e68c2c89d71334002852b09d51336002807b0d9e1b4412e852b0996133454244ff911e25fa0f3c1e7190913ae64884e680f30f3403c44e78d5e137e1e68a8a82b7056c2ad44cd83e211ec36544cb89fe296a25fc2a505461bba25bc26713a5019600d80648147076c051413b963a04ea16bcaf305ad0ed61e28626830f01ec0c3406580ca0ed2258c2a50b91056e2aa815a894f0a6c482449f84c2317a241c2a91931064e01b81928883025421ac22b046d10c604d80d28837080c49b894e8803027c01a80d684a7117c1844005800a153c12943fd8136256a1f4c47510150ece234875e86bf09ec13886ce84a70d7c129800507660fa406683fd101605a43bc43e984a6001437383d911550ece1d98253000a100406683e908d220343bd816984ce05a2207c3d719090fa620082530836099c24e8505128a19a433988790bee219c57483e9058a0b1c3a486950ed2103a20dc40108d212742828253000a251433486730cde21e42fb88670c2e2ba41f480cd058a0b1c20d8acb02d21d243b583030a71106e35c87b70eba103e4a8816702ae16fa200c253080209ec13386d0880311a412980050802140c1ec81690da1100612980050dca0f6464287768767094c002852b07660ff4405815b0ef10ff6129800508d61f2c1eb8c850ef10ece12983b300090fd62d686690ce621e42fb83e989be14ca1d9c27108d22b2c29584750f92056c3b543a188ea1b621ccc46b10150e3e376870d17ea080c6604253800a153c129437d90722af21bac6690ce621e42fb89b516422cd421a856a86db0da41b6836b150d0dc63798c290e5d0d8604d81f310bd094e129835f8aaa001219fca2311662542129c25310220ce623b872884a70c2412988ec85fb3174383428584ba2b2c662425384a611dc17e870f050a0b1c1628677128a19cc2fb8867149e2544114822b02ce2f144a142fd85fa001218ec8470a350bf6388825d15962d0a144c4770e35094e18484770d96094c142c8470cee) (q (ReplayFast.packedGroup 6 0x160e2c181f10d031dac23a87788b07160c066826708ad161e351800d0a9a1a042c3810d000a053c27d81f110151a3e086868f00091a8e3518d1100191b4e0868ad68d671d5c03d867c8d4733142a6800c8d1f01ec51446818f8604343e5467f944a2af233ec52b00061d5a332c75f199a021a321ca270eb118ee4e380050fdd18a60cc80050fe5189e216862581320bb46868a4a8c07227454c456f81322a92219c3c51752099c0968a1f062d0fc63ab810d14510cb619686588473080c11c422b90e60fc20f4ca1d14a607a435985ef045208ac219809d107e15bc4a285fd895a126c30545d7908e23aa2cbc3ff0b6d0df616282c711d60594339837d112913a608685551021134e1b1877288af318410e8008879f115c113807b0a0a17b457383ce899b1c8c1b187208967097425944578132295a1e7c227058601ec28285ed0bde177443c882b107e0a0c4da8849128a239408b83e7011e13321dac5db0e5d0e4e1c9872508f61f221c9c46f08e21c621b6c07b00050a16086875f050a1c9a19dc5f710ce2c8455181dd8c32323c0478a02829f04343bc40298eae0834002400d808200a4006814f0e521dec06682671752087432e419b8ef60f3c642414f801a29c2016c27d0a050036014800d078a31d402080cd005a28844864059858e0b14272402d805200341e2850500b201040a7833b03ba321438d86890e2e1c6439182ed033617bc016882b107e233c32141dd80520164006814f03b90cee0a78041078a14ac15e82c3058e0b1405f81dd06760c5c22f8c850cca0db43768393076a2fd21c9c3c506da1bb438b86890e36141429585ff0bde0bcc1be83b50e190df647582010ce615ac433861886db02642058bd717f507761e2862482a30bfc44c8672829f1414020816102a2053c0ee87bf0f5a1a8c34787c683bb054402083c50066066e03d84d282a30584282804100f60b1c162814f08f21efc3d686a30f8e17fc43685ef04662c840a8400d80b20104006819b0ed601ec180836d0c061ecc0ee86c886db01ec1808505058e0b143b486950ee61dd42168bd9080e0fdc1b6816702ae115a1b6c4750c7611ac298419b8ed611d45bd400d8bae0c5402c8505008201ec313836d0e321efc3d686a30f8a1f1c133842d06c62f6415e82c7058a101c12780b9001a20fc2ff8c6710ca059c0ab86a50726165a006c5ef0b4e18d417980d701a6066c006436d808201ec1b6814d02ce055c180837d03ba0d8c23a8723100a099c27485fc83bb055c0b3850500f61ecc35887f905da21a42f7842b107e2514633886503b90df6020807b06020af41be867f0c510c062828ae90fb20c0433e4629858a0b1c15e850500f611ac332842d003e2f6420383f708af115c43284970ce619c44a988670c72066c27244578c0a115c35285630062023c2d5437d857a18a21b6c0410d020db43d983630f690db6282836d08ea1b241b18723100a11ac401817d06fa119a364c5050d621fe4347c5ff131d1a06020850506da0af4340867f8e2e099c4c3846b0f6d0db603d8ae90faa0db433f84f717a51a0615e847500f618a42358665085a007c31d85308ccb1c8c401864b84ce261a31dc5050bfe10b41c088e08c5f099c4b1865e8c531c84133898708d61fea313c5d700520f3c312c625190a1c621ffc15702ce026417685ef105620fc11b894510ca0ffc11586628c4b11d41e785550c2732143934531858a0b1c282807b1546015430c864f0ba220bc43c866f128a219425484d113ca14c2306c70d18521bb2301c77506c701ec1b145e1885a141403d85d1105e21e43378b71166234522ebc0590a0a010403d8161029e11e43df87ad0d461f143e385ff085a21b42f7886916422cd459b85d6803f2bec549801e8bbf0b14163816100f61f543d986b10baf0544119414f88ee11e40a745bf998221ac102867307fe115a2dbc09911ea0bb22c7c1610d35016602080cd0052163c02c87610996243452283168b1f01643bd80590ec2163c3948041019a31122c7c05914e10fe63e9865c878f2e7c0044327878a0fe202cc029078e016419383c50a061c44138874889df11d43a8432780b20f1c01484ef0e220c9c3a444ef8e2213bc3a444fd8cd216b2277c3cf10450c9e193827109de14ac55b877306c61dd2277c9fb0de612ce14e898a864f1dcc4428774829f15543e54059878e00a40a780590ea21c6413387c50a5633c428284ef0f8e10b45fe88690df60b0c4c5829d017d053e1e284cb190a1c3a02cc3c700520104295846b00b213f4259814f0eb208343ad870f085a099c0be896d10d1053e12e81f10e461c8437681fd131623ac0a783270cd112ce392875d0ff61c14401826713160a7415780bf09661d0227ec4fd03e21c8c442872089fb1fec442880280b3033402c81690e1e09743e9864680b30334392826700b113be1e78a8a878f11e43a8876b0052132c12e87c509de1f1c44283c70df513be2aa83350f95134e43489bb16ed0ed60e783b489970f1454543c789fa262c14e80bf05862d5c1b18b1e866b127419a897486770f1419d4363885a21a2014c041019a00a403d800506c61c7c1e384b58fe212d43b844b78aaa1fca25ac07b0a560b9c0b48002878f01ec002846b0f850d8e03d85b682b712d41b1402980820f1c26580290eae1d843a8875b000a) (ReplayFast.packedGroup 6 0x2a5c00fc087021e003418d80410a56072c0c4810d156e0a843a487750ee62b4c21680bf003e1db415182a50e5e189c3798165058e0b1404c869b198208f403585d910b616342bb86390002010c2d7881901e603fa150c52b021a2adc002800d0396021c14f8271017e0a8456988df0fd90a860878775021b00340e58087021e32142a683d10c5206ac014810d053e0b543f641cb810e072c15087490e2201041ba867f017d0dd615182a50e5e15bc37942a1801a0a841e8808711be149c36b41cb801a0a841e8808700820dd41fa81cb0a9a0ffc390872715a602fc15182a5071d0ffe020858f05460a945fa83ff0a5a081c66081e9097d163e05f8ad30c8514b63a1856f0e0d0ffe39e856f0e01072e1ba81cb010d0fd60438517021e0104391875b02c2153462182111456330405f82a50e050dd600682a107a22a2a150c087021e03e415080298a560b9c10680030a5600a2150c041019a021c28b829f17ed06ae295863a81f31b4c38f4087801a021c07c81ab07a232143bd40f9810e03e4020810f001a0f4464288230eea1d243b682a1017e0f3c55e42a18ed21a543b682a10b2e175c3c342a18ed21a543b682c7058a0df439782a10bc21bca07cc00d010e043c17380f90792208c1fa86b28357043c00687f5083600141e4807b03561dea19dc07b0a0a19a443c8ae90ce6219c39187f90d6a1ed419d837487eb0014296807b03572a2c28a40f9821e14ac17383f519e61fb43f7867d15a602fc14e80dd910a1bfa043c0dd021e00341ff83d101f206ac4038729010e1dbc1a4c46d1019021e0208161010e02fc36087bb0fca003418d87ff085a234c16382c503d21d1415087090b1e0cae435802f0c7a15c4224834913cd07a62168aa5167602342fa8639197d06ae07c800d021e0ffc06e81e90ede043c02080f9065606ac38d86890e2e1a3417685970bae0f3c3768d010e191a3638b86890e36010416182c7058a0df405f870d05421bb42f0cbfb01321334339816702ae17dc43385bb09ca0bcc03388c283570104282856702c2021c05f84cd0bc21a340d582ed0bde17c42ff87338b522bea346c73705421bf20d5c2c5058e14142b38161099a17843c482a10d1a17fc19d85ef0ce606aa266cbfb013227ca195ca670e4507a602081e906561c6c34487170e421334569837d017e221438682a10dd90cae0f480410a0a01ec2b38161010e02fc1958301110a17841b1823308be1e2a2f0c6f905421cca119c505085a2f641fb840700f6007c44285e104651e2e28285670f120a8423687408f1311b438245bf8bde2c82195c7d50f661ac439e886d05421c020f4c50500821c8c3fc86b50f6a1f640b0832b03d216dc39f8703054202fc1138853079e26f42e8882f16422cd457685dd0cde0a0c4a2886507ca12a4591432b82c21f643da86b500820b0c1be833b017e1cfc33982a1128a21942df870281f300341ff83d101f21a8c3b040f987fe03e4387810f0eb614142b3832b0eb200343b78aa086572b4c05f88850b0d03e6006810f07fe0f445458789008200341ff80cd14ea243411f832b07e61c4428280f90a3a27ec42347898e221dd407c80bf15a61dca1ffc10f0a560b9c1b6810f0a2a0ffc545877b0b931dc4296c5c9000914563ab875b0ec214b400243ff821e00341e4841b07ea0ffc3ab441b8a561fd449a800487ff043c28283f50fde1c7c3f6856715a6221421980be87eb14ac002852d138d0376295810f05ce037219cc5550611066e2348704821f153c087851503360ce2087c00d0672103c5bd800d0672103c020810f07fe27ec282807b07e90ffe03d878b0f12106c1ff478b8a0a2ba4303867887ff1cbc15086f30b6e1da434a83fe8f131db434a87690e3a0df43c3c6f305421cba1bac1dd06e91e0e00c868d18521a1219cc0410aaa043c118833910221ee435e87e10e4e33342828755017e0b0c11383cf10a626f45908b3515da174441785710bba19bc141894510ca0f9460b47558eaa16dc2eb85ce8eab1ee435e87e106760df433985cf128a21942df4339821e0ce4020807b0a0a1d5405f82c307e91d5623b871b0d121c5c38e86ed05421c341be841a8e3b14142d6867310ce17dc2cb82f317760b1c5f64515821e01ec00287f50a2a12da2dfc4a90b7d14560878041096b141403d80050f621f4435680cd0b5a19cc28a871f08d212d228ac5f70676288a087c54f021d0a1623b8724821f0a1408782bb8a2a00342af840f0e91043e0068555021e02fc15d8811157a17bc41f89e307e60f5c56586d7847e0ea215dc10f017e00341eb82bb0d472a2c3bd43358dda0abc38642bb8a2213a455e410f853600342aa82bb021e1d0c19a870d081e1cba15dc00d0aaa0aec3bc83f184ba2b2a15dc00d1226080c17985ef107e253c19c42858a9e160c15d80bf058615541f882850fea1bfc3f982af08361cea142c00d0aaa053c207828487e3144416183f1157a1fd43f984e98c0e17ba1f8cbbd09d10aee15d829f07e1161e21986f105421cb2219c29d05361bba15dc58305360aec21985838eae043428a4433801a0f5c14e88230aaa1bfc14286f2857700341eb82e701f60aec411855508660a140a744338fea1c7c19a87f2820f0e2c0838a00801b010406686a30b0e10cc351800d008215342c146278e921dcc3ba86270de5))) (q (q (ReplayFast.packedGroup 6 0x7c15e89fb06fa2fc2002c02d005200341e4882305ce0014347854f0d650016002802d005200341e48823021d00160168029001a0f2441180410b0601ec00287f5096a12da014c00d008601542a6854f0a2e00b41e888230a5600a455b800500821dcc3a4876d0d2a1da43ba8779085a016431282ed12220e0c0db40598052003402180550a9a1de400f854f0eea1da434a876d005a0f4441187490ee6145c02089fb00b20cb43794059858a0b1c21680f90412040c02c85d9098618e416b4055801a010c01683d1104600a4020877b00aa00b4006804307a2208c01487490aaa1de424e89450ce617dc3b486950eda010438e86f305da1da434a876d0d2e01041be83b480b30b14163842d020617442ec88790c722dc428682d680ab1dd43bd86970ee61d243b686950ed2134c1be888506e227ea021c52b01aa00a601681f1001a00b413388df003e14ac35780050086106c2a7802901fa29fa021c52b0d5e0014006802d04ce237c02080cd043a007c20781ab0052010c0f7402d80820154043800d005a153402c80cd121a0c4c1844059810e00b400680550a9a0f4400f876f01ba1c94393810d001a0104066805901fe02fc4668a88821b322453f40dd8082003402a802d0a9a021c1e8801f019a016406e80ff017e1444332820705e217b42f788791056214c4c440ff98ea03fc21083c30a52002424381cf097503fe07f8453029602c45d9809281ff0d0c246809281bb007c043802d001a0f4463a82e4817b05144ec4059857a0b0c1dd80be805b003404383d10082033417380bd005a03fc05e80dd00b21c8c39082d5085a0104387868b097a189430640f981320b1416382f30bde17c42f985f5105616a43048639020614bc06c40dd81fe01542a680bd01f211dc06e40f981f201643f540ff808203e406682bd058602fc00f8539051903e602a854d061103763fe875f199a10b446940bd801a021c1e88a8b0e2228fc02a854d001a021c1e88a8b00b228cc05e87730ef21ddc2168aa6817b007c15e83bb13f5021e02c805505ce02f4043868f0d6502f602a854d01fd021e0068a970082015402c801f0a5606ac01480d501f2033412e8a7f09ba07bc0468a9905f605042a681990c52001410387ed0d5a1ec464182f112b610b437f85ed0bea02f443c863910362c2202cc54f00ab01640068055010e1d8403d80050fea1dbc086408780b2003402a83c90d4501660068055010e0374087876f008203740068055010e043c00f80590786053c38d870f02b60bb42eb83cf11961c320adc7170d121c6c02082bd05860df405f870d13be325c571414f829e0bb42f7882b107e278c1f98bdd011a2cf4550414f801a0f241e18c75003e0af416180bf192e0d14228800880b3010406e8087029e1c6c34487170e461c3c376859717f6102c04c84cd083a19cc0ab81670bde219c2dd805905e6019c082414f810e03743c48a6708da19ec3ae410f85ce1acc002807b0a2903760068055008203341e48087151603744868313003e053c0878710829f003402a83c91516037400f80af07862f741f9841917320af40dc89fa821f1bcc08782490ee9043e15e89fb0a6a102206ec00d00aa0f240438a8b0b91021e006805507be0ce202ac05501ba201c39480870ec20b9c295800d005205843ff8675017e10b436087bb0fca1b0c1e888d3058e0b140f4855b0e8a136c0df8041001a0c6c195869a821b0d2439440dd801a021c02a802907a2010406682e7005a021c28280550052010400f800d0a560b9c087855b01ba1c6c34487170e461c84387836315a610b415e837d017e34145ec870d089a1bb41f98c9715c60c1c1c3815a81bb14ac02a82e7010e043c2ad84db08be083400280dd00820584086814f02c216dc3da87d90676251443289e30952104c1f088d2821b058428280410586043405f81650ace133418085cd0465059608681610d6a1ed43ec86b70a620df403182050e7e33044978702821f021c02a8041021e1c6c34487170d161c8c390870f15a610b41b180bf1a0a0df4306410f810e003402a802907a203740208161021e299c0a7c3630faa1ecc364410f82c21414020810d14ce10b45ec83f307520234477818d0d3104360b085050faa1ecc35887f910da17fc2df85de81bb14143ac86930eb6159c569842d0e5a02fc614891a80ab0104043800d019a0b9c02a827d1595015602a8a3d0e51015619c845f001a01042aa83d70a56021c10682bb00aa1c6c34487170cee184c4a2871d0ce61bb42fb82ed0d161c5c344871b00820df42ed870c80ab141402084770d7a1f846668755017e0b0c1e7885316422cd457685d1105e015443c866f0c9e14cc43284d0810f003404383d1021a2a2c3bd87110a0a1dd434b87730ace221439780dd0de5043600683f10e2215543eb40dd8b2a0022043c52b010e035655b80050ee1021e00f8041019a29fc12e8a99028219542958ceb0009010e3f68c8301b9007e0068041019a0b9c0878087003e0f240218c8510461a3c2a685270d662f74486808d0626035457082a5016103561d9875c8087021c00f804305ce043c34786b30a9a00343b783088087003400f808700820334295829f017e0b0c288804305da17b443c80d5121a0c4c67b85330eee131c60640d58082033406a808681ff053c3b84043801a) (ReplayFast.packedGroup 6 0x2f1440d87ae803b150400687610ef61ffc15e825d0a86204400e8a1b0e5100763bd825d180d0056006877a80231014080400d800a004400686c50fd21d8c3de8311101200741608a01105e0054087409f81b6203a00ec005001a00443b18795023e063c208870b003a1cac0aa8c8c803b0af41338058801b00741c5800d00f60284021800d01da03e4006c01d0716151400887530d221d3c3ad84030332142c15f82c113422f6428e809f0ce619c42bc86390a861d7c5a9897f16be216c2c680d7076200320ccc0110a8a1d6c00e83af023e0af43a585430ebe100c0868cc9133904360668267049e02e4600810d051a161c0c8c203094a224a0b2c46d0e45057e10382f311de04762f7815f107e03740f2401d8a8a0074188811d023e0af4317834082ab028455240ed8a8a0c440c784110e0602fc58a854506221ad43da87d9040603b208ec01d01f30c44498401d802215143ad84030d221d4c1cb80cd0a86333c00e850b057e0b045a9851d0ce619bc33885f70af2185c31c82f3178a32b45f7897f087a15fc20080d2803b02fc00880cd0a8a0e5c2a18ccf0eb6100c3a9811f057a00140aa8427023a14fc00e82f30bde20fc07c80d50c59055649281550c7a026c2fb86f112e21882021c50b0085056e23b871881d704740754145883a17ba0a1c66f17cd0076008875f0ea60af40ed8203003a1d7c1018cc90e5a161c13389870b72277c26b411f8022047c3a483110ee9047e21f8005196903b60c7840d0142087a075c119152900562f8866f0029022e12c882680b3258c324401581aa03745f382f28023005415e80bf057e0b0400880050efa097412686c7017e142c1cb80cd00b22024201851d17b219cc33786710bee185c31c844b06ee022c400838b134226441cd808d0e160bfc5b0859d0e8e2cec39584eb03220c64545832f07b9022e404840304ba1fa436283af14ea1f3c63585710c6210dc181838c80b300143be825d0d8e02fc2858a9110020e2c4c8870b0b3a1d1c045872b03f6155402c8812811703fc3be4011802a02fc16082bf057a151404580eb135202e42858543023e06f4076814316a6076458f80108287043438340ed855e2d345a980ec823f11dc2858805023e1d0a075c0eb037a0e5c066806d14fe2d8415780b281d7097412680bf0a8a142c28b82e7028603ac15c80ed03de29fc04681411342194a075c25d01f603ac07f87210e461c6c0fe86891342100c10184a5011a027c28e8b610ce619c40a685cb0c7207245af84950bf503ae2a180ea828702fc285854301d603fc39184030a3a19c431c897f152e1c6207fc25d11b903ae12e82530e4d022e15f85450a161db43ba84030a3a19cc2fb854305e61de41018b530e5e007438886f3010f09c430a4059894a254a00ac2bd002a0dac02c87d9010e1bf404d8154810f01643ec829d05161aa41b58155011a20741234059800a15143f440458a76196200bc1db1299005600a84110136051400a827f000a076c086811901fd005602c8015010e129466f8005057a011414580ed0a8a005a022c29d008a1c2a043c059002a024415e8005010e022c14540918956337a045c931002d01162a28702802f143c3be401580b207ec0ed8201040609fc0028015002e011406a85230122046408e892502aa18f431a809f0af220cc4e680d715de17f42c083250069011633986710af218e457d8bc31249005e4988164802b06140ed827f057a100c1fd840d197205940ad894d0232050c0cc828d011a0a2c0cf80eb01a616942d385c7106612ac5ed808d0a3613d4279808b073e011400a8017038d011630585891062011409e81c7177219620ccc165028602340f94143830a0a2c0a180c08123035404884ad0a45061614e870b0a861c1a0b2c809021f155440940c18a8a197a048c20104062f6c5938543164901460028051021e00bc16680910182269a0adc7b50f7a15243dc4087853a021a02cc2bd00b2056c2f7816503b60bca0adc09b000a238c0ad4165803a01620adc4110b6a04040758927029f32f439f401d8822026c00e814585e617bc419883f1332217a00ec10d003a104404d81450ce619bc2bc85bb0c2e036408283a300d6002c1a98b7e828b043400e84110136217c29189990c3615e42dd80d9020a01ac005835716fd04361b084f312f903fe208809b059a179c07c85a715f60364035859080b310cc15e805903b60bcc2f785f10b52053c14880ff011a238c4b4810d04ba29fc126801102820612086c72f0de61dd423b81cf0aaa1afa02cc10d029e0a440a28119023a055400280d30b5217c417982070866016417e815b02de155432f415b94fe13220aac8e30c6a24920a2c005029e0a44086827f0289053e2198322828b043c3c1894c821f29a441c8b20821b023407fc43303de133a07cc83f01aa20cc28e8523139a2bbc28383510ad103762068790818303041ac85e881ab14240aa40878e161c0c2a4870680b31d1c39f85490e85015657485050fc9010e11389fc805b11441a2402996ca158a00fc25b12dd00364f78657045a241a002c041001a0334016802907920014642801f0a9a24341898996803f003401680290792321402088230ef61d243b686950ed2007c2eb859705da1bcc1e78a05017d007e006802d00520f2464287690d2a1db441187490082)) (q (ReplayFast.packedGroup 6 0xcc022c76306220112019c0050056155440480eb001a09742a682ed102a29d42f885f50806210c3e785a90b8218e408f844b0a0e14240198b6d01ae0de408d88fe81f300140158555101203ac26d800d0a9a0bb440a85ef0622210c47187630a16023404d8795030a1052075c00500561df2022c54d102900ae015809b001a151402280f901d6150400687ff100e05143b040eb801a00ac04d854301f205040028397019a097407581f10a8230f40f6810102aa2402075c0eb028201142a2802b06321014006809b072e03341768a8b0bde17c42fa83dd106616a431c83a301b2088422540eb801a00ac04d854501f2150440340458282151401580eb03e2150c0838045013600143da87d90d6a1d6c402872302be2602083c005028203ac2a1802b03e2026c006825d14ea03e42a08c3d14da0402075c02b0a86063c0758045820e0f24202809b008a28642fa4107880a026c00682ed0bde17d440f863905de1d7a075c18f0a861514015809b001a1d6c0838723042203ac17441078a8a0504006826714ea041c3e3418f801a00ac04d8543031e03e4202814104ba001453a8541187a0bb427f87cc831f1514401814104ba29d449d41558172081c1fe41459a1220d417641418056026c00680f91671047e44882ec821f0514176410d81362fe2083c3031706263a080c72901f3104417680f9084617ba07cc1c305d903d6113876480b3003452c80be80571504015405388f21c9a015c00d005601643b080a10ef60bb452c85ef0be202fc41585a9025602e4480826700a501660158397019a151402c831101421ed43ec86b50a86333c02285ef105620cc41f8951149e037427b8b8b03c903ae2f7882b167901660068397019a1d6c20182ed0bde20fc2918543093a333a022c00d05d900ae00680cd00561c24022825d0c461d1402c81fb05d217c42d485c116da00cc3e685431022082c53a83f880b300ac022825d019a1ca42a1881118a2276a022c77b005708c4006802b00b201142a287030a86100c42182ed0e0e142c2f78207017e238c449808d01c312942c381ee808b00342a28543016a02fc285884316ce011440240b584ba318416c829d0516207453f4059805615142a187790eea081c201899c805708c4006802b0dda150c3838059016a0ebc2a287030806210c28580bf05b20432065c2d9049902d62a1870704e2003466e85450e06100c4d7897e80b31bcc015c02b00b1028e3018a7e80570034015829d017e142c4218545163e150c4028203094a0bac4208c58805700340f78545011a00ac471898e80b3003402c829d017e142c4218cb280b300342a280b505da17bc471808d039a1c42022c4a517262872015c0f50e45005e46486be802b318412c868a801b005c002800d002a205415e89810a9a30f401580f905621d1c3be8971135217c405c85a9086100ae202809b00560e2c1d78005002a1ef43f486c50ec6083465784e1103e26cc66180eb0c3617bc31a82270852219c2dd80a305e5005e00a80050e1600ac1c583af001a20543f482bd019a005c292854d187a01143b1820d014203ac3be80590f2a0afc1138aab10c62e040358207020e216a02cc92d0962032c12a828b0912088a022c2bd019a1df412e8a7f008a2a6200bc02b07160ebc002800d002a20543f486c50a9a30f402c8763041a028407580ed0a520fcc40f89b30bde089c5e2801705e500ae002800d1302005440a854d187a04043b180a1057a00ac415881f140225443ca80e10962321a080c005001a005440a81010a4a03e615e80f904ba29fc126804582820112080c015000a01643b180a1001a20542a68c3d021e14a41f98100821f00140068981002a20542a68c3d0ec60284076870b080a040640f802a80b30054002800d057a03e412e8815073a0e5c066805903d903e600a80050ef900ae00280150f7a1fa436285ef0b4e0bcc0ed802a81db0a9415a87950e8e080c55540158a82005206dc635088900ae05080d901a6335403d802b1402089c55585d10bb201ac4258571087a12444c2402b800a25341668bc50056179406d85ee80a72cf43944051901a11bc3e64015802a0284028800d00f60e2c075877b0f761f943608543102203b402980f903c6076c0ef88ef14160bcc2f785f7105620cc2208a4f142e0d3c27a82291062116c2c940f9801a1eec3f286c1000a25341668bc5041217942f78a0b01b71a945d24053801a00144c04051801a20843bd80150142150c40880ed0f26014c06d80510e12169c202881e80a700343dd86c10142014c0ed8a0b05e617bc2f8882b0b52110452780d30452166a076c0a1001a0af45008aab0bb2081c4af81bb0e51036e00682bd04fe01442d485f112e22e1c3a24051801a1dec00287e50d82028415e8cd501a6253405c820900a2322c12740158a820052032c4770dd9007624581eb09ad00560068761003a0ebc00a80cd001a0af44d48c010172001412e824d0fca1b042a18811130203b43c982bf01b6003412e82bd000a09344d480b9019a30042a18811130203b43c982c1057e1eec3f286c105ce03ec31180ff0e8a30dc3948971134e17bc2f885f5005e171c2d486390b1a034c24a890700ca068c5a040ed801a0af42e989270e120a3c3a240db8e12026c21884050b4e16a42da88330be218dc08283a312e2) (ReplayFast.packedGroup 6 0x1da434a876d0026127433985228193036c16e80c881c3034c2a18545002a0c9c3ba80e10ef5036e06d8138810f034c066808704ce2c6410e80ed1169021e3bd80d3002a15143a482710a86021c46f80e10ee903be205897e81c31bcc3bc80a30ed5036e1498463035e135a069c0150016033438f87f501a6023406d80eb0eae225c005871f002a03ac3ab86ff0a3e02fc005871f04ce1ec435687d100660af407040eb82e22d82069c00b0fea034c06d40458066011401540d3802a002c38f80d30f621ab43e885450fde150c3f980eb00660b0401a40eb84ce02fc16c80e192c6195206dc00b0ee1034e00587b10d5a1f4429587570a862e343f980bf0ee22dd437f88a70816019c17685ef0bea20fc31c84e30a45019e15e82c1135202e406985a70b5216d441f85f101de0bca009c1db0132219c2dd823d046e230c4e282290026019c08a84e4810b07e4104894c80d7089c03d86690ce617742fb886705e608d4104858d09ca16bc09f885d050e0e4407840638a161f9c424404585820112028c0990816107406d40458a1601ec4248aab105e19bc28d8a6f0722010a01ac84901b22aac417840707ee050a019c2270a160bb42f685ef0bba20ac41f82810506212441b88e50a3604fc240808507ca0274331402b85820afc1138aab105201ac2d54015805615042a28543002a1bb438687290e4601143934015805615142a080e10066099c0f888df01d6005401a806300a21d1439f87350e5a102c04c897f01f3107431a40358a861504295881112621ff438387430d7a1ee43f080350ebd005601980cd01c203ac00a83c681d707c413388df062e0f145c78c750a7a2742028c05101d503b600a800881d708e43ad4051808a0142031c0630e0503862a0802b00161bfc39d852b0fea150c45387f3008b102c0c840358132102c01a841d008a220a06cc8e5109a212205ac90105b2258c4e54033816a00cc2a08728806700ac05a86ed0e1a267c25285130bde20fc291840b006502d62a0802b0b4632cc03180b50e8a036411c876081b3002c3fa827111be276a05ac40b03221cba051c49d0b41018e00586ff0e121be434286fd0dde027c378827111be11d437d402b8a82018c3a285430e861274031874500561c3413385430e86028c15e82d905da02fc59585ee8147261c234874080c700ac03187290e361c5c34480a30e1e1514391809f133d028e255800b0e3e12cc05f850b12a6080c4cf404581b20112031c0630a8612ac250881080c700ac03182670a86237c29580b501c22c6418a84d501450386015826700c6150c46f898b01fe0af417685ef107e038462c89da81c3316440840b58056018c133854511be194449840a38476028c4b885f10bea16a431c8afb15e602d404f8050816b1eb423787b68147204435e87fd0f721f8401ac0a30069018e00587f50a8600ac00582e70fe630cc03189530eae142c05a80be81b312b424d850b040207d40e08781106e2f6441783f70be22bb444d40bb8c0a14243c240298d4a00a2022c4ad0936027c03d820103ea07043c080450ba21764417861d12be18e42f88449088a0bb41fb894d0bf2046430783b901ae01661908384808b08d430c84f50c0a0fdc5ec4035806a0164179403580f608040fa8045006a1744417861d0be219bc176851b179625342798874808b01ec27a84f70a3619a4339861d0bee0bb45e58875129900d603d8237046a02740478153017613942ae842f0af600d4022851a806b19a433986710c3a15e431c83b901ae112419080348147142c28d89530ce608040fa85f710ce2bb442488370b1a02740478ca2813f1294101805912e100ae2a0872f0056027c3a440458a122f6c28d852309ea101c022409f8ef61cbc2d18063895625c410185ef12a620ac27a885480b317bc4498953141620ac20383f709ea141c022c605005308dc04780288057002c388877b0b4600ac2528203172e254a019c5450e4500ae14e82710482262c07e400f82ce04da006c439077d002e0158005001a0bb42f7882b00161cac0078b110ec5003e0158005008a2024019881300161cac23d87cf001a0bb42f788330d8e0334007881501d62a5c400838b00b22a3c385405984ba0acc051400f846200ac00280331026002c3958207001a011440482ed0bde100c5a988e311261df43ca808d01360382005c0050056011440480331026003417685f50c7212542f885a90bde20cc41585ed0c821ef436387e90d8a062404f881500161c2c07c876300f6028402c8a4f12a2110409580d901da285c27b8229001e1df405c8965106215841338251125a092c2be817502fa01844078063098200d418f84608017003417685f50c7212542f885a90bde20cc2da85ed000a00ac3de87e901361014008810510fa036457582f912fe26641f3800b006a216c2be85850bf2011c24c81a1098a121207cc271056631e204fc02b05ce145c2ad404580560014019843f01f21d8c04f872b008a260207cc02b000a00cc409809f0e561df423d83f10f9d027e0158005019a1df40b4840f013d0116050802b000a204c3de87e90d8a0034511811d067d00ce01580050aaa2024019804500560014400838b0aaa2024075800d0a9a0bb440a85ef108620cc4718a8f0a1602343858795053a07ba019c0050056155440480f90e56)))) (q (q (q (ReplayFast.packedGroup 6 0x101c1fb85d10bb220bc5ee83a90bba21e431c866f0f421404022402f80522d643a687a71842150c613836d165e00cc6078c2b0daa00bc026c501078a0f440268798808b0b2c0228b7100e207444a2404d915a1f4c10e87a508e61c52017cb590e9a1dfc11380fb037a1a743cd8797009a023406c8237115a101c2e8882f027a177443c866f10ca00bc6428714809b2d643a68059009a22b42288ab308320ea202cc77f044e22b41d483f30832107c4de8ab3029a06cc25781d480531d9c02c8c210f4e150c01986d500521cc46138c0f185601a425986f7081623ac338863910e201ae26587a080d3016461087a70a8600cc36a80290e62303c615879f00de000414e86f680b31d9c3a68c210f4e150c613836d0e6230ac02c83d1190a1c540ac88eb02a22e9a02ccc210f4e150c6138c0f0e6230ac3cc80590f4223ac3348879199611ac15e87a508f2192c38a40598f320db41e28c8515a900ce008803280531d9c02c87a70a9a1dfc3988c27184201a438a806b0e9a255c417866f005101c646f879917520e04091406f984e30ac28287a70a86303c610879f06da100c023874d0f42097453f8a75029a01443cc40698a8601a41b6874d117629fa034c0cd00d101ae4fc8a7e80d3099c5d4821d115901663b387a70a9a0adc3988c27181e30ac12e80690f3e237c3cc88eb175201643d040698f4e153415b825d0e62309c6158505181e100c02380690f4219bc53a86170f3225cc37a805080d31e9c2a6802880b319a443c8ccb057a11ac3d284eb15a9011e6078c03184d0046008888d0f3d00465e78799008e004423a8c2080231e6418187a300b225043d48403185a0f343d0838b0736185c3378011093a308a02cc27300fe28c403c8766808f023405486f7115a08bc3d189770c2e19bc02387a914be14ac03f84fb14621d9c3d2818112a9011e0088bfb093a3092008c945196e146c291850b08161dfc66c86f68003104404d879b0f2e019c30f85a70c6a112c42c806b0c36185c2dd866f002204144738bfb01aa148c28e811700d20d3427684f30a0e182c2fc85890b66183c31580f3086e0004044804701a20edc252805880d7026c20883a300ce043431a8859084e169c04d8abb0f420efc1e4821a80cf20cc41f845480a312ac29b4049800a1fdc00586ea80871d3405882b50f5204f40de8715011a1a743cd879701f602ac0e786d50efe248c2e8882f0bba21e4337804313c621943308355005d010e07d8923105e19bc03d83970f361e5c4f188650cc20d5420983e3008500be03d8505044e011416583f70ad20cdc30585b10b8a06a42b88287005e03c404489a2808b0b2414081e10a6500ce03f807b0e99000e03d87ab09b6303c610840b17f6000c338863910e21d9c58c87a080630014508402b80da095a014c7a90e6223a43bf401b8052058c30c40158a82004e00d802b0e1e1ca400980bf00621bb404c80850e421a2438b871b002a06f4022403180361ca4015870f010a1c8400980bf0a161a2438b871b01a600540de80fb0a8a1c8c0228033011a027404782bf058201441e8871900ce01ac1bf851d0a362f941fb840714de182c44d82f30b1200c42f9804900e1019e00d899e80a303ec28586890e2e1c6c2a1872700d62b12015c02b003602143908729002602fc28586890e2e1c6c0698015037a01442a286ed0e46102c4d68bd90ce619c421785f70af218e417682f308960af415f806f135220a405c806712fe035c04b885a810b006c3948013017e142c34487170e36034c00a81bd078a00ac2a187270b5a19cc2fb886715da021437682ed05e60afc104810315161c3a042c50b0b5a19cc2fb8aed10ce1a2438b871b00a21c3c1138849046a02740ab82f3178a17aa028c0fb04ba0cd44c540138056006c39486890e2e1c6c34580150a8a1c8c028870f0a8619dc61486ed0132102c08785231126004c339405184ba1842015c7110037034c0668087006a099c02880b5043a197413380cd043a02fc2a18015037a030400d809d011e00ac04c86f90d0a1bf43838085006500ae00a81bd017e099c066821d0182006c047809d0a16089c03d80fb00560324070808505da00cc39985f0810b142c070807b044e032415e82bf0582192c66380db0109038657986070c69036e23486b881932b9c27e40858a160212015c2670a8602fc46f86bd0f721f843e58033057a261c1cc401b8a16089c03d8aab109203642d585d10bb220bc20383f700362b9c31c85f10cde2bcc57682ed17ce00aa05ac0d3163200d2028c03504ce02d201ac0870192014405f80f50a8a150c3b486950eda1dec3bc8775172e1dcc01a80330132027404782bf0582021603585ac80a3021c06d827f019214ac2a185450eea014404c86f280a31a543b686f30ef61de43b9840b093a01440878893085e021206dccb10029032604380d30a86151406480bf01ea1dd401a808d013a2f741f9877b00f6142c47286690ce62b9c2fb88670d2a0bb457682f3046a0afc3b6877904121b7201ac237105e17c434a8aed0ed21db43bd80350ef1003621c822b0019032606680d30a8a0f142a18087002a0c9c3ba80e1019204b406d8313034d03261e28bdd07560cf41ae8425087200341f680c9171d036e066808d025a0c4c3bc80db021e102c37940db8336102c20e85ef05e6) (ReplayFast.packedGroup 6 0x38e10b89b8806f06c40e78092800f001c01b40e1800e22c206dc007078d035e0038c28810f001c04340d3800e04c202fc00700bd03460038212818b001c09740bd800e083a05bc00713a902d600382da80c3001c03040b192921d9a004c007001102ae23c8644803b117c00e409f88be0892017c1e7005d025e1ad802e811305e401740878c0200ba037cbff005d01ae4c3802e80d307c40174067830600ba02ec181005d016e227802e80b305f4017405788ce00ba01cc465005d009e22f883a804b1134017402388be0c6200cc45f062d001e02b803904fe1a5c02e805b004a008c003852b00b1001e00c80070a82192200cc01900ae1a7a00cc007000a1924033865b0d861a5c013825d00261a4c003865b00321adc00285450c91006601c869700320af44f84019844e142c35086a900320bb42f685ef0bba20ac41f828103ba01a428d402780ce009c34b8025153101a6240878480cf1a5c0128023179901661718254804f1a5c0128007004e195402b88ad0016255434140578d2e00940118ab8804f009c01183c5078100e634b805d00b6015c4df8023004a2b3c363800704aa0b3c00288ac805f00bc0444037807a0314055866b026100be01c802f0dca22dc033402f806e1e9401783f300d2202c043875d0fba1edc35c800500d602c440785ef0a8220ac41f880d0a46077425184930a3a1424302403780de1fc401783f3010e1d7402c8099013a023c01b8705101a107c20c834508fa151c407850513c619a43388639101e00bc1f980691016021c3ae807b0fba1edc35c844b088a0dec215883104521a1a02cc02f07e6021c3ae8551101a107406c85a70f1e1ddc1318abb121100de043875d0132028401b403980d20c2201bc7f108421c12017c069061200dc406802f0dca021c3ae80390a8e203c02c806910160c443ef87f10a0a09dc24e851b012e19c431c842d15e100e6034880b006e2034043875d005e1b943ee87b70d721e94035809f01621d042f7882b107e07745f2878509ea142c11b878f0132085201bc551016900be02c802f1a0e1fc2017c0870eba00dc406807b087e00ba01bc03704f2021c3ae80590eee02f41ed80390e0a029406840398d7604d401c80e313aa030c4ec80b700c102f605e80690726202a05ec777006e09e467287fb1806034a01bc777010e1d7403d843f00fe02f401b8269072e016406b87c907b60394062896681af021c3ae840300d2202c06b8705014a03e407740d780d2202c1bf80d70ce218e448540d7880601a440580590d76031c291878f094a035a01bc0870eba01ec21f807f00d2202c01b828481af0dbc3a040c78806239205bc17f0499021616082bf1362239201bc2650d7600dc04240ab8796039a033c7c900d20fa202cc0590fe202ac03383db016e00f40638966816f1fc4043875d00f610fc017880d0806023405b878f044e2394339886701ad02de39280870eba01ec21f802f101a1fc4201808d00d2202c05b864d0e8212940ac89f30a4502de04380b681af021c11b875c81a3100c043875d0a4203445d889ee81a3100c0684067810e1d7403d843f005e2034201808d00ce034627a84f31365019e20187c900d2202c1bf80670c6a110c213831713420ef43fd40ab80b21fc4372806f810e002c3d28551101a0c443ae406384ee29d2017c551005d0166037878f00c61e94002880f017a0234043875d00b202ac382840b01b10166034880b010e1d74561805880c701bc3c7808d00d2202c043875d0aa2018c40640b180d2202c4ba806a80e3221c4bf406f8eee021c3ae806f0e8203444068069101601c437287dd0f6e1ae404f87a501ae0a6405840d793b2098c1678963028d034e2a3880e81a301bc038808d0e821b94043875d0aa21e94552806a80e301bc3a0877713b202ac382808d087e021c3ae80d10e4a099403840d1810e1d74034880b03fe056411e882f0be219bc022880d0aa20bcc3d2407180f605dc065892100fd01be3268705010e1d7403d80b100de203420589d9011a01a440580870eba1274291867310ce08f448f807080d301a460e40c9905207742b540c1895607ec44940bd8a822032034c00500d102d63d280050a82203a043c77704ba021c05e8240810f021c044c8030ab215140604087887e02243f88087052a0aa415582a70f1e1c1440687410aae202c022866f0c2e2a2c05a8b5d0f9102d61ed83c915621b92044c6bb011202d454583c5078d030640780050f4902d61ea882481131c9412e8088812f237c3e4408991be22f2043c7a5000a203c1858005101e002c37282850ada150c1f487c8810b0b8463d407984ca05dc0c984f080e31c94355877680df15442a7802e80d7001400a880e80d3150c4074059802a1b92007c00f0c3101360478434808b102c19440438aae1fca016c3a7060e00b2019c269018a2402014c54f0a8200a2017c54100fd00a61b687aa8003000437b40038ece30843d3854300661b546138c0f185600a437b802f0e9a000c4ff84cc805f30843d3854300661b546158c0f184e00a437b80010f3e102c2828bd9085a01aa014c7a71842309c014854300662d643a6836d009a1e9c6158c21181e309c014802f16b21d342a1836d165e1dfc0198c850e9a1c540b0869f008a010c0044045844e01ec282869d0f361e5c4de823507e6)) (q (ReplayFast.packedGroup 6 0x3c43b180051152037c3a883c90eb20f443ab80f30d9e029c0788763000a1d342828b5b093a155c3af40f38ea20f6c06f40f181e21b3c2a1875f01be0f6c27740f18a8e1d34005807d0eae037c1e885c281df31bc2ab85430e9a00143b140df81be1d3400287630a861d7c2af807d06be140a06fc5570a061d7c13b855e80a31414201815d00a103766158005187a150c06f40cb87de030e09480ca817311b404340b78a0e142405c407382420182018c72f00621cc406e80b701e100c613180310e76237c03980ef0e8500c601887450a8e1d1c13180f318061cf40618a750e6900c628b803081e7027c3988005029d037636680dd01e31c3403984770e8503be23a873480631d140188c3481bb09ec06183330e69030e23a80730e8502de002807d0e8d01ce2a185570e8e0014398405f924602fa01dc05900d6097c16980b700be00ea037c72b179e334a011c25b139e00140618bcf0f9e1924235806e800f001c06e80730c89001e0438265007a001c46f83db00460cc2072c3db109d038e3a484830de5037e681881481b7137c28140458806028447e84f511f62662015cc4b0efa00ac06d86eb00161fdc004817704b22e6a015c7ab01be01140158814808b038c3d5402b8e161eac1b2877d03123044022802b0e8d011602284a50cde168430b87cf0efa096406d86eb11be29d43fb810d1001038e13582ab18f1037e154826b18f1036e137856d0f9e312c06d874708ea204c47980df0a05036e2b6826f01b50316062850281b71f3c07780e30f2a336438580db01c903be0cb87ce81c7153440a84ab0a16146c33780e301cb22343fb40e389560c0c071814d08b9038e06d81270e15036e0cb83030082153420288150956148c33786170a060e6c1e6896a8177001438a4035806a02ea064c0350191021601a808481ab00d454f40d3806a319a05cc0350c0902a601a856a812f00d44a640298aa200a202ac097088e02a404b8055115a0abc66b409781520154054800b0cb605bc1578a7f0107002c36840558d9a002c398403581aa1f9405c87d10106100c58e8635107e272401a80b90fa203543f28055012e1b6a01ac0350ea602e43e8826d04e6034a05cc0e50f7e038c07780b90eda00d406d875281df039401a8753015a0f5445140e3806a1d4c1e280e281cb0f4401a875301c72a2c3b64083813e025404140dd88d6021a06ac07508fd034e3cd800b0db5001e130800681a310fc2ad40cb887e10ea020c555008103161ec8040813f156402040958a8a010201ac095013e00d43f040b988f21c6a053c3d7008100d614480350fca01fe2a085510a9e01fa01ac1890a2e029c13d827704ce1b6c3cd8005006a1fa2053c0a700f6031436d80b900aa1f4205cc36b06d22ea43ea80cb077202e4072876c81970254020861d0c662bca02ac0950082145c00584030f362c742a386330fd221e402a40c580f6025e04b8502814f029c23487e0814f155404fc5570a8601fa04bc36b06d20d9c1ea83cd07b21f443ea804108060e2c1f540958a8a1564041c7e9000a1e6a026c04d001d01fe040807f000a218203fc081000a11ac3e7846d0102001403d807f00920f443958c850ef902060018075801211a402d404f99aa3052020cc7300820592025c4e912e90106025852b00820d92025c0ff009500ae0de82a70055012e404804b0e0603bc027878d0a16201403a875b044e27043f780810ce6219c42480990e721b8a040cbc901dd01d607e80410f46197c13582a71481013e07e80410f460a5c32f80e3009605ac10b81b1009e01d402087a301fa0a5c10b827705ee0b3c3ba404b81fa03ec07980fd00821e8c156804b0eb609ac583404b81de012c2ee8669012a20b2025c0410f46012c04182f50101020e0778083105a19cc4338837029a03f402087a3042e03443ba8469012d0256077849d01a1020e07e80410f460ab410b808301fa01043d182ad042e123c062865f02d606b2025c0ef01fa01043d182ad042e0234424882f0cde20b4247804b012a042407881d6812b03f402087a3055a085c041c2f704be1dd2025c48f044e03bc28580fd055a0af4140819f0096074a040c0ef057a03f415680810097012c05b87748103089c285811102160fcc46b404181a61d6c03d82e701021b8c03f8083100a010413d87750196027c02c408382020204371807b05ce150c03f40418eea020c04080411012150c07780d30eb61e342858849105e19bc081408381021b8c01780411012150c402878d04f6034c3ad822701de01ec28586e30fb21ed435a888b0a061fbc1e683db0ff21f1c187838b0b320e2c0538095044e01ec2858be501aa03742b488310b7a13e40c3859f027e178c0898082820703bc2d6880481fb03f4080c0d30eb503f606881010eea09a407e41018e7e03fc40286e30eea03bc23b84690e46016404087a306ca248465382270f1903fe26d80d081fb140c1ed865081f309cc4c640d38cbe016c07c872301a61b8c2b6893a81f311c4068cc0f12620342069cc7308d2034c40480f5800a303a069cc730a8e1e8c03e816481a300144044081800a202403ec189002901ce13a817712c6034416880b7033a034c039807d010103ce56c870281e305ac32f40ef9302001450940ed9752039e0c4827704f61e9c3738005002a204a072c05904a1) (ReplayFast.packedGroup 6 0x9ec13c8bb48093012c024803508ee01360028c2a8097012401a8005183200d4002804d0aa2012439c87288093003c02483db07aa162a024c035000a012407a804b0f3e00d423b8005009b1ce438a404b813e012628b8041801e22fc0684035801e01d44094031801e00be234800c805b003c23a800c8037006c054402b801e1c1c032802b00d21bca015c00f08d21c1a00ec119022a033c4e2818b1231003e02084db0aae150c2a6801d0056000c00288150dd61ef4362877d04ce097439580a702c200bc0fd81f7001e17bc2d3820505da0634186802d012e19bc4328084801f20ac596800e805f0bcc47785ef011e003e415883f001e012a015c4db005e00c401580410a86001400e804911be1f3c3de84db01ba00d42f7883f0097034c64d80b68057150c002801d0092237c3e7802b006200d639582ed057a11ac035877c8063150c002801d0092237c669402b8a86001400e804911be1f3c2f7882b0cce150c002801d0092237c3e786eb0f7a1b14015804d01dd00be2ab8002803b150c26d8557000600143be826901b60014015801c805b16a44178afb0191009e2b18034803302641ca40138dd2002c3fa400d802e1c9a000c00d0002004c13680190a82150c02380270fea09c438f879f04e62c1437f8031169e02fa013c00d002609cc136805500010066006801304e609b400080550249004e000800d002600b4024802f004e0062017c00d00a6048432a8551001a155c023802f005a08c4025877d0ef6038c2828475025630fc3b5404b8aa200342ab804700a60484009802d00920004081808b0cba012c23a815a8097155c0468403093a29d4281804b0c2e19bc23b85190a0a1caa025c40313ba0414390402f80260034016804902061b7c083802f01e61ba437580f119f500b60098001001a151c00c802d0096015436f404b800200340058c55016500b6000800d004f2e4405940198ece020c3b84013801a040c066801301ee029408d8019017e03cc002802b0666150c02380270ee21dec3b5840300e2031a013c4f101ce01e40044013819a004c2a88541003a03ca009c0cd001a004c3bd8ac90e52026c07980270039004e066800d002603cc00e8543008e0024006834b01da00b405f850b0002023408189a108ea00de0728502803b00140374013801a0b9c029801d0242004a017c1070dce00742a18048805b042c120401d8006155c0234001800209b4096401388ea2f3c32240018002003400e801302521c7a009c005001a1fdc2a18cff0a82011c5a780bf0216004a00ec001003a00b40178479179e1daa017cb6101da2f3c055402d801600340248107004f150c23b8046803b0004005801d0da203ac365401d803a1c440368b60803b09cc0008005066600ac2a1801701d62d1a000c00d020603cc3cf8aaf0212030c00087a8801b0034013801d005a29841388417017500b6070801c804f154400ec12700120034081811d00321ea400186f7082e1c5413888df01f900660298caa801b0034002864900561cac236805a8027047c004400d810e040c2a08037004e02b40048013078a2a2c1e2890d003200340164013810e040c2a08037004e00240a4814b01da02b4057854300260974138823f0146012c00e8093016a12e401780770221012e3bd80bf0a16012a009c1211532042c05f81a50ef6142c0258012804f0ea41d683d10a020914638802682070254081404b80961de2096c053048504ae24e899280ab015405941038082027c03a8102825303dc353412781da0022092c0490f3d048e61e88110d7e08c40028a0f0a56040c155889e806315940184121948200c2044c089006103860708030823f23dc01840eb81d600c2045c08b006104762ca8030823723c401840bd817a00c208bc2170061044e0de817282230754018410f837a0ae2085c29b006103b60b7803081cf086401840c3855e00c2029c2a70061011e3f988110186204c00287791516014c3e583c9008d014e00b80528187151c3f987a700161b9c00b872708f22f3c3e5409b978200c2017c4a70061005e00b81030f4e01f4373809b005e1de204dc0170206039c3d3807d0dce0ccc0b64017802e030a023c0470ff9005e085875f01da033400b809b0e0d042e07680cd01361c1c04f82e71856042c05f8b6901d9042e092877881db010c07680e70ef2001c22b40c38dce001c3bc401781ce0aa400b409b8dce002c61587a7013e304404d861718f902965c6803081371b9c04d80e700161e9c04f8c2b021a1ff453a89770f95017e3bc87a7000e1c9c04f80a502c230ac6088bfb180619cc3fe8867093e017a00ec28d051600744a380c30a7d041e2a08551020d04261588030820f1bac00286d4820b11dc66283c91835035e06b80308207204c00280028203175441b4037806e00c207fc07b0a162b9c04240f181e2155c37340f198061b8413b8a75074100de07f8543006e11dc3bc8b61074a2a2a051c0150d9500de07f80a3006e004c3658273178d00de07f80a3006e02fc2a1807d01e21b9c374850b093a0c7436882bd068d03c61388bc6814703c43d481010e2a09c405186f7015e0652051c8df0f32028c0014037853600240d8866d006d0406078841681ff05bc00440fd81461e62079c0110da903c6153826d14820022053c0ef014d037e2018518814f))) (q (q (ReplayFast.packedGroup 5 0x7ec12d802d00d2093420589170ce6172c0e2846d033e00e4009401f89ce00640078bcf0d010066223801100be24540294013805a00d4149801f01950046030844700320044365804b0e52100c007800b014e09a401486770a4619cc2fb886700261c4c016824d08d200f2009c441178a089c41b8aed1712055c4a181f905e5004622380190096004405380330026003c023847b179e1f32019c00103f60242008c061088e0064025806f0806030423b81610806040405f8033001e00443fe89950b9d0186388805f801e1f5a017c46d005d017646086ca80ab11dc02f806c80a7029c019c01509cd00ae015806100660152010c0e9022600840198b02806b00b401a404981f6043a015c1330055010e09a802a807f14ac26c40358a7e00d2019c2df006900b616c8034804f152c01a4007800e00fa008c0330021007602180188037003c00b401980ce1e7a00ac049000a00d400a807100a6009c02e802b01320064205801d0bde03644ba82f3164202fc035807703ee01cc00d402780a601c40028035002a07ec59d8aa50ae600b42f7809d011e08a4256849b094a20fc0358077004d0176032805c80f3003c3e5406580a601c40028035002a11dc0328077801e1af2039c005006a0054552800f105e17c433782f3164221dc0fb88651936035c592802b003b00642f782ed05e6169c0028035003a0052038c005006a0054037c00f147501b600786e680d7003c3dc4069853a00aa033c00f0fe6001401a84770e3e01f436f827b08ea0ccc3e1401b80360322032c853105e19bc2f885d1044e219459080ff05d9017606b80be80b7003c662401380261ea202ac24d049e019c039402d8ae60bcc27a8b928053003c006400b836a015438f80290e2a002c365802d179e1c62014c029113e016c089800080b700a46554055805203e402a8c8904810156136805c8053016c014871f1116015402ec715000a028c01a405b80aa1c54002803504e6028a02ac0290e3e09b402a88df0e310156000800f001a0aac39484a5055200ac2d0809e805300a4029809f0e29014e002804b812a00d2014c02d0e3200a438a800b179e1b2a014c02d0e32003c02587290002003425284030a4619bc30b826d055200ac01486cb021a2b6a014c5470051012e155871500930014020c541006900f602e8646802300f4008800f001a0f6c516403d806a00140078011117e1e9a014c00f002201241cb80470a2e048a008c049072e00d4002803d0052154400880a6807b00d40258053093a012428280df0ce218e423a8403007a21c4072403d8082012a004c03d01120022029c469148d012e01a80c5000a) (ReplayFast.packedGroup 4 0x540018001014e003c008800500aa139c00880050102010c00a80030002029c0b081030806040405f80bd08ee252200bc103002214142548304802b0e5c0048102801700140404009802200240068505002a00a4005871f0d96127400b80a6802b00340048011000a020400180010052029c00c877108ea006413b87c3007600643e1849d0022141426380630029006624e80110a0a03c400bc0a1008a116431f4013880614140bd8c9f0b4e18d433c804f027500360018001014e00c403f8a46801300440048005010209e4014803117e612740088505080611d406f86710c72004443880368013004400280810006003426d8001014e03342348013022e002400b401380ba307a006c00d0aa6004a00bc47500fe1f32001c003010d00563f6857516e1000e234801900220014001800f002e09b400a8517008e237c60f40198022001400180290032007402d8bdf129100660538015005200440028003013e004400280030622014403688c100f1005602680108027003c4084011810e00bc013801100ea006a008c041002202e438a801500161c3a008c01100261b2c48a8710802701bc0088019003e004c036825d08ea237c36c40138032007c00880ad0712053412d844706e6008c025800100260124236802b00b60f4c01040138956)) (q (ReplayFast.packedGroup 2 0x14001800100b611dc5ef801c800700c400281030012098c46f800f0022000c60f400585ce02c42348abe800701640038ce300ae009401f4001800202e400640018022040c00185050806005400080a700f605840028477014211e40bd8045193e01ac03b8017092e18d433c8013194a10ac06a844a800b) (ReplayFast.packedGroup 0 0x110016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2287668 : (runProg 6 (evenMask 217) (s2287668,get4 s2287668 0) p2287668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h30 h44 h50 h52 h58 h64 h66 h73 h113 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u116 := (R u52 Z2647 52)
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
  have good : Claims4 f s2287668 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4146,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1196,Z2340,Z3661⟩,⟨Z386,(R Z1469 u30 30),(R u37 Z2710 37),Z3895⟩,⟨(R (R Z675 u16 16) u30 30),Z1723,(R u128 (R u124 Z3097 124) 128),Z3972⟩,⟨Z958,Z2029,Z3359,Z4051⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1225,Z2374,Z3719⟩,⟨Z456,Z1534,(R u50 Z2766 50),Z3913⟩,⟨(R u71 Z736 71),Z1825,(R (R Z3183 u30 30) u58 58),Z3991⟩,⟨Z1027,(R Z2142 u58 58),Z3428,Z4071⟩⟩,⟨⟨Z261,(R (R Z1336 u89 89) u122 122),Z2437,Z3784⟩,⟨(R Z519 u27 27),Z1556,Z2807,Z3935⟩,⟨(R u65 Z840 65),(R u101 Z1896 101),(R u128 (R u124 Z3291 124) 128),Z4012⟩,⟨Z1089,(R (R Z2220 u105 105) u123 123),Z3510,Z4104⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1426,(R Z2620 u49 49),Z3854⟩,⟨Z593,Z1598,Z2869,Z3952⟩,⟨(R u50 Z879 50),(R u101 Z1941 101),Z3319,Z4032⟩,⟨(R u7 Z1145 7),(R u37 Z2278 37),Z3595,Z4124⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4152,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1202,Z2344,Z3668⟩,⟨(R u1 Z398 1),Z1473,(R u101 Z2736 101),Z3899⟩,⟨Z689,(R (R (R Z1761 u66 66) u97 97) u114 114),(R u57 Z3111 57),Z3978⟩,⟨Z970,Z2061,Z3380,Z4056⟩⟩,⟨⟨Z141,(R u57 Z1244 57),Z2383,Z3746⟩,⟨Z478,Z1538,(R u50 Z2770 50),Z3919⟩,⟨(R u71 Z746 71),(R Z1840 u44 44),(R (R Z3209 u122 122) u125 125),Z3997⟩,⟨(R Z1046 u5 5),(R (R Z2166 u105 105) u122 122),Z3434,Z4077⟩⟩,⟨⟨(R Z272 u5 5),Z1384,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3809⟩,⟨(R Z540 u73 73),Z1568,Z2815,Z3939⟩,⟨(R u113 (R u65 Z853 65) 113),(R u37 Z1907 37),(R u128 Z3298 128),(R Z4017 u27 27)⟩,⟨(R Z1102 u30 30),(R u124 Z2257 124),Z3531,Z4109⟩⟩,⟨⟨(R u7 Z338 7),(R u124 Z1430 124),(R u52 (R u50 Z2648 50) 52),Z3873⟩,⟨Z598,(R (R (R Z1627 u16 16) u28 28) u30 30),(R u128 Z2894 128),Z3958⟩,⟨Z885,(R u37 (R u7 Z1971 7) 37),Z3324,(R Z4036 u27 27)⟩,⟨(R u71 Z1167 71),Z2299,Z3611,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4163,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1212,Z2348,Z3696⟩,⟨Z444,(R (R Z1498 u89 89) u125 125),(R u50 Z2754 50),Z3903⟩,⟨Z704,Z1788,(R u57 Z3118 57),(R Z3982 u27 27)⟩,⟨Z999,(R u57 Z2076 57),Z3386,Z4061⟩⟩,⟨⟨Z159,Z1288,Z2392,Z3757⟩,⟨(R (R Z487 u66 66) u73 73),Z1544,Z2788,Z3923⟩,⟨Z790,(R Z1868 u116 116),(R Z3232 u64 64),Z4002⟩,⟨Z1054,Z2189,Z3446,Z4085⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1391 u89 89) u123 123),(R u121 (R u113 Z2532 113) 121),Z3825⟩,⟨(R (R Z568 u16 16) u44 44),Z1584,Z2829,(R Z3943 u27 27)⟩,⟨Z866,(R u37 Z1911 37),(R u128 (R u124 Z3303 124) 128),Z4022⟩,⟨Z1124,(R u124 Z2263 124),Z3563,Z4114⟩⟩,⟨⟨(R Z360 u16 16),(R u124 Z1435 124),(R u52 Z2654 52),Z3878⟩,⟨(R Z621 u5 5),(R (R (R Z1631 u16 16) u28 28) u64 64),(R u57 Z2922 57),Z3962⟩,⟨Z901,(R u101 (R u71 Z1997 71) 101),Z3328,(R Z4041 u27 27)⟩,⟨(R u71 Z1175 71),(R (R Z2325 u105 105) u125 125),Z3616,Z4135⟩⟩⟩,⟨⟨⟨Z88,Z1220,Z2362,Z3713⟩,⟨Z452,Z1529,(R u50 Z2760 50),Z3907⟩,⟨(R u7 Z722 7),(R Z1817 u97 97),(R (R Z3179 u58 58) u64 64),Z3987⟩,⟨(R Z1020 u116 116),Z2124,Z3401,Z4067⟩⟩,⟨⟨Z185,(R (R Z1312 u28 28) u58 58),Z2420,Z3762⟩,⟨Z493,Z1550,(R Z2800 u114 114),Z3929⟩,⟨Z801,(R u101 Z1889 101),(R Z3236 u64 64),Z4007⟩,⟨Z1067,(R Z2195 u44 44),Z3456,Z4095⟩⟩,⟨⟨(R u71 Z321 71),Z1422,(R u52 (R u50 Z2557 50) 52),Z3835⟩,⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z1592,Z2856,Z3948⟩,⟨Z875,(R u101 Z1932 101),(R u128 (R u124 Z3309 124) 128),Z4026⟩,⟨Z1129,(R u124 Z2268 124),Z3569,Z4118⟩⟩,⟨⟨(R u71 Z365 71),(R u124 Z1439 124),(R u52 (R u50 Z2663 50) 52),Z3882⟩,⟨(R (R Z647 u69 69) u73 73),(R u37 (R u1 Z1666 1) 37),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3966⟩,⟨Z947,Z2022,Z3339,(R Z4046 u27 27)⟩,⟨Z1191,Z2333,Z3620,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4148,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1197,Z2341,Z3663⟩,⟨(R u1 Z389 1),(R Z1470 u30 30),(R u37 Z2716 37),Z3896⟩,⟨(R (R Z676 u16 16) u30 30),(R u50 Z1726 50),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),Z3973⟩,⟨Z961,Z2031,Z3372,Z4053⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1227,Z2375,Z3722⟩,⟨Z457,Z1535,Z2767,Z3915⟩,⟨(R u71 Z739 71),Z1831,(R (R (R Z3184 u30 30) u58 58) u64 64),Z3992⟩,⟨Z1028,(R (R Z2143 u44 44) u58 58),Z3430,Z4072⟩⟩,⟨⟨Z264,(R (R Z1337 u89 89) u122 122),(R (R Z2456 u44 44) u64 64),Z3787⟩,⟨Z525,Z1557,Z2808,Z3936⟩,⟨(R u65 Z843 65),(R u101 Z1901 101),(R u128 (R u124 Z3295 124) 128),Z4013⟩,⟨(R Z1097 u30 30),Z2251,Z3521,Z4105⟩⟩,⟨⟨Z334,(R u124 Z1427 124),(R u113 Z2632 113),Z3861⟩,⟨Z595,Z1603,(R u52 Z2871 52),Z3953⟩,⟨Z881,Z1957,Z3321,Z4033⟩,⟨(R u7 Z1149 7),(R u37 Z2281 37),Z3596,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4158,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1205,Z2345,Z3670⟩,⟨Z410,(R (R Z1495 u89 89) u125 125),(R u101 Z2742 101),Z3900⟩,⟨Z699,(R (R (R Z1763 u66 66) u97 97) u114 114),(R u57 Z3112 57),Z3979⟩,⟨Z982,(R u57 Z2067 57),Z3382,Z4057⟩⟩,⟨⟨Z152,(R u57 Z1245 57),Z2385,Z3752⟩,⟨Z479,Z1539,(R u50 Z2771 50),Z3920⟩,⟨(R u71 Z748 71),Z1846,Z3211,Z3998⟩,⟨(R Z1049 u5 5),(R (R Z2167 u105 105) u122 122),Z3437,Z4078⟩⟩,⟨⟨Z287,(R Z1388 u89 89),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3820⟩,⟨(R Z541 u73 73),Z1569,Z2817,Z3940⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 Z1908 37),(R u128 Z3299 128),Z4018⟩,⟨Z1109,Z2258,Z3534,Z4110⟩⟩,⟨⟨(R u7 Z340 7),Z1431,(R u52 (R u50 Z2650 50) 52),Z3874⟩,⟨Z599,(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2908 u116 116),Z3959⟩,⟨Z891,(R u37 (R u7 Z1973 7) 37),Z3325,(R Z4038 u27 27)⟩,⟨(R u71 Z1171 71),(R u101 Z2304 101),Z3613,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4164,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1213,Z2351,Z3703⟩,⟨Z446,(R (R Z1499 u89 89) u125 125),Z2755,Z3904⟩,⟨(R u7 Z716 7),Z1799,(R u57 Z3123 57),Z3983⟩,⟨Z1017,(R u57 Z2080 57),Z3388,Z4063⟩⟩,⟨⟨Z161,Z1296,Z2394,Z3758⟩,⟨(R (R Z488 u66 66) u73 73),Z1545,Z2794,Z3924⟩,⟨Z795,(R Z1869 u116 116),(R Z3233 u64 64),Z4003⟩,⟨Z1056,(R Z2191 u44 44),Z3449,Z4087⟩⟩,⟨⟨(R u7 Z314 7),(R Z1392 u123 123),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3829⟩,⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z1585,Z2839,Z3944⟩,⟨Z869,(R u37 Z1912 37),(R u128 Z3305 128),Z4023⟩,⟨Z1126,Z2264,Z3564,Z4115⟩⟩,⟨⟨(R u71 Z361 71),(R u124 Z1436 124),(R u52 Z2657 52),Z3879⟩,⟨(R Z625 u5 5),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R u57 Z2924 57),(R Z3963 u27 27)⟩,⟨(R (R Z913 u66 66) u114 114),(R u101 (R u71 Z1999 71) 101),Z3331,(R Z4042 u27 27)⟩,⟨Z1182,Z2329,Z3617,Z4136⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1221,Z2365,Z3715⟩,⟨Z453,Z1531,Z2762,Z3908⟩,⟨(R u7 Z723 7),Z1818,(R (R (R Z3180 u30 30) u58 58) u64 64),Z3988⟩,⟨(R Z1021 u116 116),(R (R Z2138 u44 44) u58 58),Z3424,Z4068⟩⟩,⟨⟨Z186,(R (R Z1313 u30 30) u58 58),Z2430,Z3763⟩,⟨Z497,Z1552,(R Z2802 u114 114),Z3930⟩,⟨Z809,(R u101 Z1891 101),(R u128 Z3246 128),Z4008⟩,⟨(R Z1072 u69 69),Z2205,Z3458,Z4099⟩⟩,⟨⟨(R u71 Z327 71),Z1423,(R u50 Z2560 50),Z3837⟩,⟨Z576,Z1594,Z2859,Z3949⟩,⟨Z876,(R u101 Z1934 101),(R u128 Z3314 128),Z4027⟩,⟨(R u7 Z1137 7),(R u124 Z2269 124),Z3570,Z4119⟩⟩,⟨⟨(R u71 Z366 71),(R u124 Z1440 124),(R u52 Z2666 52),Z3883⟩,⟨Z652,(R u37 (R u1 Z1672 1) 37),(R u57 Z3010 57),Z3968⟩,⟨Z948,Z2025,Z3351,(R Z4048 u27 27)⟩,⟨Z1193,Z2335,Z3645,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4149,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1199,Z2342,Z3665⟩,⟨(R u1 Z392 1),(R Z1471 u30 30),(R Z2722 u49 49),Z3897⟩,⟨(R (R Z678 u16 16) u30 30),(R u50 Z1729 50),(R u57 Z3106 57),Z3975⟩,⟨Z964,Z2034,Z3373,Z4054⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1232,Z2379,Z3724⟩,⟨Z459,Z1536,Z2768,Z3916⟩,⟨(R u71 Z742 71),(R u52 Z1834 52),(R u128 Z3199 128),Z3994⟩,⟨Z1030,Z2156,Z3432,Z4074⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1338 u89 89) u122 122),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3801⟩,⟨Z529,Z1562,Z2810,Z3937⟩,⟨(R u113 (R u65 Z847 65) 113),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u128 (R u124 Z3296 124) 128),Z4015⟩,⟨(R Z1098 u30 30),(R u124 Z2252 124),Z3524,Z4106⟩⟩,⟨⟨(R u7 Z335 7),Z1428,(R u113 Z2633 113),Z3866⟩,⟨Z596,Z1604,(R u52 Z2878 52),Z3955⟩,⟨(R u50 Z882 50),Z1958,Z3322,(R Z4034 u27 27)⟩,⟨(R u71 Z1163 71),(R u37 Z2285 37),Z3609,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4160,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1209,Z2346,Z3689⟩,⟨Z440,(R (R Z1496 u89 89) u125 125),(R u113 (R u101 Z2745 101) 113),Z3901⟩,⟨Z701,Z1765,(R u57 Z3116 57),Z3980⟩,⟨(R u52 Z989 52),(R u57 Z2070 57),Z3384,Z4058⟩⟩,⟨⟨Z156,(R u57 Z1253 57),Z2388,Z3754⟩,⟨Z482,Z1540,Z2773,Z3921⟩,⟨(R u71 Z749 71),(R Z1865 u116 116),Z3230,Z3999⟩,⟨Z1050,(R (R Z2168 u105 105) u122 122),Z3439,Z4079⟩⟩,⟨⟨Z293,(R (R Z1389 u89 89) u123 123),(R u121 (R u113 Z2525 113) 121),Z3823⟩,⟨Z546,(R Z1579 u27 27),Z2821,Z3941⟩,⟨Z864,(R u37 Z1909 37),(R u128 (R u124 Z3301 124) 128),Z4019⟩,⟨Z1112,(R u124 Z2259 124),Z3545,Z4112⟩⟩,⟨⟨(R u7 Z341 7),(R u124 Z1433 124),(R u52 (R u50 Z2651 50) 52),Z3875⟩,⟨Z600,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R u57 Z2919 57),Z3960⟩,⟨Z892,(R u37 (R u7 Z1974 7) 37),Z3326,(R Z4039 u27 27)⟩,⟨(R u71 Z1172 71),(R u101 Z2311 101),Z3614,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4167,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1215,Z2354,Z3708⟩,⟨Z450,Z1527,Z2757,(R Z3905 u27 27)⟩,⟨(R u7 Z719 7),(R Z1813 u97 97),(R u57 Z3124 57),Z3984⟩,⟨(R Z1018 u116 116),Z2086,Z3390,Z4064⟩⟩,⟨⟨Z164,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2401,Z3759⟩,⟨(R (R Z490 u66 66) u73 73),Z1546,Z2795,Z3925⟩,⟨Z796,(R Z1870 u116 116),(R Z3234 u64 64),Z4005⟩,⟨Z1058,(R Z2193 u44 44),Z3452,Z4089⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1393 u89 89) u123 123),(R u52 (R u50 Z2553 50) 52),Z3830⟩,⟨(R (R Z570 u28 28) u44 44),Z1590,Z2850,Z3945⟩,⟨(R u50 Z871 50),(R u37 Z1913 37),(R u128 (R u124 Z3307 124) 128),Z4024⟩,⟨Z1127,(R u124 Z2265 124),Z3566,Z4116⟩⟩,⟨⟨(R u71 Z362 71),Z1437,(R u52 (R u50 Z2659 50) 52),Z3880⟩,⟨Z628,(R u128 Z1642 128),(R u57 Z2925 57),Z3964⟩,⟨Z917,(R u101 (R u71 Z2000 71) 101),Z3333,(R Z4043 u27 27)⟩,⟨Z1184,Z2330,Z3618,Z4138⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1222,Z2372,Z3716⟩,⟨Z454,Z1532,(R u50 Z2764 50),Z3909⟩,⟨(R u7 Z725 7),Z1819,(R (R (R Z3181 u30 30) u58 58) u64 64),Z3989⟩,⟨(R Z1022 u116 116),(R (R Z2140 u44 44) u58 58),Z3425,Z4069⟩⟩,⟨⟨Z187,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2432,Z3764⟩,⟨Z500,Z1553,(R Z2804 u114 114),Z3931⟩,⟨Z811,(R u101 Z1892 101),(R u128 Z3247 128),Z4009⟩,⟨Z1076,(R (R Z2217 u105 105) u123 123),Z3467,Z4101⟩⟩,⟨⟨(R u71 Z328 71),(R u124 Z1424 124),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3840⟩,⟨Z581,Z1595,Z2862,Z3950⟩,⟨(R u50 Z877 50),(R u101 Z1936 101),Z3317,Z4029⟩,⟨(R u7 Z1139 7),Z2271,Z3589,Z4122⟩⟩,⟨⟨(R u71 Z367 71),Z1441,Z2700,Z3885⟩,⟨Z659,(R u37 (R u1 Z1677 1) 37),(R u57 Z3011 57),Z3969⟩,⟨Z952,Z2026,Z3352,(R Z4049 u27 27)⟩,⟨Z1194,Z2336,Z3651,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4151,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1200,Z2343,Z3666⟩,⟨(R u1 Z395 1),(R Z1472 u30 30),(R u113 (R u101 Z2732 101) 113),Z3898⟩,⟨Z685,Z1749,(R u57 Z3110 57),Z3976⟩,⟨Z966,Z2049,Z3375,Z4055⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z1242 57),Z2382,Z3733⟩,⟨Z460,Z1537,Z2769,Z3918⟩,⟨(R u71 Z745 71),(R u52 Z1837 52),(R u128 Z3200 128),Z3995⟩,⟨Z1032,(R (R Z2164 u105 105) u122 122),Z3433,Z4075⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1339 u89 89) u122 122),(R (R Z2459 u16 16) u64 64),Z3803⟩,⟨Z538,Z1563,Z2811,Z3938⟩,⟨(R u65 Z849 65),(R u37 Z1906 37),(R u128 (R u124 Z3297 124) 128),Z4016⟩,⟨(R Z1101 u30 30),(R u124 Z2255 124),Z3528,Z4107⟩⟩,⟨⟨(R u7 Z337 7),(R u124 Z1429 124),(R (R Z2645 u116 116) u123 123),Z3868⟩,⟨Z597,Z1606,(R Z2883 u64 64),Z3956⟩,⟨(R u50 Z884 50),(R u37 (R u7 Z1962 7) 37),Z3323,(R Z4035 u27 27)⟩,⟨(R u71 Z1165 71),(R u37 Z2291 37),Z3610,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4161,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1210,Z2347,Z3690⟩,⟨Z443,(R Z1497 u125 125),Z2753,Z3902⟩,⟨Z703,Z1773,(R u57 Z3117 57),Z3981⟩,⟨(R Z991 u28 28),(R u57 Z2074 57),Z3385,Z4060⟩⟩,⟨⟨Z158,(R u57 Z1254 57),Z2389,Z3756⟩,⟨Z485,Z1543,Z2783,Z3922⟩,⟨Z787,(R Z1867 u116 116),Z3231,(R Z4000 u27 27)⟩,⟨Z1051,Z2170,Z3443,Z4082⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z1390 u89 89) u123 123),(R u121 (R u113 Z2529 113) 121),Z3824⟩,⟨(R (R Z567 u16 16) u28 28),Z1580,Z2824,Z3942⟩,⟨Z865,(R u37 Z1910 37),(R u128 (R u124 Z3302 124) 128),Z4020⟩,⟨Z1123,(R u124 Z2261 124),Z3550,Z4113⟩⟩,⟨⟨(R u7 Z344 7),Z1434,(R u52 Z2653 52),Z3876⟩,⟨Z609,(R (R (R Z1630 u16 16) u30 30) u64 64),(R u57 Z2921 57),Z3961⟩,⟨Z895,(R u101 (R u71 Z1988 71) 101),Z3327,(R Z4040 u27 27)⟩,⟨(R u71 Z1174 71),(R u101 Z2317 101),Z3615,Z4133⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1219,Z2361,Z3710⟩,⟨Z451,Z1528,(R u50 Z2758 50),(R Z3906 u27 27)⟩,⟨(R u7 Z720 7),(R Z1814 u97 97),Z3158,Z3985⟩,⟨(R Z1019 u116 116),Z2117,Z3395,Z4065⟩⟩,⟨⟨Z184,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2408,Z3760⟩,⟨(R (R Z491 u66 66) u73 73),Z1548,Z2799,Z3926⟩,⟨Z798,(R u37 (R Z1888 u5 5) 37),(R Z3235 u64 64),Z4006⟩,⟨Z1064,(R Z2194 u44 44),Z3454,Z4093⟩⟩,⟨⟨(R u71 Z319 71),Z1421,(R u52 (R u50 Z2554 50) 52),Z3833⟩,⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z1591,Z2855,Z3946⟩,⟨(R u50 Z873 50),(R u37 Z1915 37),(R u128 (R u124 Z3308 124) 128),Z4025⟩,⟨Z1128,(R u124 Z2266 124),Z3568,Z4117⟩⟩,⟨⟨(R u71 Z363 71),(R u124 Z1438 124),(R u52 (R u50 Z2660 50) 52),Z3881⟩,⟨Z635,Z1653,(R u57 Z2928 57),Z3965⟩,⟨Z945,Z2011,Z3337,(R Z4045 u27 27)⟩,⟨Z1187,Z2332,Z3619,Z4139⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1224,Z2373,Z3718⟩,⟨Z455,Z1533,(R u50 Z2765 50),Z3910⟩,⟨(R Z728 u16 16),Z1822,(R (R Z3182 u30 30) u64 64),Z3990⟩,⟨Z1023,(R (R Z2141 u44 44) u58 58),Z3427,Z4070⟩⟩,⟨⟨(R Z189 u66 66),Z1326,Z2435,Z3778⟩,⟨(R Z514 u27 27),Z1555,Z2806,Z3932⟩,⟨(R u1 Z817 1),(R u101 Z1895 101),(R (R Z3263 u123 123) u125 125),Z4010⟩,⟨Z1088,(R (R Z2219 u105 105) u123 123),Z3495,Z4103⟩⟩,⟨⟨(R u71 Z332 71),Z1425,Z2594,Z3841⟩,⟨Z587,Z1597,(R u52 Z2866 52),Z3951⟩,⟨Z878,(R u101 Z1937 101),Z3318,Z4030⟩,⟨(R u7 Z1143 7),Z2276,Z3591,Z4123⟩⟩,⟨⟨(R u71 Z368 71),Z1447,(R u37 Z2703 37),Z3886⟩,⟨(R (R Z673 u16 16) u30 30),Z1712,(R u57 Z3013 57),Z3971⟩,⟨Z954,Z2028,Z3353,Z4050⟩,⟨Z1195,Z2339,Z3654,Z4145⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2287668 ok2287668)
