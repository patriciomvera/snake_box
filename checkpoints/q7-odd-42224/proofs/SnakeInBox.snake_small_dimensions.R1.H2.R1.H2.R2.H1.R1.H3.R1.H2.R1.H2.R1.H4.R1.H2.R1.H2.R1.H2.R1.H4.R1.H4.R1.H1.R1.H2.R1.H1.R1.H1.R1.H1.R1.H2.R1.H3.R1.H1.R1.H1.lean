import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2446505 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506559) (lf 286725) (lf 286725)) (lf 99517145063587) (lf 14027432133) (lf 1144045712696983726)) (node (lf 9731940489) (lf 1044931881915941000) (lf 14564360344) (lf 139105000063196)) (node (lf 87421443301523) (lf 3691405347) (lf 139652943790238) (lf 3359007)) (node (lf 4228112407) (lf 69823216705583) (lf 128108608643239) (lf 3424597))) (node (node (node (lf 11074117765) (lf 1736788) (lf 11074117765) (lf 11074117765)) (lf 8412526040113556504708) (lf 14027432081) (lf 974931)) (node (lf 12013723795) (lf 26941055131661) (lf 14967070875) (lf 211114890608736)) (node (lf 88520954929289) (lf 1387139475112869908) (lf 123710025179345) (lf 3457325)) (node (lf 53328528793629) (lf 140200551866551) (lf 15638241449) (lf 3408225))) (node (node (lf 92918464454789) (lf 100617059377319) (lf 12544200349672429731860) (lf 8523800679)) (node (lf 29139004465157) (lf 4228243495) (lf 68725718556749) (lf 3514795)) (node (lf 50031738724379) (lf 105015642841255) (lf 7181492323) (lf 3522871)) (node (lf 10805780625) (lf 55531042021381) (lf 59930565189677) (lf 3506535))) (node (node (lf 918820095555379332) (lf 89462576903014139050622984) (lf 12618104422856315781142) (lf 16980599019)) (node (lf 99516339626117) (lf 11879702697) (lf 9298167940976811344076) (lf 3178773)) (node (lf 10478164982626875818004) (lf 1532085) (lf 13134568226422339960868) (lf 3408201)) (node (lf 29139809902627) (lf 12101532535097922191368) (lf 139104127590605) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 3277185) (lf 1335443) (lf 1335443)) (lf 99517413531813) (lf 15906480325) (lf 16040927409)) (node (lf 14026940553) (lf 32438613270563) (lf 6241869907) (lf 69826438225983)) (node (lf 86871620378770) (lf 12282405043) (lf 70925010329681) (lf 3359011)) (node (lf 10805829783) (lf 11732412989545260630046) (lf 1071984270166999206) (lf 3359063))) (node (node (node (lf 13221798021) (lf 139653412798566) (lf 13221798021) (lf 13221798021)) (lf 56627600613411) (lf 696403) (lf 1007667)) (node (lf 1220629) (lf 11068532859376786292772) (lf 1810525) (lf 3195139)) (node (lf 119307280490633) (lf 12148170917) (lf 123709890961569) (lf 3309873)) (node (lf 53328528777233) (lf 9371806279240076607646) (lf 7315742763) (lf 3309923))) (node (node (lf 92368641532036) (lf 127005338427555) (lf 121510599237843) (lf 7986798647)) (node (lf 83418980732527781374738436) (lf 11879702695) (lf 123709890978005) (lf 3244301)) (node (lf 120407060603027) (lf 100617260679318) (lf 15772459235) (lf 3440955)) (node (lf 1335331) (lf 125907840311429) (lf 59930162339885) (lf 3309933))) (node (node (lf 1302673) (lf 89464347826477860678582280) (lf 6510288981) (lf 17114816731)) (node (lf 7822122132367603810436) (lf 11879686289) (lf 6510338139) (lf 3408153)) (node (lf 14832345243) (lf 12550840493) (lf 128108474179749) (lf 3162443)) (node (lf 55528894275619) (lf 181426532859980) (lf 69826438324327) (lf 3375485)))) (node (node (node (node (lf 2483200005) (lf 1277980) (lf 2483200005) (lf 2483200005)) (lf 125906229469349) (lf 15906480269) (lf 15638077617)) (node (lf 1204243) (lf 10994736874783114616866) (lf 6107586587) (lf 115457101795695841518534718)) (node (lf 31338296188951) (lf 12550856883) (lf 106390194929471084095537232) (lf 3227943)) (node (lf 12819095707) (lf 12819325103) (lf 1908841) (lf 3490135))) (node (node (lf 22541666164741) (lf 56628540137507) (lf 679955) (lf 13651140118577370775602)) (node (lf 46731190509587) (lf 11611185293) (lf 68725718605909) (lf 3285391)) (node (lf 972865490711134356) (lf 34638441930791) (lf 1013431976714764448) (lf 3473717)) (node (lf 10805829789) (lf 1613893) (lf 15906726115) (lf 3424613))) (node (node (lf 24740957921293) (lf 1035923583082487970) (lf 119311307415701) (lf 8389615723)) (node (lf 99516339626131) (lf 16040583343) (lf 121510733455517) (lf 3260687)) (node (lf 1286173) (lf 31339772813337) (lf 15772442787) (lf 3211583)) (node (lf 11208532131) (lf 843847) (lf 16980484331) (lf 3309935))) (node (node (lf 1187857) (lf 128104447402149) (lf 6510288921) (lf 70926889607261)) (node (lf 30238247673875) (lf 11879653521) (lf 69825498701855) (lf 3244315)) (node (lf 14832345237) (lf 1417373) (lf 1044961022799544484) (lf 3293515)) (node (lf 29139809902597) (lf 15705260236) (lf 16040943847) (lf 3473789)))) (node (node (node (node (lf 10000343173) (lf 1474612) (lf 10000343173) (lf 10000343173)) (lf 125906229436549) (lf 6510223377) (lf 130857723101360)) (node (lf 1812127763) (lf 837765199746654370) (lf 16846135515) (lf 140204511707326)) (node (lf 84628054252200188107210760) (lf 1482805) (lf 106390194929469984315408416) (lf 3506473)) (node (lf 14966841503) (lf 12819292319) (lf 7047258153) (lf 3277149))) (node (node (lf 1677860873) (lf 10847144912193109418018) (lf 1744981) (lf 1859795)) (node (lf 46731190542357) (lf 3288719399) (lf 53332555767837) (lf 3449251)) (node (lf 1269787) (lf 93696104730989123407855654) (lf 1859683) (lf 3408183)) (node (lf 10805813401) (lf 6778691653) (lf 16846282987) (lf 3359079))) (node (node (lf 42334217805837) (lf 31338833174537) (lf 972894631594852500) (lf 8523833403)) (node (lf 117108525703317) (lf 26941055115281) (lf 139103322218701) (lf 3358995)) (node (lf 51129237069837) (lf 1531963) (lf 13134568226422340206660) (lf 3547567)) (node (lf 15235080355) (lf 7047094341) (lf 15906676941) (lf 3391859))) (node (node (lf 3288473609) (lf 1044931881915957412) (lf 5973385241) (lf 1711436586065690716)) (node (lf 3691192343) (lf 3959857203) (lf 140202833862875) (lf 3375389)) (node (lf 4228128799) (lf 1564735) (lf 108203214782563847118798918) (lf 3178833)) (node (lf 55528894341157) (lf 6241755205) (lf 16040911023) (lf 3383707))))) (node (node (node (node (node (lf 141839281831940) (lf 3539327) (lf 141839281831940) (lf 141839281831940)) (lf 125905424130211) (lf 14832771277) (lf 16040960233)) (node (lf 14026940557) (lf 1400875) (lf 15034163352) (lf 2089087)) (node (lf 100615582834835) (lf 3691405331) (lf 1843297) (lf 3440927)) (node (lf 6375596055) (lf 69823216705567) (lf 131407277777063) (lf 3473749))) (node (node (node (lf 13221601413) (lf 1835104) (lf 13221601413) (lf 13221601413)) (lf 8412526040113757855876) (lf 15101206673) (lf 974899)) (node (lf 14161207443) (lf 59926672416811) (lf 14698569883) (lf 211114890592352)) (node (lf 119307817394327) (lf 11363446580124630417428) (lf 123710025179297) (lf 3522861)) (node (lf 53328528793625) (lf 140200551866543) (lf 128108541542568) (lf 3490145))) (node (node (lf 92919001325701) (lf 127005338443943) (lf 12544182333624451366932) (lf 1040503)) (node (lf 46731190509573) (lf 7449468967) (lf 68725718556701) (lf 3522821)) (node (lf 50031738740763) (lf 105015642742935) (lf 6913024035) (lf 3309881)) (node (lf 123705863905425) (lf 11953940565911115702276) (lf 68726792478765) (lf 3539303))) (node (node (lf 918828891648401540) (lf 89464347826477860678582308) (lf 12618104419557378146326) (lf 16980599003)) (node (lf 117108525670533) (lf 1450159) (lf 9298167940976811278492) (lf 3211543)) (node (lf 10478164982626875817996) (lf 1532077) (lf 130307497681061) (lf 3457353)) (node (lf 55528088969251) (lf 12101532535098593296392) (lf 130307497500845) (lf 3449251)))) (node (node (node (node (lf 10872832132) (lf 102264782405656) (lf 10872832132) (lf 10872832132)) (lf 95119098552453) (lf 13758931085) (lf 15906709713)) (node (lf 14027071633) (lf 58826892337187) (lf 6241869851) (lf 115457138711704186634747998)) (node (lf 100066162573463) (lf 12550840499) (lf 53332689952801) (lf 3391779)) (node (lf 12819112095) (lf 11732696719070832476190) (lf 127558852821158) (lf 3408215))) (node (node (node (lf 1122313) (lf 2064508) (lf 1122313) (lf 1122313)) (lf 30239724216359) (lf 6107603027) (lf 811091)) (node (lf 15944596496403) (lf 11068532857727317475340) (lf 53332555817045) (lf 3227907)) (node (lf 119307817394313) (lf 12148056213) (lf 123709890896033) (lf 3375413)) (node (lf 53328528744465) (lf 1564849) (lf 7449960491) (lf 3342691))) (node (node (lf 92369178402948) (lf 127005875298467) (lf 121510330785941) (lf 974903)) (node (lf 86321931657363) (lf 11745452199) (lf 139103322218715) (lf 3162383)) (node (lf 102815008776339) (lf 104465886920854) (lf 15369789603) (lf 3473723)) (node (lf 2617548835) (lf 125908377182341) (lf 68726792233005) (lf 3211631))) (node (node (lf 1433745) (lf 89464347826477860678565896) (lf 729173) (lf 17114816699)) (node (lf 7822230220957683957892) (lf 1450157) (lf 69825498701915) (lf 3490073)) (node (lf 14832378013) (lf 1482925) (lf 130307497435301) (lf 3195211)) (node (lf 29140078370853) (lf 1794253) (lf 69826438291503) (lf 3391869)))) (node (node (node (node (lf 4630683653) (lf 1376296) (lf 4630683653) (lf 4630683653)) (lf 125905424130181) (lf 1712209) (lf 130857723298000)) (node (lf 1543675923) (lf 129204361732267) (lf 104576584825608357357961242) (lf 140204578693311)) (node (lf 84628054144109948558278664) (lf 12282388643) (lf 106389051217826615441096736) (lf 3375401)) (node (lf 14966579355) (lf 12819325087) (lf 7047274597) (lf 3539287))) (node (node (lf 1677795333) (lf 56628540203047) (lf 14698586323) (lf 2056419)) (node (lf 46732801122323) (lf 15906218149) (lf 51133398294557) (lf 3293443)) (node (lf 972861642219094152) (lf 34638441930775) (lf 1013431976714698912) (lf 3506485)) (node (lf 10805829785) (lf 5704884293) (lf 16846266603) (lf 3457381))) (node (node (lf 42334217707533) (lf 1035927981531652258) (lf 121510330671253) (lf 8389615707)) (node (lf 117108525670547) (lf 8781505959783715651750) (lf 123709890928845) (lf 3293455)) (node (lf 18143888236565) (lf 31339772715033) (lf 1876069) (lf 3277119)) (node (lf 11476967587) (lf 5436399685) (lf 15906726061) (lf 3342703))) (node (node (lf 1140957193) (lf 97318121824393) (lf 729113) (lf 14020102025499227553884)) (node (lf 1677910035) (lf 1450129) (lf 8523604059) (lf 3277083)) (node (lf 14832345229) (lf 2072749) (lf 1062975421309026468) (lf 3342667)) (node (lf 55528894308389) (lf 1679437) (lf 17114718443) (lf 3506557)))) (node (node (node (node (lf 11074084997) (lf 102266795671606) (lf 11074084997) (lf 11074084997)) (lf 6641602578041397330052) (lf 1513262256791060496) (lf 130857454665904)) (node (lf 82814444134824463330082835) (lf 1053944579064430763) (lf 14832853147) (lf 140204511576254)) (node (lf 84628054252200188107194376) (lf 31339638464533) (lf 123710025212121) (lf 3522857)) (node (lf 8191210140627843104918) (lf 17114325175) (lf 15638257893) (lf 3318163))) (node (node (lf 2751602697) (lf 96218610196643) (lf 51132995624981) (lf 1859763)) (node (lf 29138736029701) (lf 7449485359) (lf 68725987057741) (lf 3457285)) (node (lf 17044376608787) (lf 93696104730989123407855638) (lf 6913040483) (lf 3424567)) (node (lf 10805813393) (lf 5704818693) (lf 9224444023324234498218) (lf 3408231))) (node (node (lf 9887797112474236461060) (lf 57728185999397) (lf 990909030104334484) (lf 8255266875)) (node (lf 99516071190661) (lf 1369121227842879504) (lf 123709890863261) (lf 3391763)) (node (lf 51129505521685) (lf 11585104751532957909034) (lf 13134568226422340206628) (lf 3178821)) (node (lf 8338730055520019054755) (lf 7047159877) (lf 15906676909) (lf 3424627))) (node (node (lf 5435957257) (lf 8560081976655523119240) (lf 6510288921) (lf 1711438235534458972)) (node (lf 3691175955) (lf 3557187619) (lf 123710025195679) (lf 3391773)) (node (lf 6375612447) (lf 34638576148527) (lf 108203214782563847118798886) (lf 3342673)) (node (lf 55528357404677) (lf 7315497029) (lf 17114718383) (lf 3408255))))) (node (node (node (node (node (lf 1204357) (lf 3211649) (lf 1204357) (lf 1204357)) (lf 125905692565667) (lf 15906513101) (lf 16040960209)) (node (lf 10805715081) (lf 32438747504683) (lf 1794139) (lf 70927023726687)) (node (lf 100615985504407) (lf 3959840803) (lf 70925010329693) (lf 3522847)) (node (lf 6375858207) (lf 69823216672815) (lf 131407143526567) (lf 3490133))) (node (node (node (lf 11074183301) (lf 1867876) (lf 11074183301) (lf 11074183301)) (lf 1368103) (lf 123159329734800) (lf 1007715)) (node (lf 12013756563) (lf 59926403964941) (lf 16846119067) (lf 3162371)) (node (lf 119307280507017) (lf 1387137825643986964) (lf 123710025113761) (lf 3359023)) (node (lf 18143888220177) (lf 140200551833775) (lf 1925227) (lf 3514795))) (node (node (lf 92919001391241) (lf 127005875314855) (lf 12544200348022960848916) (lf 8523800631)) (node (lf 46732801187861) (lf 7449600047) (lf 68725718491165) (lf 3547567)) (node (lf 10404368998033204142098) (lf 104465887019174) (lf 13060772241828668530722) (lf 3359035)) (node (lf 15100813465) (lf 125908377247941) (lf 68726792429645) (lf 3359083))) (node (node (lf 918828892453707908) (lf 89464347790445215167578120) (lf 12618104422856315682838) (lf 16980598971)) (node (lf 117110136283269) (lf 97318390276241) (lf 9298154428528259072156) (lf 3277079)) (node (lf 10478164980977407000588) (lf 1532061) (lf 125909316706469) (lf 3490121)) (node (lf 29140078338083) (lf 12101532535098593280008) (lf 9298226494919463764140) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 1245208) (lf 1089541) (lf 1089541)) (lf 125905692598437) (lf 15906611405) (lf 15906709681)) (node (lf 14027202705) (lf 58827831877675) (lf 8255168603) (lf 115457138711704186634747966)) (node (lf 100066162565266) (lf 12148170915) (lf 70925010313305) (lf 3522851)) (node (lf 14966595743) (lf 11732696719070564040734) (lf 130857454854310) (lf 3424599))) (node (node (node (lf 22541129293829) (lf 2080894) (lf 22541129293829) (lf 22541129293829)) (lf 56628003282983) (lf 5704933395) (lf 811059)) (node (lf 29138736029715) (lf 11068532859376786243596) (lf 68725987057755) (lf 3252619)) (node (lf 720660063086346376) (lf 99517749035156) (lf 123709622460577) (lf 3391797)) (node (lf 10625473221738958618640) (lf 1564833) (lf 109412288176133265261609002) (lf 3375461))) (node (node (lf 1155085) (lf 127005875364007) (lf 121510599237829) (lf 2056315)) (node (lf 99516071190675) (lf 12819226791) (lf 123709890977949) (lf 3211535)) (node (lf 120407194820755) (lf 855784546461073558) (lf 15772475619) (lf 3506491)) (node (lf 2886000675) (lf 116561924366468) (lf 13429720636300764741676) (lf 3244399))) (node (node (lf 1433759) (lf 97318121824421) (lf 5973385241) (lf 16846119099)) (node (lf 1237015) (lf 11879653521) (lf 8523620447) (lf 3522841)) (node (lf 10537312397) (lf 1482909) (lf 1062977070778040516) (lf 3244363)) (node (lf 24741763391493) (lf 1925325) (lf 1648378493627318318) (lf 3416479)))) (node (node (node (node (lf 4630814725) (lf 1409068) (lf 4630814725) (lf 4630814725)) (lf 125906229502117) (lf 6510223437) (lf 130857723297968)) (node (lf 1812111379) (lf 129204227498147) (lf 14967087323) (lf 140203773386943)) (node (lf 84628054252200188107210772) (lf 12282388627) (lf 106390194929471084095537184) (lf 3408169)) (node (lf 12819095703) (lf 17114325179) (lf 57731273498665) (lf 3359067))) (node (node (lf 2751537157) (lf 10846928735012546469922) (lf 14295916691) (lf 2056403)) (node (lf 15944596496389) (lf 15906218125) (lf 68725718605853) (lf 3326211)) (node (lf 972865490711134344) (lf 31339772698647) (lf 1013431976446263456) (lf 3522869)) (node (lf 123705863954585) (lf 6778626117) (lf 15906726059) (lf 3506533))) (node (node (lf 24740957888517) (lf 1384489) (lf 990910679573217476) (lf 8389615675)) (node (lf 117110136283283) (lf 1450033) (lf 139103322218709) (lf 3326223)) (node (lf 15944730714125) (lf 31339638497305) (lf 59930162520101) (lf 3309887)) (node (lf 11476983971) (lf 4765294601) (lf 139104127639781) (lf 3482023))) (node (node (lf 2214731789) (lf 128104447402121) (lf 6510288981) (lf 1711438235534573676)) (node (lf 30238650343447) (lf 1466419) (lf 8523603999) (lf 3293467)) (node (lf 8117288054694580748428) (lf 2072733) (lf 1062977070777794724) (lf 3440973)) (node (lf 55528088969221) (lf 5436448837) (lf 16040943791) (lf 3539325)))) (node (node (node (node (lf 13221568645) (lf 1490998) (lf 13221568645) (lf 13221568645)) (lf 8412526040113757855906) (lf 15101206733) (lf 129757943038128)) (node (lf 10134659219) (lf 1417261) (lf 14967070931) (lf 140203706269886)) (node (lf 88520954929301) (lf 11363446580124630417428) (lf 123710025212113) (lf 3309867)) (node (lf 1318945) (lf 17114325167) (lf 128108608659625) (lf 3342687))) (node (node (lf 2751668233) (lf 100616656707747) (lf 51132995510293) (lf 1728691)) (node (lf 46730922074117) (lf 3154468903) (lf 53332555702301) (lf 3482023)) (node (lf 32437673631771) (lf 93696104703966975552176150) (lf 7181475939) (lf 3473719)) (node (lf 123705863938193) (lf 6778560517) (lf 1941613) (lf 3424615))) (node (node (lf 9887797121270329483268) (lf 57728186064937) (lf 990910679573102740) (lf 8255135803)) (node (lf 117108257235077) (lf 11879702701) (lf 139103053717709) (lf 3490067)) (node (lf 51129505521677) (lf 11585104751532957909018) (lf 13134550210374361710628) (lf 3342661)) (node (lf 1351717) (lf 7046995977) (lf 16980484301) (lf 3506547))) (node (node (lf 5436088337) (lf 1044928033423917192) (lf 123709622493337) (lf 16980599021)) (node (lf 3691241495) (lf 3557187603) (lf 140202833862815) (lf 3490077)) (node (lf 2080595991) (lf 34638576148511) (lf 108203214755541699262988326) (lf 3375445)) (node (lf 55528894275589) (lf 7315628109) (lf 140203773485287) (lf 3441023))))) (node (node (node (node (node (lf 1335429) (lf 3244417) (lf 1335429) (lf 1335429)) (lf 125906229436579) (lf 14832738501) (lf 16040960177)) (node (lf 11879456905) (lf 58827026571307) (lf 6376104027) (lf 70927023595583)) (node (lf 100615985488019) (lf 3959840787) (lf 53332690051105) (lf 3178785)) (node (lf 86441664369572614550798358) (lf 69823216672799) (lf 130857454854370) (lf 3539285))) (node (node (node (lf 13221666949) (lf 1884262) (lf 13221666949) (lf 13221666949)) (lf 30239321546787) (lf 1728595) (lf 1007699)) (node (lf 7748434236364146507923) (lf 59926672416781) (lf 9224371956933029675162) (lf 3187075)) (node (lf 88520954912905) (lf 1387139475112755220) (lf 123709890961617) (lf 3457327)) (node (lf 53328528777241) (lf 140200551833759) (lf 7449976939) (lf 3260771))) (node (node (lf 83572548509828) (lf 100617059360931) (lf 12544200349672429617172) (lf 974951)) (node (lf 46732801122309) (lf 91277957943850287122169894) (lf 105180088500219139439820828) (lf 3178765)) (node (lf 120407194837147) (lf 104465887019158) (lf 15504023779) (lf 3391803)) (node (lf 15100813457) (lf 117111747289221) (lf 68726792429613) (lf 3539307))) (node (node (lf 148437157003280) (lf 89464347826474012186542088) (lf 1777753) (lf 17114816747)) (node (lf 6641530511650192507012) (lf 11879686313) (lf 1826911) (lf 3375385)) (node (lf 10478164982626875768844) (lf 2072763) (lf 130307766132901) (lf 3539273)) (node (lf 55528357404707) (lf 876621) (lf 1957999) (lf 3219847)))) (node (node (node (node (lf 872488965) (lf 100066027552796) (lf 872488965) (lf 872488965)) (lf 99517145063557) (lf 14832738445) (lf 15906513073)) (node (lf 7674638256168252833928) (lf 58827831894059) (lf 6376087579) (lf 115457138711704186634616894)) (node (lf 1253401) (lf 12148170899) (lf 70925010313249) (lf 3211559)) (node (lf 10671579287) (lf 12819325111) (lf 130857387704486) (lf 3473751))) (node (node (lf 1140924421) (lf 56628540153895) (lf 745555) (lf 679987)) (node (lf 29139004465171) (lf 15906218155) (lf 53332555816989) (lf 3260675)) (node (lf 7969714099905612644488) (lf 1499191) (lf 1013431976714764496) (lf 3424565)) (node (lf 10625756950164884652048) (lf 12752126112) (lf 16040960235) (lf 3391845))) (node (node (lf 24740152582149) (lf 819750800968704162) (lf 121510599237781) (lf 8523849851)) (node (lf 117108257235091) (lf 16040452263) (lf 139103053766869) (lf 3244303)) (node (lf 981886983952629915) (lf 31339772813353) (lf 15504007331) (lf 3522875)) (node (lf 87650737709102135901454371) (lf 125358017388676) (lf 15906726117) (lf 3285391))) (node (node (lf 11678236816) (lf 92919941079177) (lf 794713) (lf 2072701)) (node (lf 17044108140563) (lf 1450153) (lf 6510338079) (lf 3195163)) (node (lf 121506572181645) (lf 2072757) (lf 1062977070778040484) (lf 3260747)) (node (lf 55528357437477) (lf 1925339) (lf 1648386740300103726) (lf 3441021)))) (node (node (node (node (lf 78582687194285503361908741) (lf 100067638165556) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125905692565637) (lf 53331750395921) (lf 1071986469257216176)) (node (lf 5570207763) (lf 129204361715875) (lf 14832853203) (lf 140204511707358)) (node (lf 84628054252196339615170568) (lf 12550824083) (lf 106390194929471083827036192) (lf 3457321)) (node (lf 14966579351) (lf 12819292335) (lf 7047274537) (lf 3391835))) (node (node (lf 22541666230281) (lf 10847144907794660253730) (lf 14698569875) (lf 2056371)) (node (lf 29139004497941) (lf 8707655931444491223180) (lf 68725987057749) (lf 3350935)) (node (lf 972865490711117960) (lf 34638307581975) (lf 1013430876934635680) (lf 3359031)) (node (lf 15100813471) (lf 5167947781) (lf 16040943843) (lf 3539301))) (node (node (lf 42333143932933) (lf 57727649128487) (lf 990910679573217428) (lf 8523833435)) (node (lf 86321931657349) (lf 26941189365801) (lf 123709890928797) (lf 3490065)) (node (lf 51129237069845) (lf 1405154423445291032) (lf 59930162274341) (lf 3350935)) (node (lf 12013854883) (lf 7047012361) (lf 16980484325) (lf 3359091))) (node (node (lf 2214731785) (lf 792726454291169416) (lf 53332287332377) (lf 1711438235534573660)) (node (lf 2080579607) (lf 3691421747) (lf 12913288357932669026334) (lf 3326235)) (node (lf 2214846487) (lf 1135009372759752860) (lf 1892455) (lf 3457357)) (node (lf 29140078338053) (lf 7315529805) (lf 17114718439) (lf 3359103)))) (node (node (node (node (lf 10000375941) (lf 1523770) (lf 10000375941) (lf 10000375941)) (lf 8412490009117514285188) (lf 123709085556881) (lf 974947)) (node (lf 10403111059) (lf 26941055131685) (lf 16846151899) (lf 70927023841377)) (node (lf 119307280507029) (lf 1387139475112869924) (lf 123710025212065) (lf 3440941)) (node (lf 18144022470681) (lf 17114325151) (lf 15638257833) (lf 3375457))) (node (node (lf 84122371432581) (lf 127004935774371) (lf 12544200349672429731908) (lf 137454121795762)) (node (lf 46732801155093) (lf 7449468971) (lf 68725987057693) (lf 3490053)) (node (lf 32437539397651) (lf 93696104730988573316399126) (lf 6778806307) (lf 3506487)) (node (lf 15100813469) (lf 55531042086981) (lf 68726792478821) (lf 3457383))) (node (node (lf 112710479126669) (lf 57728185999369) (lf 12618104422856315781190) (lf 17114833147)) (node (lf 117110136316053) (lf 11879702697) (lf 121510330736797) (lf 3522835)) (node (lf 10477894764999764770828) (lf 11585104749883086422042) (lf 13134568224772871192612) (lf 3375433)) (node (lf 24741763391523) (lf 12101532535098593296452) (lf 15906480301) (lf 3539315))) (node (node (lf 82209907429036952849055752) (lf 1044931881915957384) (lf 15034163412) (lf 16980599005)) (node (lf 10256632915856673923090) (lf 3959873587) (lf 123160269373598) (lf 3522845)) (node (lf 6375596059) (lf 69823216705591) (lf 108203214782563847118569510) (lf 3391829)) (node (lf 95119098552483) (lf 100344827939109294114897932) (lf 140203773452463) (lf 3473791))))))
set_option maxRecDepth 524288 in
private def p2446505 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa1e9c46f07a526662368998927310cc49c48d385fe234a42ec2cb10b9267e29d857a933b24a433b499b87360eba4ccc42901f21182368c6d100cd238600188e10dc5256626189588d531aa40014997808209da4cac22f04cd1d3e3ac874e93270d7439587458ff21d124c8c54b03b5263e316855a8faf1fe43eb47ab8006151435a87570f552636080898b886e029a4c4c29503b5261e06386ab828a000c35586f08ed70fa42f6876b0fce1f2a00fc04512be04dc207801f00c9261631b869a912b225419049838c6e0d124c0c5fb0c311e163c2867692ff17cc34c497d8806103430c497b83ae18fa4bcc4f509e621ea4bbc5f70c291c1e383806687a714441e9845e835b019c0d687078d961f9438349758bfa1a624acc0c512b11a96327867687170e2c35280668da31f3c36848e38bee238c4a4497385ee23ca272c15109c925c62f985d30c3125be08081308e2f1c5c131496d885211024b5c01d0ae122f61a38345020a22f24b4c10302591cbe327872e92cf0e641cb806e901f0d94407496586f223ca4b1c9310d720c7a4abc59b12ad258617b886091230bb444843a5874a0e9c037495f808a023a4aec42908c5256e311862112852566397832092af151c4a448db85de0eba397c72f11b619da4aac5470a9218024a9c2f90649254621784e908bd253e327869f0d1d253607c8116929703b423149498bee161a4a3c3df08be088c3af49458bba1a02093c0850032049c0234943864225064348440927f12fc33b47738ee60fa249ec11b0e5a0c8249dc2f7067924e626784a6926f10641f1489786920d1c1668896926b0cb4499c63d08b124c6314862d0cf224be3d9855a925b15042a18836925712dc22049298c4e1102493c2f7063d249607a80f10d91248e0f982f7064524861128348921f0ee448748958c5e110238bc8950e2d247e33c87858f0a1102480c23d10f1228607c864b06750ba61e8857c85bb0ba416e806e8a33069c28c47b391421eca376c47b12011b1636286ec8d9b1b34033431d85f207cc1aa831d123b1cb408d491b88021872488c1db06f2244248cc379075d1af635e8716922f09141a248498c6e002404e884906920b341a34915881615ca489c59b0add1db63b683e892230a0c1ad490f8a761562486c65f1059141e28381149217031425c8904921315743158442920b11d448249078772222a482c3b9088d24060d38900920711e4480c03d023523fe2ce856e91fb0bbc30e4121824209da3ccc23d06891dbe1e285728d631e641f486b10edd23ee115837b06711bae3d286ea8d731cbc39886b90d7a1fbc3d988f98cf218942ad48f785f22182472c5470b3a239247ac27d0ade15c4204801d079923ce324822f067123c62ad86250ce923be2ca822f04c523b6117859704cd1e2626788ec8ea702fc19342238ff21e2210ec21d000e088a370c1c105da0eba352c6d10f9e1d4a064c00301921a943f286e091db10cc22d48eb84260f2c2b848e98be215342c348e7820a01ba472c2030add1fde3fb87f90e55238e31986989157197c455476985e60b8c03746a78d4e1da41f448e18fce1aa246fc64f0ce9237617c832510ae19d246dc7e30fdd01ee1f0807b07bd236632c835a91af188c314868e91ab20fc18f48a3903207cc41247858fde1e063f187808d831cbc39986b90d821fbc3c288a291a719141bf833a91a318a433b48cf859a09fa466c54b0add232e3b583e88dfb1b0437e48c983fe09da1c9c3910725231e276868e918b21dc3f448c3873a0e7c03748c184fe074414048bf871e0d1a45ec24100dd22ee29d889a917321a422148b790d20c9245ac5470ad91bee3f686fa9167175c2b748b1874e0d1a457c409080e1a02456c65f0d0122ae2fb86989153193c2e38674914f21342be48a58caa19da451c4450c4e19da449c2ad112619d2450c7d50fe1227e11e8313069122761cd8698913720fc2ae4393872601ba44cc241072e0d2a44bc18b00dd225635e87308dff1b1437f48938fe21c863ea872091230b7c03747af8fda1eba447c28104fe0744110488d8866115a445c4290885222626186788ddf1f9c377488781aa221621a80a68f631f8c3d8488381be1172440c2ef0c2921fe425871290fb0dfc34747378e6e1fe4373487b80ce0fa436687e70ed521e61a28349032a04223d1c7a50f451fae28a87a18fd61fb43d047bd8fc61ef23a0c6c50e8121de3fc87f690eb151c2ce858890e713b428a48718ffa1cee3f1873a90df1ff43c6c7e30f191cd6362873490db045c396c72d0fda1ba2435c5bd0ce921a642a873290cf033c21a84568faf1f5c31846d585de06cc1d746b780ce1adc36a4865897e1452431c139033521860f5831e90bf07e418f485d83aa094a10ac5db042a15ba178c2f1008a09fa42dc1f3063d216617c86790642215e41a87ee90ab1b043c2485385f20c82428c7ed0fd5213e21b863e909b1eb43dcc7f90f71212e3fc87369093002c128809d0691211e2d082f10502022430e4845800a002410f484382ce058402a813f027a1b2600180670d521f9c366405d82ce058402e813f0d921ab600186ab8d5a1aaa420c55b107f1cc441ec7d50f6520ee17b8320907303b419d477f8fda1dfa41bc00307d21aac3f0876c906b1ae439748338caa19d2418c7ed0e5920be2cf824504fd) (q (ReplayFast.packedGroup 6 0x192407c847307a22524231862f0c560cf4514ca290af9252632487930f1e1d043b1833d0c5a15f2471c5f711c625242c6854f059a093a534c33d0c5e118a533c0ab0d5926fe2ac89bf07bd297e329895114be19da532c5470a96094a531c4ad0ca619da530c6770cea0ff4256876c94bf21443c54a5d8ec61e0a4c7c98f063d261634e866909fd25060c4818d1309225605f89410fea1fbc39a87811129250605f88d10cee1f9c3138940934f0d540f987530e661cc442a883d134d22e645c83268fd71fac33b47a18f4219da52dc2250afd296646288de9493024c07f4a358ce61e842884985930a0d1a392ca3508c9155e39287d70e6a1df43f48325088a155c33c4a478e7e1cec3b887fd14911b1e523856c80b71b0c363805a94af0ed42ac4a5588be294e315857894a3133c22b4a4f8cae1a2a526c62b0abd292e3d6853b0f7215e24e2c0bf13891bb605b86ec938307cc4e04a4988c2189c4634a4780520f32522c3d10af1216e17b885a948715e43e087bd0ee21ff422f8627142d24164348904947f10a42208a3f08bd29061e8845e947f1dfc3c54a3d817e1f1251dc18d0a0128e61868900946f069c08a4a358ee21f02518c32d126a0c3c1868a309467151c2c548b38b4222ca518c3cb001528be38687ee925724ac4348320945b0c241a248bf862222fa515c22f11e615fc514c7630e79289e22a8457144b009c1e74a2381420432510c7a5080e1f1a018c031016a046a473c967068a0d1c12688e693e717044f94a1f86120d2250ec42f086220da181c313062a002a180c30106061aa250ac3531429286e43081eb0e621af44764a19941e171c41e87f10ce9285e32184ed0d15285601e85970c9208bc47687db067a09a40f68a1385b22492508c8571149283e2e389b6941b0b3c1274a0b87721664504c5590c5610fa503c35d01321bde1ad835d0b52051437b8772940b1dc439f488b88da222a501c30906592806187830d001527fe236896c93fb0df41bd86be886f10dc4fdc30f0c7d1c1e0a0870693f31fbc3c0844693ef1fbc3c0843e842b151c10a49f5885a110a4f9c53d136d27c62fa86188f971f2c2f642c385720b6a15dc2c30576098a4f7c177022d27b615d876a93d714f42ac48fb85fe23ea4edc2ff01ea276a4f4c62b0af9279e3b6853f0d591f262a7824b0b111ca61bf868c85b7019c39482da8b9b17341f487c88d631bbc0a244c78d62131a4f2c39b068d278e0be835c83c714fc0f149e18072046a4efc14506b91f7619c87dd067527762a5857293b70df419d49d986120e6c1a249d78bae1a024eac2d904d5248613380ed1241274e01b81a5023527462ee83f089670e1c1c286cc83c7078c2ad44ab89561452243c42b028212cc249842b090e1102383c42b095613ac249417b82f205ec34741af8e0e06ba4e4c65909e227224e7c5e70b1127363ff87630af122ee1dc88bb0649269e05f81f3134d272e112899e93930e0c34749c7827e0d7a4d3c479134d27163a9872d1205270e3b18730938314ec2ca855a937f1ebc3b049bd8f6e15724ddc83d0ab526e62f085d507e126de0f7855a936b03b408b49b3813a0422051c0a30c7d26c61668250935f196446349ad8d1621be437845e93570ee42ae49a9883210544cc48c78c86231a283c0f9085211dc395873304461bac42a85068eeb14ec2be45078eea141c22049a78b320ee448449a5909622824d1c375102126861b98814933313ac278887a927300dc0d5811a91bb0a242a186dc919700c413347f985b2014415647ed885a1102247c48f0289038632d835a81a30384068800a8fcf02fc19047e58b561f8e001871d05211f86146876a8fbb08ac3ee47df850a1b223eec22712491cde08b873711a51f6e11381df04cd1f662de855a8fab15c42b78409079901fe028841900fd1f3e0f7826a831f191419c409f831e027c08647c78c6a115a3e2c2f70f2a0c843dfc8310e71129e33684a68f53152431f42fb85f60bf435647a7881a102422d414b862e10d4080814b014d1e9631a84588f37043409647978c7a116a3cac2f706751e4617b83388eef195446e47758c9626623abc66312711ad63ab86b48def1d5c37b43e98f360fa2033c79b00cd000e3cd80028deb1e6c37a47058f9e1c12357c7cf0d5d1c463f087108eb31f9c46546a98fce1aa2361c7e50d85073e3ac81ce830f1d640c3409b8eb2026a00bc759002d1c6e3ac871a8e471d64391470d8fc61c32385c7ed0e151c0e3f687028db71fb436d46cb8fda1b2a3a3c7ed0e8d1b3e3d286ce80ff1e9403f46b38f4a1aca3b8c7a50f211d963d287648e031f5438046df8faa1b7a35dc7d50d751d8e3ea87be8e4f1f543b145ad8ff216b2249c7f909250b1e3fc82c68dbb1fe436e46d78ff21b5a369c7f90da518c63ee86308e4b1f7c318470d8fb618c2385c7d90c6116b63e285ac8e131f1c2d645458f521512382c7a70a89124e3ca84928e071e5c24943ff8eea0ffa380c77707fd0fa63b883e8858f1c9416346df8e4e0b1a0e7c70d039d1b7638481ce8db71c2c0e741878e0a061a36cc703030d1b5e380818681371b7c04d46d38db2026a367c6dd01351b2e36d809a80ff1b5c03f40678da6019a361c6cb00cd1afe3678066802f1b0c00b46bb8d76005a359c6bf002d000e35980028d5f1abc00146b58d6a) (ReplayFast.packedGroup 6 0x2da2191c64b103a191c4138aa10c3e188c19187310bee24ac41e869d0cce13f41f88769083a101430c85910fb12dce323882696e30b3c1a24b6d96da2d725b7c64b10392db6323895792ae209a455cb5d115620aa4a1c4c312852dae1e283f092b712a4452492b8bee227208dc6210c46208c08d80bf08ee256c495882a96d3188c18f8731107a283c5b2411b823620825b1c54b0c7d178e1e285e30ae9046e4118643105a043c18c86470c9611c4413881d16c620ac24185f712ae227441288a30cce19a408d83f1015228825b3c81116cb0dc440a4b638c8620b4455c64b103a0e6c32388ab104d23c6478831e96c3092c43c4b5f8cd60c4431f4b5d8c8620b24ddc7310b7a26ea5adc181023120a6323882896b303b4112837906952d5e0e8824e95db11e45764b558fde21aa5a9c841063d2d4600e83ce944b115401384569273115422b88af14490b0e044808d04fd046e2cc803d06aa187c31183230e661cc437586bd107a24e408b811b04d6099c507817705852d3e24f863e8e5f1cbc18f4b4d86e220425a5c6610cc60fc25a4c2250e621af413349219242045a5a3c81506e620aa4adc95b168b12e44d146f38de605125a1c4cf09ba0fc2523c4ed148d2d0605680bb0d69225625b8894947b03e451e4b3f808e09da592cb25064d2a0e541823892470d8440f472d822e1cb449141d583aa093a59ec367103d2cee0f58326831f0bfc0c74b3983e60d3c13348a78a760f44453890e92e70d3c4b94b378b42084453d4961869e258259ac7470e712cce0f988d5138123c63988835107a1fbc4784b3184960d12597c34f10392cb63968114965702cc3544a49817e2032470c0c701662384524476f840a178c3b74b298c9e231a593c2f7114124de01d8936831f0dfc0c748d1906221444688320964b030417d412f809204ba591c6a90e1e08e2557c637155d101630d84050c292c860fc8992963f12dc2234b1d85f22b2258dc68f058a1a2a58cc0670fa12c5e2e38ad492ff199c4bf4b158b221852589c573080e0f32588c5c703f22c32587c5cf0add2c3632a895310ae19e23c2c4c3085211ac3c24b0b83e2078435647cf8b321f3a4e7c225139d2c2625c80c5085211a44a14b07921a133c3404b05808a04b250dc34f143528f61a88a3c90b70d3c42d4a75896e1a7c32786770fd211a411184290c8613b43f78781087e1fcc3d183d28fbb0d4c3ee4a1b85ee286a099c647026528ae3248a2a890f19742434a538c8e294a438c65910e128e62cd8a74938b0d544e24941801228e203fc1a900fd21b61a8886c874f0e9c4a04923869e248a383c65d0e0d237618288dc909300144244ae785ca2b9a487c593121d2a9e3228aa69227151c4894ae595ca204a53ec5d714f9052e067814a94bb075412844438a7610a41e8846b077215f452e8442826711ac1e884290a76164c1dc855d0f5a1ed4111876510aa118c1f0844301da00ac054813296071f5c3d64a3781f211c451b4b018f6619e257bc353045e2bda57fc03b006a1b2257ec069008a043409a4afb877a07f42ae4af9826204cc042804895ef165c4a44af58a76164c2ad4a5384461ee4529846295e709145194af18e9e23624cbc2ed132d2bbe071800a95db02fc575c3b908852ba61c7831106892b9e1058996946716745194ae586aa206254bca97008e09f2020c2ed00820a02571c81906a22072570c54f047e1622554caa90ff51dd62c987749203002448045ad851a16b256fc22308bd145e20c851685d3164c29d82e895bb03945014adb866a15f256cc3b5077a20da56bc349032a0d1256ac3b914112b4e17f853b0c9208c414481e70afa1b6e36d87ba95a3118c318c7710c612b3e21484c30172247a566c7710f6928a63248a29067d2b2e18a8108941319e43f787810f622822564c1f906492b1e21a8ac50c7a0cb2562c201041e002a55ec8eb07962af42a484df09a20fc2561c45908ae101c1e74ac184f2006c13f45b78b6e18fa480c31312012afe10582808f330c4c3cc4abd91d6038c31c845a93d327a42314ab5956a1e124cec47705f202fc25b899c9577084c1404ab98812187255bc37f135d2ad6317899d933a0c92559c457156303540054aaf873a17ec34c4aad8b7a1872438c64301f20dfc5538871118d2a9618a8967154a01ba555c06f11860ebc0c6869a955321444544aa785fe0dfc19f4aa5820e0d1a551c0bb0066046a147c76d051e1afa550c4f90cd21a6a54fc54d0be2163a54ec31304960d2254dc04902692a66098801902692676399883510aa1fbc4ce49ff898627fa54bc279010e09f2521c4bf0fd524fe327893e935b0f44321846f09da290c312862b1359264e17c865513260c7a54ac5e107e117762ee85d107e12a4e01e847b0235245620889149523089413b49e78a7a279a547c2ed05be259c0378a8d820a0d2a545c92f11512a262f9889c950f17fc1ce8698950b041409a4a838e221afa540c0af064129fe0f486ac94fb166c45a421583e615820ddc59b042906c60dd81b094f70bbc13c4a798be215342c44a77820204b20d8c1b100dd29d62a385db041a15ba539c9e908bd29c631286788eff21443bf843f0c4e19e2537c2e70c29194632885c30ce929b60ce83ae90db11b407c82f7017e21b43f34a6b85d6176c2b6856f0c3a085c20083cc9293))) (q (ReplayFast.packedGroup 6 0x2d4c316892e929718f4213894b069130ae116857e8e5319643944c298caa1f5a613c0390356046251bc0b7146d1b66277813d08ca1e3436c4c2590a219e438585cb125909a62cb826895ff0f442cb822f05ee046c18f872b0e62212c3dc86bd11e60cf42be88ed070e0e1407d854315fd226e44d8324983b07ac60e4c23834e290a517ca2f0cf1308627684648e2f07ac17b834f045e1c5c18f4b9385fe1d3c3a0833906b608945c9468f87060d740bf868e983f0be442f489588ee225260ec03d1239306e1c0835b057e1a3260cc1a7097e171c32a86790fea1bfc39187f910860a1416b82a8982f0fac1f785e4982b18d422a495985ee2562530c65114c1283e2cc8a0e80b7168402d4c1383120422608c7b30ac12d6e10885a10501060e0c18790963307cc135417982f22d6a2f7cb190bdd025e04b87d6981f176430e4a558f261f0c52a4b7588b22dd422b4c0d8caa207a605ca2506052cb6596883a981302dc41d4bdb96d62f6a603c8a510ae214a602c20304f11dd619b877485f70bec19080ad17cd300e2e38c0183f22bd25f8cbf1107529fe0fe8a7e97ff1ba408c449f893e14024ffc0b913fd206e17b82f910350b1e14282c697fb0e841a24bfb87e222be2e988148bc322bc2f088b497f310ac22041df83be2fde11488dc97eb0fc41f9887a97e702fc3f3846d17e303e45964bef93ce15725f6c30505122362363c6c70add2bbe2548aee97d707dc1934be997561a2a5f3c6ad05f6079418f492586720cec119823112492f96316855e90e711c443946398c72153c5594bc3927e02dc5e14bcb8c6a19843318bca97c702dc48ec91d064d2f860728ab097bf12b45eec5cb0b861dca3bcc1f915151b0e361877908352f6e2ec856c97b319b431f4bd789da1ffa4e7c645139d2f5605b87c497a72f4c22b4ab3944a2aca5e9ca2501a6002a545c5c715152c3e2a48b0e972f033c5cb4867979e219c0054bd1848e0d2a5e7c3cb01ba11725e6c5470b36244c2b68a870dcb00a400546af8d5e1b925e5cb6b08a92ed642d87bf12e52d7606e8b5c9743165429d855d0f6619da595c0db04320cb2592c5c50ab122c645887d4846f0bfc32c8237031d235e43b884b02fe05f446b833a937b02d44de4ad1818e2caa521c69f1485229e32388a6933f19244cf446988d22c92539c64715a1155e08d8556937b0ef44de4a5f895a297a3ffc64714e501ce32387fe801f01cc00747258c8e1c92453c593114d1f1608d87c4933f16544cf493f8d3e24fa4c2c313130928f63258a3c8887191c2214b318c8e2ed2174c64705d12ca61898b30960b1a7c594479583822c123b7c54b0edd1e4608d87948817046c3c842cb88162e820eac2cb03a92f263158444920f0bf4190486988d620ec43489068fcf0bdc3f34bc788d6241a5e2c97908c108de1ad81cd046d09a601e82689787215c1934bc18c3618742e88600937b01540fd8033002e26f25dfc01904ed2ef60228136977701240964bb9844a09925dbc59710252ed6214846b1481110e2c9844297672b1440949cf909621dc0c789cf0d19233610388cc97630bfc40f4baf81a2204202dc5db0c39003e007805a975b0b042bd4bab8bce185a13dc225005609ea5c7c9d7171e29f25d4c65709d61a3a1fec3f907fa158256dc63b06592b461e885930a761c2c56887bb15b52e9e18780cd065922ae2a488aa96c3217c42b88a894a310cc52849f5865a08445b04801816627d23ffc8010ffe1d8c3b88a7388de165c1e88a72882f17b43b587d3082e1ada427c4cf16d51fb605987ec862f0c5c427499f845e267a5d2c22f031d2e8e062883a9743008c1e74a0d8b16161c0e88a0c973f08ac3b54b9d8432081c0054b9b958600a422c4b9983f20c9a5cbc0dd00152d4e314862516a52e562a485ba944f10cc513472585d211bc1e8872497270a0c0ed4b0b83021182540cb0b05fa2a02468c4bf11a12e4629d8595141d12ae27584aa943f1c343a442358d521c3c11a49b19362287a52ec2cb14b91b9637280fe964b12e4062896c8a2f06a428b4b0b96162c9418f4b8f880e2e3653e85d7079a00a44894b8b803601225b9c0cd01b6002a45cc1f3077222e25b6cb1b0ed61a2a521c64f1485281e4f18a0696c30cb41078ac2950f153c5b6498580122d82495c02b025922c6013857082372dcc08d880d0c8620b445881c1038a06cc5c088c30bfe261454348b18c8620b408d880d0c9620741cd83af12561da431b810511612e261228a8e92eb199c4ba4b87864a1ccc42a890a925f24bc33a4b85838206cc091806f049a0d2a5c1c3031662002a10bc3cb042e15ca5c0c1c1036601ba5bfc45916fb00745614a6f8b3e29ba5bdc8150bbe174c1f84b798bb2173c1f84b778426080c0054b7589a22daa464c891105d0b9657382e51192002a5b7c613011b023430a4b6d8496162a1d2c3a511792da63d48b6a96bb00fc09b4aef90a21a924c1c9f70d4920a6321882882372dcc08d8643105a0c645728ae3073609141a5810f068a0c540848197048a0e6c4c1869a9543034c57748ab8baa15ca08dc11b16e51f6631d82450b15046e5ae811b021e192c40e824507360d141a58637062a04240cb869a8c4720fc2af432396d615c208dc81316ba046c1cd8b6e8237046c5ae8b6d11560c6441288a3064602dc408861f0b32) (q (ReplayFast.packedGroup 6 0xdcc0128c6904352f2e33189b895bf19843318b6b0c66175c2b9880d0cc2198c5b5890d0cca18d431b83730cfe2f2c22d811f08fa009410d81d10692207440f881309da08bc1a7837f15be102a54ac6630cc218cc54a856c990b2d2c26e8820969f12745a744a38946129431f4c83836e01ba640c39f18ff13f434e4c7d861216741088917048a0eac13c4c7b84222e9a63cc1c5026114be20e84d30a5d314621188c2831b14bc29b818d038e311e03787690bf2186a57fc34f15fd1f662cf87d8924b1924492423786fe08da5a9c31916a51b660d086d897c70d545f141cb8c8e072a613c1eb188d221e1aa88869837196460d468f8cb21a3a5f8c35117e12cb61a88b2c932b165c4ca4bdb87d62f6a52ac64714a9235e32288d6948f190c5234a418c8e2902376c3550dd928de1a88a369843190c6104bf388f6309a593c35117e521f60e08c508e53191439448238c8a21f23f3c351164d140e1a887e688ff140c23f44e38a06138a270c50309c1120e2818482884b140c21244ff8a0613fa29ac535104514ce29988228a6314c4411452f8a5e208a29bc5371045070e0e18822838f071c41141b5836a208a0dbc1b71045133626688228997132c41144c98992208a294c529104507160e288228a47148c41145218a42208a295c52b1045149e29388228a5b14b4411441f883e208a211c4231045149629288228a3f147c411451d8a3a208a27ec4fd104513ee27d882289f313e4411441d883a208a269c4d31045136e26d882289b3136441144d789ae208a0dec1bd1045146e28d882288fb11f441144d589aa208a0dfc1bf1045270e2388c78933f216c4e1899e98f303e42324c3d85ea0be431f866d103d273e1bf89ce8b9b30f42e64be383e62f8a5c9c37f172531a6004800701cd2c064988c6882432e041208121113120be580882e980f1d1442582ff06720d6c112828305a5004617c865502362294603872f0fd2212c3a28877002131de06f832c98eb09441a24c73840208fc2cf8a7a98e30c34100832c98530bfc6144bbd83822ef2548c04315210b261648b56960714ec5818af498df18dc1a34bfd86222ff24a1c0c5128531b62a5800a98d7041454d4c698d720c92633c3531749319632a892298c711441964b2b86122caa630c5f70d2d317e330854d0be216ea62ec59f05de17442f8861498b72fb43ef4c59808a259c45e4c578c7a2e040e08397117926d62a783130c7d1f6612287d9105e0d2401589b496032c04022896698ab259c1d743a587360e92497c379125d200640080c713cd314e1e8864712ba2b3448741cb8cb20e042f581ca8e071c0c3c549e984461ee44f44c5185da257a611c4ed18453116164824e82f713c40bd851485f7193c17d49b18bf60e7434e4929898603144d883250e6620d442a87ef125219e24d8c6290c5e247a2bbc577188923fe2bb89b0904f23fc4134b019602209a2f0c5e1104d273e4e788268c7318e441348e991d2209a5e0c57717812f365e6882695c32b844134917922e209a579caf3104d2e3e5c78826941b28344134b8d971a209a54eca9d104d2e265c48826930b2614413487590ea209a3ecc7d9104d29be53788269193232441348298aee20a24bac975104d2e0e5c18826970b2e144134a87950e209a594cb29104d29762bb8a5c946728cc4134a9f953e209a0ddc1bb104d28e651c882691c7238c41348b5916a209a53cca79104d244e489882694fb29f441348e791ce209a4bbc977104d1f263e48826909315dc42448e591ca209a124c249104d093612688268487090c413423f847e209a125c24b104d17e62fc88268b07160c41345ff8bfe209a2fec5fd104d17c62f888268a9f153c4134245848a209a2cfc59f104d16762ce88268b4715dc2d1485d8aee2172128c57704a1094e2bb82528b1f163c413458d8b1a209a2c4c589104d162e2c588268b0f161c41345f78bee209a2c2c585104d16062c088268a9b153441345478a8e209a300c5770c0120be41788268b37166c413472d86a61cb2627c5cf0c25313617785a10c392fe62588bf89897056c08c4995807a2652624c1951535311e2e386b912622182622c2d10c01310e2268453026d310603b83e2987f12dc45240158786004c00a832482472e040918898987b29fc3b64c0585f20c7a5c3c0c5170d2abe012812c874b0bbc4cd86e117022abc1d24abb80862aea5f5c23d1809298617c835e85f7298417d80bb17d5221e23d803d17c50c3e187888690fb196443e4c3b81ea067c08a4c39805e1aea58bc46b162d30660f78c1892d303344b44c378b7a0ec42b049b18612002408189b1068d30d623a8b1697bf19dc5ef86749867069c5f148f98f5e214447c4907815a241a47fc54711fd30c608d82f90cb21f5a020c21300812c062cf87d9122d2b6e1e5821915b615ca437cb011721072e0e586910c5621ba3efc65906ba236409e813f0fbd2a6e54c8a9a95531a7c5548b04985f283c580c5c7160130b63d7870b15f62132592cb050ff6214449f4adf8e7a1cfc3b187710ffd273606f8130909b10c42178a1d15b22c92346c2e9109a2bd20e5c9cd0d21024e0fc889b064a0ed41de872b143a2b7a008cc1b00220dfc469818f11b21a3404981cb0fc927d618780d513e92f5616a83ae96a72b8c07c8bd4925f089420548f191e2) (ReplayFast.packedGroup 6 0x1c943c5878f0f5e1c9c3b1855b18062bec65f85790b8220ac2f58a1d06ea0d9c11a8811103e0bf4057813f0d950b9617283a510590b96090820b102a003408e882f03ba09cc07684670c8e040c5bb882505be208423e8255176620641e88123020a224461087930f161d3c3d78c0310560dd41b383af1022207c1bc896705f201c462d42df87a2257456682b18a76164c4d541338d3e30fa08ec2df056207044b38273023a315c081812103ba20bc45e879906061b9410984590266209216fc121003601144b38303117904ce099882085630ac44b38a8485630ac409b8273020a22444cd882f1052048401280a904e60414448810301da0774197825508de2ecc005882d07a220640e481ff040623042768c21102a20942c8878b0f1e14ec39287af0ec6156c57d85790b4e17ac04982fd04690ac609b8273020a22440818a850686108c172853702e2007a139c899170209cc09a812111322e04158834b04da0eba158c2df024222645c08273025a009418189e512ce0bb40908899170209cc09680250a5a257c158816d081d0b7e44c8b8104e604b423f889f172d09ce090826f008a259c1a5412182423154139812d01522a3c1128cc9105e0d1c1d5828105be110e2d084431049103e032840f19750b7e139812118aa04d45c48c5502420b7c664847f18b204d216fc2df151d3156547824118a92a3e5478cc485bf0484120823d172e0b7c021812d18ab04141a186e100dd0b7e090800b02060bbc3ca8c5482430b7c0904a85875e2a144484ccb892a13fa664c27305de09dc0908341075d330e5cb882084e7330c1398a8e998f0c0c4734b8988fa2082417cb89105d331613b8cc38242011462a4cc18b7a22d265fc3fb07ee0f7a0dac1c3036a01ba65ec435001530de61b868099770fac20e85330332140265cca490a6532de16c81ae996b2ef41c94cb38a8e161a658c43101f61182657c2e30b3e090c13c4cad8446308216fc2df1701329e11f800a8a2b329c28a4cab8a8e15ba654c28d050a21ea653c07d0a21246e0e283ae822b045448d8116993f171c64f42c1866e0b0405b883b0e661bac61d8117165a01dc1c54411811e18742088064994b10741e64ca3838e06dc03788758bf2090c43a4ca18d72216a465c355112907d60fa88ca993f07e44784c9d8a8e162249dc11b1275326e00280d5079e116a525c61d0c32167c2f383d114962bd2464c309048a2b5c4644c998b3e091453c42e1861a0cb213ec211000e010c55d8b2b04fa0b841294c9789aa1a02016c02d04d532562b684010c25324e1cc8107069532462b78615059e2552630c4f918c129de0248a7692ef25dc2fb84050c36179421188c312e931fe3b483ab18fd323e0388924991b22441d74c8b8e8a316a644c13f028220da643c2dd0c31284e0db81c700dd265614d89d691eb151c108859d11e91f6e211853483db08bc01e899504d21f6c0f682d71425151634f8544990b1da41718c6b820a0d1c1a5831304a1221e20284250c3521fe0d38886907f20fc601452d884614b462a4339845e0bfc1a9899510fe0ce2627c5c70d19311e33484fe90b3195442c4bcb837e13342994b8f9122186a2a2c4bf0e5d025e1f488370a8a025a3e6c7cd0bd92df614d8b8e964f01a4635493581be2e6c09b8b7d126900fe06d803f025929260e381b7188d0c8e587832293a304fc055816092430c2431f486d8be2313a283c11b05f20c84395884b13b6141c4508b2710da0dec48dc077035d222e214846b088119965248820853727441b7829b03ba243433186610cca19341ba837307e20fcc40f8821102a206440882f9018a0c9439587310e8a222c40e837f06ba04fc48d488b86de0a6c1b9888b04aa26e45e58921179931a6034841f0a0214ca490c9d106de2064332881f05f20a6c0ee83751022208406283250e66215439582230cc2198c1f8867f124211a459881c509ce1074299492193a20dbc40c8665103e0be414d81dd06ea204441080c5064a1cc435e87330dd6222c31b880d06aa03142cb8479007a24825fac1d104a12a5620e85369117222c40949b9800a002410d488b91162d2a48dc35d06b62fb409e8141050a0a345fa883700a20eec61c488b979618cc2d082ef123615b2424c5e70e510a6e4248665103e127c17c8319121a274432f86630cc218cc41089b91696204c2b983b10802101c1e48a9506fe2074634837306ea205440881eb018a0c94399885511162034234829a911703144454c698c66198c4dc859b0add2b7e1a3810317052a565a586330cc626e42b983b107e6127c4e88849102624344108665103e193417c837506e6204440a80c503d60c9439587310e8a0d741ad8bed028204fc146883700aa00d435d48498c6622ca24fc36f10310a6e0e2829b109203aa14dc6370c662a540828103093e002c299847f026e2b7c02481db00d60a6a56fc34315631da41d74a958c6e0d1c0988399093e11fc29946af82fa1aba405c18f067a03e440549d18cc619843198b6b152a19843318b6b0c6a2b7c5a584dd08b627441038ab093a3274440c4adf8cc6198431a802507e2137422d40e782a2039a54ac67d0ae52746330866316d618cc4e8856d0b422a54087837518d12a56330866316d60c6454a8adf0b3531a6330866316d610e431a86330632175c2b98c8508b6)))) (q (q (ReplayFast.packedGroup 6 0xf4408883af01162f02088c82b0c9e2034239848309da1a7c204881115420d945ba8bd3103e2c3c25482f903ba1a943f5872f0fd204446564371901a05bc0af85a11042206411e834112ce15dc020800b086a0dcc241837086e70a6c4ca87a916850dc641684ed06f2046c41588290812253c40887fb15de2f4a0afc82d10320894412837110560dd41b983671022205440f80b703f219644a9872b11ba057a152c0551175057e05b81f912a61cc441e87330dfa1cac3a282f90a76164c60089bd0f2e17041fd8c8906be0d74152837914da057a1b8c53b105a09041b8869f08121de45b34371844a284c1d7837912ce0e3c038881f06e2204405b82f90b26193c29d811b05d21f0c3dd87350e9e1c2c4a9835d11b210bc21881e914fe04f414783e718590dc61b888150b8e1a3216fc63d086a304c1a3416f82de20ac4068819017e090411282df13360e9c0d88a1300de204423b808b010a11a4221828088d307741388aad12510b7e416816f1056203440c824114ea20b432780bf14260ebc4b3838f0aee108c40f882505f214ec23c859307720b7c3cb84c316cd0b7e41283b90b260be42ab8aad141105be21c8819048220341b9881502de082c1cd82de82df02fc1b3881f06e62054238837510220be4120816f1336197c555808505020774234416f817e0d9c40f8373102a11c41ba88110872090416f8bc1075e022c0378189097220942eb8c9116ee0c540b744b9897207e4482895288e30be42c885a1104a14ec1dc879685bf20b41b3881f06ea20441bc896700e20b7c41285a1132a175c5e08b6f08062554363420b8ba6320c1d740d19026091445b80d11032082c41087630cca16dc1a2880d105e0e3c40f82f912ce11c4412853b0b260ee43cb89a0905f20641c7881f05f20e6c4b3882b08f22404412853b0b260ee444d81dd105e09e2480c5a10aee20a413c81dd13391de62c987789177016464445b781a2082c40c87630cca208440988b7048a0c541818ac10b2216dc4b38798905f1644412853b07721e5c40a83731056155c2618b4c8f2f07e444d45b786060bd42db45578caa1644412853b16220ee42ab8a09113610ac21685cd8b7e17142e645b78f2e265c41281dd1175082e0688813116e09143b1880d041616dc41783448f331e641a548c995960d123cbc31506062ddc4cb45d3838e0eba2dbc82b10320de44b3839b071e01c4416881f06ea20441b9881505be2094238c5a10bae0b0c30e42df816e0be429d81f90b260c944de8c8b0e55082e0688819102622dc1228763101a0b7c40a820b06f20e644b3839b072e0e3c038882d103e16dc2e981c706e220442118533016e14dc27384670a020fbc1e884710c0203cc07b879704f216440e586bf00b61644412853b14fe18644dd89528f2f0acc64345d3902a1e5c25f8b4c8b6f0e3c1cd8379095216dc3cb839b12ce0e6426481c70846140429a45b7895220544b38ae706060e6c1c7839906f211243cb84d30992149c1f885d3190e16e42db4797903e20b434f88a50fd221dc4d7420b85be20541a2863d0606082c13b8019003a1e5c22c84830f1f14a41d74471881202dc17c811b07a211943c9878f0e6a1b14393832503ba09e413b85910056072c1f183e1022601f41fa819f0d8510262388c2285bf2ba416f8825103e10241bc8967073620b441485a10aee09e45f58483160a2c945bb87fb102210d4428895b17a520a6416869f0aef1684211861b0c3a16bc2bb440985be20942d08ac104fe011c04283ae85bf154c14e82df08120de41cd8aa9105910261a583af18260014004822104ee021402342df853a19bc16f881903f2171c2a9829d0cde046c204839912ce0e3c1d6842306ee135c2c985331496305c280440986960ebc60981c7000a00241108b3e85bf0e6c5fe83af037e0dda068c813116e09144ec882d105203440ee820904222ecc1008815104a0b7c4108be106c20dbc40f882b0cb2171c20486790fde1ec457a4409904a0dbc415836d102210d425484bf08ae116c64d852d0812164c525448188da171c56742df8ec6203440980d108da084441281dd048a27644148309069203b416f40d18612204c45b82450ec609dc464832d113e20841b7882b13b220b440680d1175e00640748c93013a22641a5846d085227fc03783790efa0214044822310ee12045208b0509ce14d2464c8130ec62502346c1f90d1922f62408536916f0bbc409489f97c2280a3cbc3030f2e00945df489786de20aa417c34b062a1e6660983ae848b204c12287630b3e1e64173827f04f22b0402382c305ce0acc30e479990261e64122859f06122b5c44882790422209448b83791192205464c896707360214161882d06de20ac30e8aa90bca103465d47999026167c122876305de09e4560890115e60882234c469018a22da0e7c289039d1d8e08e88128c4b13e42658532838717dc2c7416f80d2225a00fc1c3008a023c09b801f02de14da207c141027a21ea1d2c62d0c4a0d7217ec423011d0bb6067888485cb010c55f4273884614da11ac64f156907fe1cc8a8c803f007c29b4123876a17244df4121838a11f409b411d82420774417832f04aa09cc0768103020a224408e84670246191c5d983d110322ddc412853b0b260b7c410847d05ca002c0e481ff102a266c41684ed1842) (q (ReplayFast.packedGroup 6 0x21ea550c1ef0b8e23e23ecc2ef0fb12a3e0478966951b17c4440481b883a303a396c0b701f200f439646ef828a1bbc366480f85ee203c40d43a7817e130c1d3844695130dfc40f452f8a5e1152542c6b717b929c611681ae9003200461848cb8d3e232a51dcc630ae114be51283cf07d610742978a3b0a6d188e2e383b9017e07e45378aed0c5e18ac3118ac894df07e42e387870f061cd441e8be5159129b617c803d0b2e0d540f588f7127a162c3998731044a1bac35e8261022e0b6416b8177035d141e05f83510a0d29ae16683ae949f07ac43f4a4b983e207a1dfc5c5077e1304538855e948b0ee423a84e89473171c4944909800a012409a48d180d2312245bc0b711a120562cb8a448b4f14ec2ca83d105d215e411485a714391d0e63284bf10dd09fe45b827e89d303140fe437387660eec1b9877d0fd20f0427486788aa302dc5f8431580120c5463a42958aa20a542dd442d8b422c3a001c0030e850f0621680b1088102f61e080bd12111cde1a980f90e6d0b964228ba6853b0b9440a401f853a007a517cc871029085e10b881492ef0a744bb49b9853a26e20ddc1bb10292886537881494230a7460b4845853a2112431c8631029016e02d88148bc7178c40a49d5947220523b7c76f102925c6535881485bb0b7440a488f92e22052381c29d111d0a4e149881480cb0a740324295852a205215ac2b510290abe15788148bcb0a742f2421f853a087a10dc29d0435018e14e806285330a7414c42b7856e205210ec29d0439088614e822086ef0a741bb45df8bbe2052159c2b310290b9e17388148413082440a44e98b8627542be8543125a3224274870312a127563dd87c1184a1dc44a842c787a2088c3dc8b310d0a15fa01bc03713a90aee3dc82bb05ae08b432b82c693f32b1c49a4989842228c24c3c9f90cf1218e2a889888aab03b443141fd8caa130c22387870f021cd43f781fd12a5026e183813f015610c404d879308c510ae059898686d30da440a41fd83fa155444441fd8f021fbc3be81e903fa046c32a82f911121f5c2df85c50855282601e8a1a852f154411d829703b527960f481fd0fc5060e0c28182826b04d404e813686d70dac40a49d98ffa1a42091c415024518c6318845e939f0bfc3eb49bb8b421b1a3cbc2f90f2d26be2cd89ab8bb232522edc5db1029213e53e8995109e2df23fbc7f70d21245e48b88d6933b0dfc554499b8c9e0bfc1bf88d3166a0d724adc64f0b8e19e24aac4d907e1253e17b8544928b292430e853309f61da24a0c8350fde1cac3a2884b05ee1a7c327837f114a20cc46989198976281a48bc22f044a16442a3858a920b2de445a8a7916d5081610288149203284460248d78b322092460c2f91611083610688149177186c20282c3884a0b0c0358089116f2304129489f88960cb2277c4ef161501f603e8c40913b0bfc1bf88d88f431e842884847926e1b321b1c81506c6207a417c2d504d50bae1758814905313744a247c388e611823d4c36310291de605b8b98891b088c21787d7091a29023b1c6ad01fa1afa392c3d11482119421780f710f51c262e085c90eb11a362758a4e885710b421588368caf0b145d64245848a20722e9c65906ba2fb4644408d811a10922dbc659172515de2a7824b0b1d158e18c8ae51019155e18c854195c6203228cc47b10191456241845c89e3021440e44b983f21582255c659139d124625f8518891310d408641938942064c27f44718c562132234c0f511ae13c40c344438a8e166c2b843fb83820bcc0474189831201ba1fbc3fb07ee0f92208c9b1142614ca1f3c667151106b6275865709562c6c28a817b03590f7e117893a874f1e1c39a850286e7192c11187b913d225442be80fb12590b7e2cb83d1045e192c214843f0efa1e0c11187b913d21c9c4a8857d01f60f7c1f085430a82105401a883684e3133c3318433127108f616a8918836311f463c41598caa156c3d687b70f621d1439187ef06be0aac0ac867882df0154028815f85fe316a068c0d106ba122c2488a2e81a31d243a2870d0fd2122433c408b8bd20a345788708810b204c45b80d1048201040458a13010a08241378271041e0ebc4b3836d08461042042c81301a209040458085008208f445b8763101a284c416836f1056193c44f882108da0dac1b688151022120456788250b7a0ebc42389668117021441680411026034411e824506de20ac045889f022329d4410408b86de20ac11281dd0412084440a8c4f10490216088808b09ce0104184881313ca03b445b80d104820e6c1058245044a266c0428b5b0e4a2092088c04110260e6c45b80d104820c244f2806f03120eba045c041048a204c1cd836f105622dc0688241041608944cd869b036202141b5864d10222d6c40a84bf104a171c33c87e90f720ba2020c81301a222dc1228763008205bc410839b0482266c0d882df074e01bc045808502222094105822502bd0dc64a9881e82bf0e6c241815f0be60dc434d86370cd227941f889b314410dc62738ccb0e4a03b460589e482bf0e6c44e8c470d3904462d0805b0c3a0a042eb856316be0dda020c8130ec6091445b80d102de208440c823d04822034416815f0b420dc4105804106e620ac1e884090222204421a8abd00150dce4ca8bc109ba1092020c20b0b4220b4020800b086a) (ReplayFast.packedGroup 6 0xab41548059195105ae5bc84330bb616f42a3866f105a09542c3858b0c0e18140eb81dd0ad628340e88311103e16dc1818309068200941d7845b02d60dda2dbc4330c7e2d3c24c845b197202a45f0869f0eee20620ebc5470b0e18142fc85e70b162de421985bd105a193c2b883cb03ae0c0c188863f169e207c24c8cb90d3e285c3fd88511065075e2198255103a093c32281d70c7e2d3c3368499103e15542db88030e521a7c65c4555903a2cbc1a9881918ee2032297c5910b2e20ac0208a7d0bae213c1e284d18be20234436441181be11f451843e990d6244a188c31117b10f9e268881086430c745c081c1049a239c31d85f90b1d0c7606e8b5d026e239c00e893285230d6c1ae829102820fa2149c31d180906fe175861507e21ea440f83af05d6108c2a98a130a4a0a4c0df82d3103a09042d1824c837f0bdc175804110560f9c416864f06fe104439583210aaa06fc0e2852e8aab0bac1d7452f902202dc406441185ee046c4258745180e1e441ae8a130aaa01ba1fec2eb0a4a0eba1f3cc8107ce1074211806f118626c427c897f07e10f9e64087690d06010441586190c3616f42c883e706f20e6c1ca881d103e10441fe83f30bbe07e464f892713261a8439886b90916201441e86a30eb10ff61fe8bfa8823010441584f91796104440884a909922164062882087fb010441585bd0aa607e42f28c9f124e264c2d286a10e621ae42458805107a0ff43ac43e799021da430d85910c3216f434e84f90a5e0fc41f38975111e207429d81f91082249a297cc810ed2186430d891b101a16442de8683008220ac1f985df03f2327c3508807100a132c39886b9107a1a8c3ac84b5159a2ac2265c907064e02ec5f3444583f220fc49341c3905a216c395884b12fe0de42058bb5044a15340e141fd83fa1cac22280c510222d941b28a4a888b1df45e342b1907620720fec3b9008220ac15884a9099a204406284450f52207c23581fc888b03142e381f915e229bc3988445107a2932158c4cb101a088c158881f038a2b9c020882b018a14bc2738429166211ac43488b9048914be298846714721ea2158c2f90562307c19080c516cd0ac6020882b07720ac40fc852e877f13042e28678856320d43f78731107a1ccc42a804110560ee424283bf0562188c4168429178e11ac40046238cd23182297c73310aa2d9440884c3018a10a422244cb877201044158623134e11e4042881d074e2d9a1bac5f90c29010602084cb06de14bc4d0899506ea20442a4c825103220840fc80c5178e1e1c39a837186ce0dc2297c04109962654297847d04e114be020866306ce0dd44088c970b7a132c1b789a1132a1894416880d104a206440f84d5016e07e44a98731107a1af439986eb08e630042978813007a30744e9872d0b321f3c133819f03c60b5c541452f816e09543ec824506fe2d4a26ac3550e49121e144828d106d06261a28347049a0622020c0410b22177426a82ef0c3a10741f88b4b18ba325c2c984871049135602088130b2e235c0208591132a0a6c2f084d5171901061ba8041102113661c1840e870300bc35940bd942614ac4f8404180820e0405e44878ba20fb42a489ba870317443308c9708d6208205ec0bd16790c763958745113902f61b780410ba2198464b88211032031405e88251342152418e895303ba07ac4598812863b19842e8868109521ccc42a896c817b01042e88661192e268440c82f9104203140fc8aea808317741f884d906ea26544d0836706de2044412881f103207e417c8041038a2a54233847d10420314575404189b22654412836f10320d9c40f82f9134207e41ba881107e61894416880d016e0c9439587330e621d143758855107a1a8c18e882108f202f424385d30eb20dfc1c08383103a1b34020835513a50c761b3881f06ea20441b784d9134226541f98625192e18d418e84670a5d0c7640c880d016e265441282f90d16069401c893d063a1c960428ae28d172654412881903f20be405b83250e6220f4351872b10ee088c3a2811b0c4a20b432c866f081e0e0c34546a38a7a17042ad468b8cb2103c1c086d10d6e25e439288090fa617b4351868a881f0d6c1ae8285081d197e14685d28c4b189432f84f90bb9197e32f841118a22c2a32fc62509961772312c7db166a2c440e287db0c4a25544c08b110cbe275c20884fd0ed201bc30c861d0bee1a5437085a296231f6c5888b35883a22b426583f09623197c64b87db1302284c312895511792606171898096171a7430288ac8fb717cc2e888ad0fb6149c58547db8be62c4434e87db11852c462f985d11622186427e87689623174428e88ac9617174463f861892d718ec00d896a879318ec2b683c90d8d205e08d8645102d27a61e889e8961317e41798aa4960b040c57c4b018ed2246a542c6550e921fbc1ad835d0cf20a140a0813d15092bf65ce832c95e731844164a3983f228e2575c3b9064a226c399862b10aa2baa3e6cb1b0f992bc60628b988e3b1cd44a943e987d21c7209ac045026a2bf2577c1eb0e5d2bb620a887a81b303644084ae9902232f45e94ae786ca204226bc4d710212b5e26180c516012b360df881095970db440847db838e1f6a55fc30d16c52af65018459086a2e7255ac5db12252ab62118a2e81b7036c021813695570de41054aa98346))) (q (ReplayFast.packedGroup 6 0x20420dcc1b91021032e065881081a7034c408405f80be204226fc4df102105a60b48810828f051c4084149829220421d4c6830751180634186008a031a0c28046978d2e20b234ac69b10591a4e34c882c8cd71a7441644fd89fa20b22fec5fd10590e8e1d1882c873f0e7c416439d873a20b22ffc5ff10590e561ca882c87370e6c41646698d2620b22fdc5fb105917ce2f9882c8bef17dc41646678d2a20b21d0c3a11059196e334882c8ca7199c41646218cd620b216fc46f05bd169e31085a688d3068c23440d18ca603420acc5c702b1022e32d808a83db165c0f6442b818a10aa163c641058d191e0fc89e4891b191c246468b8c8a202a336c32f16a50aee00282ba8cc3191c4f4409b81e6026a19cc649067119362368ace86a30d4460440978cb6025a312c6471029062e0c588d08bbf151c4d7427d8b4209f22eac435193513e62358c5289b3026435744d5886a27d218bc66d062d13461aa84d087bf0d3c1ef44af8c9632c21f2c0e515b5016e173805a86d319841b4436d86321352164c5d118bd09b613682c886d317545ca42bf88fa220a051c10d1446028a15dc0cf16090a9615f87e482cf13e44164161818202bc41b40a782c2029c0b3415b85f2046c0208255101a158c05b81a709a21cac39987310e8a2fdc37e86bd107a056c4ca88250b2a14ec4f98b330b9200dc15d85bd108622b434084af105a193426c887a82b712a45a1816102ce169415240a780aa3222011c813076219cc053800701ca007401480230796209446b836902b6292430d8533011e17e42f8806f09f60fc21b4c825008220ac25484c907e217c430a85bd16f607bc4bb8561105a1ecc4ad415b8826280c40e8813008220ac559846708fa20341b680f911c600f41a98811105a0f943af87670ec2212c362885111a6046408b881f02b6256c1b440a78ce60f3c0538be108a2114c466818d0c0a32ca053c673079e28041968b9d0a8e15ac30a861d0bbe17e4211806f029a18940534673883a2ae20fdc281065a007450040bf8f62089459b88250b8e0bfc1bf86590a7608c405f808b15ea07740fd8a7b0b22213232fc2ff06fe1fbc3a4836b06da256c44e8811098a197a311c1f9124e215c4ad4017802e165c4ab461387da2f6a2dbc85d056d16b605b89a289a302dc59d43658982172c339434198361bbc1ae430590322074571883a84af07bc29f8289060a078c36e825705510bb635f887b0d5a0a3418389c684bf12dc32a855311ae30d212dc76905e629da046c08d0c2508d6219847d0992115a0b5c82d0c462dea099c069105a108c517861d0b4617da05fc64b05fe1c3200bc01711ad025e2e085ac80a7259c1d584230c39005e2cb816b0b22005c415829b0bc22e3200bc017103a165c2a3816b104220b42c882550c9e097c05f825b04ba014c04b84d112e1025e40888190b7a11ac49440539032046c327855306ca2d9440f82f909a216f45bc8341090a11d434f84b7187e224c11a87e90fea031c3a288770e46306c4e482a9051a0a24568809700a61b3205fc59102d6165c00b881d105a193c12f88191042095405f880d05da20441b28b65103e23dc41a87ef02660d04268c68b12250d062a38b790b0e162c2fc86070c0a082c5e58341169d0bb6416864f0986031417680c50986151c4168913116a1b1c0ee83b100520c0c20383eb064e1b04473869f038231a205fc59102d6165c00b881d105a193c12f88190a8e208423c80bf12e207ac3a9873310aa134426189290b6e111a268c59102d6165c00b881d105a193c12f8819104211e405f854712e2232c408836514da207a12fc54706da204412f880d09a20cac45844d1904211e42a38a03173a134436388b50802151c4d78b090c3913462de8ace84bf0c242a38b2b11ce1f540e082f306562e744b48103011218745bc84a3131506ee040812c802f245c197882d002e206459781bb10220d945b284d1103d06ee197801710322cbc0b58917104220b4062852f1746207c399836710aa20ac261888a802f165c0b58821105a0dbc0dd836d06c220ac408881f05fe0dfc261864f122e1644214846b0d721d043a78723031e096c392825f002d1c96327835d02822fb406180b10fbe1ad45ee87f88d731e1c3fa843f0cf216de1d88cc0802f0bfc1bf84c30c9e110448f877d0f0e16f42e185cb0e8a244c45a85d302de07741d88016862328045ce83108a5f063c3df8ba289a3063c3df88f68623264400542ed8b7a176c33c88571675074640c8ae50ef105ae41688d70a5e193c2c882550b2e151c0b58cab116a07741e584d11032074434f8cb30bce17c45b584330b6e0c0c18884a3103e1ae4102800b142e200c39a8c050ac6040c17646b984aa1a2e4dc8bcc8437253c5b341d1916a0f2c6558547020e1854175821b03a21622083c8b5079632ac2a385f90be2284c5b5843309922514211806f09f614c42288a0d06062f3408384a3014d134646b85910b2e05ac655854704aa2e7426885df0992251421185870bf201bc0a6830f0c4b041c50645df916a151c5b585f10b0d134646b85910b2e05ac45a83c50bbe13445b545df91ae165c2c8816b1956081c5f088b5079632f45008b9d0a8e16dc49084a309320c3c22b8103090516de2c888d70b2e151c0b58cab04aa28320b5c8d70b2e14bc2c8816a83af) (q (ReplayFast.packedGroup 6 0xdd4211808f0ace14d40948a02833707140cd8b008693151c490418b8082126424b8a1115e62cac55f88ff0015000e4098041069210340e28003065e0d3c40c836b159605a424a851b16f213944e682e5032e04320b4c32f038a1034020816916f2139423e80df0a6a273409b860f16fe0ebc0c5848882d301044158361103e19541b581c5102616f425484990992284441086790fd21fd43f7884b0e461e040b485350c1618143078423075e2a6c0c580ed00de0e741668aa7045e32720b4c745008220ac24282ff08ce0f043258429111630a421f80c307620ecc4968af308860dfc0ee872480070714020882b021e16f4254881d02d20de41cd8967071e193c211881f07e614d4233847d104210a433c891f0fd21fbc3a287810f62282c21f88250026176c5bc8bed099a0314058800306ad0fce0b4839b07320f3e24a850082d30714020882b081a12a448d8b0105d60bcc307810502d2125428d84fd16f22a64327882510de331a0b4c535033611f40b4849b09c90d262de80410692125424c84c9099a2034409882106a62074164837086eb259c1cb83ab0846180430d437187361a521a4c40d00820fc41a484e5101a2b2c57243498b6222bc2d985cf0b4a158c2de84a90082135c41588251032204c40681ef06a620741b08309103e1954437867912421fa43fa87ef086a1d1439187b110f21fe412688d711d224c42b083b50c1a2aac20743218bca0daa189c5bd05910b2e236880c859320ac406864f0c9909b6415881f101a1a7c43841d589ca2b2a06ec0290bee03740ea897d0c36075c3498697073a125428e8b57049e023427041d78c66161a0eac5f7188a153c2c340dd8bee089401485910b3603744be82eb0ed209b4622839f061a1a4c335862109fa0b54254882b104a207c409825f0b8e07bc41088f90aaa1c5413140dd81ba047e32d865307e103762c0859b0b2217dc0ea80290d261a5c1ca839d092a2d5c12783f10b7622bc0468821095220ac412881f0caa2c5a046c30d113e075a014c11f0bee2434349839f0d2e010427f80290b3e047c48685f70d260eb41b789a313420e7c3b4839d00de023434b839b07d6125424e80dd000a01941e786810c16023c0258549019e1e2206ec3eb121a0104086854912722c1c241860b01ba1e245a8812c81bb0374094806507f500a608f890d0bee1a4c1b789a313420e7c3b4839d00de02341cd86970c2a101430d85d101120fc424e858d03ae093c3818281005200943c4854885770fc40a6898c843b0b8c1ba41d78a9e25ea0afc821103e230440c411f823e127a03fc03b05b201fa092c5c9097a01641da8700823f02341b88041023620941b389a11346207c0fc82f9023e164446b8813048a0bbc62e8b43024a0c840af83eb0cc61a042de81d7064a02a43c483cf003a00a414041d7890a0dfc32c872b0e621d1443b8721113a0d740b78bed051a0a1409c813f027a0ab456c875709ce1a444f68417097a1c020afcc5d16860d9c40f837f05de0be432c89a103f2268c08d80410bba0fc43c3861507e610042f3845b01520c9439587310e8a21dc44e835d02de2fb4348828d050a04fc0a08c8913322b6461c412598ba2d0c04682710bba0fc43c386810802305208fc37106ce207c17c8659011a20944d081f913460c6421c804102be20741228255149e087440681d7064a1cac3988745107a047c15d8cc30626153c12589111651047e046882508720c8416481251986047c54e42c98872198c40889b51985075e1b8808d104a057c40e89a3134201041228a4f101a09541b3881f05f207e405480c1057604942428663099e204434087ad0f6e16f43a287230ff2316c1bc8383170a2f540eb4125864226841b3808d0bba0b2431b8b4b0cfe239c210845b05e6070430e82cb0c32023c2c1812506910b2641489b507e20b2454f824d05310c8631a84330892177434042bb811a294419082bb15862be45c18635068620a454f83f082bf0d9c40f82f9134207e44d1811b008200bc1928961015e0304409859f05de02a41bf8659008213b423786a30f3e1eb40af87470ff61a442f386150cfa20442ee415f86fe19641ae815f02a6055c20c85128d470dfc32c874510ee22745f68691051a0a142f0402f86fe196439587330e621d1441e889d06ba2fb43518285027e04f40a08ad90ac217241518bef0e1200bc03f47cb86fe1d1443b8c1b113a2fb4394828d0bc31aa43e5408d80820a6c42785d70b3617842f8808c9023133c61b878890170bdc192480183f22e1a1b8c36f06e11e1e2cf88fc86e320644108b7d104a268402089a312161e1c39a80c503f20dc2384c6cd10f61c244f547e588fa036426b84568fbf166c04647db83e6235410a47d983e632823e9c3d108e60f823bcc4c911191d9e1f3888c874318841d086928ec3036426b845c8e5b11cc4a646ef89522a8236ec84b044629a2360c4ff0d2d1ae62bf84e70bce19aa357c479007a27bc481469d8a9a17f42c7469b800e03a20dec1bd099a14ca34cc8af145d1a0e2fd869289c717cc30c40938236024a0a8c15109c50dde0a8837681d3054407440eb82a203aa032c15100c901860a88060829f05440a7417582ea20420dec1bd1021136e26d8810899b1334408417382e6204206bc0d71021038e071881082db05b4408417182e2) (ReplayFast.packedGroup 6 0x20ac0018605008617ec40c82f71286119c29a81b5059505a6020882b000616f425485db16f2125424c84c9099a20840b488190086037434b4169818a216440f80f1106a1fbc33c864f072a1a52078c83b167613c2072c4c903fa2082046c0411056195404680030b7a12a429d859310de19e440980850fd20bbc072881d10960ebc40682ff06f212244de8c8e81d3147c1f98a1281bb03740728acb01d2125424b84c9031605a440e40e981ba0394409808d0952010407440e586d6103402082ef159603c427280e50b9e05ca078c04107de2844104829681bb02343208003081a16f4254804101ba208426480e903b2193c5bc880d104a0fc40428b7b0a76164c2d2881d06c219e440f87e90fde0dfc17f884b0e8a1ec419d8bed01a215640788ad881d320ac3278b79104a21bc5bd40dd8b7a010406e882b16f22034327864d0999037604680dd0b26209206ec2cb0b7a12a4020882b104a193c56a408d81ba166c206804106420234206804107de075206ec08d0086103402082130c360bac06e8a1103a9037602182130c360374046854701d2110c3ea8027000e280c622858881d3103402185cf0426186c3b4808d0432081c074800b06520cac15d40e9881a010407484cd16f103a62a384e501d2126421b4213811a208420680410c1e14ac211852715960dac1d784e51422122424c84970a8e084c194863e8427151c22187d5003a009c09b831281bb0234021840d00820bbc56584e507de0dac10485e504ea0a04221801d082d023617082130b6222bc2d985cf11d22a7c2c8860d0c16167c06e82f5049e2d5c04642f5844a0b3448d80030952010440e83750c7e0bd4185868b0e7220ac4098aa110490dd6264806d0a02000c2248535033a0104415880d1026209407c84730dde00f45ff42e1842616c42d980430612248422584350aee0cb4005801b0042048443c88e9049a18343058a13056b2a3c1054213881a05ca0ecc041105503a6074800b040e0b82021c043103a10342d783f109922084266849500820dac2f286070c0607644068169041209d20ecc5bd008220ac1b0881f0caa1932021c04106d610342d783f1092e12642f286070c060c241a483fb0c020dd45b840038086180c3038003008210342d78213041209e416783cf07e2126426482b50bee094c00381d906d61f542f242b58b5e0fc430186070082082413c82cf05021804639858506d617942218437003a002a109c0430c0a181c2d78603079e000c20680410a82246c1f884cd072221f402282b505021794109806487232064020882b05a20714302839300de066429a846708fa0ddc2ed881f10422094110c3b909d10806168860104fe01142444043879e08042a080030082103402182ef123616f4254882b07e2206426484cd10420314110864f11121fbc3c0888a844301041ca848906ee108c15a887c84030104206800300860824100822106d6179414bc5a104eb104455d8c7b04e90886020840d0006010c104820104420b9c30685e504fa31ec636857108220f3213acc6d0fa9082610885e5041108060218221079e000c206804105de0804295861b0b420c82100c2ef00820ebc1b585e50b42084459b8417059a001c129417389920fc2021c3cf0006103402083ef0b6616c402181730a822b2c2728201089e112463889fb0015080600183cf02e60bbc2a080430b6a16c4457840d09ae1354032800b061a080420b81db052e182c13a820b1426023c29a819900dd05ce206800307de173c11088af08421834305817301cb01040e28acb01ca11f42724173800610342548041123607141c8847d09ca05cc4af820f09130e7c1ce806e8723071429a801f03320e42210c0030b9e22bc1f78221081a12a402082ef1236071430d84230a4e0e4c072837702e204c40ca839180de0e74107c82b104a20644ad87b31805039656584e5017f037c4fc4043844210843068591115e16cc2e783ef079e000c20684a90082010c28f8acd0a520714272854101ca2b1c1078b7f04ee089434b882b101a2074412895b01f211cc33087e88087001c1e78003075e0e4412980bf0086122413b8195155d02fe00383cf04a60de400688af0b9e0fbc001840d008215041b08acb041e13944cb80e500de0cb405f839e87230de400688af0b9e0fbc1e78003081a0104036839d07220b3424485411596083c27280e5065a02fe17a882b101a2074412881f0a7603e41e8865f017e28a2244c005008609dc012879a8843001c11083cf00060bbc30d8ac10a5629ac1294221891222bc1f784210006167c1e7840d0082127c307852b0846149c57083af072612f400584cf0a8208841bb8caf019625bc03744cf9596135427244bd9582090c037819515321504565820f09ca0a040728ac716fd127e2cf82ef0c3512762cf86970d2614740cc8b8e8913000c2cf840d0912075c57983f08913000c2108041081a1794173859f079e0acc13c8243047e1ea4509820b0c360ea41b58527032a2d9c2a081311056330c40f8819104a11b61dc846b09d11086001859f1965105e30d82810846011a1fdc39b075e082c28f83f38bf619aa1e7c00306af0954042419b838a0e6c4b3839908460f3c29a418b881a01041b58acb09ca0fbc24c849b1422062c595806506920d5c580810503350d5e0e289670756))))) (q (q (q (ReplayFast.packedGroup 6 0x2b8c2398655104a2b2c12a84f105fe192c07c807109ce0b8429d859314e60f444de843115a6119451486a90f2608cc366819f027a061a0b6c395103e028c41285c70caa1224038837900be00ac12a84f1037e0bfc39c88310e8e214460f835b0cf220641468acb098a103a051c05f01460dac57140a3872a207c1bc805f09ce00ac12a8825014613c40df80f90c960bfc39c873f0ee212bc230842f097a20c413185cd1809028e239805f89fa00ac02f8c8d038a203202fc825005613f418082bf0b8e059c1ca84890cd2207c32a82e5060e20340e38891104a095409a847d0a422084278895f08520ee4224844b0986017c0b683f101461e52183c02b09fa0c0424482e5072a207c32a82bf0cd2059c40681c7104a171c4488255026a11f4290882109e2257c21483b90896130c565805f02da20641f88795088a028e2a680a286030e6c0db8c8c844304d423e822110410b960e38467026a203215fc4fd1122059c5bd880d123612243338aac84c71954418874710a2214c1ae867902ae2d9a0e1c28d081d04261cf8769021105ae0f785c705ee249c6138c9f0e561cc4338881f0fb6212c3a2883d06ba0fe447d879113e605f4245887a82b3194c2fe86928267134c54a4109838a0e7c02a848880f3102c131826706fa01e202ac423036900ae41281c307e6204c415813303de171c015810f02d6207415f8361103e1954084853b172216544378a190f5a1edc25a84c503be1c8c3508807100a1d64146815905560c1c02a86ac82130c241cd8347145a092c5f08a03108a042427e85f70cd50afe0e1882b026600ac0b5881d104a171c409881903a21cc441e89c103eb17dc1d0837682d72094409835301f205ac29d8649172208bc2ca87ad0f6e212c38d833d03ea18a41808a19100a1a820dfc379072a2ec4450416b86a620942e381ef11ae00f40868267044a17dc2c785390c66283c1ba8c0d093d043601e83530e2a1c6455086eb07f900ae099882b07e6070c40681c508fa00ac40e839b075e043406f8a03010e04da086c39b072100ae406847d038a209440981ef065e05ac40c89cd01be0b9446b8137005606fc38a82bf04ca0b74086822f081904360e2847d139a01a4086440d891207f216ec0df08fa194c20687c6857f071416a83af073e04320dfc5c703de1ebc377856107620afa0b5c8250b8e204c0f782f7069e0c7c398883d11ae1272099c8130386209416e8133103a0e6c1b5881911462b9405b83270e561ee40b585bd05d606fc412853b1026168c30a85e70c4905ae409881d06d6228c40c8ae5016e0c9c398883d073620944e0816b037f0bac0fe85f70cb6186420e81be897b0dac40c449f8f6e1ec436287ef0cf20ff607c872d08e6312a16ec80d038a04cc40e839b03aa0b7427e810518de0dc2099c1c310560dac40c811b1026228c412834f10b61cac398884b0f721af424f85bd026614ec1178bb50b2a0f7c47786571672060403cc07905b504ce17585f70c3204cc24483fd0cd5127e409836b1032209442d8731107a0d3c4e0849d02d60bac2fb8b14893b07cc47887d90ab61a8425a84c50a7a1d6440243f38386204c415882107e6130c412836b03de171c46b8361103e195433c84218fde1ec41dc856087e7130c40988251032228c0628421134e0fca210c8250b8e235c56b43f3901a071417583f303aa20721f9c82510b61ccc3988855107a0fca0e1cacb08422d9c412881903f2204c41585c703861264406856311ae00f464f86a1100e1c4426587310d7a20f413387cf1722078c15c82388933135c566844f88fa03643b08537024210045a841c3904a171c40c881303f2046c566834f12c21cac398883510961af43f781c315ce207c41988fb13b61a8440488d7006e1b420e1c34f09ae203423e87610a6e14c4200816703860fc2210cacb089e2d9c4128819102620ac410881d0842269c40644219042204c1cd88250b8e046c46b83b9042a1eb4185818b0f72108224bcae7103d113e5658b67104a206417b8813105620841a785c7104a235c1dc87da889727dc33c444989f20cd445344438bee2882210c5e7139617da206c4d302e50fce41288d707722f242ae43cf8be613f428e869887470b3403743938c420e8c3414241964e0e3c580401f88fa007a0dbc39b023a06dc5098241119222621c8cb0106ee041445f42e185de167c1704375872a1a4a19dc6e90dd90c860b38370810f021c5c541b5836a14da189c6670a650c2e33584fd16010bd629980030c310b862fb861b0846093a14bc4130a162fa213ac39b0d25093e2fb848903ae07f2092c4150249091641b8c890cba0d72109c37b13fa299c421420985e60eba0fec5f70d2506261d78637038206220eac39b075d06d600185350c3212542808666831707fc58041698006185200fc91b06ee0e4c211801e81d3167c53c40e5906a1ec44c7408d86ee01941c9842310f9010e0fc89628007000c40c80e500862de44128b7b06c22b2c40f808d075a03a2001c0e5008220ac0218b79104a10341f885af0b662dec00185bd095207e44b185930b32127440940e5808220ac0218b79104a2dec00185bd0952037440c81f90c46083c4b185990489010e001804302d2037441280e51031010e24c849500860dc440e40438932125434b84c9104210a426684950082) (q (ReplayFast.packedGroup 6 0xfc426f87a708b60ec420083c711ae163c30c825b00161f6c1258b2e814700e42fb8825023609d40fe840d165e20741bc807111ae05aa028c819012e028c4128039005620ac2788051014f207c310839503f9014617b84bf0b8e07e432a8b0d0cf2030405787e90fea1fc43a286ff0e46071c144828d0d5a04941228c8913fa06a402881628147204c04b8825103207e404284f1014e03842a0872b1096028a053c1b9007200ac2cf85f705de18541d781d714220e7c36040a38072167c2fb82ef080a18540eb85e501d224bc0fe4097805200e605380390056209441582bf0072248c01c8825005614ec051880d014e20ac40984f105de2b2c0858821037e12fc0d385c70caa19e43fa86ff13a219243f48c290fde1ec43f883010b2626f457a81250ab2079c1d88335012e179c4be823b07de054211dc825105612fc2e386550cf21fa40d387f50dfe27442c9853b137a1fc409287ef0f622bd40f380970bce1fcc3d186490bca1864209823b0921025e3dc874505fe192429d80970af60cc4122427f86f621ea0dfc02b0146203413f865308f606fa13fc039104a00ac051880d014e20ac2788acb0a7612fc2e386550cf21fa40d387f50dfe27443f787b10e8a1fc417f8301037e16942f98593137a2bd409281e704fd06fe01c88250056028c40680a7105613c440982ef159614ec32484bf0b8e195433c87e91852212c0858821034e1fd437f89d10fde1ec436287f10b2626f457a81250ab2079c1d88335066e179c4be83f1092a06fc335433d85fe27f449243378b261ee43a282ff0c9214ec04b857b0af209141ea833702310cd6213848308a90c0623d802a8217171c32a810a814f0dbc01cc0a30056209440c80390b2a029c18082551056158c25f8c26860309544158563058b171c599815b85f2125a053c0391032028c0158825134624342ca825503f2046c29d880d0ac61344395873110961ee435e883d006e27cc4db85c9058a207413a85e70af608a459e880d09a21ccc37e80b7034e056c0538b4510410b165da899f07be0b140c085ee80732094051803904e32064278882b010a150422240e1903213c40428541124d00e6051802b104a268c40c81f9023614ec40684f1010a150428c8593137a16b40d382f710be30cc44d8b2d0e5600e41ea884b0f721dd449240a3904a00ac05180e104e220ac15fc743159509c6412802b014603845658361102620ac25f881f05de171c32a86790fd21fbc3dc87b115ea243c0ee882101be2e9c638800b15220ba2070c36f014700ac41280a301c2165412a8819105609c42e381b9060212fc597804284e3095441582bf1805070e17183ae81c32094051890d04aa20641b3881f01c22074172827481c30be41a78bb5133e286c59982c506fa00ec2e085ee8147209440c802b102613c419a80a31056171c60184bf0f621fbc33c8655103e0e5436a86e1072601ba051c825103200ac17b82ef066a200441081f9121a0d9c40f80e115ea16f40e1868100d2028a070c82500560bdc19a88011042164c0fc853b0f5a1edc3a287b90e6a217c40580a9018202bc138846707a20ba4246812315a60cc441b848701c109c6177802b177a09c42ee81c2866b164c08d89a310562b9c2e38c03088a207c3d687b10caa1fbc41986790a1a08ea183c65b09fd0c06170839306ed0b962fd82e187362e041048c6b00dd0afe3db873512c220741cd8c85075d061e076818684ff1a4c1bc824484771ee417482230e8a14ec1e8812305fe123419a833108c6119431384310a120d6c4df83bd090d088602c841507fd071e155815506bd070e486868109ba2d0c21284e2836f233c13f4187844a0cfa06bc0d70196002a051c90d1686332c2f9869680570104015405f903e206440e8507104100ae415802b00be028c33588db0bf6284a09ac23f17c1042e05c84c308f20ee44c340a380560954412805f010a13c41bc8395073e122440f889100e2071c32a82ff014603e4325813502160dac2e38481104205b419f8225030e12a42698a850cf205cc3d887e90b4a1d14207869d0a76164c52b41878a66107c04485d5158a09da0b6c6550e721cec3a38a8506b613140e1413596ce2b2c40c8ae30fce1efc60f410b8cda2062051c395103e195424481c7005609544128085101a0b9409a847d104210a41dc80a30442130c40c844b0b8e0daa051c82508520954278864b072a207c17f865516ce2b2c2e3881903f22c0c170405f805613f4448805f036e075202fc05f021e00ac27e889102ce209412a810b014605b41d78acd1426071c28f852309e22b8c1b583610b8e207c0a7865505fe1934410830f06022b1412a84f1021e11cc53984271566289411d8b3e82db2094015805f0146139c27e889102da061c32a82bf090220840b38359029e095427882ff0c96043c085847306ee0c3c1d78ac51426147c29183010a76164c4a483d1044a18c413b8427024e2dfa180c6390bfe090c2c742bf80562b2c40c882504aa13c422282e0830f0954278864b01f2207c1b0881905ee217c395884b11420cf45738473058105b6412802b00be095427884e706d62d9c40c80b70cda0d4439587330e62088c375883d0f52207c32580f908e61cb4257846108ca00e41eb83d50c5627f453f855c8147017c0158379072a122440f80a302da) (ReplayFast.packedGroup 6 0x1fa43fa87ef0fe21cd43d88ac9018202bc09280431516157c1ec83db09da28d2021c8770056209429e853f13ce13b435687cd0d1900e6412800f000213c4409866f04e2209440c802b0c9e0bdc009882105de19bc00f802b0cde12fc10740138b8e03144448857159100064158819001e20940fc811b0056010401483670a76207c32c82f90026165423784ed07a2048c318842f005e170401c8001051208a436d85a680730584049402f904a07e44e0802f0e3a1eda017c0af01820be40158659104a07e44e087ad0f6e1d140ef8723038e1ab43fc828518b60e0c35f401390560d9c40f802b09e20dfc40c82f90cb22094014853b0082003c0fc811b0b2600bc40580c1002617242e085d30e921c341e88ad31439004e0158659104a14ec0458af50f5a1ec43a2835d0ba6055c1da8220801f014440c804d104a00e412a8821001e2b3446b8499101a158c009832f058a056c2e38043007a07e43ed8861077a0ed439587310d7a20f401b82670f9e283c4f981e305ae18ac2638a831646122c07780ad0da5004e406803d04aa20642b185c703f2046c40e880f12c21f6c3958731077a212c35e80370f9e08f43ee400f904a0954015869f001e158c2cc8c9e801f2094015869f11521fd439a8961103a1fbc3d885c711ae283c10a83b5104a171c015869f11521fbc3d882150372043c3fa871b0e461fa443b874503f2046c573881f05f21ddc4e482571836004c0648095074a0de41d782d50ed20ab40ff800f1771014640c804d0056193c41285c700722b9c40f88d7077208543d687b70f621cd43f78b1d077e19e405980c7087612c44f38c30809b268c4154039903213c404289a3105600e4566804d104201e4028849680f3135c227854080a300ac1bf82f7104a07e418f8623088a0a4c590872b09160a144258745046e234c387809902fa1ac2026c02b00722b3440c89a31056193c41285c709e20bdc40982ef075e2b9c1bc881f009a01443d687b70f621d1439a87ef11b22fb456483bf0cf20a3405980c7096220da028c82500562b341dc82ef15ce207c1d783790c9e171c17b81f90236157c29e853f00a202cc06386ad0de201e43f483bf0cf212c43b640798e8a1a8c1ae817f091d01461dc8a6f178d013641283b9103207e408d802b0a76083c2c98b0308761e5a01cc819134620ac015864f09e20bdc412811b0d3e22a43f487f50fde1d1443b87350f622b24601849706fe2274347872918360d745d4828d0bda02540a286f50fa100ae01c836b10320134028802b104a01e40f9887e80f3021405b881d060a1ccc3758a3680bb038c005404d809a203440c805100720bac03c85f7012e2cbc02e40978736062413a40799032014412a802b00f22cbc1cd806d85c20b940368275060e19aa03cc8d700720bac40c8097005612fc41281f304aa258c02e85bd05ca168c30a405d903a206401c836311ae00e4412809710b620d43f787310d7a1cac3a2884b005612fc17b81f30236195447d86790b7e171403c8225045e089c2fb829106f207f4319858e809b014440c880d02c6025c01c802b104a204c278808510420bac3d4881f009a06740e08b8103660eb42fd866b09ce221c2c8859f00ba16f430c842507d613fa02ec53b0caa12fc33c87f50fde1fcc37f87b10f462bec2ac855b076a07740f480d10636017420c846f0a25034625f86550cf21fa43dc8859015203a411282e8809b1ea440f865505ee0bac41084bf075e0de42448071008a042c2c8859f0a7605ac06885bd0b7e17140c286f90e561eb457d804d015204dc3ca846701da0f445398a29046211c2026c32503ba07a413b8c8910ba059402682b6830b19543a287b906ba050409e887b04660ba2068c655023619e406887e90fde1d143d8835d06b615642ad813f027a0ed453f828e82d70bac1d78489008a042c2cf8591073a0e7c1bc8655097e05ac2df85c5030a20ec60280a903ba1e6c074800904a5061629d82f70e561cc44258745107a102c1ae8afb046232220b5c2f70236216413180a90e7220e43ca416380720d8c04b802b148a2092095c5fb0c29042e0db82810566110a074c2e704ee011424483af170204ac2fd82d3055e1864212840112fa117205ac27b1275025e4158039134101465b38039904a01442e38097101a03a40f78039005617dc053881f0caa05ac08584bf034e19e449887e90fea1fbc3a286ff0e461ec44e887f904ae26dc60c862b016a071c35682850d7e04f41ae8163030a016424989e682d7235c0744051912e014204bc097105620942e380e903de014401c802b0bee2b2c1b084bf11ae207c55089310caa1e2c33c87e90fea1fbc3f887450e461ec43fc89f303c626dc2b0861f0c560ec412f882101be04941de840f19120de41af81fd0cd60a143d284e708ce124c27782ec82172b2c02840e99026025c01c802b0bee167c17786151422075c127869700d213fa053c62106e9028e31b88e680a3206402880a3012e20ac0538b2f007207d2053c02b097e20942e388d70085028e412802b0072206402889a3014620ac05382550ac620342e38c1f106a1fbc41986550cf2143428784bb095a1cc441e87330dd62a4c5078aa3015a279a051c4971032268c4158051104a00ac01c825f1042036417c83590b8e06e412a85f7014618cc31a865b0ca6))) (q (ReplayFast.packedGroup 6 0x10c41280010056006c1b58819010a07cc08d801f00aa193c34f84bf127e2e843f487ef0fe6088c3dc87b10f4627042e283bd09da169c1e9404380022d1c000802b00360dac40c801f104a02140f987a9103e0be402a893f0fea1cd419280af01821fbc3d887e910ee1a7c32c811b11ae02fc021855b186216fc276842f16d9006e40e801b0056007c02a869f127e1fa443b8079156e207a064c43101fd026601a83e080ab026402a8820813300045a3800106d62064412801f00f211b440f40598bce139c17a405580022d9c04c81c508fa00041758059104a01540008099168e11f41b58819038a207442d872b0e8a212c17b8b2f0056193c08d88a311ae02fc06484a912c616fc3d4881f06fe0a4c0c788fb039a0a42064c82510b61cac43b874510960bdc015864f0236000429884e70f52207c1bf8293031e23ec34881cd0b560a4205fc5c5019102660008099097902ae1bf82ff06a600f423980f90e6e228439c873f0e8e1bac1ae81530231026600f882500aa07cc46b880d06aa02dc01e83270e621af458c8267057211cc05b882503e60d5419387330dd600044e98be3022e05dc16d409781f61d8a045c0cf020606c203cc0010f510176069805c80ab015440940599236259c0cd827280ab000417381d900aa11f40e283af026613c403c805902e6022a03cc82500022d9c1b587a9103e0bfc40c82e7038a0ebc1bc802b023a205c23e81330c9e14ec2c983d100f21eb43f48afb011612a433c85bf0b8a025c1748a290f7603b4385813108e207245cb409785fe08cc1188291143a287a045c47d005614c40cc8a270a0101e61e888250b2614ec17f802b0c9e00043a287b90fae23641748579086210bc2d5823304620a943238ad90182226a02cc8af00b1015600084f106d6206402a880c80b317c45104055800200ac5b387a900432a24336401f80022d9a00dc82b00022682009ca47067d003e143828b0d910006015801f0c9e20942e38001095219e43d980be8003004c045801f00aa003c00080591042025c40988d701322074184810f130a2f84501884510f209345098225043e008400d86e5007a20940f7845d08b6109c03c87b70e36099416a852d056901e600f8055001e000400980591042022c04b881311ae026440e810f130a2f84501821f001a0d8440f88250b8e00ac32781ef019211cc3218a0f13e6078c3168c89017e12d44f380ab01e61b3c365874d0fe61e2c2e98079115102fe412800100260164410808b012e204c00f8a0f0c5a235c4f98055001e026440e8309021e26145f08a03108a21e41268225043e00341b0881f0b8e00ac32781ef019200f433c8aa10fd21c543a282650ba60b545554099904a171c015864f03de03242398643007a0d4c08680f9017e1f3c01b80990c5614f416b8bc4819313141da8c110cf102fe1a9803d141e30bc3db86c507f902663c9878b0d8a0ff447c409780560bbc2cf8c7317c2025c04c80dd0a4e1e1a04ccbe1158e116c33981fb0baa1b9204bcac708b22e6c0fd408b803e003c00080550056193c412853b0c82164c0458813007a2e4443787ad0f6a12d41b087b90eca207c0ef847307a21f4c312809b0bd22b62045c00f104a007c29d80550b2626f401586410002193c2e3825509e20d8440f82ff06fe197c04587b10e1a2bd40f384708127140429940558026000440681c50126025c410847d01be273409b89350c7a0cb4043801b123601240ca8054812f00040498acb003e204c46b882503de00ac2e384c30842256a049c0010026071402c882108fa02fa02cc0011596007c015864f104a171c1dc84c308d610a4225404d8cb2273a01cc82305fe227439484eb18361f82017c645103e0bfc3e5401f912e0002009c02b104a003c009882b0b8e193c34f84bf0cee1fa43f787f304461ec43d1801f09e207bc46b8a190ac2187c31584ed07a5007e0008013105600ac4128361133a207a009c36f0001003e56580018056000432788250b8e206400781f9003e09540178013101a158c0e8872b0e6220d442586bd0e4220f43f787f90cf212d426288d7007a078c4f984b904ce1f3c56c876d05ae1c4443d8239033e0e1c0c180f502761b5a009c02b1032003c000801f007200bc327866f104a0714028881d05ee004c410847d11ae0132028c391071e0dda026c02b0c9e20942e381f902360d3c4b087d901ca1cac39884a9096a131438f87fd109620f429887f913e6139c3ac84b308162e7c3484039904a171c0fc84bf0072235c4984039805600bc412893f0fea1cd43f787b10e461fa425f869f0c9e171c0fc811b10be2b2406080af10ee00ac41284ed142e2c6c01c825d03c627cc2f0403990ee0aa415685ab00b205545b6842f092500be12a802b0c9e20942e38b9110de00bc3db84bf0986207c39a882109a22584406881d038a11f4120401f8056000441285c70cde003c40c81f9102613c404282f70072007c40680e10a821cac39987310a8a188c5b082230dd620f425480510c5601342ad40518b3e046c0158093031a014420e8a130486087453c85e48127046c233866d01f201e6343846080a314c427380f90f85013605b81f90abe0f741ed894c803f00e44128819001e0004015864f09e20bdc009882110260bbc337801f0056209432785c703f2046c34f893f097e) (q (ReplayFast.packedGroup 6 0x15404f8083016b07ac00b835503e607a40ec8433007a30f418f87310d7a099c112858a81070cbc2788255063207cc0f481070106078a04fc32f09e207ac1aa869f1786027c2de88df0fea1cd447b8496813f0cbc2788255063202460f189b903ad0156406802f1056007c02a832f09e20d5413181dd17862d9a041c10d0f9226e437240798242038c28a402f805e00a4415402f8cde00ba03bc1f3050e17dc0ec829a805f003c021402589061d9a007c00f105500460088362801f193c007801f02360c640f981e9050e207417b80790d3e02d40128b2f03ba204c0f382ef0466055404880cf086a01dc49f87e90fea1fcc43b87350f460c94060802f01060c5c0a84083897e1a7c327811b0336116c233812509da290c14b851080ef07a40f981b901060f9c0ec823700ee0432041c4ed037208cc21a80cf05de079c0f981e902b62074143845b024a039c11b83f104de17c40968617013e1094041817481cf06e40678ae70292207c0ba837f1046018c401879505e21d040c3407983d207cc0e280e700aa01e4506847d05de08cc48d80cf196a0dda03cc1f300f2283202ac1e700a9039e23e81e903e6078c1078003033614dc29884230c0a13ec03782490b1902d600f82f70c9e046c34f802503ba086c493872f0e5620d425d84ad10ee1fbc32884ed16d9009618c8263051e1fd439a8961004a204a03bc26f1885009617781e703e607a40ad8287041e055c13c8281195e08fc0228b810016018c03780cf0202052c0a68131089a0ddc0ba400f9056040c00f85570632193c05a81dd103a203449387330e6220d437587210fde06f44a781ef0b7a04940ec80030cf2121421984c508b619b423983fd0aa200940738385070e01dc019815d012221ec00782aa83df07a40ee89270e621af415081e9043a07cc0868121063207bc4408787046632f42f8842302fe01bc26484fb029a129c1bb42a19026041c00b803d105e18520dec1dd103a249c39582f7054102d600f864f0aae207440681bd06a220d43f787330dd61cac42580b703c616f433c80b5102600f439640b583d20bbc07c80b507f906f600f81bd02050a861598496837b155c40e82f7101a046c0f981e903c6055c2de83b1037a204c00b896103d600f439587330e6220d442586bd0fde00dc13588df05aa1a7c56683af15ce0de440f87dd052602ec15086b2837b203417781bd047e05f20dec1f303d2055c090820f07ce0a1c17b864f0236002c02e814915ce207c1bf82b70d3e2b340ba8063010622840de861b0e76139c2f389d8856f07a432781f3051e12ac3f442b386fe2692081c01f1056098c0f3805503ba155c10d881c803f007c415402383e6162a00fc043003e206456583090046037c0fc88e714060d840348145197a0acc15b814f02050ade0fc84a50207002c081830e8003299400042b598da0002159c34900010abe4ca800085371f7c000428f87d20002145c41100010a1e3098000850b25ac0004107820e000213ec3c9000109ee1b4800084ef0c440004017802e0002139cc4d000109c6216800084c72ad4000425f95fa000212ec8750001006e00d87aa84af206c000424f94760002122cabd0001090655f8000847b2624000420d841a000210bc217000108ee2ef80008473178c0004205840a000211bc905000108ce5bb800084430a6c000421f9356000210cc27d000108566518000842332cc000420f86460002103cc7b0001080e47a800083f72aec00041f9965600020fac827000107ce2a3800083df23940004015803600520f4c59b0001079e4ea800083c7244c00041d996f200020ebcbcd000107461f28000839b2d6c000405b80b600020e3cb69000106fe4ee800083671b1c00041b1961e00020cdc8670001063e5e78000831b2e740004189919a00020c2c7d50001060e455800082ff2dac000417d946600020bbcb37000105ce589800082df1dbc000416b922a00020b1c9710001058600d870482b723ac00041578ae200020aac2030001054e10c8000828b081c000413b80360f0a09bc5d9000104d61e28000824b15ac00041238ad20002090c3cb000104362b68000821715bc00040ff8ae6000207ac575000103ce2b2800081df152c00040e98bb60002072c5a1000103462eb80008157084400040238002166c2a3861315960c2463e880d0812008c50188e90b0e2e741f885f909922d3c55284231971021e00085470b36184c2ed8217179a0c0c47480cf0206221425183f08073196c190401f9056010c0008819003e203406f80ab007210440e2812104320124043836100d601a41d483ae807320641b5864f0d3e20741b0881f05fe0dfc56584bf017e19ec2e585c300721e7c23784ed118e145c401874f081d00e6322874510ee00e205fc4bf103e0dfc17f86450d3e193c3f487f10e8a21dc0b7889d06ba1ca460d882317520a3409f876b135200bc2e583b70e0102ae00080df0a8e16744758c7b18e2002a053c5f7014e0dda03cc0010a8e167447587e5197a08fc519401f9056007c40c80431596207432783610156207a011c00117c2081c2a3859b0646244c2b884c908661144011860f03190156000859b0bb60bac0838614808700042a3859b005717dc2c3401f8002043c2a3881910261674475821114020cb409a8a968037154c000c001168e) (ReplayFast.packedGroup 6 0x1fa4425869f003e253c06080af03ba079413c86a9044a102c259846f09da145a009c00f00462064072880f05de20ac40e869f15ce2d9c40f8013008612a426f83e7114a0b0c0ec87e90c2e21dc4244043801e08cc21a881d05de07ec0dc80d90c82116c09a812501e613b416180550c2e18fc07385b907e1004e40e8279044a003c1bf80510d3e193c320846f118e004c40187fb0e9e2144352891911bd008e2a08819008620ac40680b70045010e2a0881904aa203c5b3882b103a125c406837f00a22504021802680a3003c34f8641175223145314043815a02ec1bf869f0c9e250417d8be70fd21fd4378874508d2277a016c2550152017401380ef02aa20d45aa810a805708bc2974029859e1802013c80d010a0c12011c93f0fea1cd4158401f927e1fd439a80f0803b003c1cd811d03860b82008c769025601ba007c01d06de00a40078011003a07e400f8309198e07cc0f4842300a6000c02b81d8801f0074008836b159600a4042825503d2003c0a9818d0096008c1268a13154a108c179808f04ae0192007c01d0022003c0f98a03030a009c0ab4029905601dc021401d805200b44158819010600440158051103220ac041802d005600740088967038a07cc0f482f30846187400181d919721284543858b01ae0d0c0dd8174803b00b440c882b010600ac008801d123500ae008808503d609540078821101a19942b18479007a27143a9872b0e661cc43a286eb10aa1af439086af022e2fe407681e90056193c0488087011a09841bc838f00ea207c2e582f9140d02463a9873310aa27fa046c011010a003c0438261044a0d3403a83030b7a09f203ac2a9055a0af403a81ae810f0b5c65b402d802220644158083010e203403b802d014e06e2043c011010a003c41088cb008501de007811080af2d3c65c402d873607f410480a2803b07a40f9858b0b0e0b3c1798607154a075a008c0110085006e3998855111500460088041005a007402b801b0022071400781f303d207640f181b30312054c0c6825716e6096a00dc3eb001e2084415802d1596130c40e8361103e0dfc1b5864f0c8a07cc0f481b30b7a19e43f487ef0e8a1e04214846b17da22741e0888b18520a34061801a80af015c1f5800f104207cc0f481b30b7a0b24565802c80af004400781f303d207640d9810d043a10742038a131179007600e802d9056206403b8087011a207c409881d06fe0d3c17b864f001e208404884c3018a2e8c29788590e561cc441a822b044e245c3a286bd113a0d742d4813f028200b414887e30766015c01a81f10d7500b60f58a850b960a8c0168486812307640f48011001e07cc04884db0365024600881e91026193c40e86450422179c2f883f1083a095c65c82eb09ce1fdc4b0408d902620640078821103a1ea44b0873310aa2b9c26180c51115021e40c808d103a207c1f58813069e003c41081f303d2024426180c5010e2162048c81d103e0dfc242834f001e20843228429010625840f5872b0526264c4258c2905120a34469816101fa03ec379408383d2020a046c3eb10322074409834f0c9e003c41081f303d22b9c5d188350fde2224043c5bd036501de03b859f00220bbc12b83f103b22a3203bc0110b3e0bbc12b800f03e601dc00181b280ef021c40f83ef103200440f3859f05de095c10a825d011a020448d81fb00ee0ea406580550575023640e837f001e208451e880c810f20ac40c859f103a003c41081f3062e08cc03b8157101a0b2c1d883a715cd007605581f30b3e055c00782ef030a00740e64083801e07cc0b1408185de095c48d81fb0119013e1dd8098802300a40218011001e208441584b7103a1a7c1b58acb0d4a0d8405f4011809e204c40e81f310320d3c008808112c21cac42585f703d20244112840b06f207f410f811e8103021c008c04f1026207440c834f05ee003c410882b096e1a7c577881d10561a7c0278813069e003c41084b70021013e0078821105612dc0f9859f009e0d8405580811596055c40f80830b7a0ec432a880d0cf211dc05c87ef0f022c7a027c04f0b3e00ae0f9802a809f207440c82f70b3e003c410882b03e60274571804f127e03143fa87ef0e6a1e0419281dd08ea2c7c1d88156809f20ac327869f05ee046c0078821096e2d9c35287e90fde1fcc3a288770f021e8c23a87ed035a05ec573881f06fe0d045f6835d0d5610ac1dd81f7009e0e0204ec82b0c9e1a7c40c859f001e208425b881d03e6256435287e90956125a048c1f30bee163a043c5f703d203a417586148107003c1018207048608fc5c0800b08fe036a040c0ab03e901de177859f03f6329c0be400f8052003a02ac0a5014205d4096808100c5007e1818ade801f003c021401782ce1324298400f801e005c415801f0632015403b847d0116071418e8cc7170600be034802e80ef1a7c3278017023a07cc0f485870122179c2de8a59142d01560078087002d00be21182f30369005e0148055005e0cbc00f84f1101a005c05a8083073607a403b865b03f9005e02a802f0736203419784f106aa005c0f980cf00722dec0ac821707e205fc18184d302de03fc01e809f0c7e116c00581dd0c4202a404e881f12a62d241a640cf80aa17dc074823b0535027e2198cbd02de092c102886307e10156014802f065e007c41584f1101a)))) (q (q (ReplayFast.packedGroup 6 0x165c1e8847316ce07ac016891d064e1ccc39886eb0eca1af408b807d04ce03dc538402d801e07ac23983d1007a0d54573881f11ee1cac399873103be1d9435e8b410fa60f8c01b877b07ea106a010c80d10322074016882b13460d9c010402d903220742a0880d00da0d4439587330dd6003c11180b702360f4407c84730cda1cb436e8463187600b41c28033046210c4364406d903220742a0880d001e2d9c08d83d101f211cc573881f06fe266c46987c5012a1ce439f80bb0e8e1dc45f6846308ca10bc27a86aa80cf0714072805311b501861cd866b06e217cc319817f01fd016e09b861880a70bbc02940578cde03e4336893b06ee0d6416040538912108c139861b00060c4a008c0e901ca016c106842309120044021c4fd0d2a18cc085403b801e0bac07480e500b62d9c08e820d053a095c211827900c216da016c1a513c1009602080e50101008e1be80fd0db1004e0098025103200b4042802b00462032016c00f1032004c0128367103e268440e804310262edc59782f90236014c4b04025801e004c4158819004a00ac40e801505ee204c5db8b2f045e00b425f805703d6258450d87170e561ccc41a803500760b5c42586fd0fde0f7c479818107161afc32a88dd0d5a19e409f80af054e059202bc00f00262064012802b002a204c5db881d165e0bdc08d805700a7014c3954057801e004c4158819004a00ac00a8813176e00b4597881d05ee046c540883b063e2e8c0f087a9103e014c237805680a7003c425896500a5015e0078655015e030425f82f70ebe1fa433c8057007627f44b987390e8e0d6c02ec2a507a228aa02bc00f018202bc35a875d07ee04ec1e883e080a7003c11782230f721ffc1e886b8805b003c015881d045e2d9c57381eb12c2286c38b881f0e5600d401d82d711ba212c04b83de804b2064406851906da0094042803d005a02dc0d38a4f127a0be41b1402d801e20340128085007a165c197881906da1464415801316ce2b9c0f5881f180a0be432a872b0e661cc441a87450dd61af43f7803704d60b5c01686b700ce1d541c6835b051a0a8c33c84bb095a1dca016c1a302f2278c08c40259032203428c881d004a02dc0d38bf0804b003c40e880d10322d9c0128a0910250096415881900262d9c40e880d01ca0bbc573881f0caa00b4029872b106a088c3f78057004a017a02bc80d0236003c2de86790a0a0f444e1402585de185413985f300ae08cc069802507e205fc201851480af042c02880ef00ba0092029c0e510322074406836d0a06249c182882103ba02a4138802500a307640bf80f4805b19540728819101a0db444a8821005a014441a87ef0cea19dc2de84a90c2a14542f9802502fd01460078655103220744938305120e07dc0f28b4117ce2f7c3f487f510961b1419e80f917e500ae007839b023a01b200ac00f01ca0bbc00a88bb0bf62e0200ac00f01ca0bbc1d788bb0be60802009c00f002611d440c80150c8226844d18b4506ce031440f82f90cb20144015811d010a2edc0f589530e561ccc3a287b90e0e077c42a83c1088e11041d983bb0c56121c3568a6100fe0d6c09e86570d7d00ae0078367103e268c40e804310262cbc0154051903210e4406836d02bd00560098a751055004e410800f002a004c1978051023a2064278846f176e0f4427682af13460d9c4d08b43103e07ac17c81cb00a6179c52a87350e9e01543af893700ae254c17c80c1015e316c35483830d99015e00782290a86073a02ac00f04461ee4520862b0c49014e007822110520abc068811d04f629740ff87690c321094044806b0382310c14c81d30305014600a8013065e203440c802309e10056410800f00a2004c197864100a6043c40c8055105613c4327869f176e11bc1e884ed135a297c2f585e900ea1d643a88015103e2b9c5928a4303420e2200ac00f0c9e1a7c2768075135a17a42f5864107a2297c00a805680eb172c25d84151469005600782f9135a17a42f584ed07a219043ac86a70dc61d6c03a872b0ebe005449b83e110f6096403989c880eb003c27683d10c821d1411188770d1e29040648c2080af003c17c81eb0d3e190447b89010e561ccc25d874510ee1d943ac868f108d015600786411056193c34f8bb708de0f4427689ad0bd617a45b384bf14861e8452f81a903422bb2029c013065e206402a8053101a293c2784053801e01442b18013065e1904415880d09e2193c34f847b007a2edc02b80a9015a02ec24183d109da26b452f85eb0bd2014c25487a10fd6105420c8aa880a7003c1e884570a2a014c21383b10392251c20a883680af003c0f58327123a1cc441a81ab03461af43f7826717be08b435b405580a2004c40c8563065e20ac40684f10d3e2d9c45b833a80a701e4574405186ae004e00780131032010c40e881305ee2cbc4d183671342207c0f5837f174a1ce439e88310e8e1af459d88ed018200ec62d4043801e039406882af05de187420182c28047268c52789a08027003c009802310562074409893f045e1fa411187b917ad008e0098819103a204c5b3800f003f07ac57f40139042003c009881901ca0bbc415881d0d3e24fc3f48877003e0ddc40f80e9041a08e439482c31755007e40e882b05de03943d4801f001e24fc3f4822308de0f4459283331841007e49f87f30f46) (q (ReplayFast.packedGroup 6 0x7141b580670042007c5db822f1042130c1e8800906f212241d5807108462a143c687bd166201642bf4009800200140038067000607140128153031a0cac00b4007903a0034007800100060d8440f836b1596001400a8021176e00240038820802f096c1d74009801e08bc23783d10caa0bfc25f864908520dcc16f4007801e0004010822f000a000c1b0881f06d62b2c06f800906f20e7c24483ad00e2001c076803f14020cb40a2818d197a22140a7865b093610dc079845a8013003c000800301be001400a8bb700420d8440f836b159600242738193002e179c34986370cb60cb427f818d032e221200bc00f045e192423783d10046195417f84bf0afe01543e087bd0fd21dc403f867912a22a142e585c304fd002600080050d2a19ac319811f0bf60a1c5c08609075d0006000881c800f003c17f864902da0cfa000c00f101a0014000801900110006006800f002620340d3847b0c9200041a984bf0006005c00d8361103e0bfc47d88f3142a1c4c38a871903be1bec375807f0062084a000c00f000a000c40980ab01ca05dc17788bb0bf6094c0008027000e0612013c00f000605dc00282ef117617ec12980ab04e2014432d84330481009648d830b1602181c3048042803f000c16e80df051611f411a814502a632f419481c708b1006e007803d0e7a1cfc35e86eb03da046200cc0030156039417781cd0032082c1d7806b024e011c142832c80330eb40294005800a003644b8002800b003c0028255003619040018019038a20741b0822f103e00340a9832b031a096c48d801f12120124233847d025a208407683d112ba2814553400d801e001440e822f0036006400980030b2e193c1458821098600340548785004a222a006c00306c2207c196863b140211ac0078429001a130c3278641004e0ec41d980ff0b7a076433c891f090a1fa4058892d0099009e0078429087e260c012c2c70ef900660028003103a203400b836100490016010801b0006204c05580e504e205dc17781cd004e105c0028019050a097a013c029001d006e00d881d0d3e000c1b0881f001e08bc2768073156d00960078353045e207c633837f0e721cf419c87470d7a227414f82688037006c010c00f0006204c10380ab01ca086415a81850016037c11e830d049d006e409881d0cde000c1b08177044a09b200bc36b0005004e56580028023003c1e884ed04461ee443b87ff08ca2d6446340038026000c00881c5003a004400188190026003c010881d0236019c4098bb700822cbc117882b0036208400b89610e2e286c1e8872b05b20b5c01a884b0f720f7c2be8543012d006e06284c300362e8a00bc0e9038a11f408480170266047c1f885f30cd60a541e7819a8043003c40e806710262edc1178b6712c207ac38b8a1b0e560b6416b803510960f7c4b981810716237404b4011805a2064406836d103a004401088190026010441583510e56212c001847300ad00864068ae700be003c0018ae7103e20640098011103a20341b680f915ee0f442398021004e1f14399837d06f61bac08a40219026039440680f9008220ac40c836d017602b4010872b0fd203845f381dd03ca201c0d88b410d420144419848517b90086007811b1096088c36e89db08c61194118842f09ee2d043ce4011801e2074009880d00060044004caf71025000e00780210006047400981c510320104012802f06ee0e3c48d818b16020b8c1798251020a2c9c004800708fa03ac5dd402f801e01040e280e905d6246c1cb839912ce108c0178a2f08fa18041f683ef09ca024a012c00f07a20104415864f010a165c197810f023600cc5b38ae7104207ac40f846b05f200944a9872b0e661d1411187b903be1d94598895d009e13641ae83790d12296c0c54025801e0be4235842916ce07ac1e8864f065e0714087811b0152031c05980250e261d7c3be87e900760de41cb8967075601c421180371482072c31887930f16150c3a786a90d6a0d743668143125a2f7426083b30efd00de007846b08520f4432784e709ea13cc01b853305ea12a4300843f0cf216941d986f710f6121c3a582d7045a1b7a01dc1c51236062c58082d5044a04144958264806f003c32785eb0bd21a143528365087a01ec43d4025801e11ac1e8811b0446077c598895d09ea238200fc06b00d20ea2001c00f002620640108003103a00dc012801f102500de0078003103a00ec4098bb7165e0d8c00782f7174a0dfc39c88310e8e20ec602889d018202bc0f0805c8007003c01981c516ce00dc40980e505de246c0fd8257036e0f3402280630006035c0b8812902aa14c413c81990745000e00782ef123606dc022825715ce0714036823300de05d400184cd02d209cc1f885f50a4e0ea40ca813080df06440a4806f03b20b44440406d81ea09e400181d9059a05d40a383a8806f003c40e89610e56212c5738b2f174a207a019c47d01b2135c3bc818f038a14c429b8501084606640cb86d5025d0086010802d801e2064016880d016e004c042803d06aa165c1e88473006607ac078891d0e661cc40cf81a50eca1af43e983e304ce0fd411686c28067003c23983d1016e00f41aa811b01d20bac3d4881f05f2214c49e872b0e66067c0d287b90eca1f4c1f1841307ea186436185e7185500b640688190026003c042803d06aa) (ReplayFast.packedGroup 4 0x3b4529846508c61a2431788d8800b000c002836a802f1e640004015800e000c000836b1406063464987690022037426984c900ca0fc400480bd075d004600080031406001c22b845b0a5a048c092861c8017003c000832f09e2095402580070006203401e859706d6002c389875f0fa60ec4008832b17c2035407781bf02ae04dc30680650012082c1d78c1317a10046003800300020dac501824503ba05141328cbd05aa116c269878f00ca0022005c00f07a2000c003800106c2207c19784f10b2e19043a282230f7219842be857f01da14e4316862b08be139c34483a511b204e4141830f04ee063400582471406284c00880dd08a603fa008c0070006000418485310a66093c308852c8013001c000896707560eb417e40078002001c0158003112e003c000800700060c241cd834701da28b4112832f159613c4406859708f6069c01e84830cc21b9c3af877d02261f4c4ff80a9076209144104007801a003c0038013097e000c000869f0c9e047440981f90c82165c23784ed135a29d400887a10bce20843cf87e90826037c432867b140606742de818d04b61862003c003112e003c0018001159620340d3847b065e13c4320864f0d3e12fc43980110f3d00160b580648003003c0018001000e20741b0881f05fe19240068acb000a))) (q (ReplayFast.packedGroup 3 0x2c004832b01aa26cc15a8c1309fa083c0ea860d00c1002e00181d903a10026007800300020c241cd8345000e280c0a28bf5197a0b8c1fd8010800b2034239800f00020cbc2788597101a000c1b580130c8219bc1b0881f07a2026c0028821059202e426189ff147e172c2e1877d0f0613cc3b681df0e4e013c35640058002000c002815315b9001600783d10006000419784f1101a00f42cb82550096002c112801b0ebe1f4c1d8801506562f8406a80ef037e00140ab80090c1a005a00ac0010006280c00a84350319006e007800300020d8440f864106121d14111894b002a0cac5f080ef03b60a0c00280090696) (q (ReplayFast.packedGroup 2 0x6fc0b98ca50a65002e00780030002047450188ff0319002600380030002037c145847d011609140a286e4800b00140078003000e00041cd8acb06120d1400c800900162fd412883150d36280a005c0010736001c01c82e30bf6075413a866b0ca6149402d83f08013001c00c800100060c241cd83470072) (ReplayFast.packedGroup 1 0x340038001000a071400e800f0c9e190400280090002000c0038013038a07e441084c307a210a4235800b015203345b9832b123e28fc15a85bd09ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446505 : (runProg 6 (evenMask 217) (s2446505,get4 s2446505 0) p2446505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h36 h56 h58 h60 h92 h94 h100 h107 h122 h123 h124 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u96 := (R (R (R Z4076 u32 32) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u43 := (R (R (R Z4144 u60 60) u107 107) u124 124)
  have u120 := (R (R (R Z4162 u56 56) u60 60) u124 124)
  have u99 := (R (R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103) u107 107)
  have good : Claims4 f s2446505 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3885,(R u1 Z6 1),(R u1 Z6 1)⟩,Z892,(R u101 Z1932 101),(R Z2858 u103 103)⟩,⟨(R u71 Z361 71),(R Z1022 u92 92),(R (R (R Z2273 u100 100) u107 107) u124 124),(R (R Z3205 u122 122) u128 128)⟩,⟨Z520,(R u57 Z1250 57),(R (R Z2434 u103 103) u107 107),Z3460⟩,⟨(R u7 Z722 7),Z1568,Z2624,Z3710⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4137 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,Z915,(R u120 Z2053 120),(R u57 Z2921 57)⟩,⟨(R u65 Z427 65),Z1079,(R u101 Z2317 101),(R (R (R Z3289 u32 32) u56 56) u60 60)⟩,⟨Z577,(R (R Z1311 u30 30) u58 58),Z2466,Z3531⟩,⟨Z762,Z1592,(R u120 Z2686 120),Z3759⟩⟩,⟨⟨Z179,Z948,(R Z2140 u58 58),(R u57 Z3010 57)⟩,⟨Z457,(R u7 Z1146 7),Z2346,Z3337⟩,⟨Z609,Z1378,(R u57 Z2499 57),Z3579⟩,⟨(R u96 Z801 96),Z1732,Z2760,Z3791⟩⟩,⟨⟨(R Z295 u69 69),Z991,(R u43 Z2193 43),(R u121 Z3136 121)⟩,⟨Z483,(R u120 Z1215 120),Z2376,Z3412⟩,⟨(R Z675 u30 30),(R u96 (R u94 Z1527 94) 96),(R Z2567 u58 58),Z3653⟩,⟨Z866,(R u36 Z1842 36),Z2796,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3890,(R u65 Z31 65),(R u65 Z31 65)⟩,Z901,(R u101 Z1937 101),(R u120 Z2892 120)⟩,⟨(R u71 Z367 71),Z1028,(R u37 Z2281 37),Z3231⟩,⟨(R (R Z541 u67 67) u107 107),(R u121 Z1265 121),Z2443,Z3477⟩,⟨(R u71 Z736 71),(R Z1574 u32 32),(R Z2642 u123 123),Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4161,(R u65 Z71 65),(R u65 Z71 65)⟩,Z921,(R u57 (R u43 Z2067 43) 57),(R u57 Z2925 57)⟩,⟨Z440,(R Z1098 u30 30),Z2329,Z3319⟩,⟨Z587,(R u94 Z1319 94),Z2474,Z3550⟩,⟨Z773,Z1605,(R u37 Z2710 37),Z3773⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),Z956,Z2144,(R u57 Z3014 57)⟩,⟨Z462,(R u71 Z1161 71),Z2356,Z3375⟩,⟨Z632,(R (R Z1391 u92 92) u123 123),(R u121 Z2519 121),Z3593⟩,⟨Z811,Z1757,Z2772,Z3816⟩⟩,⟨⟨(R u71 Z320 71),Z995,(R u43 Z2224 43),(R u121 Z3143 121)⟩,⟨Z488,(R u96 Z1222 96),(R u43 Z2383 43),Z3433⟩,⟨(R u94 Z688 94),(R u94 Z1531 94),Z2583,Z3661⟩,⟨Z873,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2817,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z3977 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,Z905,(R u101 Z1941 101),(R u120 Z2904 120)⟩,⟨Z387,(R Z1046 u5 5),(R u37 Z2294 37),Z3237⟩,⟨Z552,(R u121 Z1274 121),Z2456,Z3501⟩,⟨(R u71 Z745 71),(R u96 Z1581 96),Z2647,Z3722⟩⟩,⟨⟨Z155,Z932,(R u57 (R u43 Z2080 43) 57),(R (R u57 Z2929 57) u58 58)⟩,⟨Z447,(R u94 Z1119 94),Z2335,Z3324⟩,⟨(R Z595 u92 92),Z1346,(R Z2484 u128 128),Z3568⟩,⟨(R u96 Z787 96),Z1712,(R u101 Z2732 101),Z3778⟩⟩,⟨⟨Z261,(R Z966 u67 67),Z2158,(R u57 Z3110 57)⟩,⟨Z472,(R u71 Z1175 71),Z2362,Z3386⟩,⟨Z652,Z1397,(R u121 Z2532 121),Z3608⟩,⟨(R u65 Z840 65),(R u43 (R u36 Z1773 36) 43),(R u120 Z2781 120),Z3824⟩⟩,⟨⟨Z334,Z1000,(R u43 Z2230 43),Z3161⟩,⟨Z496,(R u120 Z1227 120),Z2392,Z3445⟩,⟨(R u94 Z697 94),(R u96 (R u94 Z1540 94) 96),(R Z2591 u122 122),Z3668⟩,⟨Z878,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u120 Z2833 120),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z4031 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,Z910,(R u36 Z2029 36),(R (R u120 Z2909 120) u128 128)⟩,⟨(R u1 Z398 1),(R Z1070 u69 69),(R u101 Z2310 101),(R (R Z3259 u123 123) u128 128)⟩,⟨Z571,Z1288,Z2461,Z3514⟩,⟨(R u71 Z751 71),(R u96 Z1585 96),(R u36 Z2663 36),Z3746⟩⟩,⟨⟨(R u36 Z159 36),(R Z943 u3 3),Z2117,(R u121 Z2942 121)⟩,⟨Z453,(R u7 Z1135 7),Z2342,Z3333⟩,⟨Z599,Z1363,Z2488,Z3574⟩,⟨(R u96 Z796 96),(R u36 Z1726 36),(R u101 Z2740 101),Z3784⟩⟩,⟨⟨Z267,Z978,(R Z2167 u122 122),(R u57 Z3118 57)⟩,⟨Z479,Z1194,Z2369,Z3401⟩,⟨Z661,Z1447,(R Z2562 u58 58),Z3620⟩,⟨(R u65 Z853 65),(R u36 Z1830 36),(R u120 Z2791 120),Z3835⟩⟩,⟨⟨(R u7 Z340 7),(R Z1018 u92 92),(R u36 Z2238 36),(R (R Z3183 u30 30) u58 58)⟩,⟨(R u43 Z503 43),(R u57 Z1242 57),Z2411,Z3451⟩,⟨(R u7 Z713 7),Z1553,Z2615,Z3689⟩,⟨Z882,(R u37 Z1910 37),(R u120 Z2839 120),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3886,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z894,(R u101 Z1933 101),(R u120 Z2886 120)⟩,⟨(R u71 Z364 71),Z1023,(R (R (R Z2274 u100 100) u107 107) u124 124),Z3211⟩,⟨Z522,(R u57 Z1251 57),Z2435,Z3463⟩,⟨(R u7 Z723 7),Z1569,Z2627,Z3712⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4150 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,Z916,(R u120 Z2057 120),(R u57 Z2922 57)⟩,⟨(R u65 Z428 65),Z1080,(R u101 Z2320 101),(R (R (R Z3290 u32 32) u56 56) u60 60)⟩,⟨Z579,(R Z1312 u58 58),Z2468,Z3534⟩,⟨Z765,Z1594,(R (R Z2697 u100 100) u124 124),Z3762⟩⟩,⟨⟨Z181,Z950,(R Z2141 u58 58),(R u57 (R u43 Z3011 43) 57)⟩,⟨Z458,(R u7 Z1148 7),Z2348,Z3338⟩,⟨Z615,Z1384,(R u57 Z2503 57),Z3586⟩,⟨Z802,(R Z1737 u33 33),Z2762,Z3792⟩⟩,⟨⟨(R Z296 u69 69),Z992,(R u43 Z2194 43),(R u121 Z3137 121)⟩,⟨Z484,(R u120 (R u96 Z1217 96) 120),Z2379,Z3424⟩,⟨(R Z676 u30 30),(R u96 (R u94 Z1528 94) 96),Z2574,Z3656⟩,⟨Z868,(R u36 Z1843 36),Z2798,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3944,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z902,(R u101 Z1938 101),(R u120 Z2897 120)⟩,⟨(R u71 Z369 71),Z1030,(R u37 Z2285 37),Z3232⟩,⟨(R (R Z544 u67 67) u107 107),(R u121 Z1268 121),Z2444,Z3479⟩,⟨(R u71 Z739 71),(R Z1577 u32 32),(R (R Z2644 u99 99) u123 123),Z3718⟩⟩,⟨⟨⟨Z141,(R (R Z4165 u60 60) u124 124),Z141,Z141⟩,Z922,(R u57 Z2070 57),(R u57 Z2926 57)⟩,⟨Z441,(R Z1101 u30 30),Z2330,Z3321⟩,⟨Z590,(R u94 Z1331 94),Z2476,Z3563⟩,⟨Z776,(R u96 (R u94 Z1634 94) 96),(R u37 Z2716 37),Z3774⟩⟩,⟨⟨(R (R Z191 u67 67) u100 100),Z958,Z2150,(R u57 (R u43 Z3015 43) 57)⟩,⟨Z467,(R u71 Z1167 71),Z2358,Z3382⟩,⟨Z637,(R (R Z1392 u92 92) u123 123),(R u121 Z2523 121),Z3594⟩,⟨(R u1 Z814 1),Z1758,Z2773,Z3820⟩⟩,⟨⟨(R u71 Z321 71),Z996,(R u43 (R u36 Z2225 36) 43),(R u121 Z3144 121)⟩,⟨Z491,(R u120 (R u96 Z1223 96) 120),Z2385,Z3437⟩,⟨(R u94 Z694 94),(R u96 (R u94 Z1537 94) 96),Z2586,Z3663⟩,⟨Z875,(R u101 Z1891 101),Z2824,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z3996 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,Z906,Z2011,(R (R u120 Z2906 120) u128 128)⟩,⟨(R u1 Z389 1),Z1053,Z2299,Z3253⟩,⟨Z568,(R u121 Z1276 121),Z2457,Z3508⟩,⟨(R u71 Z746 71),(R u96 Z1582 96),(R u36 Z2650 36),Z3724⟩⟩,⟨⟨(R u36 Z156 36),Z935,(R u121 Z2096 121),(R u121 Z2939 121)⟩,⟨Z450,(R u94 Z1120 94),Z2336,Z3325⟩,⟨(R Z596 u92 92),Z1347,(R Z2485 u128 128),Z3569⟩,⟨(R u96 Z790 96),(R u36 Z1723 36),(R u101 Z2734 101),Z3780⟩⟩,⟨⟨Z263,(R Z969 u67 67),Z2161,(R u57 Z3111 57)⟩,⟨Z473,Z1177,Z2366,Z3388⟩,⟨Z653,Z1402,Z2541,Z3610⟩,⟨(R u65 Z843 65),(R u36 Z1819 36),(R u120 Z2783 120),Z3825⟩⟩,⟨⟨(R u7 Z335 7),Z1002,(R u43 (R u36 Z2232 36) 43),(R Z3179 u58 58)⟩,⟨(R u43 Z497 43),(R u120 (R u96 Z1228 96) 120),(R u43 Z2394 43),Z3446⟩,⟨(R u94 Z698 94),(R u96 (R u94 Z1541 94) 96),(R Z2592 u122 122),Z3670⟩,⟨Z879,Z1905,(R u120 Z2834 120),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4034,(R u65 Z64 65),(R u65 Z64 65)⟩,Z911,(R (R Z2035 u39 39) u56 56),(R (R u120 Z2910 120) u128 128)⟩,⟨Z410,(R Z1073 u69 69),(R u101 Z2311 101),(R (R Z3260 u123 123) u128 128)⟩,⟨Z572,Z1302,Z2462,Z3515⟩,⟨Z754,(R u96 Z1586 96),(R u120 Z2674 120),Z3756⟩⟩,⟨⟨(R u36 Z160 36),Z944,Z2124,(R u121 Z2943 121)⟩,⟨Z454,(R u7 Z1139 7),Z2343,Z3334⟩,⟨Z600,Z1364,(R u57 Z2490 57),Z3575⟩,⟨(R u96 Z798 96),(R u36 Z1727 36),Z2748,Z3786⟩⟩,⟨⟨(R Z269 u5 5),Z985,(R Z2168 u122 122),(R u57 Z3123 57)⟩,⟨Z480,(R (R Z1206 u32 32) u56 56),Z2370,Z3403⟩,⟨Z665,(R Z1469 u30 30),(R Z2563 u58 58),Z3632⟩,⟨Z859,(R u36 Z1832 36),(R u120 Z2792 120),Z3837⟩⟩,⟨⟨(R u7 Z341 7),Z1019,(R u36 Z2241 36),(R (R Z3184 u30 30) u58 58)⟩,⟨(R u43 Z509 43),(R u57 Z1244 57),Z2412,Z3452⟩,⟨(R u7 Z714 7),Z1564,Z2616,Z3696⟩,⟨Z883,(R u37 Z1911 37),(R u120 Z2841 120),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3888,(R u65 Z21 65),(R u65 Z21 65)⟩,Z897,(R u101 Z1934 101),(R u120 Z2888 120)⟩,⟨(R u71 Z365 71),Z1025,Z2276,Z3219⟩,⟨Z525,(R u57 Z1253 57),Z2438,Z3467⟩,⟨(R u7 Z725 7),Z1571,Z2633,Z3713⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4155 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,Z917,(R (R Z2059 u100 100) u103 103),(R u57 Z2923 57)⟩,⟨(R u65 Z430 65),Z1086,(R u101 Z2322 101),Z3317⟩,⟨Z581,(R (R Z1313 u30 30) u58 58),Z2470,Z3536⟩,⟨Z769,Z1597,Z2700,Z3763⟩⟩,⟨⟨Z184,Z952,(R Z2142 u58 58),(R u57 Z3012 57)⟩,⟨Z459,(R u7 Z1149 7),Z2349,Z3339⟩,⟨(R Z621 u5 5),(R (R Z1389 u92 92) u123 123),(R Z2511 u33 33),Z3589⟩,⟨(R u96 Z803 96),Z1755,Z2770,Z3801⟩⟩,⟨⟨(R Z298 u69 69),Z993,(R u43 Z2195 43),(R u121 Z3138 121)⟩,⟨Z486,Z1220,Z2380,Z3427⟩,⟨(R Z677 u30 30),(R u96 (R u94 Z1529 94) 96),Z2577,Z3658⟩,⟨Z869,(R u36 Z1844 36),Z2804,Z3866⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3957 u60 60) u124 124),Z35,Z35⟩,Z903,(R u101 Z1939 101),(R u120 Z2898 120)⟩,⟨(R u71 Z370 71),Z1032,(R u37 Z2290 37),Z3233⟩,⟨(R (R Z545 u67 67) u107 107),(R u121 Z1270 121),Z2447,Z3486⟩,⟨(R u71 Z740 71),(R Z1578 u32 32),(R (R Z2645 u99 99) u123 123),Z3719⟩⟩,⟨⟨⟨Z153,(R (R Z4166 u60 60) u124 124),Z153,Z153⟩,Z924,(R u57 Z2074 57),(R u57 Z2927 57)⟩,⟨Z443,(R Z1102 u30 30),Z2332,Z3322⟩,⟨(R Z593 u92 92),(R (R Z1338 u92 92) u122 122),Z2479,Z3564⟩,⟨(R Z779 u32 32),(R u96 (R u94 Z1635 94) 96),Z2722,Z3775⟩⟩,⟨⟨Z247,Z961,Z2154,Z3105⟩,⟨Z469,(R u71 Z1172 71),Z2359,Z3384⟩,⟨Z638,(R Z1393 u123 123),(R u121 Z2525 121),Z3595⟩,⟨(R u1 Z823 1),(R (R Z1760 u97 97) u100 100),(R Z2776 u56 56),Z3821⟩⟩,⟨⟨(R u71 Z330 71),Z997,(R u43 Z2227 43),(R u121 Z3150 121)⟩,⟨Z493,(R u96 Z1225 96),(R u43 Z2388 43),Z3439⟩,⟨(R u94 Z695 94),(R u96 (R u94 Z1538 94) 96),(R Z2588 u122 122),Z3665⟩,⟨Z876,(R u101 Z1892 101),(R (R Z2829 u39 39) u56 56),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4014 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,Z908,(R u36 Z2022 36),(R (R u120 Z2907 120) u128 128)⟩,⟨(R u1 Z392 1),Z1056,(R u101 Z2304 101),Z3257⟩,⟨Z569,(R u121 Z1277 121),Z2458,Z3509⟩,⟨(R u71 Z748 71),(R u96 Z1583 96),Z2651,Z3733⟩⟩,⟨⟨(R u36 Z157 36),(R Z938 u3 3),(R u121 Z2100 121),(R u121 Z2940 121)⟩,⟨Z451,(R u94 Z1122 94),Z2339,Z3327⟩,⟨(R Z597 u92 92),Z1349,(R Z2486 u128 128),Z3570⟩,⟨Z791,(R u36 Z1724 36),(R u101 Z2736 101),Z3782⟩⟩,⟨⟨Z264,Z970,(R Z2164 u122 122),(R u57 Z3112 57)⟩,⟨Z476,Z1182,Z2367,Z3390⟩,⟨Z657,Z1408,Z2548,Z3611⟩,⟨(R u65 Z849 65),(R u36 Z1822 36),Z2784,Z3830⟩⟩,⟨⟨(R u7 Z336 7),Z1006,(R u36 Z2234 36),(R (R Z3180 u30 30) u58 58)⟩,⟨Z499,Z1235,(R u43 Z2401 43),Z3447⟩,⟨Z700,(R u96 (R u94 Z1542 94) 96),(R Z2593 u122 122),Z3674⟩,⟨Z880,(R u37 Z1906 37),(R u120 Z2836 120),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z4047 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,Z912,(R u120 Z2051 120),(R (R u120 Z2911 120) u128 128)⟩,⟨(R u65 Z415 65),Z1076,(R u101 Z2313 101),(R (R Z3262 u123 123) u128 128)⟩,⟨Z573,(R Z1309 u30 30),Z2463,Z3524⟩,⟨Z758,(R u96 Z1588 96),Z2677,Z3757⟩⟩,⟨⟨(R u36 Z161 36),Z945,Z2135,(R u121 Z2944 121)⟩,⟨Z455,(R u7 Z1141 7),Z2344,Z3335⟩,⟨Z602,Z1365,(R u57 Z2493 57),Z3577⟩,⟨Z799,(R u36 Z1728 36),Z2753,Z3787⟩⟩,⟨⟨(R Z270 u5 5),Z988,(R Z2169 u122 122),(R u57 Z3124 57)⟩,⟨Z481,(R u96 Z1210 96),Z2372,Z3408⟩,⟨Z667,(R Z1470 u30 30),(R Z2565 u58 58),Z3641⟩,⟨Z864,(R u36 Z1834 36),(R u120 Z2793 120),Z3840⟩⟩,⟨⟨(R u7 Z343 7),(R Z1020 u92 92),Z2262,(R u94 Z3193 94)⟩,⟨(R u43 Z512 43),(R u57 Z1245 57),Z2418,Z3456⟩,⟨(R u7 Z716 7),Z1565,Z2618,Z3707⟩,⟨Z884,(R u37 Z1913 37),Z2843,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3889,(R u65 Z22 65),(R u65 Z22 65)⟩,Z899,(R u101 Z1936 101),(R u120 Z2889 120)⟩,⟨(R u71 Z366 71),Z1027,(R u37 Z2278 37),Z3221⟩,⟨Z531,(R u57 Z1254 57),Z2439,Z3469⟩,⟨Z728,Z1572,(R (R Z2641 u99 99) u123 123),Z3715⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4159 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,Z919,Z2064,(R u57 Z2924 57)⟩,⟨Z436,Z1092,Z2325,Z3318⟩,⟨Z583,(R (R Z1314 u30 30) u58 58),Z2472,Z3540⟩,⟨Z771,Z1598,(R u37 Z2703 37),Z3771⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),Z954,(R Z2143 u58 58),(R u57 (R u43 Z3013 43) 57)⟩,⟨Z460,Z1151,Z2351,Z3372⟩,⟨Z629,(R (R Z1390 u92 92) u123 123),(R u121 Z2516 121),Z3591⟩,⟨(R u96 Z804 96),Z1756,Z2771,Z3809⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z994,Z2223,(R u121 Z3142 121)⟩,⟨Z487,(R u120 Z1221 120),Z2382,Z3432⟩,⟨(R Z678 u30 30),(R u96 (R u94 Z1530 94) 96),Z2580,Z3660⟩,⟨Z871,(R u37 Z1876 37),Z2806,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3963,(R u1 Z36 1),(R u1 Z36 1)⟩,Z904,(R u101 Z1940 101),(R u120 Z2901 120)⟩,⟨Z386,Z1038,(R u37 Z2291 37),Z3234⟩,⟨Z546,(R u121 Z1271 121),Z2451,Z3500⟩,⟨(R u71 Z742 71),(R u96 Z1580 96),(R (R Z2646 u99 99) u123 123),Z3721⟩⟩,⟨⟨(R u36 Z154 36),Z926,(R u57 (R u43 Z2076 43) 57),(R u57 Z2928 57)⟩,⟨Z446,(R u94 Z1111 94),Z2333,Z3323⟩,⟨Z594,Z1341,(R Z2482 u128 128),Z3566⟩,⟨(R Z782 u32 32),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R u101 Z2729 101),Z3776⟩⟩,⟨⟨Z259,(R Z964 u67 67),Z2156,(R u57 Z3106 57)⟩,⟨Z470,(R u71 Z1174 71),Z2361,Z3385⟩,⟨(R Z649 u69 69),Z1396,(R u121 Z2529 121),Z3596⟩,⟨Z833,(R (R Z1761 u97 97) u100 100),(R u120 Z2780 120),Z3823⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z999,(R u43 (R u36 Z2228 36) 43),Z3158⟩,⟨Z494,(R u120 (R u96 Z1226 96) 120),(R u43 Z2389 43),Z3443⟩,⟨Z696,(R u96 (R u94 Z1539 94) 96),(R Z2589 u122 122),Z3666⟩,⟨Z877,(R u101 Z1901 101),(R (R Z2830 u39 39) u56 56),Z3876⟩⟩⟩,⟨⟨⟨⟨Z61,Z4017,Z61,Z61⟩,Z909,Z2026,(R u120 Z2908 120)⟩,⟨(R u1 Z396 1),Z1062,(R u101 Z2307 101),(R (R Z3258 u123 123) u128 128)⟩,⟨Z570,(R u121 Z1280 121),Z2460,Z3512⟩,⟨(R u71 Z749 71),(R u96 Z1584 96),(R u36 Z2657 36),Z3735⟩⟩,⟨⟨Z158,(R Z940 u3 3),(R u121 Z2109 121),(R u121 Z2941 121)⟩,⟨Z452,Z1125,Z2341,Z3328⟩,⟨(R Z598 u92 92),Z1358,(R Z2487 u128 128),Z3572⟩,⟨(R u96 Z794 96),(R u36 Z1725 36),(R u101 Z2738 101),Z3783⟩⟩,⟨⟨Z265,Z977,(R Z2166 u122 122),(R u57 Z3117 57)⟩,⟨Z477,Z1183,Z2368,Z3397⟩,⟨Z659,(R (R Z1417 u32 32) u60 60),Z2560,Z3613⟩,⟨(R u65 Z851 65),(R u36 Z1828 36),(R u120 Z2790 120),Z3833⟩⟩,⟨⟨(R u7 Z339 7),(R Z1017 u92 92),Z2236,(R (R Z3181 u30 30) u58 58)⟩,⟨(R u43 Z500 43),(R u57 Z1239 57),(R Z2406 u39 39),Z3449⟩,⟨(R u7 Z710 7),(R u94 Z1551 94),Z2594,Z3675⟩,⟨Z881,(R u37 Z1908 37),(R u120 Z2837 120),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R Z4062 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,Z913,Z2052,(R u57 Z2920 57)⟩,⟨(R u65 Z424 65),Z1077,(R u101 Z2316 101),Z3267⟩,⟨Z576,(R (R Z1310 u30 30) u58 58),Z2465,Z3530⟩,⟨Z759,(R u96 Z1589 96),(R u120 Z2680 120),Z3758⟩⟩,⟨⟨Z178,Z947,(R Z2138 u58 58),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z456,(R u7 Z1145 7),Z2345,Z3336⟩,⟨Z605,Z1367,(R u57 Z2497 57),Z3578⟩,⟨(R u96 Z800 96),Z1729,Z2758,Z3789⟩⟩,⟨⟨Z288,Z990,(R u43 Z2191 43),(R u121 Z3132 121)⟩,⟨Z482,(R u96 Z1213 96),Z2373,Z3410⟩,⟨(R Z673 u30 30),(R Z1472 u30 30),(R Z2566 u58 58),Z3652⟩,⟨Z865,(R u36 Z1839 36),(R u120 Z2795 120),Z3841⟩⟩,⟨⟨Z360,(R Z1021 u92 92),(R (R (R Z2270 u100 100) u107 107) u124 124),(R u94 Z3194 94)⟩,⟨(R Z514 u3 3),(R u57 Z1248 57),(R (R Z2430 u103 103) u107 107),Z3458⟩,⟨(R u7 Z720 7),Z1566,Z2619,Z3708⟩,⟨Z891,Z1931,Z2850,Z3884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446505 ok2446505)
