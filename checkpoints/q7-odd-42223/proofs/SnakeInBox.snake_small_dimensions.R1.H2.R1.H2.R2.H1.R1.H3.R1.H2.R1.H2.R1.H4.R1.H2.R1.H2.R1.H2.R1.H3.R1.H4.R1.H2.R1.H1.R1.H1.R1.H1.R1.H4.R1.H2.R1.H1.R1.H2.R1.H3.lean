import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2471332 : Store4 := (node (node (node (node (node (lf 1204357) (lf 119310502125765) (lf 1204357) (lf 1204357)) (node (lf 12819112095) (lf 140202833862871) (lf 12819112095) (lf 12819112095)) (node (lf 128654538793122) (lf 17248886993) (lf 128654538793122) (lf 128654538793122)) (node (lf 106115288719541) (lf 109961363914776) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 110512261243017) (lf 1728659) (lf 110512261243017) (lf 110512261243017)) (node (lf 106113677861009) (lf 15772442787) (lf 106113677861009) (lf 106113677861009)) (node (lf 35737416605737) (lf 1859763) (lf 35737416605737) (lf 35737416605737)) (node (lf 106115557073053) (lf 139649252048936) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 11879587985) (lf 9076798002144061571222) (lf 11879587985) (lf 11879587985)) (node (lf 99517145063557) (lf 8781695141208057757862) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953460881) (lf 16577781975) (lf 12953460881) (lf 12953460881)) (node (lf 140200686117023) (lf 126456051843126) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 119307817394327) (lf 123709622509721) (lf 119307817394327) (lf 119307817394327)) (node (lf 1035923583082487970) (lf 15638241481) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 101167217918116) (lf 17249067201) (lf 101167217918116) (lf 101167217918116)) (node (lf 9445602264933327044768) (lf 126458199326806) (lf 9445602264933327044768) (lf 9445602264933327044768)))) (node (node (node (lf 11074084997) (lf 1794253) (lf 11074084997) (lf 11074084997)) (node (lf 53330676293663) (lf 123710025179345) (lf 53330676293663) (lf 53330676293663)) (node (lf 846773498580074636) (lf 1153052362061512880) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 106115288719513) (lf 126454038577176) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 86321394720901) (lf 1769682) (lf 86321394720901) (lf 86321394720901)) (node (lf 11208532131) (lf 127558718603460) (lf 11208532131) (lf 11208532131)) (node (lf 106114751783085) (lf 1040503) (lf 106114751783085) (lf 106114751783085)) (node (lf 1564735) (lf 123156845821996) (lf 1564735) (lf 1564735))) (node (node (lf 1237015) (lf 1777753) (lf 1237015) (lf 1237015)) (node (lf 125906229502117) (lf 57731273498697) (lf 125906229502117) (lf 125906229502117)) (node (lf 450611) (lf 17114816731) (lf 450611) (lf 450611)) (node (lf 4362584112) (lf 125357211287616) (lf 4362584112) (lf 4362584112))) (node (node (lf 972878685320454294) (lf 14564270233) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 128104447402149) (lf 1049465172316979368) (lf 128104447402149) (lf 128104447402149)) (node (lf 34638307581975) (lf 3162383) (lf 34638307581975) (lf 34638307581975)) (node (lf 15369576645) (lf 126459138850916) (lf 15369576645) (lf 15369576645)))) (node (node (node (lf 1122313) (lf 1712209) (lf 1122313) (lf 1122313)) (node (lf 106113677910173) (lf 1153045214564909216) (lf 106113677910173) (lf 106113677910173)) (node (lf 7449600047) (lf 2056439) (lf 7449600047) (lf 7449600047)) (node (lf 101716973658265) (lf 117658213859356) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 1433745) (lf 1761367) (lf 1433745) (lf 1433745)) (node (lf 55528894341157) (lf 127558718357668) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953460911) (lf 8523800679) (lf 12953460911) (lf 12953460911)) (node (lf 35738356211759) (lf 1474612) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 100615985504407) (lf 5973401625) (lf 100615985504407) (lf 100615985504407)) (node (lf 1368103) (lf 7047258153) (lf 1368103) (lf 1368103)) (node (lf 12282388643) (lf 140203773386943) (lf 12282388643) (lf 12282388643)) (node (lf 141300197744829) (lf 1867876) (lf 141300197744829) (lf 141300197744829))) (node (node (lf 87421711769747) (lf 14967070875) (lf 87421711769747) (lf 87421711769747)) (node (lf 6789194545579406164104) (lf 201219084509230) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 105015642742935) (lf 3318163) (lf 105015642742935) (lf 105015642742935)) (lf 1026932878649892996))) (node (node (node (lf 92919001325701) (lf 15101206729) (lf 92919001325701) (lf 92919001325701)) (node (lf 88521223381137) (lf 15772459235) (lf 88521223381137) (lf 88521223381137)) (node (lf 16040452263) (lf 2056419) (lf 16040452263) (lf 16040452263)) (node (lf 4161159210) (lf 1376296) (lf 4161159210) (lf 4161159210))) (node (node (lf 9731940489) (lf 119311441649815) (lf 9731940489) (lf 9731940489)) (node (lf 99517413499043) (lf 64878166204454) (lf 99517413499043) (lf 99517413499043)) (node (lf 11879686289) (lf 7986798647) (lf 11879686289) (lf 11879686289)) (node (lf 106115691372719) (lf 1490998) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 118209782210711) (lf 15101272279) (lf 118209782210711) (lf 118209782210711)) (node (lf 100616656707747) (lf 128108608659625) (lf 100616656707747) (lf 100616656707747)) (node (lf 3557179412) (lf 9445881521099197104318) (lf 3557179412) (lf 3557179412)) (node (lf 7121298999747529801888) (lf 123158724870216) (lf 7121298999747529801888) (lf 7121298999747529801888))) (node (node (lf 103364831715468) (lf 794653) (lf 103364831715468) (lf 103364831715468)) (node (lf 8560118009301034123400) (lf 16040911023) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 9076653869361651925142) (lf 94568200896536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15436792007)))) (node (node (node (node (lf 1335443) (lf 8560262142083443769540) (lf 1335443) (lf 1335443)) (node (lf 12819095707) (lf 140202833862815) (lf 12819095707) (lf 12819095707)) (node (lf 1417261) (lf 140753462165680) (lf 1417261) (lf 1417261)) (node (lf 101717107974313) (lf 117657945423896) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 756688309946753156) (lf 14698602707) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 123708011454617) (lf 7047258149) (lf 123708011454617) (lf 123708011454617)) (node (lf 35737416605713) (lf 1728691) (lf 35737416605713) (lf 35737416605713)) (node (lf 103915996946589) (lf 1409068) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 7674638256168252833928) (lf 9076770979996205891734) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 125906229469349) (lf 9076843046387410583718) (lf 125906229469349) (lf 125906229469349)) (node (lf 1466419) (lf 16577781943) (lf 1466419) (lf 1466419)) (node (lf 140200551833775) (lf 139650191573046) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 119307280507017) (lf 119311441666201) (lf 119307280507017) (lf 119307280507017)) (node (lf 1384489) (lf 15638241449) (lf 1384489) (lf 1384489)) (node (lf 103366241173668) (lf 141304358772929) (lf 103366241173668) (lf 103366241173668)) (node (lf 9445602263833815416992) (lf 139652339056726) (lf 9445602263833815416992) (lf 9445602263833815416992)))) (node (node (node (lf 13221568645) (lf 1925325) (lf 13221568645) (lf 13221568645)) (node (lf 35736342732825) (lf 123710025113761) (lf 35736342732825) (lf 35736342732825)) (node (lf 3288719403) (lf 140753059315888) (lf 3288719403) (lf 3288719403)) (node (lf 101717107875993) (lf 139648178307096) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 95117487743109) (lf 14497235140) (lf 95117487743109) (lf 95117487743109)) (node (lf 1351717) (lf 127558718603428) (lf 1351717) (lf 1351717)) (node (lf 11879702701) (lf 974951) (lf 11879702701) (lf 11879702701)) (node (lf 4362592311) (lf 126455380754476) (lf 4362592311) (lf 4362592311))) (node (node (lf 47832447000599) (lf 6510288983) (lf 47832447000599) (lf 47832447000599)) (node (lf 125905692565637) (lf 7047274569) (lf 125905692565637) (lf 125905692565637)) (node (lf 12282405043) (lf 2089087) (lf 12282405043) (lf 12282405043)) (node (lf 4362584096) (lf 1638472) (lf 4362584096) (lf 4362584096))) (node (node (lf 972878684850667656) (lf 1008925627905540248) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 97318121824393) (lf 1126030764498763946) (lf 97318121824393) (lf 97318121824393)) (node (lf 531458844581576742) (lf 3293455) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 13490495621) (lf 139653278580836) (lf 13490495621) (lf 13490495621)))) (node (node (node (lf 40134926016521) (lf 53331750363153) (lf 40134926016521) (lf 40134926016521)) (node (lf 123705863954589) (lf 1153045214564843680) (lf 123705863954589) (lf 123705863954589)) (node (lf 11879702695) (lf 2023651) (lf 11879702695) (lf 11879702695)) (node (lf 106115288604825) (lf 126454307012636) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 11678236816) (lf 64877494992983) (lf 11678236816) (lf 11678236816)) (node (lf 95119098552483) (lf 1892455) (lf 95119098552483) (lf 95119098552483)) (node (lf 11879686313) (lf 8523800663) (lf 11879686313) (lf 11879686313)) (node (lf 35738356211743) (lf 109963242962996) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 118209782161559) (lf 6510288969) (lf 118209782161559) (lf 118209782161559)) (node (lf 56628003282983) (lf 7047028777) (lf 56628003282983) (lf 56628003282983)) (node (lf 12282388627) (lf 9445881521099734106334) (lf 12282388627) (lf 12282388627)) (node (lf 141300197744817) (lf 1884262) (lf 141300197744817) (lf 141300197744817))) (node (node (lf 120407060603027) (lf 14698569883) (lf 120407060603027) (lf 120407060603027)) (node (lf 8560118009301034123428) (lf 16040943847) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 135802505322647) (lf 3309935) (lf 135802505322647) (lf 135802505322647)) (lf 127008023060679))) (node (node (node (lf 110511187370117) (lf 15101206673) (lf 110511187370117) (lf 110511187370117)) (node (lf 106113677893777) (lf 15369789603) (lf 106113677893777) (lf 106113677893777)) (node (lf 8781505959783715651750) (lf 2056403) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 4161159194) (lf 109962437656616) (lf 4161159194) (lf 4161159194))) (node (node (lf 10805715081) (lf 122609976533143) (lf 10805715081) (lf 10805715081)) (node (lf 125906229436579) (lf 531485236149411878) (lf 125906229436579) (lf 125906229436579)) (node (lf 106114751733905) (lf 17114783975) (lf 106114751733905) (lf 106114751733905)) (node (lf 106115691372703) (lf 109963377180726) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 963857191877664914) (lf 14564384969) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 100617059377319) (lf 15638257865) (lf 100617059377319) (lf 100617059377319)) (node (lf 3557064724) (lf 9445881518900173848766) (lf 3557064724) (lf 3557064724)) (node (lf 9445602264933595545776) (lf 125357748158536) (lf 9445602264933595545776) (lf 9445602264933595545776))) (node (node (lf 2214846491) (lf 1826911) (lf 2214846491) (lf 2214846491)) (node (lf 8560118009301034107016) (lf 17114718383) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 9076626847213796245654) (lf 98966247473176) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 57180510879817)))) (node (node (node (node (lf 10872832132) (lf 8560262138234951729288) (lf 10872832132) (lf 10872832132)) (node (lf 14966841503) (lf 140202699612375) (lf 14966841503) (lf 14966841503)) (node (lf 3288703019) (lf 130857454665904) (lf 3288703019) (lf 3288703019)) (node (lf 101717107974297) (lf 123155503644696) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 900803498022609028) (lf 14430134419) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 123708011454609) (lf 6980149284) (lf 123708011454609) (lf 123708011454609)) (node (lf 35737416572945) (lf 1126035161941164210) (lf 35737416572945) (lf 35737416572945)) (node (lf 105565801250972) (lf 109962706092076) (lf 105565801250972) (lf 105565801250972))) (node (node (lf 945853788618670227) (lf 9076798002144061472918) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 125905424130181) (lf 9076870068535266164902) (lf 125905424130181) (lf 125905424130181)) (node (lf 3691421747) (lf 16577650871) (lf 3691421747) (lf 3691421747)) (node (lf 140200551833759) (lf 1572928) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 119309428072601) (lf 15101272265) (lf 119309428072601) (lf 119309428072601)) (node (lf 468400752277372964) (lf 128108474212521) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 103366442524836) (lf 17248821441) (lf 103366442524836) (lf 103366442524836)) (node (lf 125907840344261) (lf 125359358771296) (lf 125907840344261) (lf 125907840344261)))) (node (node (node (lf 13221601413) (lf 15705260236) (lf 13221601413) (lf 13221601413)) (node (lf 53330676293657) (lf 123709622460577) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228243495) (lf 974899) (lf 4228243495) (lf 4228243495)) (node (lf 106115288703145) (lf 1277980) (lf 106115288703145) (lf 106115288703145))) (node (node (lf 112711552966797) (lf 1720516) (lf 112711552966797) (lf 112711552966797)) (node (lf 29140078370853) (lf 1044961022799544484) (lf 29140078370853) (lf 29140078370853)) (node (lf 106114751783081) (lf 974935) (lf 106114751783081) (lf 106114751783081)) (node (lf 4362592287) (lf 139649520484396) (lf 4362592287) (lf 4362592287))) (node (node (lf 100615582834835) (lf 5973401673) (lf 100615582834835) (lf 100615582834835)) (node (lf 125906229436549) (lf 7047274537) (lf 125906229436549) (lf 125906229436549)) (node (lf 12148170915) (lf 69826908110910) (lf 12148170915) (lf 12148170915)) (node (lf 4362469408) (lf 1753174) (lf 4362469408) (lf 4362469408))) (node (node (lf 7969822190145161576584) (lf 14967070931) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 128104984289445) (lf 827437) (lf 128104984289445) (lf 128104984289445)) (node (lf 531458844581576726) (lf 3309863) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 15369609413) (lf 139653412798566) (lf 15369609413) (lf 15369609413)))) (node (node (node (lf 40134926082057) (lf 15101206733) (lf 40134926082057) (lf 40134926082057)) (node (lf 106113677910169) (lf 1153045214162190496) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819243183) (lf 2023635) (lf 12819243183) (lf 12819243183)) (node (lf 833265998702641304) (lf 98967321215016) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 5435957257) (lf 64877092331542) (lf 5435957257) (lf 5435957257)) (node (lf 99517145063587) (lf 64878568865895) (lf 99517145063587) (lf 99517145063587)) (node (lf 106114751766673) (lf 8523800631) (lf 106114751766673) (lf 106114751766673)) (node (lf 69823350956087) (lf 117659824472116) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 100615985488019) (lf 6510288921) (lf 100615985488019) (lf 100615985488019)) (node (lf 56628540153895) (lf 15638257893) (lf 56628540153895) (lf 56628540153895)) (node (lf 1482805) (lf 9445881521099734106302) (lf 1482805) (lf 1482805)) (node (lf 106115557171361) (lf 2080894) (lf 106115557171361) (lf 106115557171361))) (node (node (lf 119857371906203) (lf 16846119067) (lf 119857371906203) (lf 119857371906203)) (node (lf 8560081976655523119240) (lf 17114718443) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7010591510958326464662) (lf 3187075) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14362935495))) (node (node (node (lf 110512261111941) (lf 1761491) (lf 110512261111941) (lf 110512261111941)) (node (lf 123705863938193) (lf 15772475619) (lf 123705863938193) (lf 123705863938193)) (node (lf 1450033) (lf 2056371) (lf 1450033) (lf 1450033)) (node (lf 106115557138605) (lf 117659019165736) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 11879456905) (lf 9076798002144061571270) (lf 11879456905) (lf 11879456905)) (node (lf 99517413531813) (lf 9076870068535266394310) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953460905) (lf 17114783959) (lf 12953460905) (lf 12953460905)) (node (lf 140200686117047) (lf 117659958689846) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 1253401) (lf 14564384921) (lf 1253401) (lf 1253401)) (node (lf 127005875314855) (lf 15638257833) (lf 127005875314855) (lf 127005875314855)) (node (lf 846777897163571364) (lf 9408965512754617893054) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9445602264933595545760) (lf 126457259802696) (lf 9445602264933595545760) (lf 9445602264933595545760))) (node (node (lf 6375596055) (lf 69825498701911) (lf 6375596055) (lf 6375596055)) (node (lf 1400875) (lf 140203773485287) (lf 1400875) (lf 1400875)) (node (lf 9076653869361651826838) (lf 100065759117336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 57180510822408)))) (node (node (node (node (lf 9463472261) (lf 8560262142083443753096) (lf 9463472261) (lf 9463472261)) (node (lf 1318945) (lf 1843297) (lf 1318945) (lf 1318945)) (node (lf 792728653582860428) (lf 140753461969072) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 106115288719529) (lf 125354526933016) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 900812294115631236) (lf 14497235140) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 7084274890716363292816) (lf 128108474179749) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 11215841098488869093392) (lf 2023543) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103915929829532) (lf 117659287601196) (lf 103915929829532) (lf 103915929829532))) (node (node (lf 29139004497941) (lf 9076798001593970114710) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517413499013) (lf 7047274597) (lf 99517413499013) (lf 99517413499013)) (node (lf 434227) (lf 17114816747) (lf 434227) (lf 434227)) (node (lf 1581121) (lf 117660629778496) (lf 1581121) (lf 1581121))) (node (node (lf 828750302635278472) (lf 15101272217) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 92919941079177) (lf 15638012073) (lf 92919941079177) (lf 92919941079177)) (node (lf 1499191) (lf 3293449) (lf 1499191) (lf 1499191)) (node (lf 112713432342661) (lf 126458870415456) (lf 112713432342661) (lf 112713432342661)))) (node (node (node (lf 13221798021) (lf 13758931085) (lf 13221798021) (lf 13221798021)) (node (lf 53330676293649) (lf 1153045214564909264) (lf 53330676293649) (lf 53330676293649)) (node (lf 7449468967) (lf 966706) (lf 7449468967) (lf 7449468967)) (node (lf 106115288703129) (lf 109961632350236) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 148437157003280) (lf 1769668) (lf 148437157003280) (lf 148437157003280)) (node (lf 55528894308389) (lf 125909249589412) (lf 55528894308389) (lf 55528894308389)) (node (lf 11879702697) (lf 974903) (lf 11879702697) (lf 11879702697)) (node (lf 8523358271) (lf 100067638165556) (lf 8523358271) (lf 8523358271))) (node (node (lf 118207768879251) (lf 48934106505241) (lf 118207768879251) (lf 118207768879251)) (node (lf 6641602578041397330052) (lf 7047258185) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12148170899) (lf 69826907979838) (lf 12148170899) (lf 12148170899)) (node (lf 106115691421873) (lf 1835104) (lf 106115691421873) (lf 106115691421873))) (node (node (lf 972878685320454280) (lf 16846151899) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 128104447385737) (lf 1957999) (lf 128104447385737) (lf 128104447385737)) (node (lf 100617327796375) (lf 3178801) (lf 100617327796375) (lf 100617327796375)) (lf 15369543813))) (node (node (node (lf 1188972293469110281) (lf 14027432081) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 123708011454623) (lf 15504023779) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819226791) (lf 2023603) (lf 12819226791) (lf 12819226791)) (node (lf 864792845495894168) (lf 100066832859176) (lf 864792845495894168) (lf 864792845495894168))) (node (node (lf 3288604689) (lf 531476438982516758) (lf 3288604689) (lf 3288604689)) (node (lf 125905424130211) (lf 531485236149411878) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953460909) (lf 7986798679) (lf 12953460909) (lf 12953460909)) (node (lf 8523341879) (lf 105565330604086) (lf 8523341879) (lf 8523341879))) (node (node (lf 118209782145171) (lf 5973286937) (lf 118209782145171) (lf 118209782145171)) (node (lf 1324087980348211239) (lf 128108608659657) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 3557179428) (lf 9445881521099733975230) (lf 3557179428) (lf 3557179428)) (node (lf 141300197728433) (lf 117661166649416) (lf 141300197728433) (lf 141300197728433))) (node (node (lf 1286173) (lf 1126021967331868826) (lf 1286173) (lf 1286173)) (node (lf 8560118005452542083208) (lf 17114718439) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 9076653869361651925158) (lf 92369177608216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15436677319))) (node (node (node (lf 92919001391241) (lf 1794259) (lf 92919001391241) (lf 92919001391241)) (node (lf 123708011454621) (lf 15504007331) (lf 123708011454621) (lf 123708011454621)) (node (lf 35737416622125) (lf 1859795) (lf 35737416622125) (lf 35737416622125)) (node (lf 106115557138589) (lf 126455112319016) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 14026940553) (lf 8191327264458147414166) (lf 14026940553) (lf 14026940553)) (node (lf 95119098552453) (lf 9076870068535266394278) (lf 95119098552453) (lf 95119098552453)) (node (lf 11879653521) (lf 17114783927) (lf 11879653521) (lf 11879653521)) (node (lf 140200686117039) (lf 125356540198966) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 88520954929289) (lf 123709622509769) (lf 88520954929289) (lf 88520954929289)) (node (lf 127005875298467) (lf 128108608430249) (lf 127005875298467) (lf 127005875298467)) (node (lf 103366442524850) (lf 17249067233) (lf 103366442524850) (lf 103366442524850)) (node (lf 9445602264933595480224) (lf 125358687682646) (lf 9445602264933595480224) (lf 9445602264933595480224))) (node (node (lf 10805829783) (lf 140202833862875) (lf 10805829783) (lf 10805829783)) (node (lf 129204227498147) (lf 1144045712696983726) (lf 129204227498147) (lf 129204227498147)) (node (lf 9076653868811560468630) (lf 1245208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 468422745127460872)))))
set_option maxRecDepth 65536 in
private def p2471332 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e21f7c1e9044d 0x121f8c2dd01ba 0xdba05ac0b50182 0xbc093836906ea) (w 0x86c09f83088183 0xda60a38156824f 0x4fc07d803f0615 0x55a1b7c0c305c6)) (q (w 0x3241554375815e 0x2c6058815687e7 0xe3a056c0ad02ad 0x8a21c7c3a50342) (w 0x87411e43f58442 0x94612883d687ef 0xc221ebc21d0485 0x9a403543f9827a))) (q (q (w 0xff6110804487f7 0x8a21ffc31f0455 0x4b40194401843e 0x4b406d80f88807) (w 0x101e0dc8174880b 0x454040c0810065 0x3640a88174822b 0xc5e18b817c8813)) (q (w 0x101e06d84070372 0x102e06c815102f5 0x90a206c1e90559 0x3da207c1f30682) (w 0x2e40b1441181ba 0x105614b82a88827 0x3ea20bc0db0065 0x8a220cc0f90152)))) (q (q (q (w 0x30c0b0441b843a 0x107e14d82aa883b 0x5b2210c1e90551 0xc220b6c335036e) (w 0x92097c2fb025e 0x3d40c580070072 0xd40fd400781e6 0x4c4019403583fa)) (q (w 0x7ac10241418282 0xa64154401b8036 0xbcc14e82bc8847 0x3140f782ac884b) (w 0x7a416b82ac884f 0x64c0f04429852e 0x2b2215c0a10276 0x96c11340ad828e))) (q (q (w 0x10be06c8176885b 0xfb202fc05f01e1 0x14c0bc43ed8656 0x10ce04581ca8863) (w 0x5ea1e1c32f0785 0xb54155443580ae 0x10e60648162886f 0x10ee061818d02b9)) (q (w 0x73221ec0dd02ed 0x4a4019443f8242 0xc440bb4129826a 0x584191822a826b) (w 0x5d407381608883 0x5e408b80808887 0x84c0ff408182f6 0x87412d8228822f))))) (q (q (q (q (w 0x566023815883ff 0x101a109c18d02c9 0xbdc15e4407830e 0xd62222c2970676) (w 0x10a188c35b0622 0x7140194043803e 0x4ec20143598386 0x6ec0dc803286b7)) (q (w 0xfb619483ec8807 0x111e0d482ef0699 0x5e40bb8051082d 0x112600582ac882f) (w 0xc22225c14506e9 0xef216dc2db05ee 0xf0a184c32d065e 0xc5412243bd8652))) (q (q (w 0x2bc1c3423f847e 0x7c037424586ee 0x113613d834e8787 0x4ae09c812b0065) (w 0x5e212fc25f051d 0x10408a444f80ae 0x6f41b081e0822b 0x10160c3840488a3)) (q (w 0x6a0b6c14902d9 0x62c20b401b84d2 0xbe1b5802e882f 0xba1b3c37106cd) (w 0xc4c162402f86e2 0xc8c11642c18582 0x9041a081f686d7 0x94c1c0423f847e)))) (q (q (q (w 0x95c1ec437184aa 0xe0a1b8c371070a 0xe0212bc24d04ae 0x8a2128c25704a2) (w 0xbf415e42578636 0x4840e442fd8676 0xe160d784328637 0x7960f282d70551)) (q (w 0x65a229c1bb0281 0x11560b181650296 0x115e0a5818102bd 0x116618781490771) (w 0x7320d7c1af0635 0x114c0ee445b811a 0xc92229c18103c6 0x53c00242238446))) (q (q (w 0x117e00a81fc88bb 0xd0c14f80df057d 0x116e090845a88c3 0x6b40e5807b0335) (w 0x66e14b83f280f7 0x6b602b8225081d 0xfce09b819d03c5 0x103e0f483ff0559)) (q (w 0x4e609c8217060d 0x85e0a881530009 0x118e1a2805307ad 0x11960a5818502f5) (w 0x6ce0d980890395 0x8aa233c1ef0009 0xc8c114446984d2 0x12413d823e88d7)))))) (q (q (q (q (q (w 0x11b614b82c2847f 0x11040a7814d08cd 0x2c035444182c2 0x87411344678456) (w 0x11e023815a844f 0x23e092808f0399 0xcec1a9808506a9 0x7cc231408585ee)) (q (w 0x56e16a8444824b 0xafa048c0910065 0x2421a9c2f3053a 0xb540cd40918136) (w 0x62c028806c8137 0x66e0c5841080db 0x14c1a2825d07ad 0xfee02683fa87af))) (q (q (w 0x100c019805102f9 0x4ee0c9813b025a 0x5f61a4833d0445 0xd0416f81f30589) (w 0x5d618b81748447 0x314162c0b70009 0x10460a98434862f 0x10d6079803d01ed)) (q (w 0x5ea222c1510009 0x3ea231c15101be 0xbec1aa446f8042 0x7cc1024471837e) (w 0x115e0cf845688e7 0x10ba23ac31f0459 0x2fc07d442f82a2 0x3cc00480f888ef)))) (q (q (q (w 0x11e60a7816081f3 0x88405a832302c1 0xb2616482b8816b 0x15e1128057048d) (w 0x3de21a802501ed 0x91e01880250809 0x4b4123800901e5 0x11b2123c40501b6)) (q (w 0x10d606e834305b2 0x9a189c3130555 0xa7417e40278076 0x15e1a28056853b) (w 0x79217ec3450821 0xa5c21b41e5852e 0x10de1b084708823 0x91a0acc14702b1))) (q (q (w 0xcdc11a4247830e 0x64c00f806688db 0x7a413483fe88e3 0xaa223ec42108f7) (w 0x6240bc447f87fe 0xbe01783728903 0xdaa1b9c14d08b9 0xc7421b445d83de)) (q (w 0x120e0558368886f 0x8a009c013022d 0x60c0ae4023807a 0x45e05e8212807b) (w 0x57a0aec3450861 0x5ea109c14b030a 0x6140b04431809a 0x88400244858296))))) (q (q (q (q (w 0x122605d80cd090f 0xfba245c1ab0391 0x9bc192448d84b6 0xc5c21380f684df) (w 0x11ca07bc2d9052e 0x108200ec01d03ce 0x87424641e7852e 0x108617b82be862f)) (q (w 0xf52239c1a90395 0x964114448d8652 0x7d40ad448f843a 0x79e16b81e68923) (w 0x79c1f0821d0859 0xb5e196832b03d2 0x54c00281ef0459 0x117a1ddc3bb02a2))) (q (q (w 0x7b4106442d85a6 0x5f41a3822d03db 0xc9c21683bb064a 0x124410e8255065e) (w 0xf720bec2d7052e 0xcac16b817d085a 0x2ac208417d84aa 0x5f4246425582ae)) (q (w 0x2bc1e8417d879e 0x5f416bc30d02ae 0x956186825482fb 0x8a0bec17d0731) (w 0x8e21482db0012 0x80c011822703f1 0x7a410c82e1040e 0x56c1f0402384ca)))) (q (q (q (w 0xdd41ef415b83ea 0xd7c186802305b7 0xa0412f4023865a 0x8e1af82190046) (w 0xcac186815b05b5 0x174011848f065a 0xa3a011c17d091a 0xbdc18883590436)) (q (w 0xcac1cf825906be 0xe74140832f072e 0x5f4246832d0046 0xf9c13c83928047) (w 0x97e186837482fb 0x7bc115437587d2 0xb4405782a48727 0xf76239817e8777))) (q (q (w 0x8b2156c1ed0559 0x7d418f82290402 0xb7417b82c1057e 0x8c193830901ba) (w 0x741064201891a 0xa74142829f000a 0x7cc16f823d0586 0x37410e825b035a)) (q (w 0x8a411c83dc803b 0x6b610e8327011a 0x2ac07a801103f9 0xbb41d4813302ae) (w 0x6b41ec83e5059e 0xb041b88321052e 0xc9c06e801d057e 0xb74100805d061a))))))) (q (q (q (q (q (q (w 0xee424682f70046 0x7619583d3065e 0x6b616c82970841 0x85a00ec01d0789) (w 0x85a07cc0dd01f2 0x2ac078836b0016 0x5dc02c835b02ae 0x3740de818702ea)) (q (w 0xee4011830d064e 0xcbc100801d091a 0xcac19683e08017 0xb8c123809080b3) (w 0x5f418b813d08a2 0x61c02c848d00ba 0x8c00e832f0782 0xeaa048c00b0656))) (q (q (w 0x4f40ed81a10162 0x2441f4817d06c2 0xcbc1e081bd030e 0xc3400e800b0656) (w 0xf8a005c48d0046 0x2c12c832d0836 0x76194832d07c6 0x214093812f0065)) (q (w 0xafc18c835f0432 0x21617b82df064e 0x7d416e82f70581 0x2c24780850123) (w 0x7600e802301ba 0x74005848f0611 0xd7c10c828e803b 0xc9c12c83f703ee)))) (q (q (q (w 0x2c1f680590502 0x454033400b803a 0x3740ba817b01f2 0xca00ec0190316) (w 0xd6420b402380a2 0x2c606f82c2810b 0x45605080950065 0x32e0f780cb055d)) (q (w 0x5ea093c0dd0275 0xfaa097c2fd088a 0x5f6194825504be 0x37416e801d025d) (w 0xe8200ec0530316 0xef4193801d02fa 0xcb41f1800b0716 0xc340ab401d8652))) (q (q (w 0x79c0ad412f848a 0x56e00e832d0656 0x56a0bec21103f5 0xb6a0f9c2d70836) (w 0x56e196830d02b6 0x974071800b025d 0x4be0ad81f304aa 0x66a0adc25d0835)) (q (w 0x66e01082df0906 0x14c12e84670009 0x740cd809083e7 0xe7406e800b0706) (w 0x5a048c32d025e 0xe6200bc1fd006a 0xc9c0d6412f825e 0x8ec0bf419b803a))))) (q (q (q (q (w 0x1c083417f86ba 0x4fc0ab81010156 0x5fc1ac83790386 0xafc18c832105da) (w 0xd4c11182c108c2 0x66c1c382f705ba 0x74005830d064e 0x1e09780dd0122)) (q (w 0x5ec191815103e5 0x1c029818b05fa 0x4bc06e8091064e 0x2c0ad837c800f) (w 0x1e19780070612 0x8741eb83ef03ed 0x2c1c4805904ba 0xcac19780070782))) (q (q (w 0x1c195839f06ea 0x7dc010806a803b 0x62c029825d07ae 0xe2419783c1003a) (w 0xcac00380590016 0x2e14f80b0800f 0x8ca00ec34308c5 0x2461e6805984fa)) (q (w 0x2c606680bb0009 0x26600f809900cd 0x11f2097c3150451 0xec040413f85c2) (w 0x14c01dc06b00d2 0x9e41c84081868a 0x7a4170820282af 0x7a4172820482f7)))) (q (q (q (w 0x121c114417f8042 0x6b605582a48337 0x58a006c00d03e1 0xb3415d4201818e) (w 0x8fc1a740d581aa 0x81616382b48407 0x582111c145061d 0x122411542398642)) (q (w 0xaaa11dc1e90852 0xbbc182423d8532 0x43608682b6847f 0x9160a5818302bd) (w 0x10f2123c0bb083d 0x1c402242558686 0x83c006407180aa 0x45e0ce8116801b))) (q (q (w 0x11c2005c3430015 0x96c092420f8142 0x96e19b82c8824b 0x49a038c15300e1) (w 0x8740f941278686 0x97e199822283e7 0x352042c33f0109 0x60c12a40d58672)) (q (w 0xa760668160851f 0x2c007c00f0009 0xa5c16a84110552 0xaae172840e853f) (w 0x5b2083c00d020d 0x2f40cb42038406 0xf20cbc16302be 0xaa201ec14b017a)))))) (q (q (q (q (q (w 0x7a415842a983da 0xaee0a9844e856f 0x47e0d8811f0391 0x5da017c02f05e1) (w 0x3ea0d8c14b0302 0x302160c0c305c6 0x1ec0e4810b020a 0x2c4214407b8332)) (q (w 0xf7c17683a68183 0x42e17683d0820b 0xc2a161c1ab0635 0x60c20e42c985c6) (w 0x11d415742cf8296 0xb6e0a6800485af 0x80a16fc14d0825 0xcb41da41b7836e))) (q (q (w 0x109c1624203800e 0xaba155c2ab05ca 0x3360f780cd0472 0x13e112804f0485) (w 0x3e616e80f904a9 0x51e0038147061d 0x9740c5805300d5 0x52c0b042398042)) (q (w 0x6ec1ad42438302 0x21212ac1e303ba 0xcfc2158115086e 0x61c09e836108a2) (w 0x5fe134817e810b 0x18608a8061080d 0xaba0b6c04b02d9 0xb22162c0c90532)))) (q (q (q (w 0xb541e942c9827a 0xbc61f883d285ab 0xbfa0fbc2b303ed 0xacc0fc42ff8566) (w 0xa5e14b83d283f3 0xf4a17bc2f707a5 0xafc1e942bd857a 0x38615980e0857f)) (q (w 0xba2182c34307a5 0xb641e942b38566 0xb7616e83d285b3 0xf4a174c34107a5) (w 0x3741e9430d8676 0xbce17983d281bb 0xf4a17cc2f907a5 0x11841e940df81be))) (q (q (w 0x7960f283d28633 0xf4a18fc41107a5 0x3dc1e9409b8136 0x79e0f383d281ef) (w 0xf4a005c00b07a5 0x49c1e94327882a 0x7600e83d2824f 0xf4a092c12507a5)) (q (w 0x10d41e9423b8476 0xa3e14783d2865b 0xf4a14fc29f07a5 0x3041e94333884a) (w 0x3e607c83d28183 0xba610e82e90649 0x44c03f80410065 0x111c0bb404183ba))))) (q (q (q (q (w 0x5d203fc0df0632 0x74c1ad811380a2 0x62422841d38326 0x2160de80848633) (w 0x100a19cc40303c1 0xf5a07cc0f9003e 0x10a11cc23903ee 0x106408a8039007e)) (q (w 0x10bc09d81b90806 0xaaa01cc19301b2 0x974040403f84d2 0x6140a5829c8277) (w 0x5fc11381f88373 0xc74240417f83d2 0x100c2218066844f 0x614203820f022a))) (q (q (w 0x9a411d420f8296 0x28605083c2853b 0x582155c149061d 0x10c219dc14b0306) (w 0xb9c237434182a6 0x34407e811a8687 0x3f60a4816b0332 0x101a07cc0f905e1)) (q (w 0x17e08a80db00be 0x46e0a5819d02bd 0x46a023c0af008d 0x93411940af8302) (w 0x5ae13283ce8237 0xf3a04fc09f079d 0x99c1e7419986c6 0x99e1b283ce84cb)))) (q (q (q (w 0xf3a04ec09d079d 0x8541e7434f86be 0xa0614083ce842b 0xf3a13fc27f079d) (w 0x8641e742838506 0xa2e14583ce8433 0xf3a10dc21b079d 0xa241e7428d851a)) (q (w 0x98613083ce8513 0xf3a12cc259079d 0x25c1e740a38146 0x24e04983ce812f) (w 0xf3a052c0a5079d 0xa441e74295852a 0xa4e14983ce8523 0x952135c28704d5))) (q (q (w 0x64c0504255830e 0x5fe134817e8143 0x17a07cc19301f1 0x824154405f8326) (w 0x46e19b811a8413 0xc2a119c3310465 0x5ac11d42878432 0xaa605180688477)) (q (w 0x3ca1a9c0c308f1 0x10ec14780dd039e 0x3ce0a582d90186 0x9ce13982750649) (w 0x100a136c26d04dd 0xbf40fa426f814a 0x33a13ac32d01ba 0xa52001c0010006)))))))) (q (q (q (q (q (q (q (w 0x2a4070428f842a 0xd66026846481c3 0xab21aec21f07dd 0xb9c14342ad847a) (w 0x72c01b807a850f 0x86c18340378916 0x86c146833886bf 0xd66182835886c7)) (q (w 0xd9604b80a50065 0x9521b8c12b060d 0x8ca1bac403014a 0xad2119c24d04fa) (w 0x6441a9427d8596 0x264038803286a7 0x9941144071809a 0xde617683ac8133))) (q (q (w 0x81e1738219040d 0x8f21c3c26707e5 0x99c1b143898186 0xe2e172840c86c7) (w 0x76a1bac26706e9 0x61c09e837504ce 0x99c05181e086eb 0x4b609681148723)) (q (w 0xe7e0c9813d03b1 0xce215bc2e5056d 0x62c078805f003e 0x3e609380f885cb) (w 0x54c0a880190009 0x2540288066824f 0x256093818b06b6 0x3c402f816f00cd)))) (q (q (q (w 0x2560c58127012a 0x3ec00f8313082d 0x75c04a818b05c6 0x82c080412783a2) (w 0x69c11681f1020e 0x64002818b00e2 0x75c030820f00ce 0x5e418a8409080e)) (q (w 0x49c0e8818b012a 0x96c11983ea8203 0x5be17683a4820f 0x55c08381a787b6) (w 0x10c00280290056 0xe4401983190602 0x3ec06880db01b2 0x134028806301e2))) (q (q (w 0x3e403081270202 0x62c0e8815d03ae 0x19a014c269012a 0x100c00f80f102e2) (w 0x1840c5813d073e 0x105c09780298052 0x74c078801f0806 0x1a2015c0950316)) (q (w 0x4540c580a10046 0x8e014802b01b6 0x17a014c24d08d9 0x10ac019402b825a) (w 0x44a021c05102e2 0x62c172835b039e 0x17e011802b04aa 0x17c06d80230085))))) (q (q (q (q (w 0x7c07583388087 0x17c01580230316 0x62c015804300ce 0x7c20181748047) (w 0x7e011818b01ce 0x62c203811500cd 0xf6c05f816e8057 0x2cc0b740438046)) (q (w 0x62c1a08043000a 0x10e1ed802301d2 0x7641768279071d 0x8a40b9806104ca) (w 0xf6c02183150056 0x10e01180ed0316 0x10a02fc04d0055 0x10a030c023016e))) (q (q (w 0x17c0308005018a 0x99403740438046 0x8cc08240618146 0x31405f81f707ae) (w 0xfaa033c0f90046 0x2fc033806f86f2 0x18401180c5010a 0x3e2033c0430316)) (q (w 0x1860c580610466 0x1405980b70209 0xf5c021802300c2 0x19c02f80f903ee) (w 0x2dc042806e8087 0x10c00280230166 0x10e173805f00ce 0x1b4002835b0831)))) (q (q (q (w 0x4540c582690036 0x8e40fc805f080a 0x17c002401b81f2 0xd6c0dd811280bf) (w 0x8c0c580a90832 0x41401481a680c3 0x31405f802b0092 0x3e411c801b00be)) (q (w 0x6e02180610046 0x12014c21b0529 0x6c00f804d0012 0x18c114402b8046) (w 0xac0778039062a 0x6e00d801f0046 0x1d200fc01908ed 0x11402b808304e2))) (q (q (w 0x62c029822500e2 0x6412e806a8047 0x8a00cc0530316 0x36c06e826303ee) (w 0x54c17e82bb0102 0x14c2058019000a 0x661e6818b068a 0x5d40bc80e10609)) (q (w 0x6140a5803a8047 0xe609983428057 0xc2a01dc2590835 0xd940f040438436) (w 0x994154404584ce 0x15e14d838a8093 0xad415c810f01ad 0xda405582d680bf)))))) (q (q (q (q (q (w 0x18e1b2829280c3 0x502033c21b0525 0x1040ed406d812e 0x77403681da8083) (w 0x924114406d84ce 0x2c40b1406f843a 0x1d616882a480e3 0x15a040c16b06b9)) (q (w 0x9c0354057816e 0x9640db402780d2 0x5c1b3836c80d3 0x444086401780be) (w 0x1a610e806880bf 0x3da035c1370745 0x106a041c27501ba 0xcac102408584c2))) (q (q (w 0x28616283a2812b 0xe8a03dc12300f5 0x4e41d140a98192 0x5240d580368163) (w 0x63c1c383a2806f 0xcbc15540b38146 0x2fe0ce83a2816f 0xe8a064c1a30745)) (q (w 0x2f41d140d78342 0x36609983a2817b 0xe8a063c0c70745 0x40c0d240b98172) (w 0x39e08483a281bb 0x33a016c02d0745 0x3fc1d140cf8206 0x3ae09583a281d3)))) (q (q (q (w 0xe8a076c1290745 0x45c1d140ef8872 0x3de10083a281e3 0xe8a01ec03d0745) (w 0xb7c1d140f9832e 0x26e04d83a281f7 0xe8a001c1030005 0x32c1d140af815e)) (q (w 0x3fe1b883a28197 0xe8a01cc0390745 0x2e4007401f803e 0x40e06384868203) (w 0x4160a780c70009 0x40e07d810302c5 0x2e606380b9090d 0x31e1b581030459))) (q (q (w 0xbaa083c2e30479 0x792074c2a101d2 0xc5c211820d03f2 0xb840f4817b0102) (w 0xc2a084c16b0432 0x2ac03a410d842a 0x2e605c822a80eb 0xcea01bc0e3006d)) (q (w 0x27c1c6410f817a 0x2a40648454813f 0x46407a4111871a 0xfc110846881eb) (w 0x35c1c6403f83d2 0x6ac03d848a81af 0x134013407b8292 0x1c19a83ae804f))))) (q (q (q (q (w 0xc8400484488227 0x45617c83028013 0x1be02e806f04a1 0x2e2034c32f00d1) (w 0x63c22040b98202 0x115c1c6410184ca 0x114c137806c822f 0x10a036c18104ce)) (q (w 0xe32021c403039e 0x87c04c407980f2 0x8a423581028133 0x40e19181028233) (w 0xf52091c31d0269 0x1c18741278502 0x4ae1a783d48253 0x7e06c82dd003d))) (q (q (w 0xb5414c82f3057d 0x4ce1058208825b 0x52c0d8804102f1 0x9fc1ea40418302) (w 0xcb411881f4826b 0x11ec01f41378032 0x3ce0c380f2807f 0x1c209cc2e30711)) (q (w 0xcdc13e40718646 0x20e09b80828293 0x9a021c1d10085 0x54403f40018002) (w 0x1fe19f83d4804f 0xf520a8c33d07a9 0xd241ea4157868e 0x5be18683d482bb)))) (q (q (q (w 0xf520b8c36107a9 0xbdc1ea417386a2 0x5e617a83d482eb 0xf520bdc2fb07a9) (w 0xa141ea4185837a 0x6760e283d4832f 0xf520d0c1c307a9 0x7041ea41a3837e)) (q (w 0x6660cc83d4834b 0xf520d3c28307a9 0xd541ea41b18622 0x6ee1ab83d4836f) (w 0xe320dec34b05fd 0xb41c6407380e6 0x67e0cf838c805b 0xe3204ec09d0719))) (q (q (w 0x3241c640938126 0x29e03b80a68193 0x5d203bc07701b9 0x5240ba40dd8566) (w 0x37418541bf85de 0x3760b58289060e 0x4520e0c24f03f9 0x55c10641158262)) (q (w 0x6140dd41c382ba 0x99c1fc41c580fe 0xca0e7c2e70432 0x8a20e8c1a50346) (w 0xb0c1e440b5816a 0x3403c41d3877e 0x766064811883af 0x76e0c2819903c1))))))) (q (q (q (q (q (q (w 0xefa0f2c1470761 0x71c17681d300f6 0x53c002845d0296 0x39a0e9c1e5029a) (w 0x7ac006845501b2 0x3c02e800508ba 0x53c0a681c706d6 0x1162073c1e503a6)) (q (w 0x32413c82590612 0xc8c114814b01ce 0x5d2073c1e503a6 0x49c0d882ef012a) (w 0x1fc0db40958256 0x12c11b414d830a 0xa52025c3af06f6 0x12c051826502fa))) (q (q (w 0x934101827b029a 0x5360d88127076a 0x55c1068215060d 0x69c0a08135029a) (w 0x864183414d8362 0x69c0a0814d0766 0x1fc020414d8362 0x8540314041830a)) (q (w 0x53e0ba830280c7 0x75a016c02d00f1 0x31e0ec80c702d6 0x35617780d502e9) (w 0x77c0bec28b060d 0x7740d280ec838f 0x6640a741d383c6 0xe420a7c13d05ba)))) (q (q (q (w 0x49c02d41d78312 0x5dc0918153038a 0x25c1b280db080e 0x6640c3801b00fe) (w 0x5ec07f405b830a 0x24c04e8033012f 0x32408c80c7051a 0xf4417681e50256)) (q (w 0x69c07580dc8127 0x1de03b8212813b 0xf44063c3bb0761 0x121402680b881b7) (w 0xae03f802b00ee 0x1de1dc832f08b1 0x24c06d82650056 0x37610d80fe8057))) (q (q (w 0x3ae0d0819d0066 0xdfc21981ab0771 0xa3c05880a68247 0x6c40e181a7013a) (w 0x2760158093036e 0x27417782b502e9 0x22c03f81cb0352 0x24c168812306fe)) (q (w 0x29e1e2802b07a2 0xcac0ba80eb0139 0xac091807f014e 0xf441768093078a) (w 0x592015c3990256 0x2f40c880938192 0x29e06480f8813b 0x2c60a2832f061d))))) (q (q (q (q (w 0xde1e280370055 0x5a05ac1910169 0x3ae16383cb049a 0xf605380c90079) (w 0xcec1dc40f98762 0xac17681e5017a 0x712015c03707a2 0x3b40d38051044e)) (q (w 0x2fc020403783b6 0x2f6132825680a3 0x6940e880d501b9 0x3540a641238332) (w 0xb44091844b0332 0x742091c3d10056 0xa605181990052 0x4be0bc812f036d))) (q (q (w 0xa3c09a820d02ae 0xa4148802b0332 0x48c1bb80a304ca 0x74a014c02b0332) (w 0x2fc0cc80a3031e 0x69406e81d08247 0x376035819903be 0x68c0a9c1c70361)) (q (w 0x35403580dd06ca 0x2fc09183770332 0xa6085802b0052 0x3560c283bb075d) (w 0xeec1d7806b03ad 0xac1e8812301aa 0x27c06b81de81ab 0x1441dd837a813f)))) (q (q (q (w 0xdf41e8802b0332 0xda06ac02901aa 0x1fc0c281890146 0x3540cc839706ee) (w 0xa608580290056 0xa4410c812704a1 0x3fa01bc249052a 0xa4c06ac21b02e6)) (q (w 0x6940e880a50436 0x65206ec02b0332 0x2fe0f081df017e 0x25e1b2828b012d) (w 0x6640d380ed017e 0x1ac05f412380ba 0x48c0d8817b06ca 0x174015819901ba))) (q (q (w 0x6640c2814c81bb 0xecc0b5828e8247 0x48c0bc81bf041a 0x4d416883bb076a) (w 0x49e0cc8051024e 0x69c0768047013d 0xa406e8199030a 0x48a023c3d10056)) (q (w 0x49c1b2804702f6 0x37402883d105a2 0x11e01581990052 0x6c4106817b00c5) (w 0x7140ab815d030a 0x11c015819901ba 0x3540e840478052 0x25a031c1a70332)))))) (q (q (q (q (q (w 0xe5204bc1a70332 0x2fc02880d582b2 0x664031809f012e 0x146015806b00ba) (w 0x6640e880a500cd 0x60406a40638056 0x5ec1b28045017e 0x14403181b1013e)) (q (w 0xac0cc804700d6 0xf44176802900ba 0x11e0bd81ce8053 0x6941ad819906bd) (w 0xac014817303a2 0x66401b405180c6 0x66414a40378326 0x6fc1c040638436))) (q (q (w 0x6fc1da40678706 0x19e03381590766 0x86c03180ff02d6 0x64c0c681990066) (w 0x8da019c1a70056 0xe0407e825b02d2 0xed2031c38306fa 0x11c03181590096)) (q (w 0x27c13d803302f6 0x4f40c681930332 0xac0a7832b07a2 0x6c414380668067) (w 0x27c0c9818d0066 0x254015813d0332 0xce01583d1006e 0xd940ea817b02a5)))) (q (q (q (w 0xac09e81990066 0xf44014805105da 0x5ec0be81b08067 0x4f4019804503c2) (w 0x144014802b0332 0x16c09e81da8067 0xa40158033030e 0x7c2015c2790053)) (q (w 0x57c07b8065005a 0x4641348103045a 0x194049402d8192 0x340168079020a) (w 0x40c08c822d04d2 0xbb4006c0c901f6 0xa413c802d87a2 0xce1cc837f01b6))) (q (q (w 0x79406481ad02c5 0x39c1e882d105da 0xe640158033078a 0xce20c800e8057) (w 0xb9c1a183fb045e 0xbc201bc2690042 0x7f400b818b0022 0xec400380b10772)) (q (w 0x27412980d901c6 0xda003c37f04f2 0x2c41e583b90316 0x9e406c809d0762) (w 0xda2003c37f000e 0x9e404e83b10546 0xa41e8800706fe 0x9e407c40078056))))) (q (q (q (q (w 0x39c0a3805d0056 0xbb41e280070052 0x51c1d7400787a2 0x67c02083b88023) (w 0x7940038171016e 0xf1a003c02904f2 0x35a014c16d00d2 0x88a015c37502b2)) (q (w 0xee201bc0070652 0xdfc08580370056 0x42c07883b08057 0x1134148402b8056) (w 0x6a4059811304ca 0x1c06c80a303c2 0x99c0c9810b0036 0x43c1d8402b8056))) (q (q (w 0xeda01bc10b028e 0x1061c280298052 0xf2014c029000d 0x79401480e70082) (w 0xac1bf810b006e 0xca41554029800e 0xd3201ec007076e 0xca400881b5047e)) (q (w 0xe140ec4011800e 0x42c06c803d0022 0x5ac10c800706fe 0xac014803705ce) (w 0xca407583d08023 0x640b3805d000e 0x7c005819a8053 0x9940fa802905ba)))) (q (q (q (w 0x64118818b0216 0xcc103400b8022 0xb9c010803907f6 0x42c06c818b0016) (w 0xf32005c01104ca 0x1c1d883b904be 0x4413280b5010a 0x122005c3990016)) (q (w 0xeec0054011809a 0xca422c401f87a2 0xec2014c0070043 0x7c0858029015e) (w 0xdfc1c283c4803f 0x1162015c01f000e 0x42c1fa80b9090a 0xf4406380070652))) (q (q (w 0xaa019c00b0056 0x1152015c03304ca 0xac08580c9035a 0x2c1e882d101c6) (w 0x7e0a383b1003e 0xac00f800d018d 0x2e005810b07a2 0x42c01480af03c9)) (q (w 0x115403a8398801b 0xec406480a7048a 0x42c1bf814701ce 0x3600683c507a2) (w 0x92c048401f805a 0xee40c580190276 0x4a41cc8143028a 0x3400f83b10776))))))))) (q (q (q (q (q (q (w 0x2c00383d10652 0x1c13c800a800f 0x400e81f2800f 0x62412e812500a6) (w 0x26c00340018036 0x3608880068017 0xc940fa82210181 0x4cc0e182bd05d2)) (q (w 0x5bc14b82d502ea 0x79c0034019800e 0xd4c16d8160803b 0xb6421381910186) (w 0x1a00fc007052e 0x9cc1064029853a 0x85c199804d07fa 0x79c0fa80cb053e))) (q (q (w 0xc1414b82d50266 0x1540a0402b800e 0x10c022800f0046 0x9c18f8115064e) (w 0x1c13382d5060a 0x3cc194827900da 0x1c0a58181022e 0x8e0f48006801f)) (q (w 0x1a013c0c3000d 0xac4003402d85c6 0xde15780068067 0x1a01cc1ef000d) (w 0xb84003403d854e 0x10e05d80068083 0x1a023c0c5000d 0x7b400340498626)))) (q (q (q (w 0x1361c980068097 0x1a028c13f000d 0xdbc0034055848e 0x18e160800680b7) (w 0x1a032c2cf000d 0xa7c0034067819a 0x1ae18f800680d3 0x1a036c2d5000d)) (q (w 0x6e40034075852e 0x21622e800680f3 0x1a049c23b000d 0xadc003409582fe) (w 0x26e09c8006812f 0x1a04ec2ad000d 0x18400340818102 0x15e02b800680c3))) (q (q (w 0x1a038c071000d 0x28400340838106 0x2860548006813f 0x1a051c0ef000d) (w 0xfc00340a588fe 0x29e0838006807f 0x1a054c2c9000d 0x4b400340af826e)) (q (w 0x2600480068163 0x1a059c109000d 0x40400340b58266 0x660a58018800f) (w 0xe6205bc1830731 0xf12041c0b70106 0x20e1bf808308b6 0x9da01bc04b006d))))) (q (q (q (q (w 0x141358073032e 0x1ce243815d0802 0xf2c037842d0731 0xec2049c093004e) (w 0x24a007c077001e 0x3c00e806b0106 0xdfc03b83b10016 0x1bc216400b828e)) (q (w 0x640f2400f8796 0x2e005801980ee 0x10c13c80110009 0xec408b80790486) (w 0xaa008c00b0312 0x1be010800b0002 0x7d4035800300d1 0x400d801d0007))) (q (q (w 0x4403781550016 0x28424240018042 0x2c0ad802a8023 0x3441ac401b8042) (w 0x2ac021800501ca 0x4841e5848505a6 0xa400f839900f2 0x7e00583b1078a)) (q (w 0xa6005803f015d 0x554005825d0005 0x37c058402b8052 0x9b404e820d019e) (w 0x874120804d042e 0xa4182800b00a6 0xc0368075016a 0xa40aa801d0056)))) (q (q (q (w 0x84000801b003e 0x11c24340018032 0x15c0118097045a 0x8c03083b08007) (w 0x8b411080708017 0x9e40058023033e 0x8c02080a48017 0x2e00580b28033)) (q (w 0x3d40de401b8796 0x401c80a7004a 0x3e007837e803b 0x2a200fc0ad0761) (w 0x860cc81d10436 0x16c181801d0065 0x7940c680270016 0x66a00ec02d027a))) (q (q (w 0x1c13280670086 0x582003c1e5031e 0x11401880250012 0xb409e80630042) (w 0x7940058027031a 0x79408b80768013 0x19403b400b84f2 0x2c133402183ca)) (q (w 0xa6005803a804b 0x416580150381 0xe6401483cd06fe 0x56012801b003a) (w 0x8b41b1803d0615 0x90c00581810452 0x121c098807703ca 0x664121804301c2)))))) (q (q (q (q (q (w 0x1fc0c281770016 0x79403b81810296 0x604033401b8002 0x2400d81e500ee) (w 0x1a004c0150016 0xf14003c0090016 0xcc403284588013 0x116c1cc400b8002)) (q (w 0x2413c800b001a 0x1e003837f03ca 0xe62005c00b03c9 0x2cc005800d801e) (w 0x1cc0254007800e 0x1c02a80330072 0x27c1ff80368017 0x284011808102d6))) (q (q (w 0x28c073837e801f 0x560f280090192 0x2a001c0030731 0x794013802d0136) (w 0x5421f80030732 0x9e41bf8009011a 0x4d402481ba8007 0x26c08681c3041a)) (q (w 0x38c03d80088017 0x79400a80650772 0x5600180b3001a 0x794050833b08b1) (w 0x3c00680010656 0x2a006c00303ca 0x4740f28027005a 0x4ac21981a9039a)))) (q (q (q (w 0x54004808b000e 0x22c21f83990006 0xdfc0048015001a 0x242003c05d0007) (w 0x4001833102b6 0x5e40ab80e88017 0x100411580050096 0x87412e804d009e)) (q (w 0xc02881f702a2 0x1441e540058002 0x8fc0a4400d8006 0xb406c81fb0422) (w 0x341cc80010596 0x3e0058005079a 0x47c15a8035005d 0x4165832b0366))) (q (q (w 0x1441e582cb002e 0xc00380010656 0x1e004800f0016 0xc12980950795) (w 0x7fc1ce400f8002 0x92c129800f0736 0x141e64007800e 0x1f401740058016)) (q (w 0xae411a811b01a6 0x140098059056a 0x1c006832b059a 0x16003801f0002) (w 0x92400c82530795 0x2141b94005800a 0xba005c0c90146 0x22415a805f035e))))) (q (q (w 0x2c18d843f011e 0x9e4000832b059a 0x1600280070012 0x1162003c0210731) (w 0xc0f2832b0022 0x240d780018002 0x4bc106400b800e 0x264132812b051e)) (w 0x6a40438005017a 0x48421f81c90006 0x240058001000e 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2471332 : (runProg 5 (evenMask 217) (s2471332,get4 s2471332 0) p2471332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h30 h33 h56 h58 h60 h62 h64 h74 h93 h106 h120 h122 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u33 Z3911 33)
  have u67 := (R u33 Z3913 33)
  have u29 := (R (R u33 Z4051 33) u93 93)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u61 := (R u62 (R u57 (R u29 Z3112 29) 57) 62)
  have u54 := (R (R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64) u190 190)
  have u46 := (R (R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64) u190 190)
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u110 := (R u46 Z2329 46)
  have u118 := (R u54 Z2753 54)
  have good : Claims4 f s2471332 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1846,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z739 71),Z2414,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1075 u69 69) u93 93),(R u120 Z2902 120),(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨Z1421,Z3948,Z1421,Z1421⟩⟩,⟨⟨Z187,(R u121 (R u106 Z2100 106) 121),Z187,Z187⟩,⟨Z801,(R u121 Z2532 121),Z801,Z801⟩,⟨Z1193,(R u121 Z2943 121),Z1193,Z1193⟩,⟨Z1540,Z3998,Z1540,Z1540⟩⟩,⟨⟨(R u71 Z368 71),Z2219,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z904,Z2643,Z904,Z904⟩,⟨(R u120 Z1228 120),(R u121 Z3039 121),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1589,Z4045,Z1589,Z1589⟩⟩,⟨⟨Z579,Z2256,Z579,Z579⟩,⟨(R Z966 u67 67),(R u120 Z2685 120),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R (R Z1338 u74 74) u122 122),(R u120 Z3299 120),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z1657,Z4142,Z1657,Z1657⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z1891 101),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z768,Z2466,Z768,Z768⟩,⟨(R Z1128 u118 118),(R u120 Z2910 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1426,Z3955,Z1426,Z1426⟩⟩,⟨⟨Z284,(R (R (R u106 (R Z2166 u74 74) 106) u110 110) u122 122),Z284,Z284⟩,⟨(R u65 Z840 65),(R (R Z2588 u118 118) u122 122),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1210,(R u60 (R u57 Z3000 57) 60),Z1210,Z1210⟩,⟨Z1553,Z4010,Z1553,Z1553⟩⟩,⟨⟨Z493,Z2223,Z493,Z493⟩,⟨Z908,Z2650,Z908,Z908⟩,⟨(R u57 (R u29 Z1248 29) 57),(R u121 Z3143 121),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z4073,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R Z595 u74 74),(R u106 Z2264 106),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1000,(R Z2697 u124 124),Z1000,Z1000⟩,⟨Z1358,Z3382,Z1358,Z1358⟩,⟨(R u106 Z1752 106),Z4153,(R u106 Z1752 106),(R u106 Z1752 106)⟩⟩⟩,⟨⟨⟨Z141,Z2011,Z141,Z141⟩,⟨Z787,(R Z2484 u110 110),Z787,Z787⟩,⟨(R u7 Z1149 7),(R u121 Z2935 121),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1434,Z3972,Z1434,Z1434⟩⟩,⟨⟨(R u71 Z321 71),Z2170,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z882,(R (R Z2593 u118 118) u122 122),Z882,Z882⟩,⟨(R u120 Z1217 120),(R u57 Z3010 57),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1558,(R u33 Z4020 33),Z1558,Z1558⟩⟩,⟨⟨Z525,(R u60 Z2233 60),Z525,Z525⟩,⟨Z917,(R u60 Z2662 60),Z917,Z917⟩,⟨(R u121 Z1276 121),Z3257,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1636,(R u33 Z4091 33),Z1636,Z1636⟩⟩,⟨⟨Z626,(R u101 Z2317 101),Z626,Z626⟩,⟨Z1017,(R (R (R Z2830 u39 39) u53 53) u56 56),Z1017,Z1017⟩,⟨Z1384,Z3756,Z1384,Z1384⟩,(R Z1761 u97 97)⟩⟩,⟨⟨⟨Z181,(R u120 Z2054 120),Z181,Z181⟩,⟨Z795,(R u121 Z2519 121),Z795,Z795⟩,⟨(R u71 Z1174 71),(R u121 Z2939 121),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R (R u29 Z1469 29) u30 30) u61 61) u157 157),(R u33 Z3985 33),(R (R (R (R u29 Z1469 29) u30 30) u61 61) u157 157),(R (R (R (R u29 Z1469 29) u30 30) u61 61) u157 157)⟩⟩,⟨⟨(R u71 Z361 71),Z2205,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z895,(R (R (R Z2618 u35 35) u49 49) u179 179),Z895,Z895⟩,⟨(R u120 Z1224 120),(R u57 Z3014 57),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1584,(R u33 Z4036 33),Z1584,Z1584⟩⟩,⟨⟨Z538,(R u106 Z2250 106),Z538,Z538⟩,⟨Z945,Z2677,Z945,Z945⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z3261,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1653,Z4107,Z1653,Z1653⟩⟩,⟨⟨(R (R Z704 u74 74) u110 110),(R u62 (R u46 Z2345 46) 62),(R (R Z704 u74 74) u110 110),(R (R Z704 u74 74) u110 110)⟩,⟨Z1021,(R u120 Z2839 120),Z1021,Z1021⟩,⟨Z1390,Z3941,Z1390,Z1390⟩,(R (R (R Z1817 u67 67) u97 97) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1865,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z745 71),Z2418,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1076,(R u120 (R Z2907 u118 118) 120),Z1076,Z1076⟩,⟨Z1422,Z3952,Z1422,Z1422⟩⟩,⟨⟨(R Z188 u67 67),(R u121 Z2102 121),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z803,(R u54 Z2554 54),Z803,Z803⟩,⟨Z1196,(R u121 Z2944 121),Z1196,Z1196⟩,⟨Z1543,(R u33 Z4003 33),Z1543,Z1543⟩⟩,⟨⟨Z386,Z2220,Z386,Z386⟩,⟨Z905,Z2644,Z905,Z905⟩,⟨Z1235,(R u121 Z3040 121),Z1235,Z1235⟩,⟨Z1597,Z4049,Z1597,Z1597⟩⟩,⟨⟨Z581,Z2258,Z581,Z581⟩,⟨Z970,(R u120 Z2686 120),Z970,Z970⟩,⟨(R (R Z1339 u74 74) u122 122),Z3300,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨Z1658,Z4146,Z1658,Z1658⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1892 101),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z770,Z2470,Z770,Z770⟩,⟨(R u7 Z1132 7),(R u120 (R Z2911 u118 118) 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1428,Z3959,Z1428,Z1428⟩⟩,⟨⟨Z285,(R (R u106 (R Z2167 u74 74) 106) u122 122),Z285,Z285⟩,⟨Z864,(R (R Z2589 u118 118) u122 122),Z864,Z864⟩,⟨(R u120 Z1212 120),(R u60 (R u57 Z3001 57) 60),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u29 Z1554 29),Z4012,(R u29 Z1554 29),(R u29 Z1554 29)⟩⟩,⟨⟨Z503,(R u60 Z2229 60),Z503,Z503⟩,⟨Z909,(R u60 Z2655 60),Z909,Z909⟩,⟨(R u121 Z1265 121),Z3211,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u33 Z4079 33),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R Z596 u74 74),(R Z2274 u124 124),(R Z596 u74 74),(R Z596 u74 74)⟩,⟨Z1002,(R Z2748 u118 118),Z1002,Z1002⟩,⟨(R (R Z1363 u28 28) u155 155),Z3388,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u106 Z1753 106),Z4157,(R u106 Z1753 106),(R u106 Z1753 106)⟩⟩⟩,⟨⟨⟨Z160,Z2029,Z160,Z160⟩,⟨Z788,(R Z2485 u110 110),Z788,Z788⟩,⟨(R u71 Z1161 71),(R u121 Z2936 121),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1437,Z3975,Z1437,Z1437⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R Z2191 u35 35) u41 41) u171 171),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z891,Z2594,Z891,Z891⟩,⟨(R u120 Z1221 120),(R u57 Z3011 57),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1559,Z4022,Z1559,Z1559⟩⟩,⟨⟨Z529,(R u60 Z2240 60),Z529,Z529⟩,⟨Z924,(R u60 Z2667 60),Z924,Z924⟩,⟨(R u121 Z1277 121),Z3258,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1641,(R u33 Z4093 33),Z1641,Z1641⟩⟩,⟨⟨Z632,(R u101 Z2320 101),Z632,Z632⟩,⟨Z1018,(R u120 Z2833 120),Z1018,Z1018⟩,⟨Z1386,Z3824,Z1386,Z1386⟩,Z1799⟩⟩,⟨⟨⟨Z182,(R u120 Z2057 120),Z182,Z182⟩,⟨Z798,(R u121 Z2523 121),Z798,Z798⟩,⟨Z1177,(R u121 Z2940 121),Z1177,Z1177⟩,⟨(R (R (R (R u29 Z1470 29) u30 30) u61 61) u157 157),Z3987,(R (R (R (R u29 Z1470 29) u30 30) u61 61) u157 157),(R (R (R (R u29 Z1470 29) u30 30) u61 61) u157 157)⟩⟩,⟨⟨(R u71 Z365 71),Z2214,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z899,(R (R Z2619 u35 35) u179 179),Z899,Z899⟩,⟨Z1225,(R u121 Z3036 121),Z1225,Z1225⟩,⟨Z1585,Z4038,Z1585,Z1585⟩⟩,⟨⟨(R Z541 u67 67),(R u106 Z2251 106),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z948,(R u120 Z2679 120),Z948,Z948⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z3262,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1654,Z4108,Z1654,Z1654⟩⟩,⟨⟨(R u7 Z707 7),Z2382,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1022,(R u120 Z2841 120),Z1022,Z1022⟩,⟨Z1391,Z3942,Z1391,Z1391⟩,(R (R (R Z1839 u34 34) u35 35) u164 164)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1868,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u71 Z751 71),Z2420,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u54 Z1080 54),(R u120 (R Z2908 u118 118) 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1423,Z3953,Z1423,Z1423⟩⟩,⟨⟨(R Z189 u67 67),(R u121 Z2106 121),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z804,(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),Z804,Z804⟩,⟨Z1199,(R (R u121 Z2945 121) u122 122),Z1199,Z1199⟩,⟨(R (R Z1550 u93 93) u126 126),Z4005,(R (R Z1550 u93 93) u126 126),(R (R Z1550 u93 93) u126 126)⟩⟩,⟨⟨(R Z436 u74 74),Z2221,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z906,Z2645,Z906,Z906⟩,⟨(R u57 Z1239 57),(R u121 Z3041 121),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1598,(R u33 Z4065 33),Z1598,Z1598⟩⟩,⟨⟨Z591,(R u106 Z2260 106),Z591,Z591⟩,⟨(R (R Z992 u28 28) u148 148),Z2689,(R (R Z992 u28 28) u148 148),(R (R Z992 u28 28) u148 148)⟩,⟨(R (R Z1340 u74 74) u122 122),(R u120 Z3310 120),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨Z1750,Z4147,Z1750,Z1750⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z777,Z2479,Z777,Z777⟩,⟨(R u7 Z1146 7),(R u57 Z2922 57),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1431,(R u33 Z3966 33),Z1431,Z1431⟩⟩,⟨⟨Z293,(R (R (R u106 (R Z2168 u74 74) 106) u110 110) u122 122),Z293,Z293⟩,⟨Z875,(R Z2591 u122 122),Z875,Z875⟩,⟨Z1213,(R u60 (R u57 Z3002 57) 60),Z1213,Z1213⟩,⟨(R u29 Z1556 29),Z4016,(R u29 Z1556 29),(R u29 Z1556 29)⟩⟩,⟨⟨Z522,(R u60 Z2231 60),Z522,Z522⟩,⟨Z910,(R u60 Z2656 60),Z910,Z910⟩,⟨(R u121 Z1270 121),(R (R (R Z3233 u61 61) u64 64) u191 191),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u33 Z4087 33),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨Z597,(R u101 Z2313 101),Z597,Z597⟩,⟨Z1009,(R u62 (R u54 Z2771 54) 62),Z1009,Z1009⟩,⟨(R (R Z1364 u28 28) u155 155),Z3505,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u106 Z1755 106),Z4161,(R u106 Z1755 106),(R u106 Z1755 106)⟩⟩⟩,⟨⟨⟨Z161,(R u120 Z2051 120),Z161,Z161⟩,⟨Z790,(R Z2487 u110 110),Z790,Z790⟩,⟨(R u71 Z1163 71),(R u121 Z2937 121),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1444 u124 124),Z3981,(R Z1444 u124 124),(R Z1444 u124 124)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z2194 u35 35) u41 41) u171 171),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z892,(R (R (R Z2615 u35 35) u49 49) u179 179),Z892,Z892⟩,⟨Z1222,(R u57 Z3012 57),Z1222,Z1222⟩,⟨Z1560,Z4026,Z1560,Z1560⟩⟩,⟨⟨Z531,(R u60 Z2242 60),Z531,Z531⟩,⟨Z926,(R u120 Z2674 120),Z926,Z926⟩,⟨Z1288,Z3259,Z1288,Z1288⟩,⟨Z1644,(R u33 Z4101 33),Z1644,Z1644⟩⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R u101 Z2322 101),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨Z1019,(R u120 Z2834 120),Z1019,Z1019⟩,⟨Z1388,Z3866,Z1388,Z1388⟩,(R (R (R Z1813 u67 67) u97 97) u103 103)⟩⟩,⟨⟨⟨Z183,(R u121 (R u106 Z2093 106) 121),Z183,Z183⟩,⟨Z799,(R u121 Z2525 121),Z799,Z799⟩,⟨Z1182,(R u121 Z2941 121),Z1182,Z1182⟩,⟨Z1537,Z3991,Z1537,Z1537⟩⟩,⟨⟨(R u71 Z366 71),Z2217,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z901,Z2641,Z901,Z901⟩,⟨(R u120 Z1226 120),(R u121 Z3037 121),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1586,Z4042,Z1586,Z1586⟩⟩,⟨⟨Z546,(R u106 Z2253 106),Z546,Z546⟩,⟨Z952,(R u120 Z2680 120),Z952,Z952⟩,⟨(R Z1336 u122 122),Z3263,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z1655,Z4109,Z1655,Z1655⟩⟩,⟨⟨(R u7 Z723 7),Z2388,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1023,Z2843,Z1023,Z1023⟩,⟨Z1392,Z3943,Z1392,Z1392⟩,(R (R (R Z1842 u34 34) u35 35) u164 164)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z1870,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z758,Z2435,Z758,Z758⟩,⟨(R Z1125 u118 118),(R u120 (R Z2909 u118 118) 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1425,Z3954,Z1425,Z1425⟩⟩,⟨⟨(R Z190 u67 67),(R (R (R u106 Z2164 106) u110 110) u122 122),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z805,Z2583,Z805,Z805⟩,⟨(R Z1205 u56 56),Z2999,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z1551 u93 93) u126 126),Z4009,(R (R Z1551 u93 93) u126 126),(R (R Z1551 u93 93) u126 126)⟩⟩,⟨⟨Z452,Z2222,Z452,Z452⟩,⟨Z907,(R u60 Z2649 60),Z907,Z907⟩,⟨(R u57 (R u29 Z1242 29) 57),(R u121 Z3142 121),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z1606,Z4071,Z1606,Z1606⟩⟩,⟨⟨(R Z593 u74 74),(R u106 Z2262 106),(R Z593 u74 74),(R Z593 u74 74)⟩,⟨Z999,(R u120 Z2692 120),Z999,Z999⟩,⟨Z1341,Z3357,Z1341,Z1341⟩,⟨Z1751,Z4148,Z1751,Z1751⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 Z1938 101),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z778,(R Z2482 u110 110),Z778,Z778⟩,⟨(R u7 Z1148 7),(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u61 61) u185 185),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1432,Z3968,Z1432,Z1432⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R (R u106 (R Z2169 u74 74) 106) u110 110) u122 122),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z879,(R (R Z2592 u118 118) u122 122),Z879,Z879⟩,⟨(R u120 Z1215 120),(R u60 (R u57 Z3003 57) 60),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u29 Z1557 29),Z4017,(R u29 Z1557 29),(R u29 Z1557 29)⟩⟩,⟨⟨Z523,Z2232,Z523,Z523⟩,⟨Z911,(R u60 Z2661 60),Z911,Z911⟩,⟨(R u121 Z1271 121),(R (R (R Z3234 u61 61) u64 64) u191 191),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1634,(R u33 Z4089 33),Z1634,Z1634⟩⟩,⟨⟨(R Z598 u74 74),(R u101 Z2316 101),(R Z598 u74 74),(R Z598 u74 74)⟩,⟨Z1012,Z2806,Z1012,Z1012⟩,⟨Z1381,Z3545,Z1381,Z1381⟩,(R u106 Z1758 106)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(R u120 Z2053 120),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z794,(R u121 Z2516 121),Z794,Z794⟩,⟨(R u71 Z1172 71),(R u121 Z2938 121),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1445 u124 124),Z3982,(R Z1445 u124 124),(R Z1445 u124 124)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z2195 u35 35) u171 171),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z894,(R (R Z2616 u49 49) u179 179),Z894,Z894⟩,⟨(R u120 Z1223 120),(R u57 Z3013 57),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u29 Z1566 29),Z4035,(R u29 Z1566 29),(R u29 Z1566 29)⟩⟩,⟨⟨Z535,(R u60 Z2243 60),Z535,Z535⟩,⟨(R (R Z938 u3 3) u17 17),Z2676,(R (R Z938 u3 3) u17 17),(R (R Z938 u3 3) u17 17)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z3260,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1647,Z4106,Z1647,Z1647⟩⟩,⟨⟨Z652,(R Z2325 u110 110),Z652,Z652⟩,⟨Z1020,(R u120 Z2837 120),Z1020,Z1020⟩,⟨Z1389,Z3940,Z1389,Z1389⟩,(R (R (R Z1814 u67 67) u97 97) u103 103)⟩⟩,⟨⟨⟨Z184,(R u121 (R u106 Z2096 106) 121),Z184,Z184⟩,⟨Z800,(R u121 Z2529 121),Z800,Z800⟩,⟨Z1184,(R u121 Z2942 121),Z1184,Z1184⟩,⟨Z1538,Z3994,Z1538,Z1538⟩⟩,⟨⟨(R u71 Z367 71),Z2218,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z902,Z2642,Z902,Z902⟩,⟨(R u120 Z1227 120),(R u121 Z3038 121),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨Z1588,Z4044,Z1588,Z1588⟩⟩,⟨⟨Z577,Z2254,Z577,Z577⟩,⟨Z958,Z2683,Z958,Z958⟩,⟨(R (R Z1337 u74 74) u122 122),(R u120 Z3298 120),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨Z1656,Z4141,Z1656,Z1656⟩⟩,⟨⟨(R u71 Z736 71),Z2411,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1056,(R Z2858 u103 103),Z1056,Z1056⟩,⟨Z1393,(R u33 Z3946 33),Z1393,Z1393⟩,(R (R Z1843 u35 35) u164 164)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2471332 ok2471332)
