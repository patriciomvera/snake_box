import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1724140 : Store4 := (node (node (node (node (node (lf 286725) (lf 1396180759832051734) (lf 1925227) (lf 3441021)) (node (lf 3288473609) (lf 1581217) (lf 8255135803) (lf 10469629980)) (node (lf 1302559) (lf 53331750395977) (lf 3326223) (lf 116561118134336)) (node (lf 26940786663461) (lf 121510733455517) (lf 3408201) (lf 26940786663461))) (node (node (lf 1409359877) (lf 16980123835) (lf 13429788191944845393964) (lf 11543830572)) (node (lf 29139004465171) (lf 55531042021381) (lf 16980484317) (lf 1695784)) (node (lf 1318945) (lf 1744981) (lf 3326235) (lf 16913031292)) (node (lf 26941055082509) (lf 69825498701855) (lf 3424597) (lf 26941055082509))) (node (node (lf 1122439) (lf 16979959965) (lf 1958125) (lf 1106020)) (node (lf 1677910035) (lf 745539) (lf 140204511707326) (lf 138550008840236)) (node (lf 123705863954585) (lf 14899789974) (lf 3244331) (lf 835663)) (node (lf 1450033) (lf 70925010313249) (lf 3228003) (lf 1450033))) (node (node (lf 24740957921293) (lf 69823216705583) (lf 2056419) (lf 10201194520)) (node (lf 720660063086346376) (lf 7315496973) (lf 3449251) (lf 12482797626)) (node (lf 24741763391493) (lf 53332555817045) (lf 3359035) (lf 16912449636)) (node (lf 417811) (lf 6778806307) (lf 3260783) (lf 417811)))) (node (node (node (lf 1106053) (lf 1482905) (lf 7449960547) (lf 3359103)) (node (lf 82209907429036952849055752) (lf 811075) (lf 16980598971) (lf 10469802012)) (node (lf 6375612447) (lf 15101206733) (lf 3211543) (lf 138551351017536)) (node (lf 1333091880732508168) (lf 123709890928797) (lf 3162443) (lf 1333091880732508168))) (node (node (lf 2483200005) (lf 12550774941) (lf 16980484269) (lf 12483354682)) (node (lf 29138736029701) (lf 1630279) (lf 69827243663455) (lf 835624)) (node (lf 53330676293663) (lf 12544200349672429731908) (lf 3522845) (lf 1695816)) (node (lf 11068532859376786243596) (lf 140202833862875) (lf 3359067) (lf 11068532859376786243596))) (node (node (lf 22541666164741) (lf 4362592315) (lf 130857723101360) (lf 16912539772)) (node (lf 711652314142883974) (lf 1925325) (lf 70927023841345) (lf 12080144436)) (node (lf 7084274890716363292816) (lf 48933972287513) (lf 3375413) (lf 17046683727)) (node (lf 35737416605737) (lf 106390194929471084095471648) (lf 3457381) (lf 35737416605737))) (node (node (lf 9887797121270329483268) (lf 140200551866543) (lf 8523800679) (lf 10201366552)) (node (lf 50031738724379) (lf 15906480325) (lf 3547567) (lf 13893058618)) (node (lf 55528088969221) (lf 51133398294557) (lf 3350935) (lf 139654889193596)) (node (lf 1482805) (lf 128658095751330) (lf 3482023) (lf 1482805)))) (node (node (node (lf 1204359) (lf 34638576050203) (lf 68726792478821) (lf 3473791)) (node (lf 1812127763) (lf 1859779) (lf 16846250171) (lf 11543085096)) (node (lf 4228112407) (lf 6107603027) (lf 3408153) (lf 14228676692)) (node (lf 58827831877675) (lf 139103053717709) (lf 3293515) (lf 58827831877675))) (node (node (lf 13221601413) (lf 12953493661) (lf 69826438324327) (lf 589831)) (node (lf 46731190509573) (lf 40136939708425) (lf 115457138711704186634747966) (lf 102266124582956)) (node (lf 35736342732817) (lf 12544200349672429617172) (lf 3178789) (lf 835656)) (node (lf 4228259887) (lf 17114587355) (lf 3318163) (lf 4228259887))) (node (node (lf 40133852274697) (lf 4362592303) (lf 974899) (lf 10200875032)) (node (lf 10330320810210796666888) (lf 1679437) (lf 3195139) (lf 13893009460)) (node (lf 2886000675) (lf 6376087579) (lf 3506485) (lf 14227914836)) (node (lf 11879702701) (lf 123709958095056) (lf 3408231) (lf 11879702701))) (node (node (lf 1433745) (lf 35738356162593) (lf 8523849851) (lf 10469310492)) (node (lf 120407194837147) (lf 647239) (lf 3326217) (lf 12483084346)) (node (lf 55528894275589) (lf 53332555767837) (lf 3506497) (lf 55528894275589)) (node (lf 1387137825643986964) (lf 1603340847750594596) (lf 3539315) (lf 1387137825643986964)))) (node (node (node (lf 1597603) (lf 11585104749883086422042) (lf 68726792429613) (lf 10469212167)) (node (lf 10134659219) (lf 55531042054213) (lf 1711438235534573676) (lf 548904)) (node (lf 14966595743) (lf 14698586323) (lf 3522841) (lf 1597540)) (node (lf 1053944579064422562) (lf 9298167940976811344028) (lf 3342673) (lf 1053944579064422562))) (node (node (lf 73735) (lf 16980123805) (lf 13503516619794991923246) (lf 14228185172)) (node (lf 117108525703317) (lf 12101460469257547055112) (lf 115457101795695841518534718) (lf 116559775957036)) (node (lf 53330676293657) (lf 990909030104334484) (lf 3457321) (lf 14228774996)) (node (lf 7449468967) (lf 70925010329693) (lf 3440993) (lf 7449468967))) (node (node (lf 79791760533807327459983364) (lf 69823350956063) (lf 811091) (lf 105563317338136)) (node (lf 10330573015638421438472) (lf 6241755205) (lf 3293443) (lf 12080431156)) (node (lf 55528088969251) (lf 14967087323) (lf 3424567) (lf 15033221216)) (node (lf 3557187619) (lf 123709823778976) (lf 3309933) (lf 3557187619))) (node (node (lf 1695919) (lf 1441222253865320480) (lf 8523833451) (lf 105563585773596)) (node (lf 10478164982626875818004) (lf 1695943) (lf 3211535) (lf 13087801408)) (node (lf 3154452519) (lf 51132995575837) (lf 3342661) (lf 3154452519)) (node (lf 1482901) (lf 61029808365607) (lf 3219847) (lf 1482901))))) (node (node (node (node (lf 548869) (lf 1396180759026647062) (lf 7449976939) (lf 3473789)) (node (lf 5435957257) (lf 565315) (lf 17114833147) (lf 13892812828)) (node (lf 2214846491) (lf 53331750363153) (lf 3457297) (lf 123158187999296)) (node (lf 10920688686960707141640) (lf 139103053766813) (lf 3457353) (lf 10920688686960707141640))) (node (node (lf 2483101701) (lf 12550840493) (lf 16980484331) (lf 12080021511)) (node (lf 46732801122323) (lf 97926681079912863791333380) (lf 139105000063196) (lf 14227767336)) (node (lf 18144022470681) (lf 46734814781461) (lf 3391773) (lf 17046683715)) (node (lf 59926672416805) (lf 12913153249393756454942) (lf 3473749) (lf 59926672416805))) (node (node (lf 1237127) (lf 864793395117523100) (lf 16040960209) (lf 835591)) (node (lf 2080579607) (lf 12175328519692063703106) (lf 140204511576254) (lf 139649520484396)) (node (lf 123705863938201) (lf 122059885166742) (lf 3260715) (lf 1695846)) (node (lf 26941189365801) (lf 106390194929471084095537232) (lf 3375461) (lf 26941189365801))) (node (node (lf 24740957888517) (lf 69823216705567) (lf 2056403) (lf 13892780056)) (node (lf 32437673631771) (lf 14027432133) (lf 3482023) (lf 13087752250)) (node (lf 55528357437477) (lf 68725987057755) (lf 3391803) (lf 17046683748)) (node (lf 3959840803) (lf 7181492323) (lf 3285391) (lf 3959840803)))) (node (node (node (lf 1204357) (lf 1581209) (lf 7449960491) (lf 3383707)) (node (lf 11879587985) (lf 1614019) (lf 17114816747) (lf 10469818396)) (node (lf 2080595991) (lf 15101206673) (lf 3227927) (lf 139650862661696)) (node (lf 1333091880732491784) (lf 139103322218701) (lf 3195211) (lf 1333091880732491784))) (node (node (lf 4630683653) (lf 16980074669) (lf 15906480301) (lf 12885426183)) (node (lf 46730922074117) (lf 12027628456416746422278) (lf 69827243663423) (lf 16912449576)) (node (lf 18143888220177) (lf 12544200349672429731860) (lf 3178785) (lf 14227767368)) (node (lf 8707655931444491223180) (lf 17114603743) (lf 3211615) (lf 8707655931444491223180))) (node (node (lf 40133852209157) (lf 35738356244527) (lf 1007735) (lf 17046683655)) (node (lf 1253401) (lf 1794255) (lf 70927023611969) (lf 13087703092)) (node (lf 1335331) (lf 53332287234073) (lf 3391797) (lf 17047347326)) (node (lf 26941055115281) (lf 106390194929471083827036192) (lf 3506533) (lf 26941055115281))) (node (node (lf 9961593105864873607174) (lf 140200551866527) (lf 1040503) (lf 10201382936)) (node (lf 10404224882845128286226) (lf 13758931085) (lf 3383707) (lf 116560715481146)) (node (lf 29140078338053) (lf 68725718605853) (lf 3375425) (lf 29140078338053)) (node (lf 1387137825643986964) (lf 59930162520133) (lf 3359091) (lf 1387137825643986964)))) (node (node (node (lf 1335431) (lf 11584834533905444192282) (lf 59930565189677) (lf 3539327)) (node (lf 3422773267) (lf 1613893) (lf 16846119099) (lf 12080021544)) (node (lf 6375596055) (lf 5704933395) (lf 3424537) (lf 15033172035)) (node (lf 10994736874783114616866) (lf 121510330736797) (lf 3342667) (lf 10994736874783114616866))) (node (node (lf 13221666949) (lf 16980123829) (lf 61030076833839) (lf 1105992)) (node (lf 46732801187861) (lf 44535120453641) (lf 115457138711704186634616894) (lf 105564659515436)) (node (lf 53330676293661) (lf 120960574963908) (lf 3375401) (lf 16912449608)) (node (lf 7449485359) (lf 17114587295) (lf 3342687) (lf 7449485359))) (node (node (lf 40134926016521) (lf 4362592287) (lf 1007715) (lf 94568200896536)) (node (lf 10330573015638421454868) (lf 5436448837) (lf 3227907) (lf 116560312827956)) (node (lf 87650737709102135901454371) (lf 6107586587) (lf 3522869) (lf 138552693194836)) (node (lf 11879686289) (lf 123709958095008) (lf 3457383) (lf 11879686289))) (node (node (lf 1302663) (lf 70922862469153) (lf 8389615723) (lf 94568469331996)) (node (lf 1286173) (lf 778319) (lf 3178765) (lf 138550948364346)) (node (lf 88255274378863047984037892) (lf 68725987057741) (lf 3522881) (lf 88255274378863047984037892)) (node (lf 169328347742228) (lf 1603336999258325028) (lf 3252619) (lf 169328347742228)))) (node (node (node (lf 873787397950718084) (lf 12819325083) (lf 59930162339885) (lf 10470088732)) (node (lf 1220629) (lf 46734143692805) (lf 1711438235534573660) (lf 1597480)) (node (lf 12819095703) (lf 14295916691) (lf 3195163) (lf 835651)) (node (lf 1417261) (lf 9298167940976408625308) (lf 3227987) (lf 1417261))) (node (node (lf 188423) (lf 12148121757) (lf 13503584176538449985582) (lf 15033171975)) (node (lf 117110136316053) (lf 12101460473106039095304) (lf 140204578693311) (lf 123156845821996)) (node (lf 53330676293649) (lf 14899888326) (lf 3506473) (lf 15033172047)) (node (lf 7449600047) (lf 53332690051105) (lf 3490145) (lf 7449600047))) (node (node (lf 79791760605864921497911300) (lf 4228341807) (lf 811059) (lf 10201096216)) (node (lf 10268893333) (lf 7315497029) (lf 3326211) (lf 138550545711156)) (node (lf 29140078338083) (lf 16846135515) (lf 3473719) (lf 138553498501216)) (node (lf 3557187603) (lf 1859683) (lf 3342701) (lf 3557187603))) (node (node (lf 927837191354318982) (lf 11806492703664705503264) (lf 8523833435) (lf 10469531676)) (node (lf 10478164982626875817996) (lf 1827023) (lf 3244303) (lf 12885491776)) (node (lf 6912548903) (lf 68725718556701) (lf 3227975) (lf 6912548903)) (node (lf 4228177943) (lf 13208400242012121219142) (lf 3375485) (lf 4228177943))))) (node (node (node (node (lf 548899) (lf 1396180759831953430) (lf 7315742819) (lf 3506557)) (node (lf 3288604689) (lf 581699) (lf 16980599019) (lf 116558702215196)) (node (lf 2214846487) (lf 12396576851988690042896) (lf 3358995) (lf 12885721152)) (node (lf 1333091880732508196) (lf 123709890928845) (lf 3490121) (lf 1333091880732508196))) (node (node (lf 4630585349) (lf 12550840477) (lf 15906726061) (lf 12080701492)) (node (lf 29139004497941) (lf 117111747289221) (lf 2089087) (lf 15033172008)) (node (lf 35736342749213) (lf 51133264076821) (lf 3440925) (lf 17047249022)) (node (lf 59926672416781) (lf 12913288357382577569822) (lf 3490133) (lf 59926672416781))) (node (node (lf 1630343) (lf 1135012671294636188) (lf 1958097) (lf 1106022)) (node (lf 10256524826167014998022) (lf 1695949) (lf 140203706269886) (lf 102266661453876)) (node (lf 123705863938193) (lf 53332287332425) (lf 3309867) (lf 16912449615)) (node (lf 35737416622125) (lf 106389051217826615441096736) (lf 3391845) (lf 35737416622125))) (node (node (lf 42334217805837) (lf 8523341871) (lf 1728691) (lf 116558433779736)) (node (lf 32437539397651) (lf 14832771277) (lf 3514795) (lf 12482838586)) (node (lf 29139809902597) (lf 53332555816989) (lf 3440955) (lf 16912449638)) (node (lf 3959840787) (lf 6913024035) (lf 3309935) (lf 3959840787)))) (node (node (node (lf 1335429) (lf 12886376600) (lf 15906726115) (lf 3408255)) (node (lf 1543675923) (lf 1630403) (lf 17114816731) (lf 138548935098396)) (node (lf 4228112411) (lf 1008921229322190992) (lf 3277079) (lf 589891)) (node (lf 32438747504683) (lf 123709890863261) (lf 3244363) (lf 32438747504683))) (node (node (lf 78582687194285503361908741) (lf 16980074653) (lf 1135037413930401964) (lf 12886007872)) (node (lf 46732801155093) (lf 12027736546106338197510) (lf 69826438225983) (lf 17046683688)) (node (lf 35736342732825) (lf 12544182333624451366932) (lf 3359011) (lf 15033172040)) (node (lf 3288719403) (lf 15101321375) (lf 3244383) (lf 3288719403))) (node (node (lf 40134925950981) (lf 35738356244511) (lf 974947) (lf 17046757502)) (node (lf 18143619768341) (lf 1925327) (lf 70926889394241) (lf 12080185396)) (node (lf 2617548835) (lf 1794139) (lf 3424565) (lf 123159530176596)) (node (lf 35737416605713) (lf 106390194929469984315408416) (lf 3539301) (lf 35737416605713))) (node (node (lf 1187975) (lf 864796144299262110) (lf 974951) (lf 138548666662936)) (node (lf 10404368998033204142098) (lf 15906611405) (lf 3178761) (lf 123157785346106)) (node (lf 55528894341157) (lf 53332555767885) (lf 3408193) (lf 55528894341157)) (node (lf 169328347856932) (lf 59930162274341) (lf 3391859) (lf 169328347856932)))) (node (node (node (lf 1335443) (lf 11585104751532957909034) (lf 68726792478765) (lf 10200743943)) (node (lf 5570256915) (lf 46734412161093) (lf 2072701) (lf 12482723880)) (node (lf 6375858207) (lf 12470404363979179180050) (lf 3473689) (lf 15033983072)) (node (lf 10994736881380318601250) (lf 139103053717661) (lf 3178833) (lf 10994736881380318601250))) (node (node (lf 13221798021) (lf 12953428125) (lf 69826438324271) (lf 1695879)) (node (lf 46732801122309) (lf 48933166964745) (lf 115457138711704186097745982) (lf 11543314476)) (node (lf 35736342700049) (lf 120960574963860) (lf 3408169) (lf 17046683720)) (node (lf 7449468971) (lf 9371954918371161129118) (lf 3375457) (lf 7449468971))) (node (node (lf 40134926082057) (lf 8523358271) (lf 1007699) (lf 98966247473176)) (node (lf 10330573011789929414664) (lf 6241787981) (lf 3252619) (lf 123157382692916)) (node (lf 24741763391523) (lf 8255135771) (lf 3359031) (lf 139652204838996)) (node (lf 434227) (lf 1013431976714698912) (lf 3539303) (lf 434227))) (node (node (lf 1433735) (lf 1441187619047604256) (lf 8389615707) (lf 98966515908636)) (node (lf 18143888236565) (lf 909391) (lf 3195149) (lf 139650460008506)) (node (lf 98967120789636) (lf 68725987057693) (lf 3547567) (lf 98967120789636)) (node (lf 1482931) (lf 13134568224772871192612) (lf 3449251) (lf 1482931)))) (node (node (node (lf 1089541) (lf 12953542829) (lf 68726792233005) (lf 327687)) (node (lf 29138736029715) (lf 55530236715013) (lf 1711436586065690716) (lf 589864)) (node (lf 14966579351) (lf 1794259) (lf 3244315) (lf 1597542)) (node (lf 26941055131661) (lf 1826911) (lf 3375445) (lf 26941055131661))) (node (node (lf 319495) (lf 16980025517) (lf 17114718443) (lf 15033491552)) (node (lf 6641530511650192507012) (lf 12101460473106039078920) (lf 140203773386943) (lf 11543543852)) (node (lf 87046200935750735069642768) (lf 14899888278) (lf 3522857) (lf 819279)) (node (lf 12819243183) (lf 53332690018337) (lf 3514795) (lf 12819243183))) (node (node (lf 79174032212100) (lf 4228341791) (lf 679987) (lf 13087473688)) (node (lf 10805780631) (lf 5167947789) (lf 3350935) (lf 139650057355316)) (node (lf 55528894275619) (lf 9224371956933029675162) (lf 3506487) (lf 139653010145376)) (node (lf 483379) (lf 6913040483) (lf 3211631) (lf 483379))) (node (node (lf 1187857) (lf 1441222253865205792) (lf 8523833403) (lf 13087506460)) (node (lf 10478164982626875768844) (lf 1958095) (lf 3260687) (lf 12885549120)) (node (lf 6912532515) (lf 139103322218715) (lf 3342663) (lf 6912532515)) (node (lf 1396149972701069334) (lf 13208400242012121219110) (lf 3391869) (lf 1396149972701069334))))) (node (node (node (node (lf 9518817198302440767492) (lf 1581237) (lf 7315742763) (lf 3539325)) (node (lf 5436219409) (lf 680003) (lf 16980599003) (lf 123155772080156)) (node (lf 4228128799) (lf 12396644407632502292496) (lf 3195157) (lf 12885737536)) (node (lf 1333088032240467976) (lf 139103322218709) (lf 3539273) (lf 1333088032240467976))) (node (node (lf 4630618117) (lf 16980074677) (lf 16980484301) (lf 12482723847)) (node (lf 46731190542357) (lf 112163408068740) (lf 70927023726655) (lf 819240)) (node (lf 35736342749209) (lf 51132995510293) (lf 3490077) (lf 647240)) (node (lf 11068262641749675245580) (lf 15101321435) (lf 3539285) (lf 11068262641749675245580))) (node (node (lf 1122313) (lf 1564735) (lf 1941713) (lf 16912449543)) (node (lf 10268893331) (lf 1794253) (lf 70927023841377) (lf 105565196386356)) (node (lf 123705863905425) (lf 53332287332377) (lf 3457325) (lf 16913129596)) (node (lf 35737416622121) (lf 106390194929471084095537184) (lf 3424613) (lf 35737416622121))) (node (node (lf 9887797112474236461060) (lf 8523341855) (lf 137454121795762) (lf 123155503644696)) (node (lf 50029725442067) (lf 14832738501) (lf 3522821) (lf 12482895930)) (node (lf 55528894308389) (lf 68725718605909) (lf 3522875) (lf 17046683750)) (node (lf 837768498751226002) (lf 106993846205060452603936802) (lf 3342703) (lf 837768498751226002)))) (node (node (node (lf 1597573) (lf 1531963) (lf 1941613) (lf 3441023)) (node (lf 3422724115) (lf 1728707) (lf 17114816699) (lf 139648446742556)) (node (lf 6375596059) (lf 1728595) (lf 3375385) (lf 14227767363)) (node (lf 32438613270563) (lf 139103322218653) (lf 3260747) (lf 32438613270563))) (node (node (lf 13221568645) (lf 12953493677) (lf 1957999) (lf 1597575)) (node (lf 29139004465157) (lf 113263053914246) (lf 115457138711704186634747998) (lf 98967589650476)) (node (lf 53328528777241) (lf 12544200348022960848916) (lf 3391779) (lf 819272)) (node (lf 3288719399) (lf 140202833862815) (lf 3277151) (lf 3288719399))) (node (node (lf 22541666230281) (lf 69823350956091) (lf 974931) (lf 85772107743256)) (node (lf 48930482233367) (lf 1053962173398220994) (lf 3162371) (lf 12080242740)) (node (lf 2885984291) (lf 6376104027) (lf 3473717) (lf 14227898452)) (node (lf 35737416572945) (lf 123710025212113) (lf 3359079) (lf 35737416572945))) (node (node (lf 1302673) (lf 1581121) (lf 2056315) (lf 139648178307096)) (node (lf 10404369013426501148690) (lf 663631) (lf 3227913) (lf 12483067962)) (node (lf 55528357404677) (lf 68725987057749) (lf 3440961) (lf 55528357404677)) (node (lf 169328347856916) (lf 1603340847750594628) (lf 3473779) (lf 169328347856916)))) (node (node (node (lf 1597587) (lf 11585104751532957909018) (lf 68726792429645) (lf 10201653272)) (node (lf 82814444134824463330082835) (lf 55530505183301) (lf 70926889492573) (lf 12885426216)) (node (lf 12819112095) (lf 1745107) (lf 3490073) (lf 819267)) (node (lf 129205167038635) (lf 139103053652125) (lf 3211601) (lf 129205167038635))) (node (node (lf 7231862348606289805445) (lf 16980123821) (lf 69826438291503) (lf 14227767303)) (node (lf 83417800140907063963435012) (lf 44535120437257) (lf 115457138711701987074490430) (lf 13892943916)) (node (lf 53328528744465) (lf 117112082825364) (lf 3424553) (lf 14227767375)) (node (lf 4228243495) (lf 1843297) (lf 3408225) (lf 4228243495))) (node (node (lf 79790579942186610048679940) (lf 69823350956079) (lf 1007667) (lf 102264782405656)) (node (lf 10330573015638421454856) (lf 7315529805) (lf 3285391) (lf 12080414772)) (node (lf 29139809902627) (lf 104576584825608357357961242) (lf 3408183) (lf 15033204832)) (node (lf 3959857203) (lf 123709957996704) (lf 3244397) (lf 3959857203))) (node (node (lf 1695903) (lf 1441222253865320496) (lf 8389615675) (lf 102265050841116)) (node (lf 51129237069845) (lf 1712335) (lf 3162383) (lf 12885450816)) (node (lf 2751782947) (lf 68725718556749) (lf 3178821) (lf 2751782947)) (node (lf 1482917) (lf 1603340847750348836) (lf 3187075) (lf 1482917)))) (node (node (node (lf 872488965) (lf 12953542813) (lf 13429720636300764741676) (lf 1105960)) (node (lf 46730922074131) (lf 55531042086981) (lf 1711438235534458972) (lf 647208)) (node (lf 14966841503) (lf 1728659) (lf 3277083) (lf 16912449603)) (node (lf 59926403964965) (lf 69825498701915) (lf 3391829) (lf 59926403964965))) (node (node (lf 581639) (lf 16980025501) (lf 17114718383) (lf 819207)) (node (lf 1237015) (lf 630851) (lf 140204511707358) (lf 11543560236)) (node (lf 123705863954589) (lf 14094483606) (lf 3195179) (lf 1695844)) (node (lf 16040583343) (lf 53332555735073) (lf 3539297) (lf 16040583343))) (node (node (lf 1155085) (lf 8523341883) (lf 13651140118577370775602) (lf 10201137176)) (node (lf 10805780629) (lf 7315628109) (lf 3416479) (lf 105565599039546)) (node (lf 29140078370853) (lf 1810525) (lf 3522871) (lf 835684)) (node (lf 417827) (lf 7181475939) (lf 3244399) (lf 417827))) (node (node (lf 2214731785) (lf 1581247) (lf 8255266875) (lf 10469572636)) (node (lf 10805813397) (lf 1712209) (lf 3293455) (lf 13893107776)) (node (lf 6912598055) (lf 139103053766869) (lf 3375433) (lf 6912598055)) (node (lf 1396180759832051750) (lf 13208400238163494748198) (lf 3416479) (lf 1396180759832051750))))))
set_option maxRecDepth 524288 in
private def p1724140 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13dc2fb852a8edb02cc3b6488388e2126a2bbc577058513f62f184fc9103059c35e487f83aa20a243ec471096521ee21e8425089121e60f88537030921de29b81f090eb0704224432388b20c8c1f9454d88e21532439c16d02be1a9a3edc1d50f5116962d287db093d204e24d839b88aa0ca21ccc44f06550b1e1cd82c707311db62a681ee8dc7123c371876c8a9b1534409849a90e302fc1ce833c90df11c426384b2899f17dc267800689df17cc277486d88da1d9a435c5cf0a6521a60f788678f5a0caa432c47710c70dd424d45938b260b0a42fc1ef10b31ec4068478d8f1a09e2426c347015a2122425c3dd104621441f8484981b21ec40f7483788ae116c24e88078a2e0fc23fcc3e307ca1dd23f4c36f06551f8622a832a8fb307540f6477b818603043c245f582ce17260ea81f08b3f167c15c85ff0b01155614c884c8a9707c429cc45d065514de3ec85388a33201c19545178fc21722289c34b106d13e63ed851689bf17d428940bb8906137c3ae88410eaa118c3e084830e4a1d2c420875509f2137c3ae80bb090a1dec3fc864d08c60ccc43082a501fe02f404c82af067d13e624188410eaa137c27c875c89d313a428c44f988c607e43e044df8906137c35644e189f201aa26fc483017619bc42f84890dea1cd43b1834b00aa155426f86dd046608f438586c30392058c0c5853709c215bc3f444df890602ec33784890dea059c052854b0d1e137c11c82410a6a1c2c42c86c28aab01542aa86dd046608fc11e870b0d1e1b0c0e4883702c6212c0c5455583ae059c0f584eb8f62036205dc48310ca122424186f501761b740eb86ad0ec6059c40c854909d6155412488290ecd02ee241874b090a1c9442087550ef6118c05d83348a97075c2a581ef03da02940b6884890bf0484241874b090a1c9442087550ef61fe442f866f10c21d74431868f02662196105870a90c7120c392874b10821d54242877b08c602e419a486188c6218242fc12109061d2c242872510821d543bd87f908c6032c42f868f025e1d74430c3d905c60cca42fc23f04720832420c48310821cd2271c4e30a7121763c4818a90b717d429b48598392062a42bc0a7106d21560ee824902f620a43e481888f131e2429b458d8b1a0b0a429c12d04f1212e29c85e90a292106241884b0e16210424486f5041219bc356824910a6029c427485380aa0d2411f823d0d1e1b0c09681c9105e03623d7c7af0b3d21462e28534909f08fc347484d87ba0fba425c2331081212636182410d1d211e059884386e220ea420c48309121bd436e876303ae210c059868f04821b0c0b681ed0a9e138c2e4873505321b0c0b68840908b0fcc22c832c9087120c24486f50dba1d8c39a81d703de153c27185c90d5a0a640b3884187e60f743b3483b868a20ea41fc2990e6920f618483d890770a641984837825e20da41cc349106f015406c4835815a0cb22c7c1610315135e16184d70b1d20ce0bc825b03fd20c62de8516905f09d4416c7890a2520ae2a6854f09c2138c30085c9093a114c1f8482988da05ec0ff4827807600f4101482587e2114c24c482382f60612410c17b030d207e05681f2874f0e9c18e833a903b095413b481b8f1617ea2c4c30b07ad15de15185890bee15da40cc1d703d9205e2fc84d0902b11c424c48138bea180225bc0ad069207bc22e832c896b12dc22584b4902311f410a480f88a2115c259480d88a6115c405c3f310131e040f648078c0216862fa85a0900b11ac12f82008b17115c24d45278b160b0a272c4e50a4d200e26f859f06592006134826b00f51ffe1d584c28ffb02e43fdc395034f0c5c19a4195834e06a420381948ff3121424382ce8fef18242fd47f58f5a0cb2291c5ff0a451fce13e87f18fa607ca3f7c40f06be128a0a4c3d107b204640a447ed85d20b9c25147eb8906128a3f4c24904e91f9e238841909311f9623b849a8fc7115424d47e18bd2180a3efc1f10fbb1e041f947db8b7a181208bc1bd022e01ea3ecc4e30a9d14a627485288a8f17a42a345c58bfe17123ebc5090a3717e428d47bb8f76167a3eac27503d61f4e3b7856c8a7f17e429f47118e22006a3e8c6390e7201ea2e3c5f50b8d1f3e37186290035150e28f85e30a851f36124878e8f9718242da47c98f1614ca3e3c5550c16143a3e2c06b058613e43e1c5f90b151f061c383348f7f1e5413e47bd8ae216ee2de85ba8f7717fc2db47b9862e0cfa2afc4e90abd182630586088f6f183c2acc5f50ab1154e27485528f6b0c5c19d47b388860f523d8c54b0f5f17fc28847ad8f3a15423d5c37b093517ae2f5845e8a0315f426ec06b09ba14023d4c15f03d91e9e0b681ec8f4b13343d047a382ce07b23d0c13904f11e7e3b886008f3b13942d2479b83ae07ba3ccc79504f11e5e09c827909361e562b685fd8bfe17f23c9c46d07ba058c0bd83f107fa1e462e185cf8c16173a3c7c46d039205ec13a81ff0f1b15ac3c5c60b0aa91e262fa856e8f0f03f407c806301ca038c3c2c00700d613442fc84f889ab001c269c4d509a51e0e1f887818a9e1dfe2f485c88efb07540f7457389d215ca3bdc37f07220b3a3bcc5ff0b3d1dde037807104d91dd600382c309a617cc2c64773870e128a3b8c4e10a991dbe2ff854a8edb122c24682ce828b051409f807a8ed705ec1fe845b03fd) (ReplayFast.packedGroup 6 0x195a00ec61b003a197415d86730d720de609680a70c9213da15dc2bb0176128c22382490c4215ac3c581dd10520de43454447888e0f6215dc2490c4215ac30485610f160774235847d0876209c25980c101860e7415d83d306f30de431a83470cf90aee33d82ba8c6b18d434243798e9a0de4343461b8c361c66137823f041918e607687d700b918860e482768c3718e40a586210c52186c30b837986f219f237cc6f90cda08f432a46f98df21bcc11e86c48e2b006400b87ce8df31be433a823d0d191c4600c80170b091be612481dd10a615ac3c588290df10e6605380d901a60124027871106e20f3419882ef0506084c1cc81fe8e231c4c39d875d0426182a37cc26f041a08f43b245b990521d42109c1790425160612384c28a031b7c37984d384661b1215dc1dd08d611f440882170966063c1a884d2855b1474076414b8c72052c15682bb0b02070c1a485008b031a4c103869685771abc10386b2855b19541038658842705dc3bd41c38426070c33a82070cf1084e36f82070d89070e04481618e12081c36d4089814e140402a8089025e048c09586f907b2058406a850f0f161c520b0c2ff0386058412f871083870154299857f0e320aec15e828505e20a6c3bd8179038606220b0c03b00aa0774053878b0ac217fc41482ad0576161c2c0853d0ef21c641098063053605840164213807616e410386c90d9e084a2dcc03b0dee1bf410940898a02015405380d90a1e144428a84df0f161584291877909c616e404486f906e20f341e3883b066203e4181810f05060a6c07280e90e320d5421d83a30b5a18fc26a4355814e0dc41988283079a0bbc01d835504b6084a38cc17702aa061a044c0a700aa036428a85030a1e15843c583d905fe0af414d80890e2b10ec388c841088e128a044c50300aa0aec178828509c600ec061808904b607ec0c48187039605543bd408983ba17fc41480888df31b54365c2070e05022628182bb055a072c03080888a031bec10386cc855b0bc428082ac829718e40a5869b0c9e0d2433f469b8c9219441a4869c8c93192432983490d6919260e4869b0c92195a34dc3490dca0de609683490ba61cc21aac0a706e20f3419882ef05061dea0a5c14b0ce619dc33881c903ba092413b856b0f1620a4345414b8d361a4434a869f0c3a1a6434e86510492214c053812d0ad615b42b785610ef2137c06980d9017e012c0288213029615a418f82af067d084e06080a703ba136c3bd818d042608541aa845508fe0cac1bc85928d37197433ec0a7025a13de27b82490d621b940e4805504fa20b406c44f784f215ac2b6856f0f16158426f80d301b2012402a804f0e1a1c9c35a86e50bfe07743bd817702aa063c0ff844d09ed19763298657039219260ee824904ee15ac31ec78b105219aa31cc6eb0da61ae434286a30cca18d410387008c6b0774124812d0f1e1d42317c1630315182e23581fe8bff07740bc818d03fe112c10a45f98d3e1a643c245f788c60cd22f9c7130e7618ec3c245f186160f622f7c1d50a6207bc2f6c76f0aad17a60ec81db09a9178e23183368bc319c40b386888a630754100433983aa07fa145c28b067105ce26784d50a62163420b81728ba707743e6401b8c7a006a2dec6490b7916c630b85b08b5318b42d4459b8c4a166a2e0c6390e21164632285908b0b186c2c245838c82160a2bdc64d0af515a630f8568859f18d4167428d808a0a32157c2f9055d0ab617882ac85570bc415542ad850a0ab2155c28505550b3e31782ce80330064167400f801e0b3a00bc017059d006e38a801a8b7b1c8400d45b18cba006a2d4c6f90035166e365801a8b231c7400d45858cfa006a2c1c719003515ee392801a8ad31a6c00d428d851a006a147c28f00350a2e145801a85230a4400d44db8ad2136a290c5690a4113c62b484f0858716c4161406b8b6201aa003c5b1000d15d62f185e087cf17cc1f343158be60c52285c5f30a15158e2f9857a8a4f17e429344d18bf21342283c5f90a0d13d62fc84f489cf17dc273402d8aea00b229ec5750a7913ee2ff84fa89ef17fc27b452f8bfe158a296c5bd0b0902262f480888a0b17a42e945038bd2160a1abc60b06ad054e3058152812f182c04b445f8bde117a27fc5f108bd13ee2f6845e87cf17041f343578b520d5a18ac59b06290b0e2c882c282a714b40a944f78a5e054a04bc505012d0226281808880d713fc03544e789ee01aa26cc4fb00d500b6273802c800f136400344db89b6001a3bdc03b0ef51fe614487f890af0d1442b4805870a218221dc1dd10090c56143831487cf0a241f3443985ea10ea182c2ef06090a8e14182a2874b0bd421c43a385e60e92183c2f30745016e01c805a80b300e402c40578072015a156c03f05590aae01f82aa818b0bbc183405d80760312020c04100b90c3617b830c8193010c06443b585f60ed2153c28b054d0fa614883e8855f0a34157488b87ba0ff240bc3ab07a513f627e806a8f87031400388170a111db61bd876c8b570e8c16187c30b5513462688006911302fc19f45eb885e0ff22b3c5750acd15863058560822f022c08b41d38c1617aa0e8c1d303a201ea269c0ed000e134c28e435b86b60d6426145398a7207ba28cc5190935221e21e84c085db19440b3866885cb0b941768448910b0c8c194452b80d6)) (q (ReplayFast.packedGroup 6 0x164c01b816909b5197620c865c919f0a641f784590651233610b8091042a085c20380ed0a42164a465c0a7025a20e2461c31106ce230c24d48c9846a1a1a463c675046a1aba2cfc349050a0a1c14186c90b3e20d2091c0e3024603e2462c3470fd11e5e1b78796918718042d08328915b1cec45648c186260cb245fc3df0cb922f612688bd04f107960f2831309f522f6081821690670774419474783ba030c3a348bb887a122c25f48b98b1a0f8426a48b7838e095c13b48b58a7e1382459c5c50ef20a840b488448bb30774414441f883e0b0e16185d891630c441944435886a12c2457c64b0e461f12456c63b0e261f12455c1cf026a09f2454c231045e19ca453c10b042d163e143828306510fc61f083f082ab055426a80490b1d05560aa81770309084e0ff8213040118f617f873300aa18f2452c04902d2062a451c45508fe120416c8592853f0a7c210474784ba08022dec7470032003c00b85bc91430c241ea46498e7e109c00c800f0c91099e12384c084cb099c13284e0913f08dc40f815f0d6122762f4858c87e305641f8489b83b2076c0b284d50e3122660998278804706140118188912b093c310485386c20f1a16ac03b0072035a169c2d505a60cc240bc23d047e19ca148c28f0522119a34dc2ef05e60f2a2ffc2db06610b6619582d90659078e18880e906d2078c1ab4263838e092c13b41f7839e04d413d41e386220d3c1954107820e0424259414b850e0a240e9405f83c600da023c47d0742098a01bc15907c20c8c0e9401d803a187c34a86510d461aac2ff8249112a1ab444b81e9047a08fc0a58671025a029c429869b0ada15bc0fb81f90a461de426f80d9008e00dc1b888170d4900de07e833100be0a4c01b489584921944235847d112e2264429856b0ada1e2c3048779087612cc05f8894913308fc33845698d4215a244bc26f041917fe34a86a303ba194434b82330d26225c05686ad047207bc338855110621e742dd88170d4a0d1c09783710bfe034c1e3830f10e1225e23e825f08d61a8c0ee86510d2602b411c867103de17bc2a48551017e18243ce84b3112b0e7419e83d3061e17fc3524569801e006400b8568912708e43384891815a059c3eb488f83ae13da446c2ff0795220618883610655098e13184b290c3091c21784c0905b0fcc2e685cb0aa61e740f8845d10691f5e1a483548f63207c3d888388e4b1e6c12787248e23003c38847cf89c6062a3e6c15f11011e1e29b818a8e4b1f4c13c45638ac617a415581f107f61c86282854e8e3b057c3f9471984ae096426c471587ba0fc233ec0a706e219f442b46f98b9a0fca33ec5110ef220ea2cdc6d10b3519760b183f08c7b0a6415e4635827204b434345ff868e029c1b8832a8a0320340e94211814602d43ba416185320fca044c36106da164a00ec01d0112058433687530de6084405681dd03e2153c27185010e6515d623683988a0301544108764873305ec1ee83fe86ab0a64422421182ce1d82044c01d01121b7c3758657046e140435881d5015a057c0f88551106213942dd8211048e0d5437a884109860e7411c8677102e0e6437643558dce189c374826704ca08e433b83550dda111c2518485090e20f41f2c00f0e290d561a38137025e0dc427e80d3078e03e428f80c1073e03ba108c2370d62057c0ea80ad03e215243c588290de107ae2f681f083970e7c1d087c4826f013c09b80d88113007431e808903d6091c12f80bb0946103c0e587010eaa08dc35c84c1085e1d3c3c987508397097c05d84a304b6097412381e903ba13dc2a485510a9e16ec1068237047215d40af85ff042202ec25185ff0176128c207854703961e2c0ee867d08da05ec1018355031e0f940a9435589c60d54024818686ab030432e421182be077427b85510b761e7427288310a9215840568347025e0dc442680d301f20cac024804f03f60d54108845902a517fe11c840f01761a3c26086890d1610bc3c940978626030404b45758d8619cc261839d0ffe1aec1ccc347025e0dc41e341eb83ba150c1cc823703d608e411b81dd09ee15243c58561105215d42ff868b0c6a19f20e5c1cb00c206a233ec0bb0946111c3ac465d888e17ca31ac4f70aa216ec3ce80ad068e04bc1b8884d078e0cac01c82f3050e18d22bac8290d7d0e660ee8399046e07ae35c815f03d6155c2dc41eb8ede07ac11c80a50d090e6623e846b03ba08dc27b85490aa21e2c2b0860910621e742dd8829096612c435f846b067205e421d80c301820774414847d094a204410b8191074a15d41a885af0a3e0c1c0768347076e04bc1cc4649802e160a0e1c3130655022632481c304661b4c35782390cea1b341a480888b37006400b800f0b35070e32487010d661b1c11f86fb0692070a324c23d046e1b1a31ec659046608dc32986650c7a091c12f866f1082128c260842f081e19ac3c986688c7b195411b865303ba1ea431e85488c6b154427285490ac203e407e80e301d2018403284dd0f0e164c0c7847f042900762a2801c8c3718842b6876f0f511516137854383d2083227bc0ad03dd0aee07685430325007600e86f30db613dc360824903ba0aec31044f784920774336823b0d1a214c15dc56b0f1620a43b2401d803a090415d43798816001e003854503250aee37c801d8e32007433b86eb06f2) (ReplayFast.packedGroup 6 0xfba45cc3df11710dae1b589008fbb0cd4199809b05261f740f948c583620f341e38087022a1362448c1b3035e0ff2446c0a103dd20760ae84d48fef059c1fb46958fee12c2038c0710d291f8e239841509311bce264881c8ddf16bc1d146e58bfa1de41b784cd0fc62312314c36306e6149a0fbc17902ee1e12038c0710de1022e149833280e305ec23680710dbe022c31486e5055e015410386c50dde07540b388210a6614d43c587790b8a080c44880bf0f721baa038c0710de607dc26486f5099a1bb404580cb0c520abc416487582721f2e1a3836f078d1b9e25987cb078d1b8e18b87b50f72026408e833506b20ed2370c41102b21dd2358c1890f920812313c30f067d16fe04f80ab09a107de378808b0c4e1b84373846d02f61b9437780550dc616fc2b9855f0a7a07dc0ff8205030e06240ef81e1018605a40e387848b7f1b9437786e307ba022c02a8629055e05ec23680710de61b8437385870b7e17342ea86130cba0ff4358842f111a1bd443e8437073a1ed43758349053215541f982bd081e05a40ac82ff121221d40c449098a66216c3c5856f040a07dc3bd488d8dca022c44684bf08c60cea446c6e907622234212842b07c91b8e1ee808b00aa05ec23680710de61ba431386e10dce091c12a86f5120e16fc2e685d50cba0ff4358842f09821314371842b111b0e74374862907560ecc37681d1069604e44468448920f094c128855f0a7a061c0c4816902b2073c3bd84e111a2080a482c3ab0681240e47a860709350d3e0bd8255099211ac23881d5067223d42ab86070c261dbc24c849b096221f414087a905be10c41a7841e91eb07542b985530abe23d413b408b8dca022c34a490188ea126a47cc49b09320b7c1b1858c91eb07fc0c081ec87d711ac23881d511ea07fc0c081ed0a921dc4304860107d523d623885570ab217f430783eb89360eec43e408b8cae082436286ef00e21bcc0b382810a92153c2e784e30efe23e447a808b10560fac37888ff88da05ec41082b107fd022e47a829306be022a47cc6eb053223d61f983dd0de123c60b38299101a00da44fc27704fa23b4128813b0f8921ae0e7813b04f9216642c81f289d7029409684eb03e502a60f981ed015217a2433c4e109b213442f4809d03dd14e605688670c0e18042a985a10a71219e056858b093613dc22a886689eb0a6427a444f82ce0fdc406844e8feb1fd40f9484b84ae09643e247bd8c1221ba279c517093d026619f833b023a026406442a5854a1e821e5c7bd0795019e27384f300cd1eee3dd832888f711e423d47fb8b9e15fa23dc47b0f891ec605f83408f470dfc19a43db815a1ec20fac0a50a2506660b3871480e31a540cc87a3041a1bbc03886ed0f46195c37287fb0dea0f6c11f81f50cee23c433e83170dd51fee378817b0f46195c0cc86df04aa066436f80710dda08f43d086b10ade07240b1885b030911861d884be87b71e8c32b81990dbe0f6c230823d0d6207240b187fb048e095437a84c1085e1bc4236817b104621ac1fe47fb83321b7c03886ed027209d42b7885b10461bc23d1c7a30de108461b0836d04211e8e0cc86df04121a54362846d02f61bbc1ee88f90502091c12a85490dea02ec2e785eb8bd61302269c1670fba0a02223c133016609f4152c7d303dd0a060ea87a283330664105865683331a5426981990136029405686770ff61baa0ccc6e500e21bb437886e10dce06642fa86ee833307541a5817b08da01540ba85490aa2153c3c5883109c620a409b88210312055c0b281b10ef505d610187c701a901c60ba86eb00e2082c10386570d2a1b1444f85510a9e1e743bf86e511221bba0bac0710dd205d4243848507ca0a04402417580e20e1c2518281088d052605685ee80e301c421486ef00e2103c36f86b10d2a058c0e4884b0de103fe0b687d881170c5c19940718dd223d437583870946118c24384850bee0ccc1f281f9054a0bac171880501be005607f8149017a090c038808b002a06640ba81aa91eb1bbc36f88ff0d8a08f411f82090d2a1ac433b865702c6072405386f111ea208c29a85c50fae1b9247fc8ff0de113d605684f491ff1a541ee81670dca23f614c88fb87e617342a987d88f5f04b419587af01a523e610486950d8a059c0bd81d503fe17b40f648f783a6152247ac5a30efe0f741f982990dc923ce197845907e523c6241846691df15bc13a47898f12062242ec85d04f923b612988eb825209e2474c34703aa02b4473c7e911cb1eb40f748e382722132470c17103e1237e23580b311bd1e8626587a0896f0d24053812d01a612dc28848df84aa17ba46ec1d504aa0802416c3ab06760d04231831f0ffe046c06444b78ede1de425b44f582ce20b422d84590fea07c2034c0f901fa043403484f509c118f605387650d561ccc3b0834900aa0a641ee846d02f620b436d863d1196081c384463d87ba143c28885150b9e1714271850307fa0fbc0c4863d085e103c43a482d82ce20b246dc8310b76034c43883c691b319f43b048d78a0a156a46ac333066a234e01982a6917f0e1441e4413882622fa468c1df03c21342467c16310951efe1d587b48c071efc24f426788da05ec1fe842f04ce07fa227c77f0c06126201bc34506de126c30085c70b4217ec14c883b119e230c19484170822117422783130646))) (q (q (ReplayFast.packedGroup 6 0x14ac057480184b223aa057c0af03d906b640c879b04ee05940d64211853217143bc816707e61fd41aa83df07c208423fac2990b8a1de4442883a8fdb04a41e345178a2e0fda3e9c16705321fd23a5c7d310311c760e4871c811f11c4265836f0936181c2a985fb0c1207b40f9808f03b202d426884d509c21c641d0886e835b028c0d64565899611f40eb824f042e15942b0852f0ee215ac30681ed116e09e4023852b124d1d0e45388cc8a87201c24c444d889a082c467854288c31234230454388da19aa226c5430e860abc3f6874b02ce1134149829910020c5c3dc80db066d160e00780170032160a146c00f0519114624184c0889b1134228880a835b04a40d6486d88d621b24a5c46b0cdd1c9609987249217242c3034949824e219a2c8c0170032003c2c84947925e07b24a2c43f00f5250e35589430e6524fe49f873492871d8427a8752927f1ab43b184f50ea924a613f84c29217154c3d448d3890612fa467c7ed0f0620043a584f50e8522ce2368758900311b43a842f786920bda3f6c46d0d511e0e06587288e9711b43af474388da1cc239fc3870b791ce618c85bc879704e41e582788e530abc005c31700160cfa37fc8730f9a1a4205ec35f034d01de03b80bc851b01dc14646d180ee242a007c077001d005e03b8016803301dc00c411780ee045a35bc0771001074603b81d080f701dc03d414580ee0512350c78303d9198e236870680670ccc01983348b7b0ccc19a87ed11a515361a383490e5913162a681ec85fb13d43af42fb90a20fca17cc24f04f10bde14c883484e305343c240af815e07ca0ccc52b0bd2028c0f7407987c2054a03bc2f705fa066439f82710dfe01dc33182090d421b440b387430892070403c89290e9501de06582f900ee0bec19d8341063e0322138c73f05f20bec10582070d42198c368872909ea1ce203cc07900ee0bec17e84c504e2123c13644ef82be07ca02cc05909de1362216c1c910450b3609d84dc859705ec0fe42c583ba22ca0ccc73f0d42103c16682c5059610b43a186b7033216f411981c90dfd06660cc86d08b7b233c35b42cb8d4210a416543e582ce061a165c2cb0b7a103c03c807705f60b1417e893f0e961314138848f07ca1d0c49d86d1045e09b249fc2f905f61d0c39481990da208bc37f84c9102a18042e3893e833306642e689418aa60a0249fc5550e731ed439c493d839a1f12305c1d504aa182a49dc1d71013059c4048198927309dc3ca87e6926f1d3c0568668926b1f4c3be49338f92208a498c4c9102908163af81670db107f6102845103f924be2a787710efe180441248a58c1a12c22b1c46907ba062c452804f0ac61c62494c255125124b63c58609118a24ae43884b2899f133c276492990461f2443f49178dae1cf438b875f069e1c12483c2770fa60a02459c25f0c15221e3b785fd0b1607ba057c0af0bd1179605588b2813f027c0e1406b80d61792245c48b110d23fe18684488a971de42a548ef84aa1d8a3dec7a10f7a15aa461c373093d14ae0b2815709a904f6295813c8f8f216c47745d7891e01c2280c80f1051035e06b87c7040904763a286470e3e140405f8733055e1d843b286ab07ba23fc36d820704121c24336805508da05ec005875305320d2404c85870b9a175415e83f30aaa0ff416b816302d2056420184210bae13540f0809f02e902660bd846d00aa241c461400b862e1ed404c811d122a002c06448ff8ec21d9435587330a0202fc46ec16707ba0754236817b0406155c2ad85c509c61414463c8ff07e5231623588dc8bd70f74236817b0bea1c841ff45018e660abc3dc833f0ea60c3c23187610eca1aac1ee82990bd619b410486db08da075414081670a0215222f5c29907ba1d1438f863d00aa13d434686db040e1c242f588c30b9a0fcc11d81630d81230e0bd846d00aa157c29e8829040a20840c481df02d2073c0e3877a8bd705ec23683dd0e8a191c38f824704aa241c3b485d50bd516f621584250b791ebe05387ae812f027c04b47c1862e1f021f2c48f091612341f2469b8d3623123cbc283122d07de01e81f68ed711b43b54481899a1e5a0f1c48103c5072e17981ca915f1d2445745f98c3a17e243ac4cd10e922a623a88c2812f078404b46e99152231a1f2c6e907c90abe02282ae924f04ec26c457b8e96003c2bd41eb83aa02b40f58202924b157c27f47af86f61eba491c53d030924860e985c2923f09242f745378a6e208a3c6c78d0671206e23b8249103524763cf849e853b0a740b883f28af71d2c00c80170af514e61b78538921b15bc13d434b80aa0d2c48680d70056023426d491b85320cb248cc0a710850c0e181813b079923e648488f8922f0a5c14e877489e70dbc279855490271de42fe8812922b0cdc19a82e7054d244e2348257086e12c2488c1330c9d1696053837b0b4a0caa132c46b04ca13841d084b284e30bf417d84be835b04ec1388215029e06b43c2447f89fa147c3e280ed08fe085a487c3a9091a130a40dc1dd1052206c24d44f5869213d2431c0b3014a19923ddc47110c51c463b187350eaa211c36e46838d061c421e1c7bb0785235618b838711a9243602a834b01b10a36167801700320a3c14683ab0675242e00c890a817b005c00780bc9217005c00782cf03ce0a42484c47308221262480c32d08b2) (ReplayFast.packedGroup 6 0x8a4038847d00de15242fd82810fca1d82020c1d5099601042b5856d00de1dbc23887a90d810106265862104ee09e41f586c0805f010402b87fd041219c401786928083082402b87fd062e132c0208255023208462b580e10db1046644c867481c31e2c2808871059501be12a892c8083015c3fe82110d1600be12a8317099604cc13c856b0ada1e2c3b788c50efa02fc04d833d034e0cdc1ac83b500de0464070802f0081084612a84cb10fe155c3c5876f0ad620ec11580711132178440c41c38266132c15d411385ae0b0a02bc0570d2e1c04089825f0dbe08442638709044e070c363421180ae084410486c68423015c0ea870104221c24238876d0cf2044c12f86df0d2e0dbc11487090d66242c24d421180ae1c04089825f0dbe089c36386970387075431586f70dfa1c1c38286fb055e059c1ee88dd0532084405f83f30ba20cfc3bf888b061e12ac22f411380ae1c0434b87070c561bdc37e82090d8e21fc38286fb0422155a02bc4cb02261a8c12a805702661e4414e405782261a8c06580570d560a741b7847104aa132c24d85fb0c0e18043c586090ae61684462860b10fa12c413c8801037204ec1de81c280af044c3388057053a0e7412a86a303aa1aa4353869d055e0f7414c8341067602fc18785310aae090427d86ff1019015e0898057053b08243494057822619c435481130196015a14ac31300b9070e30e869f09b2142c02e80a30385015e3518255052a04ec09481d50c3a1a6434f84cb0d4e1a7415783dd05320d141e183bb06da0efc1e385490afe170c3ec81ef057a0a740ae80a3099e015a1e3c1d50f16074c305817f08f50eee1a283bb0b3a0ca21e1c30f08aa0cfc25980bf0c26157c29843bb868a04ec094825509961e2c304860b096605fc22a847b06020f0a14ac4cb101e090437f4113852a044a15dc2790ada17f43dd4295852a15942658255113215ac154c78b10fe1d4214ac4cb026609543c883710576032c10486d902f60e841ce82550c461b2436b82950552235c25442bb84aa132c15d88990ad614043a842bb85760dc412a81330996082436c85010d9a16d41a283c68577095409984cb03aa111c40781810f19044e15d8685022606b4345825512a61a22089c2bb022606b6104867482271a1433d86810c32095426581d5022606b430d868d00e208ac33942bb84aa132c1f382bb0ea611c42ac887d09620eec2b2c2090da50eee1cf87530e6e1c3c12a84cb069e23d430389311106100c1b983bb0a4e1e342ee81790749156612a84cb0c2615cc31086b911ea08ec36942bb87ce159415d85590b73082436c4559899616e4238836f103601c411282958d92188c1ce825509961b34157834506820cec05f830f0596155c2ae85590ef216ec307832906060a5446645b984121b6a15dc4cb02260e841cf876504aa075430d86c110fe1564307822900e211f415d84b08227095426581128acb0f9c2b28255099616e430687648b730954265817b0a0217ec2ef8071044a16e436d45df88fa0b143db84b28b730dbc44145658996102412a81d50c361b043a286470e3e06b411480708813095447a861310f908461a2821087cf095426583e7045a01c423e84090c2612cc11f86d30ea225443a7440983ba09542af85b887cf132c1f3822d00e2077412a84090f1615ac44a894c881320a411f86d887cf253c1d0839f05e6095426580cb03aa08b4038847d11ea184c25882bb03fa10ec1628833105205dc1f384ff050e0c4c31c856487cf132c20483a50bbe179c1f382cd02ce1d2a15dc47d04aa075430d85570f161dbc297856b0f361f6410b8215116e028c0ab840b0575254e0b381d502f621fc1ee85570ab61dbc2e285050bea12a419184fa92a307541ce817b10fe0abc2ab855b0676141418783dd095213ea4a7c255099608b4038847d0966184c2b9889511ea253611f82410d5d0666265847106de126c3038573116e154c26c8199011d18361b7887d0c1a17f44414935862621a20d6c4cb08fa12cc0d68612911705ec4454791816624d413c42a987ba05ec41482cb03c202fc02e83410a120aa446883ff0f2223ae0b488ea8843020c1e642c38586108207bc0f70651249e1138070920702cc3be42cd82520b323ccc79911050e6e1cd84b083fb00ec01e81fc854f00c4153411388e20dbc48140238b9e1e2c12a817b10521404165876b03be0784089843700ba1424286802309a123ae15083f28397102c0e548b58d7a0a6435a45018f161824280402389fa073c0114035922a00d419b46298c521382092c37b024a181c44146a183ae22d2229c45708a61a82446c7610e7a18fc38b888d0d11233e11586ae901f09e42b5856d0c121dbc40781ec911b132c3dd8607024b15cc2a98124835b132c0d6480782be1fc431041ad849e06b2092c125015f02bc0ed888c824b22dc0928279100e09f232ec3dd0cb9159e0e784d8835b075c2b985530ace06b413c4853877a09e23fdc39f10a51d2e3a582f885731fec15c48038ba20a64401428f84f209dc04281c502790a2e147828a919b132c25889130862072a254c45309520ff2452c3e3086213ec45248b591ee2062453c27704f2073c09e407f80fe04f2442c3970af521be213859a907709dc13c81c9026619ca405c8b50325201e0e78718824b049409884d8815f)) (q (ReplayFast.packedGroup 6 0x1c0c380881f0a9215442b086090d2e20c41a380ad0c561bdc09b809d06e20db433c822d0dbe11f40eb8811096612c40da81ca813b02b41a38831026e1e74440862b0dfa0cac04f830f08ba115425984b10742027433c822d0dbe085c40880ed036a146c270409d825e236a043c02f0276021c332874d0ea6095404e40a98fc624f204ec47109961cdc38786370f421ef42b5856d073e18243b785fd096224c4441840305be164c2c680a902ba056c0b5809d09b505760f7858d083e05740b88173013b17a404e82a483df059c0af841e810f04ec04381ef0eb6095417c43b5860e12ba17cc0ad05f21df21c9c471099215ac2b686090bfa221c258893106ce0ddc218841f02e2066217cc471099215243b886090ade1804258827904ee24c444181b3026a049c16f840306ce22b214ec4c90d0e18d4147c37b0f3109ee23884c90a921dc4304856f0c0212c413c88b7115624c4441812709c20b7c20183670a4d07be09d808704aa0a3a047c04901b1021e01786670cda0954265836f110617ec304887d074218142dd86070ae6185432d86610ca222dc05b8087011d06663b7888703de0d9c44e408f811e05940cc413b805e04ec332874d0272132c13d807108fa093c0eb82f90ad615b42b086090ede204425881b508161c3c31b874f0f3620640ae8171013a05b4003427b8e9a08b434280a504aa09ea09dc02f02760a721b9c8390e590d460e4815f0fe209d216bc311062603b214ec667052b1d5c35284f50e5904ee12a813b051f02b413dc1d5054904ee12a813b005e0904115864f0cae132c4318724827700bc329813b0c9e08b432b84cb0c2a196c330829c8277132c1a8410f8ede152a07dc1db04f502be14382830e1e20d432d402f805e0ed4042c02f0e160e4c356875d0ed213343a487230c96075404286070ae6154c47a88ed077e094412486c30dea08a43478133051d02161c9802f0ed21c2c3ae813b015e0dd4042868e815f1c2c09d86c3099a1d24391864b0fca126c24f86f508e611d4356829505ae0b84114868f02660dcc2b685710a461dbc44385bb01f602bc05083c9021e1474077437382661334476889904fa09440e784fd09b2147c057855109ca03f407d80a101dd0a5626682950ada1dbc1408762852b23b43a487230c960a5209dc1d5099a1d24391864b0fc60eec1b9836302750efe3d38762877713343f181d50e921c8c325849b093e11d420e813b8d5a1ea40e487710ade227a042c02f0d860e4c3b4870b03aa02143ae84cd0e921c8c079813b06be0dcc1b183bb0ad61e2c2b082290dea092423b85310e8612621ddc0b9066a0c3c0ea84cd11da08a437a824908ee09dc24c86ad077623d420284fe82771da4385875d099a1f9409d86f4852b0eec44f413b84521b0a042c02f076a00bc3aa875d010a0d1439a4085872600bc3b487550eba0dbc38584cd077e02142b6876f0bfa204c3ec83ed093d02160ea836f052a09ec26687490e46192c47683c70bf6181c302878b0aa616ec3ec877d02ba021426a825109b204ec34d827c878f13340ea836f052a09ec3a487230c96242424d849f08ea105c2c984db02ba20fc40643bb839e0eea1dfc02f0ec50ef63d38419123902160148531011a02121ddc1c7115d0e4e0178393076b082436e4393805e0e4c3568767055e1cd43b183a591ba0e6e05f87b8872700bc1c942c38146239416143938eaa07540f4875d0726090434780b303de15443ce871087271ab438586c303aa1ea42a784e302be0724411876684e3014c0fb41af926620a2042c27704f20ce404281af04e10a3e2b9855304fa02bc2b34107899211c40ea876d04aa229414785490ad617ec3ec877d020e24c4441802901460d9c1bb81730ff2053427f855f0c150a3e0ea82550f1618240e9860b07f212c2083c25504f20a3c08281070f6e23121c0c3190f4502de26580b683fb03b42908088816f17ec30386090ae6214c43e402b89960dbc44186050b760cf430085a10b1e095423885fb0c1212c415d86070ae61e2c0fe86f3010e06cc05b84e108ba23443f4802b06510d460998790853b0d4414e40b783fe02dc100435188fa075412a878b0ac218244628217008e12cc04883510c710a762a4856b0efa23b4051829c867b0e843f64295816a0a8414a87ad066109ee0518934810f04ec13d808707990a5605a88e0816f0aec05b832b08aa0a54258850d037213f205bc2bb011a0174284850d0a0e13f405b81b900560e6a161c0a311810aee17a82f309690a762a4856b0efa1f6413b80b502b607340e28784805f00bc14e82090da90a7601787030d4a0954108c75910fe155c3b782810ead06b629e802280af162c414402f80ae00bc34b831704121b1c37d82af0e0e1c1444488dc80831e2c304892b0a6100be0208255005e1aac0d681c30ce106b6020802f0996015c05c86ab08e20c5c0d3835f04121a4c03780e18bf6126a020c02f00ae0104108825509960c5c0d6856b01c21d940e1868a835b22640d6421180ae00bc020825509960c5c10486db042202e40d383810726166c20086cf0c460d7c12a84cb0c421abc13c88b7059a179c114807108e2095440d849b074a1a52020c255005e010414e856d0ede0a04446429d8996226434684cb04ee0fac13c404184aa015c05c81a706be0c5c01784cb0082) (ReplayFast.packedGroup 6 0x18040f681f31106117419286610cb61854176866905321f4c22788a9016a028c20b8411117216341f985e91241008e011869309920824328869d04aa03dc33886a90d4e022408c40238046032c137820d09920954043873d0c7e1c5c067875e810f132409284c901ee0a64043813b0d1608ec35f413b853201541a484c9027600fc14282f1019d04ee15c8398824b1cc4084c7270e1a18c406740d3825a029c06987aa8047095409286d90d92188c36784c9004611c401383b70211049612a84710992009c1db82090cd6185432d86610046042613b8279116e073c07587ab021204f443e81050c26157c16540eb8bf606b43034093812609ec40384f7103e07640b2839304f222dc4558948812711c401383b704ae0964075837706ce024c0e787191096137421883e30b66055c05684710275024e075836706ee096412b84710126049409a8719109613741f185b302aa055e0b281570a5617a4433831311ed05560568471004e0edc09dc1f30a9218241da412581d60d9c12c80ad08e2009c1db827d0fe615ac2b681650c121dbc25784f70bd216b4183409381d60ddc21884ad012503ae05684710936221c303856d0aa622ac27b889b103d024e12c8257049e02b40928471027604d442584e106ce0c4428d849b0bf6181c1ab855301d6024c27b413b84fa1fcc2b681650331033e12a8471004e0edc09d88b704f222ac09384dd0b66033c0aa85fb102a126c1bb87c5080612c430986110abe14143b54155860e1402067c3670622126c2fd878b0596033c0668518827711c42b5856d0f16182428085fd059612c424d80c308620ddc1b385aa823308ec3484109916e09e408488a6804715ac2b7885b0045034e27c80d281ef04b414740ef8f2a1eaa016c06302de012c01686f8813b0a641ee852f0b8a027410a40b78716128a055c3ef1202116c22c80f7042d02762aa819f07e502263f384190c02171c2aa40878fce10640b1851681070d9c24d4047844a19c2015c353062603ba013c0270d4a009c13784a5005e199c19080870daa095401586bb0392011c3ad823f0d0e18d413a856f09be232c3964047894a09bc1908087004e1b54017866704aa00ac35d81c9099224e43ab402b847a08ec14e875a804f09bc252802f0642021c023865500561b6c12a802704de12940178321010e020c023802b0db6095432a80890cea25340b186d681130d1c26580f3014e0dc408c81cb0275011e12a802b0112011c355809d047e01c40b58670808f02241a3813904aa00ac26587a10ade15c426f85bb05aa023c3fd809d00e205ac023409d844e02da044c02b010609bc252802f0cda194411e865302c619a2023c08909961e842b58609008e15bc42d85610f1611f438f868d015608ec0ee843b0d82085c0608155055900ae0158471013900ae24a826f094a0c8412a802a813b09542404083894a09bc190809d010502de0f782250d19027612a84a504de0c8404e80b68107020c08e40ab8996073c0e3815a811f02ac04740b784aa020c015c02f010e19b40e1836f0996220c05b802a813b11c42404083813a020c0b9819104aa1a94053812d047a1aec0e482750ade137c1b9419182e6020c11f868682e7020c04e822700e202240b5c371014e093c0b54089847e186433d8681102e089c038824f08fa04e41a384cb04f215ac2b8878b0ac218242dd804709621fec0ee843b058a03044088217037205440c880ed0a3a147c29084d509fa0224055817283df0dc4053816b82720d1c265889902e604ee2b885bb02720d1c265816b0275056e15d821302b6115c13241cb827204dc0e784df121905ce2b7857109be16ec21080d882d7132c1d0833d0dce16dc0aec7790fc104ee1a383cd0ff615ac2b6856f0c121de426f834705aa0aec06c833105a60a0c09d415b91a2084a09dc2b7060a165c2ca852709ce11e421a409f839218ba041c09d010e1b5404f8255004f132c041867506e2029c09c834704f215b42b785710a461de426f85bb01fa009c198408381e608b44a6807108fa04e41a384cb0d9e1b2431182790ad615c43c585610c1216ec0ee874708760b1406084b10ff6085c40881b901da0644366851f0a42022418184fc804f009c041409f813a021c36a8139068e132c3678623013e19d41b8813b11961b3209dc0a70a22137c29187790ade03f4198827d04f222dc455802705ba0724034409f899608b44a680710392093c310856f10b61b3402a818a813b00bc04386550ca2027c333823f0c9e0dc404e409f8cce0d1432f409d84aa199c26586150cb608fc113809d0c9e01c42b58571026611f430485bb0dce0f3432f830306022334335409d847a09dc0e48652810f00bc04386590e061c041a3809d0e12131c29c409d810e027c04e410f836e0ff204ec0870d2e021c04e802f0e061c0432c810f0cf208b412f86de821f0d1c0568371021e144428986fa813b021c04e809f8d2e059c3824083868e0cc41e680d901060b4c15b830500b613c42cc409d810e1c0401786590e060d1c05686f70dfa027440f85490aa2158430488310f3a220404f83c106e20ee40698679045a1b7c23e81d71022085c25c840b021602440fe409f805e19643818697103e15443ce8347015a0cc437d829b0656117441885490f161bdc37e813704250276043802f0cb2)))) (q (q (q (ReplayFast.packedGroup 6 0x21f4489839d06820cec05f830f063e1ac40bc80c9039e234408084e080bb12944368023000e1cac3a986a3055e132412a80550ea22084299878b0a020b2c1ce87b08083073c02e402f88fa04f2011c08b0d4e022c3af813100de0384017808b089a1294137808500461d840ea88ef070e0edc43f85570ede14bc067807108fa085c10a804108521dcc24284870bee02f42c1404190fe156c27185570ede05ec0ea873d0d7a1f340e4878f031a07cc0c1810301ea0102067c4890ee608ac21187cd0c9207cc04d8380811704c403780e1005e008c04580ce81d707240e7880a81bf013413840cf889a12941378085055e03ac3b2408b804604c403780e1005e1134252826f010a0f7406786ab0116037c3b984270852108c2b4824301720e0206fc387090a121c2fb8569017b037c45f408b870e08ac24486ff0ee61f6420784270846153c2b4877f0632022c1fa4023826201bc0708023005f02f436d826f094a11ac01782af01d71f0406d87b8817b1b6434982af09921b3c364862301d61ee444180db01790386070844d000e1d3c3518255089a001c14082a90a91038609881730da501be0988896804711c42648317004601bc1af80e0804711c4264844d062e069c04d8022826305cc098417987ba249441441318412199410481310cda194411e86530cd2095407b866a8263082432881f90cd619a412a81310ca6132418b833506be088c40d865682630724098403d807e00f41ff417388d6001a0b7c55503460fca0b5c41707dd05960078019052102a60e280a882b70d143fa415788da222a037c44d00dd0556141834a8293113447a413d889a1a8209dc289117104c62648938824f11342f7412583b60b0a08cc4cd1131044e226891e821711340f54109889a0522083c44d0a6102ae2268338813b0bac153408788b20cba03fc227119d017e1af832e80bb04c413e4041807201fa016c40d07d1009e0eb807080470954020877c803b075427b4007800e008c353801d005a1a4c056805d0aa2153c3ce877f0d3a0d2414c82f7061e0abc19f8845017e1bfc25b802680bb223c40f807104561bfa016c01d000e1a9c01182270d3a01c411f86710d5208f434883dd03ba029c096824f08fa0a64016809d0ada155c13a8747058a10ec0e681c502fa03042fc401d800e008c32886a7055e1aa41ee869d0532082434988fb0dfe08ac038801d004f0904338401d88fa075446f80b3017e1e6c2a4862703a5001e00e802300ba001c02f8071004e19fc04382410d69021e3978167103e15242b0847d049e075c10a82170c621c9c0568351031a049c09a84fd0a3e0b5c35083dd0e61009e011805d000e00743978167103e15242b0805f00e211f412781d7042a085c2a7877f0c621c9c0568495025a038c01387d5038e073c26e85db02ce1cc41ee893b07e6101c14f405f803a008c003822d0cfe04b4013822b0d69009e00e800700ba1cbc0b3881f0a9e138c05681c906a21c7425381670c621c3439380ad0ac61cc200ec02300ba001c056834909ea015402f807103ae212409686890482001c013802300ba02b402a834909ea0c8402f807103ae212409080cb092a04b4344838f003a1bfc043405f845a1a2411586ff09d50176003802300ba1b341138071049e089c038823f047a19fc35a812d039209d42b5878b03ba20a4398405d8046017436b810500e2093c23e86cf0c461b2424a805f129a02ac33a405f849e11f414c80550692009c1db81c902c618bc29985350a76216c3bc85c50a5a15bc3eb83f7057a09d402f85bf083604d42cb80c481570a6402a834904de03cc05388cb0486143c2888515033615843bc85c50a060cb40f180ab057a117408984070429041614c8349091208b433a80a7119614443bc85c506621fbc480405d844e01c412781050532017411f881701221a2a082c23f047a1a2435e812d11960724417405d84aa04b405388cb0a1e144426f878b0ef217142b782c50fae060413a4007804e008c003805d0e5e1cc4067c255012721fc2f6828080bb07a41db80cf0c861d0438d875f040a0a64140880d04aa075447d85490aa2153c3b8845907c20f7c3c585610f3a138c3bf856f118a182c3fb81790126017435f409385320724317841b04ea014c082813d0f8a02cc04940cf84aa21fc2ab876f05021f643be86ff016609043444007819e008c2dc800704121b3207bc1c902c606bc0ee8926800f001c10486d6800f05ec12a829907ba024407b822b00e211f40ee82c50aae156c29785c509f6079428282150aaa0fcc47582870732222c0da840702b200fc00340f784121aba067c0230caa08f4329865f0cd20a64335809187ba07240b182fb104501761158071042a085c0c9810b01221504285805c81270da4197408986fa1a0a043c055103e0f6c2a782730f9d008e08e8023010e032c2a24087810e008c12a80270d3e1a6430e84c9076e1aa41578107061e0cec1ce83c2810f008c04380890e621324084408983d2024c27a873d0111024e02a859e811302b4264875f0c7e024a043c087004501060208548810f0abc04387270e1a0d3c3984087804e07a4264826f010e245c0b3829901120d7c067839d0811033e1a080dd07a5022623884c50936116c30085c707e5021e23884c90cd60bb433483dd05320fcc2e685c70aa6) (ReplayFast.packedGroup 6 0x1a6054803b001e210413781e900d103260f480c8819b02fc0894069845a1fac03484230da2118418e83b106ba10fc26180f104d903261c787eb045a01a421180c90da204fc1d4890f11a606fc13640c9871e1fac116806908461b441d487b311a502a601d80a90cea01a4064800f108209bc11680cd07061284368843d01a322ec260811f0eee09b40de88fe819b1fac211859b08821182064c0a9007619d41c787eb0c4a01a4211859b0752234c21f8443028a0f52054c047015218d401d8671044e205c33b85d30d1503162118648815308fc01d408990821a2c1d588bb0d12155420784a30716022201dc03b0239014606488bb0b2100ee01d8019008e153402e872d0daa22cc3ac87130e7618ec05681d50212007406180c10a9215443c5852d0f3a012c055884902fa05fc09a85f30536014202ec4cd019901461988377018a0af2025c0510096017201dc03b0239023e3c482748077032c047868100761a1c26683470151023e0688047011d03361a38114811f00642a6822500e211dc24087130e7618ec39681dd00aa22cc3ac813b02f6033441481cf038e09cc2ab855b0aba035c29784e310620854410808f029e1dea09dc01908ee12040ee863b0e761c4c459875910360334414836706ee073c0e385570f1614bc2fe856b117a11fc24c87c5080a0792066c17b00aa00640c486b10a6614d442d80c10f16173c3bc856f10521dac13a845d03be04d4066832b065a0b641b3829b0ef610cc3ba4115803202a417782f30795034e41488d70ae903463388019019608940388477090200ec35240a98032003c05440c9871a2282054c13906de120413c8457089611d42b5856d0ae21e2c09e85bb040216bc43a80c30745020e0eb886880f309243764069884e0e5c3f54017859e005a032c3110655005e00b81648033092400c826f00e20194113811c80cb032c1064063910e15b200cc0c900320924038405b8cba058c49185cc808f032c01dc2af1059009626184c1075e251200cc247001e00641798749091e009401d873b0272089434080a702e500ee00781050e9100660078019004a123c0c08735069200ea012c00f004a1cd41a486ad0077089434780a706f6232c288877906620a643b14025899a091c0078223098210bc3ff813b0d4a1d5c3ac84190f25006600c8139025a0484123800f00d2123c24884930eba1a3c2bd838d10790066023837b014e0064107800f004a0d1c372817301a615b408a803b04fa07340d881c909ba16cc05483a30582016a012c04706f6029c00c8247001e009413e81830c0615b420c84150a461de42fe80fd01061eac031846f08aa1f840a8832f069215da012c01903920734023837b014e083c123800f029606040a8805b01061eac24f80a908aa0694070811101fa13c406985250692137c2d080d1004a0cba02dc1b106f6029c2fd86070c0213a429485a101f203f4086819d034a0684031806509ba138427385790a362344276802b0b4a0cbc1a482a300b603440fd80790ef5060e1bb841d0c05011e023827d0ada17f404185710b76003c0c18247001e0064023827d0ada17f4034846f091e126420c876283070d1c1b787cb027a045437740478032072402340a9810602a420e849e8303123c35640a983921a6430e80a882a31c4c3ff872280d3089434787ff0d0d0066123801902a215b403481b104f90546053800f0dca0542012c02500b505462fe87ab08de088c36187ff0d7501a600c815106f6029c034827d0ada1de42fe87e10f5501a6069803b06f6029c0c086070c0213a429485a101b203f41988081003e0b74034418181a600ec1bd80a70f56127c3f085a709d214a406c80fd0102007c170806881a7034c22a87ae82e71b942db87ca82a30d1c0078247044604ea0a5c64b020a18ea09ec5fd01061de424d849f1026163c23982db09ad04ee36186bb020b123c3ff408388ea020a081c13b07e50406080813b07e61b841f7410186ce22c204ec0b303e5022e00880090b6101760ff820102fe05f43bd403382c610b2017c0f70d75008e00c867504521aba00cc225044619ca00ac0550031003e0078023019605cc39486a2801f008c065826f041a003c01180cb094a040c007805d0046005426581730e99005600a805502e61d3c3a68139047a022c35c401582e61caa007c05d0046032c1378033020a001c017800f002900be011825500ba027402a810100e211f43a786d30c6e1cdc3a8816700ee075c1ee893b005e15242a7856109c61dfc4088217030e0fcc203809506a605443cb4105889a11a436c410180aa08b4082844d000e1d3c342812d00320402082c6d7020a1b4a04ec6cd0e561134003403380ba008c252886d027a001c11e872b044e1d4435c805500e2072442a4015862e1f0446a83870b7a00cc19982c9100a0ba404e82e3002904f60fc87c08263059c3c3807782ce206200cc1c90f8e18ba007c48901960e1c11687730e7e0c6c18c842708460b3c03b800f00320a2a081c2af0dc5040611586b881eb0d8c070c41d082a164a045c1630115031627385950189033e1ce87b48193032c44b40bd82961522045c1c910b90176011878300b901be14b8417089d0176252886d00ba008c06580070c6e1cdc387872b0ea61d3c35182af00aa1324238816904aa1d4404c817b0c26)) (q (ReplayFast.packedGroup 6 0x19040098009002219f427a858504621892012c633002e187c3208013002200242d483dd004a170400c82990c2e08240284045808a002a028c4d30c49010e0228043120901361b38064805f01544104025808a010c3dc401780de005c1058706802f1d7c00b8765004a1bc423b813f0db2075c3a08643005e1aa403b8205023e15243b884110f1615842b788bd04c6092448380ab042a05dc075402f804a1bc400b8765027e1b6426487670d5201dc2a8854f0f3a1dfc0268751027e1aa410286d900de00bc3ac87410c861cc414c83f30fee116424b8417065e02d405180b302061a2c1a6814307560142026c02f0eb2005c3b284c90ece0abc3df4025827a123c017875900de02840a1813f0db2005c3b286450d521d7c102814b009a0d7c2f886b70049013620c804c814304fc05b826f002e0914322800f0ece09ac35b802f0eb201bc0a3864503a20c2c05085f110f612f41d482e50b2102de0178759001e04143b340a1828e162200bc00f0ece120c017875904de005a037c6a90cd61ca43a88731027e0bf436c406386de1f92029c24d049618a43f2403b80761632017c731027e1b643af86a902ce014c37881d700c61a2c0f68551106200bc38381f5041619aa031c02f0e0e08e43b28731027e1b643af86a902ce014c37881d703da1dc4300854f0efe15444188477005e1c1c03182350d7d018e3af86a9027e1b640b3802f0e0e1d0438d86430832104c05b87f707e212741e0829706c6164c10581550cd5014e0178707043e00bc383868b044208743b286bf0ebe10641ba813f0db21aa40b3804d906e20ac3d4404183ae0862017c75f0d521cc4017868b026604fc36c87410e36059c3ec854f0ee2138c2b7804d0142010435f81c9011e061413a825301bd010609f86d901e61d443548167005e1a2c39887d90a921e2c15780410736041a020c13f0db2059c3ec87710c0215bc3a0871b0c86094c12882490de208ac3b284cd12120dac03780410f89013609f86d901e61d443548167005e1a2c09987310fb21dc4300856f055e1d0438d8643009a1afc0668765099a0dd4031890906d601bc02088ed04a21f12026c1670fb21dc42b7854f0efe151c271855109ca04cc0e481350826023c0c2827500a601340db825303ee1f141b280e701f1033609f86d904561ee406686f081e71d7c09f86d9005e1a2c059877d0aa21e744238730805f04fc0798751029a1bc436c87410c861d7c35487310532059c1a28125103215442a7879d0efe0d5405a8323005e0ca2079c14901e61ff43b241498d52052435f81c9027e1b64398814d0de219ac098875e829309043b280f3899a05343788477027e1b64354873103ae03cc3a0871b04921d7c102814900ee01bc49786070a921f943c5856106c61d0c083414d827e1b641168765099a1aa40ea875f040a07b44978419029708a435f413f827e05161048728827f1d441038707003204fa04bc78b1066136426a80e5012d04fe104866a827b003c3b340f5899a0dbc1de40db893603d424c4085889a0c7419d83a707620212064c0db067d031e18f80c7067d0236064802904be10ec1628811096202340a683788277009c0f64135883606a416e83f682630154098411f928e114c22d854281ef057c0c240a9826a1b1c10480a90e521c02054c705026a1b1c10486590d2e1bec02a80f70e06047c05481390e0d03de38281350d8e1a5c10486590df60d2402a82af0e0e198c0bd882d0e1604e407b80a904761b7c33c81dd04be029c0ba847d02f202fc313413987ba0a6417d8820826b1a5c38287070df6059c14083dd0a92153c2e784e30efe231a08fc6fb0e0a13d433e86c7047619e208dc4ab03a504562fa854f0efe138c0b383dd0bd6208415883f28227169c2a9890281ef088c05440f1826609f2077c3470a71035e0078755003219ba068c08107c903261308215036a12c205bc419104902a638286b302c61a5a04cc2490bb1023e0b3818a80d70bd40358438811309440e2827680d3133412488650f2a046202ec7e50f3e1e6a025c0190f061a8a023c22500e100ee0b8881c805f0db41b0832702050066017800f00321b74190893e8033003c017801900761d7409c805d0ed208f435686c3039209d42b784df0e6a215c427403b801e00bc43686ad001e1cd402a8349055e1c8c32687490c9600643b18767053202640bd80910b0e17342ea86c3057a15540ab82ff081e10bc22481c103a21ac41d687b0805f09bc065820d008e00ec00c804b047a00bc398872f0d3a03dc35a402f805e1aa43af867d0eb100be0968019005e01a4053812d00320f7433e884305321a442d385a30ae61dfc0b7827480d31a9c35e805502f60724047402f8eae00bc352404b808e153401d80a7025a006403480890152012c46c86aa8153029c389873b0c761d6c3ab86a506f60a6404c85a706610226396805d0e6501a63ac805d0ec9012e266804a80c7018c13c404b86f609e4025815d0ad9005e3ff83ab11a606fc45d8069011209b408d82af0686119418e8016811301a41d588bb0ffe0a341be831d04360d72034c427016d012e0778278807702a4226803b0032003c034867b0d02075400e85490a9e1e2c3bf867f01121a1c345804b11c501a6054803b00d209bc0078841019207a41c18397045a1b4421e842301a1) (ReplayFast.packedGroup 6 0x502046c08d0171016e0e4805a811b111403c808d097e22ec246859a817301f405c808b06b212f400d82e50b3502e6157800701ba0d0203ec42501d1015e12384cd00fa106405c835f103601c402b8119004502e603e841900ca133412380b9103601c411486750232015e2b5856d0f1617f402b40b986de0dd405c86d280fb133400786dd0d92188c27986d300fa0d7c1ba80b98cea02e40d3407d899a091c40d849f00e217ec3038601004a1e2c2e785730b8e01f4414815711da09dc38a83f103c206cc085816909a1043e11b8064820306ec08740a3813a028a073c459062605ac0804029804200a40c340a186ee17fa032c6910142019407386af0d6a13d435e40e780ca032c050820701cd057633e86e881431ae43c1806481370abc0504065802e019435c86530d7a082445a83dd0d5e1bfc47d40658ca6005c35a806504161aca032c6bd07ba1a4400786c304121abc37f811500ca024c47d809b085e091c14985e3098105561bf84870e7100b6016846682a3104420b8014829f15442a7879d0efe240208fc417023d02ee1ee816081430c5c0a4409d8142027400940738ed202ec03983170b7902c60b1865d10a200ba043c0b10542021c475414d829a08fc36e87350176128c1ca82410eaa1b0c00b876307ba0a640b688fa829b108c356814d045a1bd405d823f0dba1d8c251840f1276005a0a6c3831109050e03984a2827f02642f6881880d71d5403586eb091e027c369875501a30194430809280d7027c36981670c6e075c0328281012605ec40484030a9e097412d84e300d6034441140e9887a22ec045814081c30384461409f8412040c38081430d721a8c33280170e9e1cac02a809f0a6a171432e87530392215411386ea81cb0394074813e8287088c37581030e0208f43a9847703ba092400b86a30286040c38088290f1615ac00787550f4a1d3c00b82af02970334187814980f60cea0a1c2090cc9050600d84488237094408f4103802e050c0ea86a30416199422681410eaa1d3c1ee81670e560abc017810311ba14cc05f85cf067e055c187811a828f0b9405b4103820621fa0a1c2070da5050600b86a30e560abc3a783dd0416081c33286d300aa05ec0ea88dd07ca02fc299833f0f16173c2318266807701ec261401580760052019c03b0065016601d8058808b00ec02240438076010a06dc03b01b5025e01d809680a700ec029410180760402070c03b01c104fe01d8774827b00ec1664135807623e2033c03b00cd04c601d889e806f00ec01b412b8076228a08fc03b0f89045e01d84dc822300ec27e410b80761382082c03b09b1038e12f8345103202cc1b885490aa2049c07d878b0ac220c43ce82c5042e07d4198817701c60a6c3e141038f9200ba079c68509ee193a073c65300321aca01dc03b01ce1b3a075c07b1175039e10382090dfa198400c87290e6d037e03d84be81b300ec47840cd88da05e205bc3b7061902d61db82c6800f0f5c00340ab87a2001a051c3d9000d02860a38006813b0504003408f8616001a046c3cf000d022e1d7800681030ea4003407b8756001a03cc309000d01de1c2800680eb0e240034073870e001a01dc0170d3e1cf4226803b12821752032c2810e42055a01dc3dd05e20bd41fd40158076107a003c0170d4a1d5c39682af002a1b5446e80bf0f72001a019c2810a9e138c2a4878b02ce0f74028803311f501461ee816711f9001e003868700ca014411486ec80a3005436a80730e061a94107805080e72324032400780e61d34003890301660dec35285510f3a1d5c0b3854f0efe23cc14c872c80bb075c23b844d0fca017426285fb0f161584304808c80cb0194039c0150da901be157833a80cb1aec00386a50fb6153c3bf80170cba1d5a02fc0b306f621a200ac0150f061d3400c86ca802b082433340078eb6001c36a823d0d761d5c113805f0e06001c36a82090cce1d6c11f86350d4a01e400a872c80bf001c36a82330eb5016606c80d502561dea019c2a10089001e02c874d0eb60194019806f0d0e1a943ab80b3089a001c3ae8167013a15442a7879d0efe1cb414c83f707e6103c22c805f0fd501be12086ba806701943ab86a501fe153c2718033002d0196381820b00b2199c14a874c80b31d6c02c800f0e06005c11c868704161cb4032866680db08840384065814a1d5c08a86a480b31d6c02c866700ca01c403682410d0e029411b8703009618d4396805503ae217c05f82af0f7101b63ae875b00b2199c03280710d7601b4381804b03921cb4098875680db09fc0eb87570f4e15242e786a508a210bc0ab801680cb088438180590cce012c1168687014a08ac35d872d0eae072427780550a9e138c047405984161c0c35281d500b21aec0e4815f002e1d5c29b87a680b31a9410587030456014603c8210808b05ec0ea844d040621fc088882307ca06c40408058808705ec1ee81d5089a02b408585c90bd621e406185490a9e0aac2e784e30afa22441f2804f09b900260048116804b002435b401b80120742009c00900f500463f0849c801301d4039806d001200443e8864d001e18b4105804480231914004864d001e18b431980110c4a004c056820b0c2d004e30f81150c810046004864d001e081c3164009804a082c00980090022010c00d80250c66187c04587290b82))) (q (q (ReplayFast.packedGroup 6 0x3243da8085034e1ee401a8915066e0ecc05f803105ce15a42458247020e155c3b780ff0036023c0408089016e02343bb401982f61a62004c1c901ed000e35184a50e9e01ac00b4001802a1294394801700021a8c035800280030054054800700ae1ca401d836f00121334000849f0832000a000c0150152001c02b872900760dbc00c86510012000401b81c9099a181c2b980f10c9e012c0234001839213340af80590b16181c2b9853d0001002600a80a900ae1ca401d80190ca2196c30a8007099a0024010803701b2000a034c3b10b0101660af81c903da153c3b884e30ade0006000818a80af1ca400b8015000602a4004805900e20194106809f00fa015a02cc729000e0054054824903ba005c0348021013e006402b823f00b101a600a820c80b324443c7404b899a0924310403b8cda00643a9400780b20054003820c8013197c00c872a800f001c01d82af0155001e15780ab055e016401b8015010a03ac12380170096016401b800700f2024c2c14007802e012c02c80150152001c090809d001206fc134844900e21b442e9807e800f01ec003404b802a02a402582af0ca2052403d8463097e0d0422280dd000d01661048729002a02a404f80190412015c010800302c6029a026c729020500561058015040e00dc02c8729020601a400b4015840e00dc02c8729020602b4026801707ba00544a1810f02da018a026c72902061a74021c017007f02b42f5803f02ce010a00ac0ad03aa13d41a482990c3a1a64092877d0fbe15440a788730f3a104420b804d002901a632882ed0cbe045405d80b30b9a193c2a9821f0275018e05d87810b91016602c8207006d0166353820b00c61d8400b810f10e61cbc02c81d50cd221dc01740638d4e082c33487290206005c0bd81d5126e113439782af00aa0d240ba80bf06820cfc03d830f11d10166394893680430164010400380061d3a010c145013e02a400c802100c60824336406380ee01c40318019010e01a4104864e810f025404d805901520254104807700e2018c0108059013e0064327809f003209240ee80570cda0dec23b865b0c2a005c04c85570a5e1de42e285fd042e127400184170822029c043815901c902ae2318148814f005c32f80bb0b861e2c2e7809902ae01c4217848f01bd000e0018704812b082404a80a38e52035a04ac2070151019611580648123066c3e6401b80360192047c87b00c902360cb806481170904032408983560192040c42500c901fe215806480ef088c032406f846a0192033c22900c9018e11d806480b308bc032405387ba0a641a2836f03aa03ec27988a911f603d40a84045850a0a241ff402982f6055c0b385d50aa6157c29e85f500520112010c23d00c9007e2668062800b1d8c0078704800700643344001899a21ac0af81c9000a007c000854700062062002c4cd0111000601c81c9099a09f4094886b04ee03c40af801f021604142a3853f000200142f481ed00071dc43008002803f057c2a787d88007133413b827d025200e4085853f000204f407887e30006001406d847501c204c2002c10b0a7e001415f80670329000e266844d103211dc0eb80bd00a5000601c84cd00060004010801f03e6153c3b885470c0206543f1805280af012c3284023802e008c02b87290da5015e34986d700ae058c02c40578d9a1b5c011865500ae1a4a02cc6930dae05640b480770046195405386d70d9a0d243498055055e00dc36e86c900de035402c80bf086e0cfc0ab830f100501be01186550d261b5c037851080ef00dc36e800f0dd21b1a037c5c50ef200dc36e800f0d8e1b341a486c90c460a642f287d71236058c073810f0db500de0118693041a1b3400b8023006e1b5c037865501621ca403b40378046195401b869280ef0574369406f8caa01bc00c86c7055e052403d8463125101be04d86d2806f1b6c24186d7006e01bc369814302aa108c437406f8db61b5c00c86c7046e01940b186cd002e015e02a8138806f1b3436d86930f061b4c00c86c7046e01940b180170176172c3ce8919047219d2012c21d00c9008e01286d70d9a1b24311801700ae1b74349820b0d8e01fc36d80230d8a11dc0ee8249013203342ab830f0a5e17f4037807b042e133401b813506a6025418a4023891e1304222843f087a123c260842f02ae05ec36d805b00ca1b243118023045201dc05185d10bfa17542b984cd06ea046443588ed093e24241b58251023d01de260842f02ae17442fe85d50ae61b6c364862306b6166c16880810da601dc266811910d623b4484836b0235020619080b5007501fe36e86930d9a1b5c00b8451085e110421e81570fd617541ad855f0b3602641c880710da601fc03ec2990121009636b80250db6015c36e869304161b1c123801700fa058c032822b0852253436287770fd619d404c808d0ab61e2c09985050ad609d40ab81c1085e051c224407d8d9a091c10586c70d26005c157807d1042208c0e48065045610a44a686c50fd619d40ee809906be023406985570aba056c09982b5056616ec36980cf078901f615785330a6a1e2c2e282cb017602fc3dc86d280af003c02b4025804a015e10586c6804b091c36b86cd001e1b7400b82af0d2605ec02b805b00ca023403e808f004a1b1423b81dd029501f6055807d011612f4040859b0856) (ReplayFast.packedGroup 5 0x2c0068103015a1134007872f03aa01541a48017055e05ec0ba80bf067e0c3c087894300be01bc344400f8012001401080230016003408184f50085003600187288017001401080230012000c00080a9001e035c3568763002e059c1ee82af0e6a015418b87b90fba02fc03a868f025a029442c400580060004002800b0152003c03980d68017005c10380230012000c157800d00261cbc01f800b0205004e0068017040e008c4398009005e14d43b782070046075415780090006002c08180ad03e1003600b8207004621cc00480030d4e1a743948103015a018a002c0170002003401182070152001400786ad02f6016a006c1e90012000c106804d10e6207c2a7877f001a1dfc271865d005e1cba006c69d01761a9a004c0030cd2000c000866f001e02a4328801707ba081c011816702f6252c14085490a9e173c271877f07fe0f941f982b10cbd001e26380ee8007000410580a9000a003c35682090046005c0548001001e1cd415788dd017e01443dc806a800300040018209006d000e00180070012003400b83dd00261a7414c88fb02da022c3388113108d004e00684830012034400b400d8012000c00080cb001a18c434e8033002d00360018007023a00540548009002e0d14266836f0532204c2e8844d001a0064022400d868a13341b78299102617441ee844d007a014a004c6a703aa00340048003000e0054054801f0ec2004c00a80a9000e000c004800d003e1d8403281c90f521dc42b7802906be154427285490b9e083c31f844d026602cc07c827501fa006c086806108b200ac00b851f02020442014c48f045a1fac34480c5026601a413a401f899a1db402c80670d11003600180070e5e0d1422b8455001a239c00dc0090006001c39783450ec221a41b88013845a1a22006c457000602cc3448009000e0054054822d0ec20164033400980e200540548003000e005c353813f013202442ab876f0bfa240c00f868901161d82001c001002a000c1048037055e00a401d848b0002000c00480150eee00a41578209006e001c18b80c9018e1ed41d9803b122a12f425d8013059200340de80b703ce00b422440098006000400b80290d4e05ec104803703aa0abc00a80a9009620a42ad84e3008e09ac18b80c9007600d448a83370062002400d8081011a0222023c003000200a41048037055e0054023404b800600040148209006e0abc00a8247008f122c01dc317019202140d3833705ce160a014c001041200dc00b80cb002a02a401d86310d3a00a4049842f048e09242eb84c08077000c0008209006e00ec00b82af074900ee00082af041200dc0038015062e)) (q (ReplayFast.packedGroup 4 0x15242a8878b0ac220c43ce882710661d1c09b8881015e042c08b851b0256003c12f843b042e0304076400f800a0d1c056801d0aa21e74440844d0a921e2c3a387710c021584000814d0ed20dbc474801105ae02840208407115d00360008003000a081c01180090206002c0ea868f08fa097c3278347015a186422680f3024e15242a880c101861e2c2b088310f3a20cc10b8137110203b428d810a8017081c01181d5000a000400182070046040c005800d025e0d1c4318009001e001c42480550e69003e0818001000600141038023001618f4006c66f0cda075423884c70ed9002e10380230006218c081800506e20024000800b0cde185432d81d5021e057c27785510f3a197c1a287e101c601b2005c2070046000c431810304420014097834706e200241038023089a01c4013888f010621342a4855108b200e4024804f09ca048c005810f10e6063c0bb815280170a1c04b40098006013410380230d4e001434e80090d56002c2a8879d108e224a005c0030ca2081c00e80228013000c32882070046001400080070d59001600280210046002c00781d50d3a1a9c00086ad001a040c0048017055e0f74009833f017e0094084825f00e1004e0058103000a0084011844d00120c3c17b810f0b3a250c23881d2801f002400280210046) (ReplayFast.packedGroup 2 0x2000c00280a30151001600187290002002c006868f0006193c0048005040e008c0818221000e1a32006c21f001300040018005040e008c004810303aa01c4006800f0cde185432d82390cda0dbc263805d02be1312007c071001a000c002820700460024081800b03aa11340568347003a)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h43 h58 h91 h94 h107 h108 h120 h122 h123 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u116 := (R (R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u120 (R u116 Z2678 116) 120) 124)
  have u114 := (R u124 (R u120 (R u116 Z2684 116) 120) 124)
  have u100 := (R u124 (R u120 (R u116 Z2690 116) 120) 124)
  have u84 := (R u124 (R u120 (R u116 Z2691 116) 120) 124)
  have good : Claims4 f s1724140 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R u27 Z1364 27) u28 28),Z2700,Z3876⟩,⟨(R u7 Z340 7),(R u94 (R u92 Z1644 92) 94),(R u57 Z3124 57),Z3969⟩,⟨Z705,Z2022,Z3390,Z4070⟩,⟨Z971,Z2362,Z3653,Z971⟩⟩,⟨⟨(R u1 Z37 1),(R u94 Z1530 94),(R Z2777 u56 56),Z3902⟩,⟨Z446,Z1732,(R u94 Z3204 94),(R Z3989 u84 84)⟩,⟨Z758,Z2117,Z3449,Z4100⟩,⟨Z1088,Z2392,Z3710,Z1088⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u94 Z1546 94),(R u120 (R u116 Z2886 116) 120),(R Z3928 u114 114)⟩,⟨(R u27 Z496 27),(R u37 Z1882 37),(R (R Z3259 u123 123) u128 128),Z4015⟩,⟨Z791,(R (R (R u107 Z2221 107) u108 108) u123 123),Z3521,(R Z4122 u115 115)⟩,⟨Z1182,Z2451,Z3769,Z1182⟩⟩,⟨⟨Z261,Z1568,(R u121 Z2939 121),Z3949⟩,⟨(R Z594 u108 108),(R u37 Z1915 37),Z3333,Z4051⟩,⟨Z876,Z2330,Z3589,(R Z4156 u114 114)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u57 Z2497 57),Z3822,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u124 (R u92 Z1436 92) 124),(R u37 Z2712 37),Z3880⟩,⟨Z360,(R u37 (R u1 Z1678 1) 37),(R u121 Z3138 121),(R Z3974 u114 114)⟩,⟨(R u7 Z714 7),(R u120 Z2051 120),Z3424,Z4077⟩,⟨(R (R Z995 u28 28) u52 52),Z2368,Z3661,(R (R Z995 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z43 1),(R u94 Z1534 94),(R u120 Z2794 120),Z3908⟩,⟨Z454,Z1765,Z3225,(R (R Z3994 u84 84) u115 115)⟩,⟨Z768,(R Z2138 u58 58),Z3458,(R Z4104 u100 100)⟩,⟨(R Z1102 u30 30),Z2411,Z3733,(R Z1102 u30 30)⟩⟩,⟨⟨Z155,(R u27 Z1554 27),(R (R u120 Z2909 120) u128 128),Z3936⟩,⟨(R Z540 u91 91),(R u101 Z1892 101),Z3268,Z4020⟩,⟨Z805,Z2238,Z3563,Z4130⟩,⟨Z1193,Z2459,Z3780,Z1193⟩⟩,⟨⟨(R Z270 u5 5),Z1594,(R u57 Z3010 57),(R Z3954 u114 114)⟩,⟨Z609,(R u101 Z1937 101),Z3339,Z4055⟩,⟨Z880,Z2336,Z3613,Z4167⟩,⟨Z1288,(R (R Z2537 u114 114) u115 115),Z3830,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1461,Z2758,Z3884⟩,⟨(R u1 Z398 1),(R u101 (R u65 Z1704 65) 101),(R u121 Z3149 121),(R Z3980 u84 84)⟩,⟨(R u7 Z722 7),(R u57 Z2070 57),Z3433,Z4086⟩,⟨Z1032,Z2372,Z3668,Z1032⟩⟩,⟨⟨(R u65 Z68 65),(R u94 Z1538 94),Z2817,(R Z3915 u100 100)⟩,⟨Z458,Z1822,Z3233,Z4001⟩,⟨Z772,(R Z2143 u58 58),Z3488,(R (R Z4109 u100 100) u115 115)⟩,⟨(R u7 Z1137 7),(R u107 Z2420 107),Z3756,(R u7 Z1137 7)⟩⟩,⟨⟨Z159,(R u27 Z1558 27),(R u57 Z2922 57),(R Z3940 u84 84)⟩,⟨(R Z567 u28 28),Z1905,Z3319,Z4024⟩,⟨(R u1 Z823 1),(R u37 Z2291 37),Z3569,(R Z4135 u115 115)⟩,⟨(R u120 Z1212 120),(R (R Z2482 u108 108) u128 128),Z3786,(R u120 Z1212 120)⟩⟩,⟨⟨(R u71 Z321 71),Z1614,(R u57 Z3106 57),(R Z3960 u84 84)⟩,⟨Z629,(R u37 (R u7 Z1971 7) 37),Z3359,(R Z4060 u115 115)⟩,⟨Z884,Z2342,Z3618,Z884⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z2563 u52 52) u58 58),Z3841,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1472 u30 30),Z2771,Z3897⟩,⟨(R u65 Z415 65),Z1726,(R (R Z3180 u30 30) u58 58),(R Z3985 u84 84)⟩,⟨(R u71 Z740 71),(R u121 Z2096 121),Z3439,(R Z4092 u114 114)⟩,⟨(R Z1075 u69 69),Z2378,Z3696,(R Z1075 u69 69)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u94 Z1542 94),(R Z2829 u56 56),Z3922⟩,⟨Z479,(R Z1842 u52 52),Z3237,Z4008⟩,⟨Z777,(R Z2168 u122 122),Z3512,Z4115⟩,⟨(R u7 Z1148 7),Z2438,Z3760,(R u7 Z1148 7)⟩⟩,⟨⟨Z163,Z1563,(R u57 Z2926 57),Z3945⟩,⟨(R Z572 u28 28),(R u37 Z1910 37),Z3325,(R Z4029 u115 115)⟩,⟨Z868,(R u101 Z2304 101),Z3575,(R Z4148 u115 115)⟩,⟨(R u57 Z1244 57),(R (R Z2487 u108 108) u128 128),Z3816,(R u57 Z1244 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1629 u28 28) u30 30),(R u57 Z3116 57),Z3965⟩,⟨(R Z675 u30 30),(R u101 (R u71 Z1997 71) 101),Z3384,Z4066⟩,⟨(R u27 Z922 27),Z2347,Z3641,(R u27 Z922 27)⟩,⟨(R u94 (R u92 Z1326 92) 94),Z2607,Z3868,(R u94 (R u92 Z1326 92) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R u27 Z1365 27) u28 28),(R u37 Z2703 37),Z3877⟩,⟨(R u7 Z341 7),(R u37 (R u1 Z1666 1) 37),(R u121 Z3132 121),Z3970⟩,⟨(R u7 Z707 7),Z2029,Z3395,Z4072⟩,⟨(R Z991 u28 28),Z2365,Z3656,(R Z991 u28 28)⟩⟩,⟨⟨(R u1 Z38 1),(R u94 Z1531 94),(R u120 Z2781 120),Z3903⟩,⟨Z450,Z1735,(R (R Z3205 u122 122) u128 128),(R Z3990 u84 84)⟩,⟨Z759,Z2126,Z3452,Z4101⟩,⟨Z1089,(R Z2404 u43 43),Z3712,Z1089⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u94 Z1547 94),(R u120 Z2888 120),(R Z3929 u115 115)⟩,⟨(R u27 Z499 27),(R u37 (R Z1888 u5 5) 37),(R (R Z3260 u123 123) u128 128),Z4016⟩,⟨Z797,(R (R u107 Z2222 107) u123 123),Z3522,(R Z4123 u115 115)⟩,⟨Z1183,Z2456,Z3775,Z1183⟩⟩,⟨⟨Z264,Z1569,(R u121 Z2940 121),Z3950⟩,⟨Z602,(R u101 Z1932 101),Z3335,Z4052⟩,⟨Z877,Z2332,Z3591,(R Z4157 u114 114)⟩,⟨(R u57 Z1253 57),(R u57 Z2499 57),Z3823,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u124 (R u92 Z1439 92) 124),(R u37 Z2716 37),Z3881⟩,⟨(R u71 Z368 71),(R u101 (R u65 Z1692 65) 101),(R u121 Z3142 121),(R Z3975 u115 115)⟩,⟨(R u7 Z716 7),(R u120 Z2057 120),Z3425,Z4078⟩,⟨(R (R Z996 u28 28) u52 52),Z2369,Z3663,(R (R Z996 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z44 1),(R u94 Z1535 94),(R u120 Z2795 120),Z3909⟩,⟨Z455,(R Z1787 u43 43),Z3226,(R Z3997 u84 84)⟩,⟨Z769,(R Z2140 u58 58),Z3469,(R Z4105 u100 100)⟩,⟨Z1125,(R u107 Z2414 107),Z3752,Z1125⟩⟩,⟨⟨Z156,Z1555,(R u57 Z2919 57),Z3937⟩,⟨Z546,(R u101 Z1895 101),Z3274,Z4021⟩,⟨Z811,Z2241,Z3564,Z4131⟩,⟨Z1194,Z2460,Z3782,Z1194⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1595,(R u57 (R u27 Z3012 27) 57),(R Z3955 u115 115)⟩,⟨(R Z620 u5 5),(R u101 Z1938 101),Z3341,Z4056⟩,⟨Z881,Z2339,Z3614,Z881⟩,⟨(R (R Z1309 u28 28) u30 30),Z2547,Z3833,(R (R Z1309 u28 28) u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1468 u30 30),Z2760,Z3886⟩,⟨(R u1 Z404 1),Z1712,(R u121 Z3150 121),(R Z3981 u84 84)⟩,⟨(R u7 Z723 7),(R u57 Z2074 57),Z3434,Z4089⟩,⟨(R Z1046 u5 5),Z2373,Z3670,(R Z1046 u5 5)⟩⟩,⟨⟨(R u65 Z70 65),(R u94 Z1539 94),Z2819,(R Z3916 u100 100)⟩,⟨Z459,Z1825,Z3234,Z4002⟩,⟨Z774,(R (R Z2164 u108 108) u122 122),Z3508,(R Z4112 u100 100)⟩,⟨(R u7 Z1139 7),(R u107 Z2427 107),Z3757,(R u7 Z1139 7)⟩⟩,⟨⟨Z160,(R u27 Z1559 27),(R u57 Z2923 57),Z3941⟩,⟨(R Z569 u28 28),(R u37 Z1906 37),Z3321,Z4025⟩,⟨Z833,(R u37 Z2294 37),Z3570,Z4138⟩,⟨(R u120 Z1224 120),(R (R Z2484 u108 108) u128 128),Z3789,(R u120 Z1224 120)⟩⟩,⟨⟨(R u71 Z327 71),Z1626,(R u57 Z3110 57),Z3961⟩,⟨Z652,(R u37 (R u7 Z1973 7) 37),Z3372,Z4063⟩,⟨Z887,Z2343,Z3619,Z887⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2565 u52 52) u58 58),Z3854,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u94 Z1476 94),Z2772,Z3898⟩,⟨Z440,Z1727,(R (R Z3181 u30 30) u58 58),(R Z3986 u84 84)⟩,⟨(R u71 Z748 71),(R u121 Z2100 121),Z3443,(R Z4093 u115 115)⟩,⟨Z1076,Z2381,Z3701,Z1076⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u94 Z1543 94),(R Z2830 u56 56),Z3925⟩,⟨Z482,(R Z1843 u52 52),Z3253,Z4010⟩,⟨Z778,(R (R (R u107 Z2217 107) u108 108) u123 123),Z3514,Z4118⟩,⟨(R u7 Z1149 7),Z2439,Z3762,(R u7 Z1149 7)⟩⟩,⟨⟨Z164,(R u27 Z1564 27),(R u57 Z2927 57),Z3946⟩,⟨(R u92 Z575 92),(R u37 Z1911 37),Z3327,Z4032⟩,⟨Z869,(R u101 Z2310 101),Z3577,Z4151⟩,⟨(R u57 Z1245 57),Z2488,Z3817,(R u57 Z1245 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1631 u28 28),(R u57 Z3117 57),Z3966⟩,⟨(R Z676 u30 30),(R u101 (R u71 Z1999 71) 101),Z3385,(R Z4067 u100 100)⟩,⟨(R u27 Z926 27),Z2348,Z3645,(R u27 Z926 27)⟩,⟨(R u27 Z1358 27),(R Z2615 u52 52),Z3873,(R u27 Z1358 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R u27 Z1366 27) u28 28),(R u37 Z2706 37),Z3878⟩,⟨(R u7 Z342 7),(R u37 (R u1 Z1672 1) 37),(R u121 Z3136 121),Z3971⟩,⟨(R u7 Z710 7),(R Z2034 u56 56),Z3401,(R Z4073 u114 114)⟩,⟨(R (R Z992 u28 28) u52 52),Z2366,Z3658,(R (R Z992 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z39 1),(R u94 Z1532 94),(R u120 Z2783 120),Z3904⟩,⟨Z452,Z1756,Z3211,(R Z3992 u84 84)⟩,⟨Z761,Z2130,Z3454,Z4102⟩,⟨Z1092,(R Z2408 u43 43),Z3713,Z1092⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u94 Z1552 94),(R u120 (R u116 Z2891 116) 120),(R Z3930 u115 115)⟩,⟨(R Z515 u43 43),(R u101 Z1889 101),(R (R Z3262 u123 123) u128 128),Z4018⟩,⟨Z799,Z2234,Z3524,Z4128⟩,⟨Z1184,Z2457,Z3776,Z1184⟩⟩,⟨⟨Z267,(R u27 Z1571 27),(R u121 Z2944 121),Z3951⟩,⟨Z605,(R u101 Z1933 101),Z3337,(R Z4053 u100 100)⟩,⟨Z878,Z2333,Z3593,(R Z4160 u115 115)⟩,⟨(R u57 Z1254 57),(R u57 Z2503 57),Z3824,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u92 (R (R Z1441 u84 84) u91 91) 92),(R u101 Z2732 101),Z3882⟩,⟨(R u1 Z389 1),(R u101 (R u65 Z1698 65) 101),(R u121 Z3143 121),Z3978⟩,⟨(R u7 Z719 7),(R Z2059 u100 100),Z3427,(R Z4079 u100 100)⟩,⟨Z1025,Z2370,Z3665,Z1025⟩⟩,⟨⟨Z61,(R u94 Z1536 94),(R Z2804 u114 114),Z3910⟩,⟨Z456,(R Z1791 u43 43),Z3231,(R Z3998 u84 84)⟩,⟨Z770,(R Z2141 u58 58),Z3477,(R Z4107 u100 100)⟩,⟨(R u7 Z1132 7),(R u107 Z2415 107),Z3753,(R u7 Z1132 7)⟩⟩,⟨⟨Z157,Z1556,(R u57 Z2920 57),Z3938⟩,⟨Z547,(R u101 Z1896 101),Z3280,(R Z4022 u100 100)⟩,⟨(R u1 Z814 1),Z2276,Z3566,Z4133⟩,⟨Z1196,Z2461,Z3783,Z1196⟩⟩,⟨⟨(R u71 Z319 71),(R Z1600 u91 91),(R u57 (R u27 Z3014 27) 57),Z3958⟩,⟨(R Z621 u5 5),(R u101 Z1939 101),Z3351,Z4058⟩,⟨Z882,Z2340,Z3615,Z882⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z2560,Z3835,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1469 u30 30),Z2762,Z3895⟩,⟨(R u1 Z405 1),Z1723,Z3158,(R Z3983 u84 84)⟩,⟨(R u7 Z725 7),(R Z2086 u43 43),Z3436,Z4090⟩,⟨(R Z1049 u5 5),Z2374,Z3689,(R Z1049 u5 5)⟩⟩,⟨⟨(R u65 Z71 65),(R u94 Z1540 94),Z2821,Z3920⟩,⟨Z460,Z1827,Z3235,(R Z4005 u100 100)⟩,⟨Z775,(R (R Z2166 u108 108) u122 122),Z3509,(R Z4113 u100 100)⟩,⟨(R u7 Z1145 7),Z2432,Z3758,(R u7 Z1145 7)⟩⟩,⟨⟨Z161,(R u27 Z1560 27),(R u57 Z2924 57),Z3942⟩,⟨(R Z570 u28 28),(R u37 Z1907 37),Z3322,Z4027⟩,⟨Z865,(R u37 Z2296 37),Z3572,Z4139⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z2485 u128 128),Z3792,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1627 u28 28) u30 30),(R u57 Z3111 57),Z3962⟩,⟨Z653,(R u37 (R u7 Z1974 7) 37),Z3373,Z4064⟩,⟨(R (R Z914 u84 84) u114 114),Z2345,Z3620,(R (R Z914 u84 84) u114 114)⟩,⟨(R u94 (R u92 Z1315 92) 94),(R Z2566 u58 58),Z3861,(R u94 (R u92 Z1315 92) 94)⟩⟩⟩,⟨⟨⟨Z35,(R u94 Z1528 94),Z2773,(R Z3899 u84 84)⟩,⟨Z443,Z1728,(R (R Z3183 u30 30) u58 58),(R (R Z3987 u84 84) u100 100)⟩,⟨(R u71 Z749 71),(R u121 (R u107 Z2102 107) 121),Z3445,(R Z4094 u115 115)⟩,⟨Z1079,Z2382,Z3707,Z1079⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u94 Z1544 94),(R u120 Z2834 120),Z3926⟩,⟨Z487,(R Z1844 u52 52),Z3257,(R Z4011 u114 114)⟩,⟨Z780,(R (R (R u107 Z2219 107) u108 108) u123 123),Z3515,(R Z4120 u114 114)⟩,⟨(R u71 Z1163 71),Z2442,Z3763,(R u71 Z1163 71)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R u27 Z1565 27),(R u57 Z2928 57),Z3947⟩,⟨(R u92 Z578 92),(R u37 Z1912 37),Z3328,Z4033⟩,⟨Z873,Z2325,Z3578,Z4152⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u57 Z2490 57),Z3820,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z334,(R (R Z1632 u28 28) u30 30),(R u57 Z3118 57),Z3967⟩,⟨(R Z678 u30 30),(R u101 (R u71 Z2000 71) 101),Z3386,Z4068⟩,⟨(R u27 Z932 27),Z2358,Z3651,(R u27 Z932 27)⟩,⟨(R (R u27 Z1362 27) u28 28),(R Z2616 u52 52),Z3874,(R (R u27 Z1362 27) u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u124 (R u92 Z1433 92) 124),(R u37 Z2710 37),Z3879⟩,⟨(R u7 Z344 7),(R u37 (R u1 Z1677 1) 37),(R u121 Z3137 121),Z3973⟩,⟨(R u7 Z713 7),(R Z2035 u56 56),Z3413,(R Z4074 u115 115)⟩,⟨(R (R Z994 u28 28) u52 52),Z2367,Z3660,(R (R Z994 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z42 1),(R u94 Z1533 94),(R u120 Z2793 120),Z3907⟩,⟨Z453,(R (R Z1761 u100 100) u114 114),Z3220,(R (R Z3993 u84 84) u114 114)⟩,⟨Z764,Z2135,Z3456,(R Z4103 u100 100)⟩,⟨(R Z1097 u30 30),(R u107 Z2409 107),Z3715,(R Z1097 u30 30)⟩⟩,⟨⟨Z141,Z1553,(R u120 (R u116 Z2897 116) 120),Z3935⟩,⟨(R u107 Z523 107),(R u101 Z1891 101),Z3267,Z4019⟩,⟨Z802,Z2236,Z3531,Z4129⟩,⟨Z1187,Z2458,Z3778,Z1187⟩⟩,⟨⟨(R Z269 u5 5),(R u27 Z1572 27),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3953⟩,⟨Z606,(R u101 Z1936 101),Z3338,Z4054⟩,⟨Z879,Z2335,Z3596,(R Z4161 u115 115)⟩,⟨(R Z1282 u91 91),Z2511,Z3825,(R Z1282 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1447,Z2753,Z3883⟩,⟨(R u1 Z395 1),(R u101 (R u65 Z1703 65) 101),(R u121 Z3144 121),Z3979⟩,⟨(R u7 Z720 7),Z2064,Z3432,Z4085⟩,⟨Z1028,Z2371,Z3666,Z1028⟩⟩,⟨⟨(R u65 Z65 65),(R u94 Z1537 94),Z2806,Z3914⟩,⟨Z457,(R (R Z1814 u100 100) u115 115),Z3232,Z3999⟩,⟨Z771,(R Z2142 u58 58),Z3479,(R (R Z4108 u100 100) u114 114)⟩,⟨(R u7 Z1135 7),Z2418,Z3754,(R u7 Z1135 7)⟩⟩,⟨⟨Z158,Z1557,(R u57 Z2921 57),Z3939⟩,⟨Z553,(R u101 (R Z1904 u69 69) 101),Z3317,Z4023⟩,⟨(R u1 Z817 1),(R u37 Z2278 37),Z3568,(R Z4134 u114 114)⟩,⟨Z1199,Z2463,Z3784,Z1199⟩⟩,⟨⟨(R u71 Z320 71),Z1606,Z3105,Z3959⟩,⟨(R Z625 u5 5),(R u37 (R u7 Z1962 7) 37),Z3353,(R Z4059 u114 114)⟩,⟨Z883,Z2341,Z3616,Z883⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z2562 u52 52) u58 58),Z3839,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1470 u30 30),Z2770,Z3896⟩,⟨Z410,Z1724,Z3172,(R Z3984 u84 84)⟩,⟨(R u71 Z739 71),(R u121 (R u107 Z2093 107) 121),Z3437,(R Z4091 u114 114)⟩,⟨Z1058,Z2375,Z3690,Z1058⟩⟩,⟨⟨Z87,(R u94 Z1541 94),Z2824,Z3921⟩,⟨Z461,Z1831,Z3236,Z4007⟩,⟨Z776,(R (R Z2167 u108 108) u122 122),Z3510,Z4114⟩,⟨(R u7 Z1146 7),Z2435,Z3759,(R u7 Z1146 7)⟩⟩,⟨⟨Z162,Z1562,(R u57 Z2925 57),Z3944⟩,⟨(R Z571 u28 28),(R u37 Z1908 37),Z3324,(R Z4028 u114 114)⟩,⟨Z866,Z2299,Z3574,(R Z4147 u114 114)⟩,⟨(R u57 Z1242 57),(R (R Z2486 u108 108) u128 128),Z3813,(R u57 Z1242 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1628 u28 28) u30 30),(R u57 Z3112 57),Z3964⟩,⟨Z659,(R u101 (R u71 Z1988 71) 101),Z3382,Z4065⟩,⟨(R u27 Z919 27),Z2346,Z3632,(R u27 Z919 27)⟩,⟨(R u94 (R u92 Z1325 92) 94),(R (R Z2567 u52 52) u58 58),Z3866,(R u94 (R u92 Z1325 92) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u94 Z1529 94),(R Z2776 u56 56),(R Z3900 u84 84)⟩,⟨Z444,Z1729,(R (R Z3184 u30 30) u58 58),(R Z3988 u84 84)⟩,⟨(R u71 Z751 71),(R u121 (R u107 Z2106 107) 121),Z3446,Z4099⟩,⟨Z1083,Z2385,Z3708,Z1083⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u94 Z1545 94),(R u120 Z2841 120),(R Z3927 u114 114)⟩,⟨Z493,(R u37 Z1874 37),(R (R Z3258 u123 123) u128 128),(R Z4012 u115 115)⟩,⟨Z788,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3519,(R Z4121 u114 114)⟩,⟨(R u71 Z1175 71),Z2450,Z3764,(R u71 Z1175 71)⟩⟩,⟨⟨Z247,(R u27 Z1566 27),(R (R u57 Z2929 57) u58 58),(R Z3948 u100 100)⟩,⟨(R u92 Z584 92),(R u37 Z1913 37),Z3331,Z4050⟩,⟨Z875,Z2329,Z3579,(R (R Z4153 u114 114) u115 115)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R u57 Z2493 57),Z3821,(R u57 (R u27 Z1250 27) 57)⟩⟩,⟨⟨(R u7 Z339 7),(R u94 (R u92 Z1633 92) 94),(R u57 Z3123 57),(R Z3968 u100 100)⟩,⟨(R u94 Z690 94),Z2011,Z3388,Z4069⟩,⟨(R u27 Z935 27),Z2361,Z3652,(R u27 Z935 27)⟩,⟨(R (R u27 Z1363 27) u28 28),(R Z2618 u52 52),Z3875,(R (R u27 Z1363 27) u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724140 ok1724140)
