import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2478369 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102266124582956) (lf 57349) (lf 57349)) (lf 58827831877675) (lf 15906611405) (lf 69826438324327)) (node (node (lf 11879456905) (lf 125357748158536) (lf 11879456905) (lf 11879456905)) (lf 12953460881) (lf 9076798001593970114710) (lf 17114816747)) (node (lf 119307280507017) (lf 139101174472885) (lf 69825498701915) (lf 3195157)) (node (lf 35736342749213) (lf 117111747322053) (lf 495453140528414790) (lf 3318163))) (node (node (node (lf 319495) (lf 109963242962996) (lf 319495) (lf 319495)) (lf 59926672416805) (lf 12396644407632502292496) (lf 1908945)) (node (node (lf 46731190509587) (lf 17046683727) (lf 46731190509587) (lf 46731190509587)) (lf 101716973625493) (lf 6241869907) (lf 16980484285)) (node (lf 10404369013426501148690) (lf 69823350956063) (lf 140202699612319) (lf 3227941)) (node (lf 88521357631641) (lf 126458200178887) (lf 15638257893) (lf 10469212167))) (node (node (node (lf 9887797121270329483268) (lf 117660227125306) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1433647) (lf 102157552558725185994768402) (lf 2023635)) (node (node (lf 117108525703317) (lf 139653010145376) (lf 117108525703317) (lf 117108525703317)) (lf 12416622745) (lf 68725718605909) (lf 2089153)) (node (lf 86322065875085) (lf 140200551866527) (lf 8302034753247350751392) (lf 3211583)) (node (lf 1400997) (lf 8560262138234951729288) (lf 7449960491) (lf 85772107743256))) (node (node (node (lf 1433759) (lf 139650862661696) (lf 1433759) (lf 1433759)) (lf 1071961176731410602) (lf 9002984002601856041108) (lf 2023655)) (node (lf 1253401) (lf 855787295844155546) (lf 123709890978005) (lf 3350935)) (node (lf 4228112411) (lf 12953460897) (lf 55531981545509) (lf 3178833)) (node (lf 12148121765) (lf 1925327) (lf 16980484331) (lf 94568469331996)))) (node (node (node (node (lf 1161964988953313284) (lf 11543371820) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 102816082665643) (lf 663631) (lf 16040943847)) (node (node (lf 1543675923) (lf 14227767375) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 123709622509769) (lf 16846119099)) (node (lf 101715631349897) (lf 139100905971885) (lf 69825498701855) (lf 3211543)) (node (lf 35736342732825) (lf 116561924391109) (lf 495452590436827174) (lf 3244397))) (node (node (node (lf 40133852274697) (lf 117659824472116) (lf 40133852274697) (lf 40133852274697)) (lf 486415151055323148) (lf 15101206729) (lf 1007699)) (node (node (lf 46731190542357) (lf 125358553464916) (lf 46731190542357) (lf 46731190542357)) (lf 1098981675520925844) (lf 8255168603) (lf 69827243663455)) (node (lf 119857371906203) (lf 11732696719070832476190) (lf 1843297) (lf 3260711)) (node (lf 123705863954585) (lf 44535120437257) (lf 1908967) (lf 12885426183))) (node (node (node (lf 139271) (lf 138550948364346) (lf 139271) (lf 139271)) (lf 7449485359) (lf 1744981) (lf 1126035163149254866)) (node (node (lf 116558702772373) (lf 138553901154406) (lf 116558702772373) (lf 116558702772373)) (lf 12953526453) (lf 68725987057749) (lf 16980385985)) (node (lf 121506572181645) (lf 1581121) (lf 7181492323) (lf 3350935)) (node (lf 29140078338053) (lf 630851) (lf 9224444023324234498218) (lf 105563317338136))) (node (node (node (lf 3288473613) (lf 14227767363) (lf 3288473613) (lf 3288473613)) (lf 1369121227842879504) (lf 52232641470487) (lf 8389615723)) (node (lf 18143619751945) (lf 106115557187765) (lf 123709890928845) (lf 3293449)) (node (lf 6375858207) (lf 680003) (lf 486445941139456036) (lf 3162451)) (node (lf 161631296610310) (lf 6241787981) (lf 139104127639725) (lf 10469531676)))) (node (node (node (node (lf 2483134469) (lf 123156845821996) (lf 2483134469) (lf 2483134469)) (lf 12550791339) (lf 1712335) (lf 140203773485287)) (node (node (lf 1812127763) (lf 15033172047) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 123709622493337) (lf 68727664902236)) (node (lf 7969822186296669536392) (lf 9298023808194401697964) (lf 105784551419033653416149022) (lf 3244315)) (node (lf 53330676293661) (lf 1630279) (lf 1108013067185963206) (lf 3244399))) (node (node (node (lf 110511187435657) (lf 138550545711156) (lf 110511187435657) (lf 110511187435657)) (lf 130303739125901) (lf 8265082710607389065360) (lf 679987)) (node (node (lf 29139004465157) (lf 123159664394326) (lf 29139004465157) (lf 29139004465157)) (lf 12752191638) (lf 14832853147) (lf 69827176415294)) (node (lf 51129505521685) (lf 140200686117051) (lf 53332622934096) (lf 3309867)) (node (lf 123705863938201) (lf 468418346611163144) (lf 15638241481) (lf 1695751))) (node (node (node (lf 385031) (lf 12885549120) (lf 385031) (lf 385031)) (lf 7449468967) (lf 50583239802948) (lf 16443547861)) (node (lf 47830433718291) (lf 1531963) (lf 68725987057693) (lf 3187075)) (node (lf 8117414157133615939724) (lf 4362584096) (lf 1876195) (lf 3211591)) (node (lf 1315079681447600132) (lf 745539) (lf 68726792478765) (lf 13892780056))) (node (node (node (lf 5435957257) (lf 15435874371) (lf 5435957257) (lf 5435957257)) (lf 12953460911) (lf 47834259308566) (lf 8523833435)) (node (lf 13745371906056) (lf 103916399665325) (lf 121510330736797) (lf 3326221)) (node (lf 10671579287) (lf 55531042054213) (lf 134705812644005) (lf 3178845)) (node (lf 101166882259080) (lf 7315497029) (lf 16980484301) (lf 116558702215196)))) (node (node (node (node (lf 4630814725) (lf 139649520484396) (lf 4630814725) (lf 4630814725)) (lf 26941055131685) (lf 1712209) (lf 1958065)) (node (node (lf 1220629) (lf 15435874383) (lf 1220629) (lf 1220629)) (lf 29140413874196) (lf 1008925627905540248) (lf 8389492828)) (node (lf 32437673631771) (lf 35738356244527) (lf 140202833862871) (lf 3211553)) (node (lf 53330676293649) (lf 98531217821735768159698950) (lf 7047274597) (lf 3252619))) (node (node (node (lf 24740957921293) (lf 109963645616186) (lf 24740957921293) (lf 24740957921293)) (lf 8707655931444491223180) (lf 5704933395) (lf 2007267)) (node (node (lf 83417800140907063963435012) (lf 139652339056726) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 135252682408086) (lf 1810525) (lf 9408965512754617893054)) (node (lf 414348759850500108) (lf 12819325103) (lf 53332488618016) (lf 3260721)) (node (lf 123705863905425) (lf 119310502109321) (lf 7315742819) (lf 15301640199))) (node (node (node (lf 9961593105864873607174) (lf 123158187999296) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040468655) (lf 119311307530437) (lf 17114783975)) (node (lf 10671562903) (lf 549471593488007194) (lf 68725718491165) (lf 3260675)) (node (lf 2214846491) (lf 12953575601) (lf 1876069) (lf 3244363)) (node (lf 1876133) (lf 1695949) (lf 68726792233005) (lf 125354526933016))) (node (node (node (lf 2951695242168969035784) (lf 13893173320) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1450157) (lf 8191327264458147414166) (lf 17114833147)) (node (lf 84122774184073) (lf 139100906021037) (lf 9298167940976811344028) (lf 3260687)) (node (lf 14966579351) (lf 55531042021381) (lf 9003056068993060733092) (lf 3342685)) (node (lf 127555698294920) (lf 14027432133) (lf 139104127590573) (lf 126454307012636))))) (node (node (node (node (node (lf 155653) (lf 105564659515436) (lf 155653) (lf 155653)) (lf 1342130966160048171) (lf 14832738445) (lf 69826438291503)) (node (node (lf 14026940553) (lf 126457259802696) (lf 14026940553) (lf 14026940553)) (lf 1581233) (lf 123709622509781) (lf 17114816731)) (node (lf 88520954912905) (lf 106115557073053) (lf 53332690034719) (lf 3227925)) (node (lf 35736342749209) (lf 125907840344261) (lf 495453140528414758) (lf 3342687))) (node (node (node (lf 581639) (lf 12080242740) (lf 581639) (lf 581639)) (lf 59926403915789) (lf 14027432137) (lf 1908913)) (node (node (lf 46732801122323) (lf 17047347326) (lf 46732801122323) (lf 46732801122323)) (lf 103915996881045) (lf 8255152219) (lf 16980353213)) (node (lf 102815008792731) (lf 69823216705583) (lf 9371954918371161129118) (lf 3309861)) (node (lf 106113677910173) (lf 1646665) (lf 128108608659657) (lf 11543085063))) (node (node (node (lf 95118293082253) (lf 123157785346106) (lf 95118293082253) (lf 95118293082253)) (lf 3288719403) (lf 14430150867) (lf 2056419)) (node (node (lf 117110136316053) (lf 126459138850916) (lf 117110136316053) (lf 117110136316053)) (lf 1581241) (lf 51133398294557) (lf 17114603713)) (node (lf 103914654638229) (lf 17114325167) (lf 1859683) (lf 3244351)) (node (lf 1859749) (lf 8560262142083443769480) (lf 4501501009324950700074) (lf 94568200896536))) (node (node (node (lf 113261375897744) (lf 13422362691) (lf 113261375897744) (lf 113261375897744)) (lf 1450033) (lf 9003002017000365523092) (lf 2023639)) (node (lf 18143619768341) (lf 1126004373065261226) (lf 139103053766869) (lf 3178761)) (node (lf 6375596059) (lf 7121298999747529801888) (lf 59930430971941) (lf 3211601)) (node (lf 15369347237) (lf 128657491869900) (lf 15906726061) (lf 98966515908636)))) (node (node (node (node (lf 1409359877) (lf 13892943916) (lf 1409359877) (lf 1409359877)) (lf 12550774955) (lf 647239) (lf 17114718439)) (node (node (lf 1812111379) (lf 14228774996) (lf 1812111379) (lf 1812111379)) (lf 3557187603) (lf 123709622509721) (lf 9372081034554964132026)) (node (lf 119309428072601) (lf 139100905971869) (lf 69825364451415) (lf 3227927)) (node (lf 53328528777241) (lf 125358017413317) (lf 9076870068535266394310) (lf 3309933))) (node (node (node (lf 9739988966106397196292) (lf 123157382692916) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 486415151055273996) (lf 123709085524113) (lf 1007667)) (node (node (lf 29138736029701) (lf 126458065109076) (lf 29138736029701) (lf 29138736029701)) (lf 1098979476296204436) (lf 6376087579) (lf 69826438225983)) (node (lf 119859250970779) (lf 12953575611) (lf 53332690051153) (lf 3309863)) (node (lf 123708011454623) (lf 468418346611163204) (lf 15638257865) (lf 548871))) (node (node (node (lf 253969) (lf 139650460008506) (lf 253969) (lf 253969)) (lf 4228243499) (lf 51132995624981) (lf 16980549861)) (node (node (lf 116560313385109) (lf 139653412798566) (lf 116560313385109) (lf 116560313385109)) (lf 106115288703129) (lf 53332555767837) (lf 1843393)) (node (lf 6936696433977169445004) (lf 35738356162593) (lf 13060772241828668530754) (lf 3178821)) (node (lf 55528894341157) (lf 745549) (lf 1941613) (lf 10201096216))) (node (node (node (lf 5435957261) (lf 14362001475) (lf 5435957261) (lf 5435957261)) (lf 11215908654132681342992) (lf 52232641372183) (lf 8389615707)) (node (lf 144128933447761928) (lf 106115557187757) (lf 139103322218709) (lf 3326217)) (node (lf 10805829787) (lf 811075) (lf 468429893160960036) (lf 3227987)) (node (lf 11879620745) (lf 7315529805) (lf 16980484325) (lf 109961632350236)))) (node (node (node (node (lf 4630618117) (lf 125355869110316) (lf 4630618117) (lf 4630618117)) (lf 15772115115) (lf 1695943) (lf 9372022478413690945710)) (node (node (lf 3422740499) (lf 15034081376) (lf 3422740499) (lf 3422740499)) (lf 29140480991253) (lf 119311307448473) (lf 8389607532)) (node (lf 7969822190145161576584) (lf 9298023808194401632412) (lf 105785658228184424664121374) (lf 3277083)) (node (lf 35736342700049) (lf 56630687899719) (lf 1108016365787996358) (lf 3285391))) (node (node (node (lf 13490069641) (lf 139650057355316) (lf 13490069641) (lf 13490069641)) (lf 130304007577741) (lf 1728595) (lf 67076786634802)) (node (node (lf 46731190509573) (lf 125358687682646) (lf 46731190509573) (lf 46731190509573)) (lf 16510337208) (lf 16846151899) (lf 69826371108926)) (node (lf 144131132739452940) (lf 12953575599) (lf 53332622934048) (lf 3326251)) (node (lf 106113677893777) (lf 468418346611146760) (lf 1908937) (lf 14227767303))) (node (node (node (lf 385055) (lf 13893107776) (lf 385055) (lf 385055)) (lf 7449600047) (lf 50583239802900) (lf 16443547829)) (node (lf 47830836387863) (lf 549473243359494186) (lf 68725718556749) (lf 3195139)) (node (lf 8117414155484147122316) (lf 35738289045536) (lf 15772475619) (lf 3227975)) (node (lf 1315106069726666756) (lf 876611) (lf 68726792429645) (lf 116558433779736))) (node (node (node (lf 3288604689) (lf 16912449603) (lf 3288604689) (lf 3288604689)) (lf 1450159) (lf 51682885550102) (lf 8523833403)) (node (lf 17593863946248) (lf 103916399665309) (lf 139103053717661) (lf 3162383)) (node (lf 12819095707) (lf 46734143692805) (lf 9003074085041039229124) (lf 3195229)) (node (lf 127555698294948) (lf 7315628109) (lf 16980484269) (lf 117658213859356)))) (node (node (node (node (lf 2508919334607006007301) (lf 102266661453876) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 24741897609229) (lf 53331750395977) (lf 1941737)) (node (node (lf 29138736029715) (lf 15436734566) (lf 29138736029715) (lf 29138736029715)) (lf 29140413874196) (lf 1008925627771322520) (lf 16980599021)) (node (lf 32437539397651) (lf 35738356244511) (lf 123710025162911) (lf 3244321)) (node (lf 87045020344130017658339344) (lf 127008023060679) (lf 57731273498697) (lf 3187075))) (node (node (node (lf 24740957888517) (lf 12482895930) (lf 24740957888517) (lf 24740957888517)) (lf 8707709976289488486540) (lf 6107619411) (lf 2007251)) (node (node (lf 83418980732527781374738436) (lf 125359358771296) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16510337174) (lf 53332555817045) (lf 2089213)) (node (lf 414348759850450956) (lf 12819325087) (lf 15101321437) (lf 3309873)) (node (lf 123708011454617) (lf 8560262142083443769540) (lf 7315742763) (lf 15435874311))) (node (node (node (lf 1302673) (lf 125357211287616) (lf 1302673) (lf 1302673)) (lf 12819226795) (lf 9003002018649834406084) (lf 17114783959)) (node (lf 14429659287) (lf 105016045559979) (lf 105180088500219139439820828) (lf 3285391)) (node (lf 2214846487) (lf 12953575585) (lf 59930430972003) (lf 3260747)) (node (lf 12148121765) (lf 1794253) (lf 13429720636300764741676) (lf 126454038577176))) (node (node (node (lf 9731940489) (lf 116561655005256) (lf 9731940489) (lf 9731940489)) (lf 106114751766673) (lf 9076798002144061571222) (lf 16980599019)) (node (lf 101715094462613) (lf 139100906021021) (lf 9298167940976408625308) (lf 3293455)) (node (lf 14966841503) (lf 97926090784102505085681668) (lf 9003074083391570215076) (lf 3211615)) (node (lf 1044936280432214152) (lf 14832738501) (lf 130307497500845) (lf 138548935098396))))) (node (node (node (node (node (lf 548869) (lf 11543273516) (lf 548869) (lf 548869)) (lf 1342130966965370923) (lf 8707854109071898083468) (lf 13503516619794991923246)) (node (node (lf 11879587985) (lf 138551887888456) (lf 11879587985) (lf 11879587985)) (lf 1450129) (lf 119311441764553) (lf 17114816699)) (node (lf 101715094446217) (lf 139101174472861) (lf 69825498701911) (lf 3277077)) (node (lf 53328528793625) (lf 125908377215173) (lf 468430992672604198) (lf 3309923))) (node (node (node (lf 1122313) (lf 13893009460) (lf 1122313) (lf 1122313)) (lf 216197523944275980) (lf 15101206733) (lf 1071986469257216176)) (node (node (lf 15944596496389) (lf 117661971955796) (lf 15944596496389) (lf 15944596496389)) (lf 846777897163456660) (lf 6241869851) (lf 9335178535360133824700)) (node (lf 120407194837147) (lf 69823216705567) (lf 9371954918370892693662) (lf 3211559)) (node (lf 123705863954589) (lf 44535120453701) (lf 15638257893) (lf 12080021511))) (node (node (node (lf 112711552966797) (lf 125356808634426) (lf 112711552966797) (lf 112711552966797)) (lf 3288719399) (lf 14698586323) (lf 2056403)) (node (node (lf 117110136348821) (lf 138553766936676) (lf 117110136348821) (lf 117110136348821)) (lf 12953526425) (lf 68725718605853) (lf 2072801)) (node (lf 121506840682645) (lf 17114325151) (lf 6913040483) (lf 3277119)) (node (lf 15167996068) (lf 8560262142083443753096) (lf 16040943787) (lf 98966247473176))) (node (node (node (lf 1187857) (lf 647235) (lf 1187857) (lf 1187857)) (lf 35737416622125) (lf 9003002018649834291348) (lf 2056315)) (node (lf 13745439023113) (lf 1126004373065261210) (lf 121510733455517) (lf 3211529)) (node (lf 4228112407) (lf 565315) (lf 59930162274341) (lf 3293521)) (node (lf 15369412773) (lf 1679437) (lf 139104127639781) (lf 102265050841116)))) (node (node (node (node (lf 2483101701) (lf 116559775957036) (lf 2483101701) (lf 2483101701)) (lf 15772000427) (lf 778319) (lf 16040911023)) (node (node (lf 3422724115) (lf 14362001487) (lf 3422724115) (lf 3422724115)) (lf 3959840787) (lf 119311441666201) (lf 2072701)) (node (lf 6789122479188201341064) (lf 139100905906333) (lf 52232909938719) (lf 3277079)) (node (lf 35736342732817) (lf 125358554284229) (lf 1108016365787996386) (lf 3162479))) (node (node (node (lf 9740205138888510980100) (lf 125356405981236) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 103915728511147) (lf 14027399313) (lf 811091)) (node (node (lf 46730922074117) (lf 138552693194836) (lf 46730922074117) (lf 46730922074117)) (lf 1098981675319459988) (lf 4501428942933745877018) (lf 69827176546398)) (node (lf 1286173) (lf 106115691405487) (lf 53332690051105) (lf 3326247)) (node (lf 88521223381137) (lf 360328107062231048) (lf 15638241481) (lf 13422362631))) (node (node (node (lf 647185) (lf 12885450816) (lf 647185) (lf 647185)) (lf 7449468971) (lf 46734814781461) (lf 16980549845)) (node (node (lf 116560313417877) (lf 139654889193596) (lf 116560313417877) (lf 116560313417877)) (lf 12416622745) (lf 68725987057741) (lf 139654889996480)) (node (lf 8117288054694580748428) (lf 35738289045536) (lf 15504023779) (lf 3227973)) (node (lf 55528357404677) (lf 745551) (lf 68726792478821) (lf 109961363914776))) (node (node (node (lf 2214731785) (lf 15033172035) (lf 2214731785) (lf 2214731785)) (lf 11879702701) (lf 51682885648454) (lf 8389615675)) (node (lf 144128933447761928) (lf 106115557187741) (lf 123709890928797) (lf 3178765)) (node (lf 10805829783) (lf 1613893) (lf 486444291670442020) (lf 3277139)) (node (lf 12416491657) (lf 5436448781) (lf 15906676941) (lf 10469629980)))) (node (node (node (node (lf 2483200005) (lf 126455380754476) (lf 2483200005) (lf 2483200005)) (lf 1053944579064430763) (lf 1827023) (lf 1958121)) (node (node (lf 5570224147) (lf 15301640271) (lf 5570224147) (lf 5570224147)) (lf 3557179428) (lf 123709622395033) (lf 8389607516)) (node (lf 7969822190145161560200) (lf 9298023808193998979228) (lf 105785658223678075989245982) (lf 3326235)) (node (lf 53328528744465) (lf 98530627489893313900199942) (lf 1108016365720846534) (lf 3309935))) (node (node (node (lf 13490135177) (lf 105565599039546) (lf 13490135177) (lf 13490135177)) (lf 6936768500368374268044) (lf 5839167571) (lf 2023669)) (node (node (lf 46732801187861) (lf 126458199326806) (lf 46732801187861) (lf 46732801187861)) (lf 135252682408086) (lf 14967070875) (lf 17114816751)) (node (lf 3394345040695296950284) (lf 12953575583) (lf 436900847076114464) (lf 3178801)) (node (lf 123705863938193) (lf 119310502125765) (lf 1925227) (lf 14362001415))) (node (node (node (lf 647199) (lf 116561118134336) (lf 647199) (lf 647199)) (lf 11879702699) (lf 46734747664404) (lf 16443416757)) (node (lf 10256524826167014998022) (lf 549473243359494170) (lf 51132995575837) (lf 3227907)) (node (lf 8117414157133615890572) (lf 35738289045536) (lf 1892579) (lf 3162443)) (node (lf 1417381) (lf 876635) (lf 68726792429613) (lf 117657945423896))) (node (node (node (lf 5436088337) (lf 17046683715) (lf 5436088337) (lf 5436088337)) (lf 12953460909) (lf 122609976533143) (lf 8255266875)) (node (lf 17593863929864) (lf 139100906021045) (lf 139103053652125) (lf 3211535)) (node (lf 14966579355) (lf 55530236715013) (lf 9003074085041039229092) (lf 3244381)) (node (lf 127555161325704) (lf 7315496973) (lf 15906480301) (lf 123155772080156)))) (node (node (node (node (lf 73735) (lf 105565196386356) (lf 73735) (lf 73735)) (lf 59926403964965) (lf 53331750363153) (lf 1941713)) (node (node (lf 46730922074131) (lf 16912449615) (lf 46730922074131) (lf 46730922074131)) (lf 3557064724) (lf 1794139) (lf 16980599005)) (node (lf 50031738724379) (lf 69823350956091) (lf 140202699612375) (lf 3277089)) (node (lf 87046200935750735069642768) (lf 117661570236615) (lf 7047274569) (lf 3219847))) (node (node (node (lf 42334217805837) (lf 13893058618) (lf 42334217805837) (lf 42334217805837)) (lf 8707709974640019669132) (lf 5839151123) (lf 2056439)) (node (node (lf 83418980840616371454885892) (lf 126458870415456) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12953526453) (lf 68725987057755) (lf 17114833121)) (node (lf 88521223397517) (lf 17114325179) (lf 15101321377) (lf 3326257)) (node (lf 123708011454609) (lf 7969930299079227113608) (lf 7449960547) (lf 16912449543))) (node (node (node (lf 1433745) (lf 126456722931776) (lf 1433745) (lf 1433745)) (lf 16040452267) (lf 8117540287063797563540) (lf 2089207)) (node (lf 14429708439) (lf 138001394393259) (lf 105181121531399715726917660) (lf 3293443)) (node (lf 4228128799) (lf 12953559217) (lf 59930162520133) (lf 3293515)) (node (lf 15369347237) (lf 1925325) (lf 13429788191944845393964) (lf 138548666662936))) (node (node (node (lf 10805715085) (lf 117661166649416) (lf 10805715085) (lf 10805715085)) (lf 12953460909) (lf 9076770979996205891734) (lf 16980599003)) (node (lf 119307280507029) (lf 106115557138605) (lf 1826911) (lf 3326223)) (node (lf 8191210140627843104918) (lf 97926681079912863791333380) (lf 9003074085041038983332) (lf 3244383)) (node (lf 1400875) (lf 15906480325) (lf 139104127393965) (lf 139648446742556))))) (node (node (node (node (node (lf 155655) (lf 109962706092076) (lf 155655) (lf 155655)) (lf 11745468587) (lf 1695823) (lf 13503584176538449985582)) (node (node (lf 7674638256168252833928) (lf 139651399532616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460881) (lf 119311441764505) (lf 16846250171)) (node (lf 119307280490633) (lf 103915996946589) (lf 53332690001951) (lf 3326229)) (node (lf 53330676293663) (lf 125908377247941) (lf 495453140528185382) (lf 3178861))) (node (node (node (lf 40133852209157) (lf 116560312827956) (lf 40133852209157) (lf 40133852209157)) (lf 486415151055323172) (lf 123709085556881) (lf 1007715)) (node (node (lf 29139004497941) (lf 123159530176596) (lf 29139004497941) (lf 29139004497941)) (lf 1098981675520925860) (lf 6376087635) (lf 2089087)) (node (lf 120409073885339) (lf 11732417495893935505438) (lf 9371950412022486253726) (lf 3227943)) (node (lf 106113677910169) (lf 40136939708425) (lf 15638257865) (lf 12482723847))) (node (node (node (lf 112161730035853) (lf 126456320278586) (lf 112161730035853) (lf 112161730035853)) (lf 4228259887) (lf 14698602707) (lf 1859795)) (node (node (lf 98966516727957) (lf 139653278580836) (lf 98966516727957) (lf 98966516727957)) (lf 1515673) (lf 53332555767885) (lf 2072769)) (node (lf 121508719763613) (lf 9371810785588751483038) (lf 7181475939) (lf 3326271)) (node (lf 1351717) (lf 647245) (lf 16846250155) (lf 102264782405656))) (node (node (node (lf 2214731789) (lf 1695811) (lf 2214731789) (lf 2214731789)) (lf 35737416605713) (lf 1761367) (lf 8523849851)) (node (lf 18143619768329) (lf 1126003273486385306) (lf 139103053766813) (lf 3227913)) (node (lf 6375596055) (lf 581699) (lf 486445941139456068) (lf 3342673)) (node (lf 125906229502117) (lf 5436448837) (lf 130307900350637) (lf 105563585773596)))) (node (node (node (node (lf 4630585349) (lf 117659287601196) (lf 4630585349) (lf 4630585349)) (lf 129205167038635) (lf 909391) (lf 17114718383)) (node (node (lf 5570207763) (lf 14362992726) (lf 5570207763) (lf 5570207763)) (lf 1378133375302656018) (lf 123709622493385) (lf 68727732019293)) (node (lf 7969822190145161576596) (lf 7084401006900703232156) (lf 69825364418591) (lf 3326231)) (node (lf 53328528777233) (lf 125358554316997) (lf 1071984270166999238) (lf 3211631))) (node (node (node (lf 10268844169) (lf 126455917625396) (lf 10268844169) (lf 10268844169)) (lf 95119232770189) (lf 15101206673) (lf 811059)) (node (node (lf 46732801155093) (lf 139652204838996) (lf 46732801155093) (lf 46732801155093)) (lf 16577454231) (lf 16846135515) (lf 69827176546366)) (node (lf 18143888236565) (lf 106115691405471) (lf 53332555735073) (lf 3195179)) (node (lf 106113677893785) (lf 468414498119122952) (lf 1908965) (lf 647175))) (node (node (node (lf 253959) (lf 109964048269376) (lf 253959) (lf 253959)) (lf 4228243495) (lf 51132995510293) (lf 16980549813)) (node (lf 1237015) (lf 12953526425) (lf 53332555702301) (lf 3162371)) (node (lf 8117414157133615939732) (lf 4362584112) (lf 15772459235) (lf 3342661)) (node (lf 55528894275589) (lf 876623) (lf 59930565189677) (lf 10201194520))) (node (node (node (lf 3288473609) (lf 15301640259) (lf 3288473609) (lf 3288473609)) (lf 106114751783085) (lf 51682885648406) (lf 8523833451)) (node (lf 17593863946260) (lf 139101174472891) (lf 139103053717709) (lf 3244301)) (node (lf 12819112095) (lf 55530505183301) (lf 486445941139210276) (lf 3293523)) (node (lf 15637717129) (lf 6241755205) (lf 15906676909) (lf 13892812828)))) (node (node (node (node (lf 4630683653) (lf 138550008840236) (lf 4630683653) (lf 4630683653)) (lf 1417261) (lf 1958095) (lf 1958097)) (node (node (lf 5570256915) (lf 15302516836) (lf 5570256915) (lf 5570256915)) (lf 3557179412) (lf 1008925627905638600) (lf 68727664902236)) (node (lf 1269787) (lf 1564735) (lf 123710025195735) (lf 3178785)) (node (lf 53330676293657) (lf 98531217785703672605851654) (lf 1908841) (lf 3342703))) (node (node (node (lf 109961364504713) (lf 12482797626) (lf 109961364504713) (lf 109961364504713)) (lf 8707709976289488486564) (lf 6107603027) (lf 2056437)) (node (node (lf 46732801122309) (lf 138552827412566) (lf 46732801122309) (lf 46732801122309)) (lf 16510288022) (lf 9224371956933029675162) (lf 17114587327)) (node (lf 414348759850500116) (lf 17114341567) (lf 53332622835744) (lf 3244337)) (node (lf 106113677861009) (lf 114912455614601) (lf 7449976939) (lf 15033171975))) (node (node (node (lf 647215) (lf 117660629778496) (lf 647215) (lf 647215)) (lf 12819243183) (lf 50583239688212) (lf 1135041811574325428)) (node (lf 10256777031044682629126) (lf 549473243359428634) (lf 68725718556701) (lf 3252619)) (node (lf 1302559) (lf 4362469408) (lf 1925347) (lf 3195211)) (node (lf 1482917) (lf 12175328519692063703106) (lf 59930162339885) (lf 123155503644696))) (node (node (node (lf 5436219409) (lf 13422420040) (lf 5436219409) (lf 5436219409)) (lf 11879686289) (lf 9076798002144061571270) (lf 8255135803)) (node (lf 88520954929301) (lf 103916399599773) (lf 9298167940976811344076) (lf 3244303)) (node (lf 12819095703) (lf 55531042086981) (lf 8707908163813707907236) (lf 3277149)) (node (lf 127555698196616) (lf 3984911095072614285324) (lf 139104127590605) (lf 125354795368476)))) (node (node (node (node (lf 188423) (lf 12080144436) (lf 188423) (lf 188423)) (lf 26941055082509) (lf 12396576851988690042896) (lf 1941681)) (node (node (lf 29139004465171) (lf 16913129596) (lf 29139004465171) (lf 29139004465171)) (lf 103916265447573) (lf 6376104027) (lf 16980598973)) (node (lf 10404368998033204142098) (lf 69823350956079) (lf 122610245099679) (lf 3178789)) (node (lf 87046201075363972919820304) (lf 126457663258823) (lf 7047258185) (lf 10200743943))) (node (node (node (lf 9887797112474236461060) (lf 116560715481146) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8707709976289488437388) (lf 6107586579) (lf 2023651)) (node (node (lf 99516339658901) (lf 138553498501216) (lf 99516339658901) (lf 99516339658901)) (lf 1515701) (lf 53332555816989) (lf 2089185)) (node (lf 121506840682651) (lf 140200551866543) (lf 15101272225) (lf 3309875)) (node (lf 8265006124671624773776) (lf 8560226109437932765320) (lf 8255299691) (lf 17046683655))) (node (node (node (lf 1695889) (lf 138551351017536) (lf 1695889) (lf 1695889)) (lf 16040583343) (lf 9003002018649834406036) (lf 16577781975)) (node (lf 117658348617879) (lf 105015911211163) (lf 105181121517887267174711324) (lf 3326211)) (node (lf 6375612447) (lf 12953526433) (lf 59930162520101) (lf 3342667)) (node (lf 15369412773) (lf 1794255) (lf 15906726117) (lf 139648178307096))) (node (node (node (lf 10805715081) (lf 123158724870216) (lf 10805715081) (lf 10805715081)) (lf 11879686289) (lf 9076798002144061472918) (lf 16980598971)) (node (lf 88520954929289) (lf 106115557138589) (lf 53332690034775) (lf 3178773)) (node (lf 1318945) (lf 97926681115943859833552900) (lf 1892455) (lf 3277151)) (node (lf 32438747504683) (lf 13758931085) (lf 1957999) (lf 98967589650476))))))
set_option maxRecDepth 524288 in
private def p2478369 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a4605388f4951f107c02c87610f361bca544c2550429247e33c8a8910c2247c31e86370d3e255c36287df1182065c1a88317151b0afc1594a8b83220d5a544c91f060218dc543c2c9119d2a1621a845295070b241534a8183ce0ab253fc1c714fb0afc15547598eb20f5a53dc18906a129e615f82a694ef07f41694a75886a1142539c5450acd29c60cb80ee94df132c5314a6d8ad618b422a4a6786e2253a531c37108ad296e06d82b494b30c5c159491f8cf2247c3638860923f19e445189af0be2247c33c8a63106619fc33c884b0cf6228c46a8289135e238414b81c70132296c40c830d008a08fc0aa826314b1296e0e386430c6e072c46389ad8b6215d248fc6790cf6228c53188d5106619fc4258289135e199444389ad1196167453388e1052e071c04c8a5b123d299e33c88a3135e17dc5338545118d26b633c8a63106619fc33c884b0cf6228c46a8289135e1994321863711c20a5c0e38099135a296c40c81cb118e29ae2d2857494b70c3452d4a69815e1152533c679114626bc2e585f7118e0dc42b34a638cf220cc53187fc94cb16cc1e24a638cfe19e44258a61816a23d252fc6c511812976057829894b701140a9823d022e07f416c491f9032190c31b8295038e072c48f88c6935b19e445189ac94b305fc1ab4a5791ea212a3adc7770db70f5c36d875a94ab011411f4a5382e204aa528c1d703ee07cc12b808100c5293e1428a4d83b207ca485c1a91215292e06d82b6949316940f94a478ad2189c3494a3589c628d2522c0af0539290e19582e494830ba41534a3f80b20ca451ec6f90f261d1251dc08500c51bfe00480bb0d9e1e6c37f4a39870e116a51bc5510af528d622284629467168c4b24a3182fe0d42517c1c7052928b60ec85749457177c2a7857294530e6c32f8a278aaa1642512c60b0b19258e14182cf006a07e2143c28712c5288e2f883e284b3021412c80628da31b443aa83d6944315142b44a1f8f3a1b4a50ec3a10b560e7250dc6670d252866144829a935b17842f889ac942f16dc2de856682eb05d425a8522942b10d42374a13875e01c41d54a11815e283e14b863108a928360f981f5058e01ec01b4a0b8ce60b4a504c62b0d61281e31b804313f5281636288a6940706bc0d88858940309b40f849c789e6271a4ffc6010d5927f6315869493f7276c03189f982460cec17249cb8412272a4fbc3850ae527d632a88ce93e70b24327893c93e3082c17149ef8c861a924f6c663056927ae17081a30412018a4f4c1d70559279e32789e5857e233a4f1c5510ae927863ab83d693bf18d415b49dd83ca0ab24edc20906720b8a4ecc23102a1275e19d806293ab193c4e9c30b12ad25e60eb897893a3261c031417d824605f24e7c33f0682018a4e6c6430389272e09180629393082c17349c78886117a4e2c12707c5265e33f868511992606091833b13011b862498996865f1c3c1eb86e10ebd0cb6196832e9387084417149c18a0a1ac24d2c2e505ce05bc4d249bf84da018a4dec65d067a0ad24ddc339056108ae18b82b0840b089411585bb040926e6323845e936f19544dac0c511d126ce18b83529363075c15249af8cf626b633e83e28a6b12ac252853492b716c44ad49ab86560ad24d4c20b046d269e13c81e303f5269612d80629347076c15649a18bf215d24ccc64f03b626624cfc5eb0ae9267632e83450569266e327899986120a9a4cbc495091a229c4a788b0932b16cc41049938c9e0c244ab4991859a263e32a80c311d126361cd865f08f9262e33389898baa1a4a4c3c16f0561261633686949307132c09d4981856a25fe31e82e492fb19444bdc3850af125e62d981f692ef07840fb49758a8a16642b54973907a018a197c32f00c525c619a82b092df095c0b7806292db09cc031496b86660ac24adc65112b525a632789678602255a4b2c651070a24c24b1c27100c525862d981f892bf16c44aec1d903ed256e1c2855103b215e24acc27103f1255e16688ce92ab075c16681f692a7111422f495187860f041fc838e929f10d422a494d83ae1ffa4a5c4cb08ad25260eb81f6928f09d40f082c903e1251613c828310051cbe3ce872e9287194c153494188520f0a49fc88b00c524f618088ce927716bc4404939859e24de14181f8926b193c32a88ac926716c416681e503ed1ca63c98728926315442bc492f8aae1922496c175025124ae02c83d70dea1e743ab492985660adc0bb80de88b3191c22c8578924f13b422f4925888611f2491c1df054d248626581910a65247e2d78574923b15342d2858c92371414299491983120d5a48bc44308f5245627986a49227110c23b49118b961a4a486c579121a15d2487c4d70d2924361fe8388921706e4031490980b200b4379879b0dc5241e06282ac920b010c11f46fd80b21b8437e490389a214ca480c1cb052923fe1b6845491fb17bc0f3857491f717bc2ba48f9850a23de01781f891eb0a2414b48f3847e070411d48f189c213a41f148ef832e0d42476c1d703e123ae16088e983ae0aaa473c00900b21b4c3ce86f491cb0a2419e883891c7002436bc6d70da92386144829491bf00241eb86d50f321d6246ec66d0d25236e0f082a685bf0bdc16f823a91b306d40d2806291af16a40fc48d589ce13d41f148d3897e13fc29948d1870a116a467c1d7054d) (ReplayFast.packedGroup 6 0xf8c09e85f504752b9e3178568846312c43e48b470fce2c8417b8853165a071c39c823115cd2d063338690964312c43e480af1686272c0b784b10f922d1c3f38853067a0ce417b886100c62364333807d10b2132459681c71641272e25887c9015e214c0a5844905222d1c3f38b411686032e17b8b1d1396032c022822f07c6049c17049cb8e7208c44e54b47815e2d1626b8aec968312c43e480af10a6052c224829116822d0e47a883496830ce419d82f700c6010c0654b3d89ae2612585c02f03e11b3e00481d30d9e1e6c38f44b1896220d44c28851109a1ea44ec475587ae1d543cd87870bb5276626984c105120a5c05b80a3089619b414486330d2616e446f44af8cda0a24257475786720aca258c75713b2214c17b8a03035a068426489fb00c61994344868704120f8c02284b095e318bc14c475790a6052c3ab89d98fce271626b8b0a8eaf0bdc3ab83390676018c0218af102a217d42f189c484630bdc022823093970bdc065c0cb02a926fe13f89be8eaf1d5c4e544af85b21a4c14a81fd0b9612ba4e5c2f70e722bc44e58045045e27624e5c2f713960542578c2f70086082c11d42318462276617082e3024e2bc23abc2f70bea178c1f1812713b20b8239cc2f713511b5e08f80090dae1c4238ec3d70c0a1d5c3ce878e89f71ce43c9871c829713ec0a58b3d1005100e5708403008d2cfe10982e2967b1b045898818966f068c03144f981b20ac20a5c14b09f22cda59dc66301ba0ad259cc663056513e634684490d9613e259bc14b09721f9c585c0b515d9052e0a586cb16152cd601a811496172c2c0a54b3389722612598c1d5046d2c8e32386450b912c7617b8b158d0e083c1714b0b89721afc58a44af838e08e20a5cb2304fa2c8c257868d08922c740a58b0a965f02bc5764b0b860612e4224868d05860d8c0bf8b0b0366068c031847d019e26143e380af01dd052e3468449163a052c5814b2d815e2aca257c27d0d1a1124181832b095e2cae16183629653198415949d785660ce44eb4b2396462c9e34686cc964712e4591898510692c962f7857c96470bdc342833d13e12c7e287850b125511362268450895f06cc0a284ae8e2f1c5c02c4a3d8a620e94236419b80b2066c38bc6f30f361c5a27bc5ef03c615f2258cb1f047511fe05a829688f311e4320847e8803033c087414b8d1a112427c8303036609ec0218b23029612c427b840111e527ae51e80588df31e4c37c44af89f20c0c58e84af027e27aa591c4b9013205245598453038e18a4590c23f163f172c34844af895e2c7c20084f6963f2c7427c84af09ee100c0a589cb939608ea257c4af09620b9258ec3d907be13da58dc843109614144204b19815e1f0258bc02507852c361cd847695e31a1c1f1444d8c5a11342b5457783c615342bb44fb95e213ec58684b9162b2bd44304b0d961a2c4e25c8af4961b1f7c162868d08922c2c25c82830d2a2614314884b08a60cac05a8b0d06c52c464c2884a961f16bc2be4b0d85da1ff249bc2cf0b6600d449b4b0b835e06ec27c4b098cbe292a583c3170bfe1aba582c0cf08dd2c0e19a833300c50ae615c806296030d0c1a2806295c300bc04344fb95e213ec36087c90cba0b1c2d7885315c22a6215cc0d9057113ee25c8af116022bdc3ec81cb09f52c0642d8aff8baa1a6257ec69515f718a4228457d8afa18e42bb4af9886a11c227dc9fd052913e627d83db09f12bde16783370cba0aca57ac6670d292bce2a68ab095e312e4577c0af0ebd2bb64fe829695d7033c27e847a95d30754573c20b04692b960ea820b03892b8e142803303f12b861a2834311f2018a56fc6350c72164256ec43b09fe11b256cc6670d612b363cd86cf00111d363cc874c958b033c23846e78f321b9a558c6590c16162a4b5c6590aaa192223ec2c312d5055e23e847f088e148a081c07f020600da084c16f02da055c08482b093a3193c1554987816a1d7e55882968deb118c22e844309311b56336853589a21a521dcc2c90549055e566803502ad07b63af83d682af27444c381090fbe2b6433188b90c7e20cc1dc88cd02ae05fc01287bf10ea228416181ed10c20d5c56287fd034a23041a880f301ea091c06880ab038a00240fe86d30daa1e743cc86f50e821c4402c832900ee19b414482d90a6a047a56dc63511d12b660b7816d05752b5e17882ac95ab190422d49c78c9a12144e34ad389e6117a1dcc3b90212261a1dccad30fbe05bc0b6817f004a274407a8833015e029c45787fd0c9a13cc15d864108be0ee42314ad382fe009404c810301ea1f7a568c443090a117a4c3c16d130d294627184b68b8b171431249d195a205fc01287df01e60afc06788a300fe27440308a5105612b462d98acc959f0c5c15d4acd80fe00da565c2ab159318d41594aa58b9617545524ac78caa0aaa562c0a701e92b0e17f82a488cb02bc07a445d88ba18ec2324ac1819e03ba55fc63d05652af61b88454957718d455cc2f3054d2ade2a488de956b18a42294a7386e229ca559c299156318c42294aaf87261612137c27b04de018a556c18b0a712aae55582bf0c6e2aac34f88ce955719e4419867f10962aa61448aa781320a5a552c23f10312a8e06782b695431bd402c4a9f8a8a160254ec35115370c5c54cc2c705652a5e0e588e0952b0c2c549c0c50551)) (q (ReplayFast.packedGroup 6 0x1142608c55111f91c5616982d50b76047c38a81ec981f130434a4c0d8fc60c0c3ff45bd8b7a18ca256c63b0ae5047608e84ac9817135c57a4c098132253a603c4c90d292fb64488bec980b21fc1cd88b0920b09ec4824c03887211520acc31b02b20d42600c28d087218ca0acc15905a92ffe124871c97fb151c2b34bfb8c5a16125fcc7a10fd224aa5fbc27d01952fd63308bf38aaa16325f8c5b714352fbe10382368f170f5c3c54bed8f6e21b44954beb83260d5a5f4c7f5060e20425f3c8bb0d7e231a3adc75b09b52f9617f82fd0fc12f8e204840d0a612f861b4836508a12f7e5bb8b9f12552f7640487a3100a24aa47fc09911fd2f6e44a886f0f7224aa5ecc4470c910fd60c986dc844b089c11283f5007d2f5e32988c497ab01142024bd3813a237a5e8c2bd066e0aca5e7c89f07c52f3627e86b097970db42bd4bc98cf619f45a84a238bd6288a5e3c5f116a1288e44b8a22978b17ac4164bc3819e0ad25e0c79b0eb106160c28bbf82ca03ba5dec6710d6126be3e889ae97770a2416a4bb983220d425dbc1db14aa0f8a5c9cb9308a62e9e5d48ba6976b12ec299401d803e00740794bb3857a0aa25d8c6bb14bd2ebe1f483e708ad2eb6184830b0fc12eae204840d0a6d2ea622983ef08a92e9e36d877709b92e965c986f30df21dc43bf8511086a253c22983ef09b92e8e00c86d30e492e865c98510973f0da41b28454973b060c18d835097371b144484b998d8e1aec43045f98bf2192c3524b978ef614425cac18302ce03ba5c9c437093e114a5c8c0af11e92e3e28280d6895b10dc25d850109592e3621a84391717287c06b4b8982ba057c358419f8e2e067a5c3c40f081a1ab25c2c36906d618ca2d1c6730a12168a4f7c9ef0af52e0e18e86b096ff2dfc20f47658eca1caa5c0c4370976114a2d1c3250d610e0e1c185a30ae52dfe387876696fb009407a4b7b8cf617943524b79863a29ea5bbc01f003a03c25bac50901ad2dce18f83210db92dc620f86d10ec12dbe339831d13812db641283e296d7033c0784b69832e06243fa4b6781522d96265845296c719cc4e04b618dbe12ec26381ec96bf107420d8b5896bb15142c24b5b86e229b25acc5010a1224aa5abc80b14452d5621c845296a717f42f48b5190a60f8a5a7c0af052d2d360048731040507fe0ff88e695c718dc322845e820b07d408281f2956f21b444887b711cd288617b8904943b199c56c8351069e1a540af849f0a2201cc37e8782937318e44dc49fb8d6e150213bc20b03aa071431f82b70566036419c8063005e09dc0f849e184ea0b3c1b148d18d1212da3cec65111a11e6e14588e285c3048c19d82e08f331a1417147938a8e18ca3c6c50111bd1e16328857a8f031a6434984c509b219a43ac45938c6e1914230458f8b1e18fc2c94773959a238c38f87590ba6074a3b7c2f713f51db633e8a208e93104c50e43a188260e821cec41307390e7e209839e8733102c1cc439788160e5a1cac40b07290e661b38398872f0d9c1cb439586ce0e5236fc7490dbd1d1e3a487468e7b1d2439e47338e921cca396c7490e591c563a487148e1f1d2438747078e921c1a378c7490de11bae3a486ea88831e0422043d78f020f5a02cc78100b100263c080088ecb1e043b246e98f021ba236cc7930db11cfe3cc873e8e4f1e6439347218f321c82385c7990e151c0e3cc87028ea71e643a9476b8f3a2782369c79d0da51da63ce87728e031e7438046fb8f361bea379c79b0de51d763cd878c8a971e142a544418ede110239fc76b08811bee3b484408def1db422043d78eba0f5a147c73f051d016637d80588de71bcc02c46dd8dee0162004c6dd00111b6636c80088dbf1b7c004471d881e1c72528c36b156d281e17b8a06921300744844a358b662b8a2bbc5a50aed28862228a5083d300740f449eb8b3228824d3c5af134d25661618958926700d449949d9804207a206ac01f01a911061b484408a970dac2a54607881e181a20fc409083d0df61b2837c8c0b103c3024515881a1452288c40d0a21144e206851286ff0d941bf437b86ca0dea016c01d005900ae00e802a8733008c1cc439780460e5a1cac02307291086204842081af007c06b48fd8ca623f2309c33d13b1096620b82588a4f193451a4431882210c2291c4150a45149620a8526846310542924175882e184a09ec41502e9032e09e80cb13d608c25a5c8470b3a20e25a3cab50d29296e3318a5a846327143d087e90fda1f944c2823109921ff436187f493d704f417589ea8b17197c1cd858a8df31be402c4a1f8012287c38440cb968e032c3e880af169623d441e4b4b827a0c0c4f5c32b1655276632e86850d71032e09e86cb019512be4f583268197032c5a3813d02960c0c1618363066e2c0c02189d902a2045c25740cb968e04f40a5844905220cac06546d38da600224ecc7c7108602bc26489d912de115c2e581c706da15945878844969313244c24b47827a0c0c5a384070f62219c1628363066e0cac451823110792d1e09e8303058a0d8c581804311e618745704b21841a08da4ecc4c9130a2d0442549cb89921a424b7c4c915652366042896e827b04f410b8944896315440e2423193b22bd209ec4b10f9202bc5a18b2109621f245a387e71396214c17b8b1d0462132442c81b511b227ec104868905c2) (ReplayFast.packedGroup 6 0x71c0f845618cc20ada15cc54711bd09c6167828104e22c0c15c40cd8ac2212406686c71069158606688350ac2210c26886950cce1b044254cf189a2029c5764961806a258263ec37109ae2bf22b0c7a7106e20ec2b0884919d2073c63e8297013e238c3c085d30b9a1d6464bc4c5192d31f631589fd0f3631f2674c29d052a027c058862b13fa238c63ec693098a136463e4cd783961754578c295159f18ac3494561819a1b2441a455b88b6117c1b6809915e215aa0c2cacd0e960dea066c185107e03344238599016a15841d1855b0f4e20dc41d829d052e071c0e7828b0f362b3c36986e519ae1f1c0c480f506ae01bc0164cd7862e1e9c41d8035058e33a45b9884b198b197454c40cd830a20fc05a80cd0f8e06241a883170cc230a656082ba819b158401a85ab030a20fc0968291130e210c24a80cd1989261e2658986830b158461481c7030a211c2d58cd70f8e00d4677c2c703ed335e6148185108e06241a8835704c60c5c05385610b56071c33082bb03ea033c01280ea830b30a40e58801039e071c2b083a30ab61e9c41b883b0b3206144218acf19de1f1c0538189052e0d5c145879b12e61b4c38886e519ae00b4640816501d52b3e567834e99df00d4247883d058e07c413689bf1216338a674c18d06ae098c2d981fa830b30a40e781c70ac21e9c41b883b03220d441ab818519d21f1a676c84119d70b1c52d4ce9806a06441ab8263058e07c2673c5b303e906161238191014e061407a806f190133960378a3e99c70b1c06c811299c30b1c46b4cdf822a05b40884cd5858e07e408a811102da25b2662c83d0aba0b1c0fc88d9022930a62b083a30ab620f43d38837052a0a7414580a701622b343e3874b1852165c2cc8847058e00d433082b703f203644b64c29889215ac2b483f106f5158666a85611072167c2ad87a7106e0a5414e856b0ad20a2c04c80b5014e02c41b6836f11c620fc3e3862b0f4e20dc41d8c29108606441a88cd90972134425f845d10921d6424385b71082305c6624cd9848e14e4299807702d21b7266ac5611072167c2ad8a8b10860a5414e856b013202d4053836d107e1f1c614c49108ba12e427589fd1091158641c859f0ab615842bf839f19aa20fc66c8a8b10861e9c41d8357069e06040c4818d0f8e12446148841072616042c2825313b21c9c36e4cdb813e238a66cccd5107e073c2cf855b0f4e20dc66c809f014e00243e3873b19b601dc03783b10726210466ec4871851336e2ad859f12e6331a66cc973039e0a5c145879b0e221cdc6638cd7809606340348133027612940904cd5816a334e1b88a0e959f0d440c0818d12e61b74471879b199d25ce12482450b0515860e781c7108e15841318973014e1f1c2d482c703e525ce3d38837052e1e6c33089730f8e06240778351019e2b3a4b9c6610f4e20ec2ae82c7062e0adc0f8835101b200bc0c0818d12e6090436e4561869e0d5c18b81890f8e15763308a988ab71e9c41b862f0aba156c41c859f052e0a5404f80a70162158436986e5076600ac0c6806f06ad156e2a288470b5618bc2ad884303220d5c14b829504c6029c0e387c7006a0b1c0fd455b8ab61b14424455d8ab63354424455b8c4e1a4c2ad855d19a5335631787a7106e33540c8829706ae027c058807711c60d4414a8737048e331a66ac6c51085334e31782950abe32e2668c1cf0f361b4c667c09f052d333605888e299970a54664c62f0ad5331e0e58268998b1aec42544f589ea17c43524b3783662cda661c6090aa6162a660c283059207ca65fc6090aa6163265ec27914a929e60f08a7899770ffc1c44af38b422bca65ccc8b0d2527de32889f6996f01c40368536824b049425b4cb58da632ce39289d8996319a42e88692995f065c1ab4cad900217544224cab8c0224aa654c39308e5329e3bd8512994b12f4266876a990f0a5c6438694994713242994ca187262be264fc09901e9327604e80ad0da5326e060845c993312f464bc66b0d29325634a869307e6324e25e875899230c5c0bf8362991f06641ab4c8d86e20eaa645c6270acd32261c98470990f026425c845e990b0a7414a8c8381561e6a640caa10dba1b4c3cd809b052d31fe573829498fb17343ac4c7b863e31e6190892a98ef062c4814c7581120352639c70b01a931c627e891298df033c0bf8112958f030c5634c6d86da159a4d9c17f136531ae17e8a8298d3198415d4c678c9e29e259dc61b0d49055e23c815702f62cea632c6f30dda00fa62ec66f18b9318e21a846c98c30dd43cd4c5f8886116a62ec67112552ef65de892a98b7009462cc26303e1315e316858098ab154c3244c538a8a2112628c46f0c522702627c3930b0131362828530989717a41f14c4988861922623c2bf125131160c580ee87f7117c1fd838a988715342c84c4183ca29f261fc2cd055530f633d8648987716bc4cf4c39830e0d4261bc113022206b40664c35813205fc08a442388461012619c1cf053125b6142896c9863078417882a6985f0e543a9875895d703bc5758532985b0e2c22d45938b260fec5714c2b85820ada614c66301b62492613c213038930963ac850d0db9308e06980d111cd308632a80c315ad307e3288385183615e260ec5191225306e31c864708c1306617f87e4982f14143564c1583ce2c92609c5670c5a))) (q (q (ReplayFast.packedGroup 6 0x3634356831d1ad60bdc6de81c7135136f6224809910ce1ec414a862f05161e6c56680090f121e443a5872b0bb618142b589d906da0dec2c2845d0726120c44746fb87e6199c43387b1080e1bec14a879b0efa336e3ac85b71b821abc35683210a211bee22483f310ce1ec4209840705261bec3e88cdd111e370466d875a8df70fcc4338407014e026c26d875b0ee216e46e086fb0c6536d66d5859700be20944498db90b5e16a42d98897113621e42a28d571b6a36fa6dccdab0d29017e6de889307be017c1f083d90b5e16cc15f889710f21afc4518db91316202c0f08dc91b9a1fbc63e888b0186372a6e6c1e100be02fc6e5c03703e137261ef83e107b20a9415583070caa1fbc63e888a9b83165c2dc85b70b9a225c2d685a110f2313c44d4dbd9b7a37026e3c1990df9370645185af1b82225a6e2c4c91b870dc457e4dc187be0f8420a83d9082e36ac309883d0daa1a4c34a87ef0baa13244058d9d111536f62948b310d1a0d2435386cc9b7716bc44b4db98b5e09e46dd88969663165c35088530b5e16a42d98283112e226c43c86c10d961b1c4518893113e199c42983df07c20f64603888b1b7236f44128cf711ea202c6b582eb166136fe43387b1080e34dc3cd82969663082c5984dbd9b6e0bf46ddc98b101536e6445866710a60f7c1f083d915ea13443f78db51b5e20926dbc655150d36d625e854510ce1ec42038cf71aae34dc67c86930f360a54319808f0ee536ce0f083b89b63104c20a86350c7612026d7c0c50caa346a648c505138232442994dad8caa2eca511c393111d1a8635083df0be6288c6ba4cdb99b61d626d5c3df07c210541ec84170cda199c6b58613114536a60e389ea9b4f198c4894da184ce24aa694c0c31a511a8640586a11b41288e2e583df07c210541ec841714361a4c451866d0c2635aa350cd7111360f7c1f08a231b4e1a82633c37110f11a86350883d18ce279c470882498cf071c0e58c671049369e2e58da71b4a279c4124da78b960bd44128da5839627aa6a1c64f1a8536862e58415082e227c6d086131436228a6d0cda1113d35c62d48d709b4320f46cfc66d12210b8617b820b1b3e0b846d0471b8e3606726d1c14b10a903ee3308c6901f60aca625cbe101461b4a4e4cacd0dc508f64e4823d189635d211ec2f70416367c0ea823c943f02dc0518a1f18e936864df8ae89b3f2724022804307c61a1c3b74c4b8bfa312a6cec1db19f5366e058879a93930bdc09386891391366604e8b548f330cc43cc4d978ca2365623186f50b5a12b26c9c28905b20a5410e86929b23167c6c7c37119e9363635882530d59362e02c87949b13175434b4d878bbe15d211ac209046936163448d83824e0b926c0c08901e535fe37c870d01ad35f62e984cd0d3135ee3338cf914361a542e984bd1255320e14e8295190634da12dcd2d0566071412d83469a3b02fc68e4d798bda177c5e747178e2e0672572c55515c9164e2c98d009aef0bdc1724d758bea178c5e74d73841e178c30485c891a3049c46844ad8c8e12b23c6cb850f192e4e5cf8b929acb02a46b24c2f86ce30ba5c6c369171925ee329897a984f155c6134d718826105c2c74d6f89922bd23c6c40d0f192e962068ba4972710345c94cd99756336266ac5a919a934ce1b28d3296bf10345af4c23803e308a612c40d18492c7e2068b1e976f0c1c5db4b59881a2d62617c40d185d35b61618d10830b0d940c24d298ca20aaa5c6c01f17192fe63f68bf884ef0b1c13b410980fe04224bdc5b112f532f62fa8cbc981f19ac60749ef8c9627ba08ec677023929ce2cd8a72998719746944a6b8a9a29aa61dc64b18750e0e2a68382920b0c0c4824b578be62d5a606c5a719852f965f28c0c96f7192c5bd4d6b907a0f8a680c6871a0135a631e81c105c5359e1a783570632066436e4d6589ae114a6b1c5450b360dc42b54d61813204426afc6350c7e24326aec38508c1042608481be9ab709e43124d598726221a6abc375039e15aa6aac8a307c5354e00a80ba9aa313245974d4f8a8a166c2b44c5798ae11c26a6c63f0c6a15d26a5c6611885352633182b69a8f198c0b84c2f8a0a14046174c438b4a310a6a2c0a914dd350e17a88ce96bb166c5ae46198b1e18640f945c38402170a697c0811a5d35060eb81f29a7f07540f94d3d883a066429c4d3b883a14da69cc27903e52abe2cd8545155d34de67c8c949a6b262c3ee4d3386de0dd446f4d318a0a2704314846c9a5f00dc0fb4d2d856e05dc1594d2b8cce1ab262cc1c718b10fee1fd84609a530d0c1594d278c8e118a5fdcbfb08e129761448a5c9a4b151449586dd0c021c9c4ec85889a470c7c30186ae9a43132c2994d1f83221f024bdc1e512f5347617982a8933f07944cf438f87fa0e3a68dc2ff176534661768b3706c5345e39e81ec9a2b29643574d13867a0aca688c32b05652a8e5518a149a1f14243584d0d860e0a92685c03503f5239e0cc834b05a6090c473417182e2037a684c0ab004e03d2683c21103890b7616e823e810307cc04081f69a0b199c29a47ef8fde0f8a681c3930a0a160431386ac947705ac51d4d018cfe1a245e74bd98d06196c5ec4cff8ca6248a67ec0b515092c862f18b2099f71954183890699f319a42e6869299ef17540e58c7e99eb11543168566897f12fc280853299e7) (ReplayFast.packedGroup 6 0x1452580c539093e1452555c1c9190123ee0f1854d11f5171e2e381c48d3b247c555869d15c622ba46ac4ed113f110c44f405f80be23524ebc05f13ad0b8602f82e091e3017c478423d80be08f2573c05f1a3128ee02f8a3a84e3017c138415780be055a56fc05f19a92b0e02f8b3692db017c4b64a9380be2eda137c05f04dd09de02f827687c7017c1f14a8180be2c0a46cc05f11b1292602f8b00939f017c4e749bf80be26fa143c05f050d281e02f8a069217017c48549a580be26923b7c05f0edd0cb602f832c80c7017c0314a2383b229224f0c5ab07362b7a4d4c5a503b234ba483c5530d0e35ca451c09b0dbd227e242879c9137111c46848978aaa30f2449c38508b9223e29983e90a6d222e45687fb09e213945e747ef89e6138c27787ee90f317cc3524867863a0d42429c37114d120f617c86a4904b033c158480b835e27823e8c3a701e11ec604d80ab0dbd1de6004872303a11a8607c81f08ae30e4c236448b89b21a6220bc6531501105632a890688270acc6a382b088230b140d78362880f141450a43e19b360a721efc50512410d7605f8ac28623033c23941dd83ca30ea02fc3110fa2105c20886a100be18940ee835d11250f6632a8a9286bb0d74141885286bb098c65741dd86221f440ee889f082e1044350805f0c4a098c43387b1080e1b2c35f88531146199c1ef880b06ba2bd41ab81890326060c1a78a1b19620c7c2ec892b0dfa13043bc879707b10f7e3508411082e017c6ad43d98a52222c26d8dbd091e0f54250849f111e21e4356846d07261812188c1dd113e105c20886a100be189418886cb0d7e214c45183d90922122c24a888f10f2222c20b84110d42189413182791016199c43387b1080e2bd41ab84d309822e241a78cb1063e24ac03680751ae2226c1c9859d07610f6644f88a310a6098c1aec411082a2bd41ab84b902fe1502188c1dd082e1044350805f0c4a224c20a841707b20d74366861307be09e418843df86ba227c6d582c104f2202c18980bf03ae0aac3298655112e222c2ea89ca87b3227c6d5889307b220944ab8655180e222a1ecc413113e36ac449826307be0f8420a83d9082e0a0c13c88530d9a202c309883d06ae364c0bf8191022e1fbc34a84b9029d104e449889f07be0f841ec809915da134426487ef0182222a0eec05f0d42104420b86250d8e1aec451885304c60774209883c83bb017c3508411082e189436386c51126214c13181dd195e1f420eec41708221a8435d88a30d8e214c362862503ba19fc44982630f62101c1ab8199069e0c5c18f8b730e4e0b8c16381c103ee00d443c8417058e07ac5fa82b31a9a276444d8663112e288c5ae41dd9126228c429826307be0f841ec84131ad60bec54587ee80bf017c44f86c503b911e631f81c488270c741a741dd80be2cc4573889f11261a8420983df07c210541ec86bb1146336c4128db51ad619fc17c89a9038e15c433181dd112e2dfc35284b9165a1f4466e80db1116120423c8433091a319c2284b2d89720f7c1f083d9165a222c27987ef014e0a725bfc8931b62193406780db11161f44559c0af14e115c64d483e107be0f6444986bb114636d46b582f9111e14142b88533032e2aca2b8c6bb1146071c17c867f0b2e1a8425c86a50ae2193444b888b1b7214144e08a090c4e0a64227856a9567224c4478505038e0f841ef83d91b6a35ac33f8533033206440c387ef156618c414a4ab38a62071c350846f1b821a94279888b156629d463a83e7147a2dfa6e0c1c70ae2193444b888b1566370453a49a987c20f7c1ec88930d76228c6da89a91ad537061b8837716fe31d26ddc077125526a617c86a104f226a26dcc31713e136d643387b1080e239e14485a311c223d418e867305aa00541a783510116239a66dc89f1337076c15f899a977b076c4d44ae79b76224c598805f113e202c573882519b6065c3e883d907be0f840c887ef017e0c2c16682a5038e2ef266dc64f07be0f841ec83510d76228c18e8d6b191f0bd44f24bbd9662017c44f864f10160f7c1f083d90b6621e4647826504ce1aec2d482cd1146226c4ba8d4f07e20dc42e7888b01862ef41a8831d1ad60bd41544bbd8f62219c5ac84070696061c5de4c8f8c9e0f7c1f083d91516274c3f74ae79126165c43387b1080e0f7c1f0841507b2105c2d7889703960a5414e88e10c5618bc5738d6b0ad6175c2e78613002e228c3cd87590a021ac437dcb7304ce323a02fc05f104a1bec4058cd71b751bee598805f104a219c3d88413080e36e46da85290d7e228c50d83f30df6372466d8dcb053a321405b87d111163374058875b1b82223a6e5c1cf1b75372633384b90f62101c1ef83e1082210541ec83d50942325c24f84c10fde2b646c686ad11160c846de888f1b921504248848f08da1f4443c83931a1218140c98d8a9b9305fc0d887d11b7f02ac07a800d053936f620984150906369a37dc6bf1146286c1f986230a521a8443387b107be0f841ec86fb11ea0a5c14e8d6b0f36071c66d8c970e721fba66dc77d0cce219c2038cda8df71afc4518a1b07e612e443387b1080e0f7c1f08411082a0f6437d888b016a028c05784c10fde1f440d885410916223c6e088de8df71afc4518a1b07e6199c25c86230a52085c2cb86a107be0f841ec86fb07aa325c24f87ef15b2)) (q (ReplayFast.packedGroup 6 0x2d8a742c61f058e11247278857092e3a0e1158035058e2d8c56c883510be0bec2d989811ccd386e0d080629aa70724471461f8c3e1b3269dcccd025a34ec4178821195220a269dce491a7623243338af51a56286c6c68e1a9a77392469d846f08e618c4314843d08160e4c35688850c02325414a82970e06354a69dc88d116e1ed443e866715ea34ac6918e19099a12f4300892b033234ea72bc0e1065e3a3c6668e57119234143fc4e5781c231e47248e191d0a385c3858e8301320a5c3158631182e2e1c236860107263254442432f9cae395472f8e491c0a386450d8af50cce34ac70b83f3097a2e1c300832e9d1f0b1c0608e7b137637b4655c33b00c5187e1638ddd1956033c06d80d9020239a424b8e7f0cfe187c666840d0a0a20a43da87f303222a2c13183511d1a2dcc032826700c6203c17c89da9d1b21ac3da8cf307c136ee2d7895c999b36ec41787bb10e2226444188b50ff20644667846f06a2063c3188b73199a0a5a6ddce491d0a38f423784730c5210ec2058e410d621ab46918191064218041ab8537111e36ea742c87d0fe606440c78e1906a20c7c7424e7f9cae2c6c206850510521ed443588e69caf395472b86b1063a39e641c8ca91081395e314867308de210230fc4f30c9a19fc17d86a50c3e186c0fc4cab9cae3774655848d0926229445588890f6621a42828b6f107e39e43f88191097e0d5c1a88537111e38644ffc31f00ee31744ff892a9cf30b1c4dd82fb130228d449f4cab9cae32ac73f8505058e39e43f98e8b83223a2611583509cff32ac282840d1c9e125c41487b510d639f44738b1a9957395c1638ddd195620bc3dd8871113222ac4418e551cfa1fe40c8818f06ae38641a88b73062e0c7c1f082b500b2071c31f873b1876331c4614e7d858e030473d8e7c9957395c6ee8e7f1cf239247448e09177238640c884bf063a0c7c5d58537111e20e442087a7169610746558d029d1331e41638e831d0f02641158a09052d3a164478bab0f6a1fcc62e86fd097e1ab430081ec98f31e9440f882310421f8c41483930b3a064468186010c0634c456e818f111e31e2741c2c704560b1c7418a3102193a0e16389bb005e3a06031833b056139e624387f1032239e41a84e7f9bba0b1c72784970c9a03042798e7b1cfa0b1c0608e7f021a05fc43382b11072210418b83931a6139fe163802505620adc18b86410d62118c339836d107221045a58393075d39f64dd82fb1302018a73dc02f035a043273cc31719d539de6b788b69ceb382c4c38e739ade20c2738c1a11bc1398e06c8e6a9caf395c73180d91cd9270e17d89c29cdf101c45a4e6d858e39ae01a8e698b66399e4b681f89ccb0b1c6e7c2b113760cec6e74e3b889238e42828e65130e38ec7044e659a421f8a71dc4350a0a261c3d087ed08de14cc71d84b905f238da731ce63062e37b2731ce57006a0b1c2d981f91cc3098c1a74e5f90362dbc4144e5d9376018a72dc34704ae07e26a4c0db1a91396641789870ff1395e2248e51092d39564238e538ce62e0a728c0db1c9f198c6ec4e4d87263852725c7f11a0a22b2639cc7316e539261b3836910d614142364e478ed61c2470b4e458c96390e2f586a49c831fe471fc3930fd538f600f802308e538ee4c387f91c5e1f8271cc8290fe6261c4524e378c6a18f443c4e359c5e2852719c2fb0cfe35cc15d82e3024e18d410984f507c538be70c8e170e1a1c2c37d8e2e9c63099c1ab4e2f9c321acc1a8860303321be24d6c5eb135938b612f858c9c5722dc20388ac9c033814700898b11662dbc4224cfd899633f2714c8570a0a2c163308b0494b329641a84e27819a2112712cd2d12d92c167118629160a0ada711c66114b227026efc8f505aa00546ef4e21858e198401a85ab03f2098c52c834e96130b1c584418f831e34ea70fc181031a1b72667c28b199d38761a780730e2d386e25e84cd0b6e1c7270cc3211871385e63a80d501260a5a70ac50518c5384e00f802315f21ed2708c28b01a9383e33787589c1b261c705cd6f0ff50f861f082949c131fcc5b787e49c0f0c745dc4e05916e2dbc4244e03800202ea700c80f16de2002226c371089a298a6ffc1870a6537f62828dfb9ade24843fd4ddd858e198415b8d2d1bb90f7e45983df0fed37e66c6871d0d5937de22288d08217042c15b4df5857e15540eb825a9be70ebc509802a9be3072c4084def8d021a0c1f14ded858e0ac26f5c27103f137a623a86b88a3b1a0c28e86b8836f00bc54041a7836e069c0314de781b626aa6f2c51d1135268632581e31341378e01780629bc306b40314ddf81161bfa6eec1011bb725b446b4dd9858e0ada64dc4f31935375e5248a989bab01740df4dd394920aca6e8c03100c5373e51a806297ff16dc5ff4dcd8f821f0c6a3c2e10f8d235628b8d548e9323546a345958c1616362ca87490b192cb62d48b2c8bcb17942bd4dcb804a0eba6e4c4ef07c537061f783aa9b7b0cf415d4db988921fbc4454db586da149a6d8cd190af136ae2218cda9b3715343244d7385f60b926b8c1d91875351e06384609a330e1c1f14cdb8aa219222fdc3870bf615f2586c4891619335606780f298cf169c5584c3d8d0a19225e3c5e1178d301e1cf8476976f05940794b7f813203ba59bc24719012cc60cb80f2965b182c2c74b038f06) (q (ReplayFast.packedGroup 6 0x33f415b4e7d9c72141472c83111c7a392420589ff15461fc21efc3df056139b62d989509a0739b47594c51858e01a41cf81571d7e0b1c6818069073e055c7608c51018213cc73e843308bd39f60348c9b06da3a240708ec50a0a11bc2368b6f019e102c73e8eb51ca93b1645a880f039625d2628c2c718a23b0641788211d6e20a2628c2c718a23acc2828b6f1caa3ac441c4c51858e1d5c33f82fb13f2018c01781ad022a044c04c80cf05c20acc18b8ec10a0a3142760c87d116a2294407859d06e2072c5364d039a063b047288ebd1d87230c44a87b910de1fdc4ff88b29d830b1c034839f02ae3afe75f8a9c98f3141463c882e9d7f0b1c2828ccd019e0ad418b8d311772390254ec7f303222a72681cd031d7a20b444a87b910de239c4228e6d8cfe0bec4fc8e6c9d7b0b1c75dc03512bd38d62828b6f10761e9c4008e35107d340e1638069073e055c6818eb99166230c4408eb78a0a3ac61c983109a0701a46818e89061a0e260f185af197a0e245924d0380d20b1c1cf815701c23ac45a5ce5f1d66141472a8eb31a062dbc5a54d039d66340c5b788389a073acc2828d03081e2dbc75ac7a7100238bc73f4eb3911a1ed443588e710813ac617d85af058e1d5c33f89f911ef018c4b688f69d231fc47208e1486230c447484eaf886611b2216c42d0785055e06d81569d1303042f98e889d5b05942374eab85823522754c8ab1ade232272cce5911553a9e22a845306e212e4722882c947b10d451e8a749d4b0bc440b4ea3825a3a72750c0650edd234e44788d312553a7e1c285ad07753a7645b8d050fe53a6e32782f5054d01fe088810f137601fc0314e938a0a11ba744c64d09e60c3457186a49d0b0fc40c24e1d8cfe193432449ff832214141ab8e1906a214dc44788d313fd3826333850515ea133425e8d231a563864300892b03320d5c6aec0770a6d31663288d5c976b2b641a881910ff52d962808bb495b734044d2410b858e2572034c0691bba394445c88cb11820b1c62c88331c12124c45784350216026405f8b650ff9042e0348c5910660b1c6ee88cb1ca2382401a8adb01b2075c0854adb80d2316441982c715b63762704c8b91182228443a8887092e16741c9865501860aac0e381e103ca2064463854515ba2abc2c0856b13d609441b785cf0ed634863c7860698b301a443088c11bba394445c88cb058e34844578493110e31646ea80c11c11316646588af0926221c1c982c7019e03640808c589bab16741638dd51c133a2c3fe4dd5872622bc43a87bf01c204b43708e8f004a212c1d788e111ea006437f8dcf887a02242384d2180d239441638449092e348404c80fd11ea373c4254d21806a218416386e119fb03647344ab783aa26fc0f84979858e075413b81f104da0d1a370c2c71c110f7e0b78dd5068d041e1ef88a880d30b1c034810701b6036407e810103ae0aac32a8497021716cc4b681fa820f01a41638cfd006a25e2034c10b10b21edc43688911bba22f4163882b020e033c06d80d9020222c46908493114e2854285850f1c3a1fd405a8ccf11ea0a5c14e86e10c56006469188e3156e1c4470f812106ae01a40994e1d90b21edc44880e1025a3a144218673063a219c6918e1c9d0b0b1c72785970b32257445d4e4f825a21643db8891058e038413b88111c360c5c159863d1c9e39ee4b681f09c9f07640e088bb05c633dc17d88be9c370d441a7807304ca1c5a690c8b1105621fc1c98c5988e218c44b68a2f03e1041e45e8e4f1a42026447a88431cca348408388b10f6e21b4163887f092e16741c980c10fea08ac30f8c59069d34861638d21006a3826086817f1d11377e73d8e1a9a4322c43db886d11220b1c43f84970b3a0e4c1c787f5199e3a44285850f0c3e08ac1a8834f02fe0634086802507620ebc1f3801914a225cc55b461f999e0a7414a80b10c5618bc6918cb50b090e3e22487b710da03840968e8f108619cc18e82891bbe2382085c2c70c3e0e3c08580cf01b603f442b85051d0a381442a410b871e377442e861f1ca2215c2828e930926215421a810b013202fc5b287e68217124c42a80350a0a0b1c086817f021634843f3410b858e00d408585b31c113a4e42b82c71d253a560f2865305550e3e30f838f019e036c07e82c71d2a124c74b8e99080e075c3f882ab1a0a24d274cc8a503ae1fcc15584cb0c9e396a74bc2c71c0327540eb82ab054a194c17983071c013a5616384971c0b1954474438f8c3e0e3c74a4b1b92be22a21c7c0350926377472783a1058e381428288a51d2e2c6c2d98e090fe60644265831d0ce61abc1a985390bfe098c20c81fb0c4a0efc0f2838e9d2f124c4528035058e042c3f984cb1a86396e57a88b69c0b00d42498e049c130b1c05f810d0342396c1584e059d32381474b8e0916de248441f4e05858e2754702822b15b13a66163810b1a8637ec7254d43858e350a74bc8a512421fca085c0bf1a3a043431a810a9d2b187c67ece4f058e263c24b4ca9916a20544618b6f1316211c17a88c88c3f0b1c30f8ca90a0a352442b4ca98c3e377442e8cfd019e036c42b8e8510aa124c654884e9d0b285442b4cfd8c3e20746ee885d058e3a143f38e4f10ae33f442a84931d27213c1c98e9188da18a411586b099fb33f442b4e858c3e0b1c7428855090e3a3c42b88350456) (ReplayFast.packedGroup 6 0xe4c758861f0a16169401283af07620f9c00c8a510b02180446f45a59d620e4c2ce85a5019e11c462b86310d560a5c61a83508b4b08ac5188112865f01fc0348e51116204b441588590f6e2244070832f0c9a3a241c78a3d1022033c219864108de143c54d8e1a865f01a4728807f116222f441588a7027e143c19782af855e156e75e88ba855f00d415780d9058e16642ad8099053a2adc6f8455b90b200d415780d9058e0454727817f10ce210a197c06900fe216441588a7027e143c21a812d058e038443f859d072611c4067822b055e00941d883511c2e01d4385871a855f0b1c0888113013206b40d088f50562018c19c8842827f0b1c7588a1510fe033c01a81078222026447a8e65108501fe163807f020e277c42f813f1a0a1f9a09fc85d058e394442b850512be3ac406c8e6b109d041e03f8069027e2c2415781070ab50abe1578661058e03046ec80cf0b4a198445b8af514b212e429689b91a5617fc2c642af858e27fc0a380cf0b49051e1638560827f01fc0348e51027e051c73a80e11d3a141415780351cae033c69d42af9d3a14141978e3d176a0c7c19082c7055e033c06c8ccd08de11cc1d1863108160a5c04c811502fe06fc29b888f00ca2a3a157c2c7055d0cbe3f18d0510610abe1158bb4828f39d44e18826828700d466f8e6a827f01fc7288069153a18d432081430182117c23084b909ca04fc01a83fb1a32051c0678e7f03b2309a0a3ce570a0a396a09fc6410c6a030422f82c70222337c08a80cf055e051c09f897f1545050e03f8e51058e03844ff8505028600bc01a832f12f2033c525c9bb1d01050e03f8e5113fe050c06785051d52392450a8e2b1c7a2224704497993fe141469d8e6f1d62292a0a1ce51153a0b1c03480e10222044c15881a1028623644bc8de103f216cc5a54a9d80fe39441638069153a376406780d9160a00bc01a80630eae39fa582cdd901b2033c06082c7022a06b40318757154739ac73f4a9d93fe14147548e491c7a37640678e2b08e6102c7044a4b910a35bc43d49ff9cee22924e1ce0d1c9501fe163807f1386277e5848e2893870b1c034885d1ca2215c2828eb1109e398c01a82c702260ac40b78e6a9343398c6ec495f858e14147588e83109d01fe4af807e8b4b141423786291c45042e2d2810a92bf2c2433082c7127f34b4159893f005e018c2aa8e2c927f0b1c39ac6611a5a376a2adc6611539041e28282c7160901fe083864d0c6a0b1c03f8a4b1cf901fe083864b0c9a01a4728855b0a0a0e843268635058e2dbc03f803513be033c06c8a15107e1d5c216893e80ff2dbc39a85050c9a18dc163895f115639544418e6f05f60dc406789f9181201fa4afc635058e193475f8311019e0e4c15a883906760ce4031802f186d1cd62828635058e192c3268aa31151156e4598829114a3acc681895f10f9051621681be820f041c0a28c510cc60e84034855b0a0a1cd43f18c79032200d475a47358a0a392471e89a111321fe40c885371c320d5c1a88077063e2dcc37983e10e6a331a4d0c5051c7a0b1c188840b072627fc3f5803519fa00d41638e870221156e4d08107028a31443318641058e01a441488b50fe606441ab826312c21fcc0c8859906a20c5c1ab8559058e0ac42ad80f907f5156e13187b503e23a340e38cd90972156a4d0c14518a2198c1638e391cb214141888e491c7a102c4e18c510cc6051416389a1006a38e4282806901c238ec6378a14930300d45694107828a314433183a100d2041c4c080351d862b4e1c285b107812606331898118f220a24c0c66301c226043dd8899116a220c3fc8505031e06446668ccf1c3231cc1a849818cc639241638ad30a0a38f44c08dbb9c820c42569c6630c7e22cc44687b50fe6239c0c88a8b10820d44131831715a600bc6f68b1b81b2018c0ec8d0695a70b1c0ec81f0820f05146288663058e041c75d89a0938727fc3f849a19c72141472c8ccd003e3a44724898183222eac4ff414598a219040348a3d028a260433189a11386397a4d0c663130200d416380691c9226843dd88991156239c7378847019e39724d0c981006a0b1c03480e1134214145b789c3107e38d450a830d1c6e033c25c811101322a124e1c0350c7a0b1c17d89f91cd126863318981006a0e840348eb305c23b141b685b30781260633182c71d8201a472489a10f76226445588b51106239c1b88e6f108e253c06782fb1302026403f49a1858e26842828ebf16de0c4406783931072270c76349a18cc60b1c760887d1d6622944afc37105c23b120a2cc51058e051401a8ad31342257c41649a180d20b1c01a8641147a198c4d08dba95a7257c46149a196de141471e863f01c22b4c41f8845107628542d88e2f13422002569c505058e00d476380cf142a2c6a0a2c06918a2190451e8663058e05147604a3d81822b4a0a2cc510cc6392431e81450f76226445588c3116a220c4738505147a211c25c82fb1c890516331814513863acc5b7883f1c9a20e24e1c02f0c7a0bec4fc80630672270a0a2c6630c7a0b1c0348dbb0a0a2dbc75f80cf0222044c0a28ec7028639144224ec7858e01a472ec113035a18f417d89f91cb93afe50a8473072621ea6f0c63d13f2044c4dd8de09b7736ec4594eb58a6e10642d983c298a33ad4628442d8b6610b275ac035058e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f4c41f819711de0d5c29c831f19b201dc11e880d155632120b9c069133e263c5f188e70ebe05cc05780b70f8e1bee37d873b847a1f0a37dc8e30df61cea4ffc79b0529277e318828b14d2003c3698acd0e121d2c1be83a9074e14dc70a8b7490a718c4145885314d20de436986e50e1200b40258b8f196d2746406823d8d1a08f24e1c6710a021ac24cfc36906ca21a453487ca931f007c3d98ab30f3d25e605f8d0c828b1914344868702891c4e0ef8a328ddb0d44039824917121c5a2f2c54f0bc90fb617c8878826f16a44bc412195421b7466883e0808314e466c807707c21be437987130dda048409b813901620fb410f804092f315344cf495f8b322a7a226c59f089925462848dfe927f02dc6194923859a248a499c0a3180524862a78c3a923f103c20686b28f17078c6a6423584da08d239dce19069e0d44132826715421cec263852d18ba1ac239dc75f016e312a39ac97510b91c6e4398667170904a6171812905cd1c062aa8e1c8a570fac295417381462d52094c17302511b862f08b56810b12e426480848c3f016439d82688a571e2c2ee440189c6372212dc67f108508ae0c38dc682af19347228b7b0c8a19f40a2cd1908c504261f9849f0571021642f82fb0cfe391203fc0731ab901a603f82c710c2230408487fd032201a43308a5880d301fc4308069010a264441981090ffa23040c882c702ae00d472883a106ae098c0a2809919e60a720a2c035058e045466f814482af232c4c8883303220b1c443839f19ba22e41c98351062e08ac564815684570b1c04c82970c622b141584157932220cc0c883510726333c545844910ea1efc6ea80cf08e210cc318845f052e12e405888e319b1042603f886100d202144c88833058e04243308b091c42221c1ce8c43118e167c0ab88cd19ae20642aa8ae503aa096a0abce89193620641b681438396332a084c0c1025a264441988c1058e11244658e51117204240a18886821321d43df80e10726375406784710c6210f414b8295002a1bfa083cca51541021603f88af00fe230403482c7020e20cc0ab87fd0996021401780350212221c2958d49117210d41c9845315f20264200408580fe041c03488c102ae1ff42658e51117210d4042809908a5021603f8107106601a416381d71182055c3fe811519be0aac0df864f0ca6021446688c703f631f42d9888682af20cc16380e1025a27546a488cd117213240ab802f006a221c115852b8c3e232a115c435072611c4236845308a2059c044801718ea02e4380870882af02fc1154107858e01fc46088a110ea1efc0838661161222e40ab8035110e0e7462188c70b3e0dc45338a75014602dc26384bb057215ac2d481c70c31055e03f8107161222e4430810b118e055c04c8a671c42221a0abc06915bd041e03f88c1130e1ff416388a10f7e01a407088cb1ca222e421a8107004a00d4443859d072611b457c83b10a0e033c295841d08a6026463a810f0e1a377c12086f8820f01fc03488611182261c3fe8e51117210d446582c7020e12e426488cd123e055c04c88f5109609dc17d88191c8a231c157c1cb0539055e16386e1022a033c0bf84710726221c2d981f9027f098c1ab4107886a29d4229809906da044408a80cf02fe11c429c8391074a10641de888680ff01fc4c8810710b20b1c03f813f1d5638a209fc10710b20b1c034885d027e00d4427839f1d6e215c3318156827f01a4163810710ba216472883a110ae1414758813f109d041e03f82c7020e00bc4c782af0c3f19844eb8df4855f041c03f82af0cc618d401a80250e361cd41638eb91242187c45581d7119e0aac65480bf133237f2490c8a510fa075c1558099017e29bc3f9471b8c6a18fc01a85a4855f01a41638107006a0e7c0ab802500fe1c6c1578735917a229c43f88b1117616641c98371075d0abe01a802f0e6a141416382af11563ac443d42af95320c5c16382af13ae2d8c42342af8a0a0b1c7588921055e3a5c3f54735858e0adc07c8e971d311c6e16381e50ca60b6c153410780fe0b1c4c78735020d0f7e4998950820f041c0348e51074204fe75e8e6c820f01a4163807f027e18d43318107117a229c43f88b103ae10d41c982ab054e02fc3fa8c0b08e222fc06782f507be044a157c0bf12421faa083c6350c7e0b1c08385050b4a1c6c46188ab055e220a38dc2c70c3f187c282887b16de248441c8d1d1b75187e28282c71d6116960f285af1219041e33181d7020e22cc2d78d5e827f04fc03f4107916a16642a2810685b70acc2a8825b05b607121c7c2c712da0cbe06c82b6855f0dc450a894f019e358209fc2c71856036409f422b858e337c09fc96d11d9041e16388a510fa0dc42b581c7020e1fcc5378ea301322742083c2c7017e380203fc2c700fe1984584893e80ff01fc415832f117e21641638069027e229c11587f5020e22f43db886d112221fc1cf861f19ba22c2115caf5097222f41638e5101820e3c458845d01b20db41158e6b10fd08ae2ce83931b96169209fc667117a21646918af50f6e2244163806909ae1fd472888b1027e143c11582af10fd08ae28780e10b3a0e4c2d28af9004a033c70b83b104561c341a880750df10cbe03f882b065e1fd445e88590f6e21b444882c700d23944458861f10fe041e7318035058e041a30fcccf0b3a) (ReplayFast.packedGroup 6 0x16741c986ab18ad161e758859d07261aac2c3498395960ac406c80f91cf5252e4c587d890a71d7c424830910011d7e17a8ea484e7199c17882f3121e1f8212ec7c705e21f0a09ec1d700bf2b2415340138026017c353834908920214415825d117e01a43eb830b027a09ca12ec01306921a9c03487d708920214415805f027a0974408886d0f6e22443af82f310862bd426984c1069e2e7426ec265147904f618e884305ea0bcc09e405f80261a9c1a48449010a20ac02f89e7117d09ce5b4835080bf017c13980130d4e0d2403487d710da1edc4488af509a613041a7835104ca060c51e405f84e6004c353834908920214415831d10860afc26e88bf00be071c74d44dd93162794147c653117509ce00986a706921124042882b102209cc4cd88be84e7004c353834908920214415881100d21f5c13987b71122199c357828f10862e741a7835100e6151a147c01310220b843af4273862e0c74555884284bb0c24183813d8ebe22fa09ac1df13c5004e35383490892021403484dd1ade214c41887c5032e23bc18e801310360be417d83570ffe1f8c10f80a91305004e42986a70692112404280690f8a065c4118d6f106213740e38317063a0c7c190881b0cfe0b9408b80130fc627e409a80ef01ea00940068b8d1d4e2084484806500c609cc673413590a61a9c1a48449010a35bc4188317063a206c03487c50f4a208c33f82e5022e004c3f1813d032e2d9440f809d015a04d425c84c70896391441682b911c600241478e0f0c6504d6056809d062e0c7440d867f05ca049c17181971046207c3d286a704ba208469e88e316e5004e0cb80a9099604d44a580131569214e4f088ef06921a9c03489e11ade214c3ee4b19889203224f0c3490d4e01a426e8d6f057e278255ac19700e1278618e8317038e2ad43e38849032e193c4cd82ab054e200404c830b06ae278410f8982956b112474d8ab496130b843f144dd8d4e0d2422484dc960b0bc40f382a695df007c6bf4abb85c21f0a26ec069010a017c73984dd062e0c746b78ab590920afc55a88b71c5614140678dfb056a0bcc6b48aba956b0afc59c4ab385e60a92555c2bf159230c2551c2e10ff517163ee85c50f85137647784dc93bb194c4ee4a59857e0a922e2cc0b0f8e139e17087c080bf171402f8a5909ce0c2c17a87f5153f2de44214a9d974e2ad22e2c05f09ce171452c4a6d9a5a39ea2e2c30b05ea27842658197003a17141a849e1832e219c3f2489b825a03222e2c1970a72171403b83568b8b065c2998505175636645f0831f06422dcc550870b01ae327453845478492187a273c9e700bd113e2f585af0c49017e52c80851056065c02f8351063a206c17d844e80bf02144158a59032e017c227c7e30152132c4a580f5001e01c202fc085105629640cb806900be20841a88317063a206c33f82e31ae604f4093825d09723914416844f02e238ca227c4b91042198c27389e1105e25d42278c2889cf19fc27385e10d49097633f89f912da16cc29985390a0a1064414854709ce2db44f085f10c4a05d612e81748a8f17842e244e78cfe139c27a8b6c89cf139c44d405f9056065c411881f0f4a29b418e831f103619fc02f84b91c8a151a02fc67f103e1e9441585330a7211345af882d0b6a017c7224a6d91de20aa2a3c82d06e2167c2b58a6d0a8e02b404e8b6095370c2c4674a8f8616032252cc069010a1f1432787d710a60c7464787c690a7193c4f2830b02e7347c1a8408582e62154042806910b21f246a8885e810b01a40b988550f9202bc5a1817310b221540348a5910a60c5c3e4867f15de132c3f382fb010a216c0e589f1100529a6127858294b305cc42a8069148a1f22504c5ff0c49214e0b9806910b221543e480af0f52213452c84cb0fce0a5c5c88a09106a14b4042885294b301a457787c880e3115c29c80f500e22ebc1d4841f005a1bac3b3485381de03d4429885a947b32c46d04a31996e03ca4e8c79b0e7e18ca39dccb10e75263e6c283e28ebf302c3fa427f8ede09fc510473b95da0a5c2608bc08bd300e4099420f8bd2083c11b47398a9e15d237dc5e107c517f62fe86a482e701a40b986fb0fa6229c3d98869111222b40cb83571c96239c131883f1c3223bc50d873b0b9608840e3873910191bee0b980690df61f5c448886d0f6e22fc0578297165e18c414584c109a60a745348a1b003215943cd8acd0eb21c7c65881d28df713746a880af10e61ef437d84c70ebd13766b787dc82e701a40b987d7112221b43db88a7015e2e444218297053a1d7c3188ba914d200643cd84dd16d20d441ab80f500de2dca26ec775097219fc3db88910d1a04b417d84dd1c8a127c45d8a0903962dcc7508810847b03d462d835482e701a44c7899f1c3205cc25c823d0fa622240cb88ef11ce0d5c18f883f0e7627443f880a713bf03d4037800d1901274633f82fb1c8a22a40e589d08e77065c14a829d190a0a2c0558b730da601bc03f8709171e03ca11ec069130e131c37d823d0f811bee0cb8465169e2acc42989de847b12e403487cf11ce1f1c33f82fb1c8a1f6411e81cb0e7508f603487cf11ce1f1c14a829d051602dc37d417380d238644cf898f17c6239c0b9823d0fa61fc40cb88ef199e0d5c25f831f008108f64c38b190ebd05ce034899f131e2f8c4738e1902e6)) (q (ReplayFast.packedGroup 6 0xefa6fdc5ad026937d61318df18b6635026f6c4d30ea937ae22d8de787020f8a6f0c2e11029234e30088d29bbf1fa417b88049bbb37643f182f70ffd376617982f10fc1375e36b88e3099e1d626eac321063e187a5b0c1c716c1372e0f28b609b930afc4fa4dc780520ec25ffca1b15ea0fcc24f8bfe9b7b15f46ddc49d1a3136ce25e8d869573194c0f282bf157127b606789ec9b4302bc50883730e75366e2d78d2e9b27286c57a8cb107e61d6a6c3c5d90ba207b24dbc2bf136d360e15f83d89aff037c1584d7998f2118a6bac6f30ec210826b9c5ed0ae535a6344864899371a2468c4ba79b0a2e9c64d8a549ac3073c0e58297143633e464b828b0ee50f6617983d897ab127c21d846c884b10942fa8bd492cb153c6c3423998f20e2c1fe82388b6316c44b2483d8cfe20f26afc2c7067639aa47bc2c706760ce447b4cc981b2378a629c3171695302601a895c96971254163803519d62ca45a5417d81b205f2412c3170726209457c4b75872627e44e4c6ab0b011aa64e4802a86230e4c18886a896ab191434386891a32116a5a1caaf1a46276254ac29506da33224c1c2f7163a263a4bcc03507f5250632a8a9487bf0d2435383de8b4b19846ee8adf005e275a1efc6610b5233440eb808113ad0b6e3fc80bf1d2a2dd2013c01305b6260c4a083df0ff63aac05f81b1181222dc44283930b3a009c0868025075e0dc474a88c487bf0b6c009857f08922d0c2d28013130625042bf8eab07420f7c4bc89998b3a16644404979802614a45c38d2316aa384c4cc897913f20e4c05286ab063a314c2c04b4385b6004c4c189411686286c6aec5cb16af16bc09a4b43802615fc6918b871d560e8470983df16aa16744cc80bf05e626c24ccc7f3168627e24c1c57f0cce3aac1d088b707be22142ce839306210f7e24a85b307bd25062bf8013089225042d2c6531d560e844cc85a49283302c4a08317130525067558b571281260e0eb89829ab7008c01085849807076c02f42db8fba0b6c60187d885b7194c0f282db054e0c743e382f318161f02601c6670f961f3c3cf8693143a175418b831d04ba243c60187c69a871cb43cb4bcf85e62f3a69dc1d700bd349645b80db0fb92a6e15f8a9a9a3f0afc5944d1d857e15824f6c2bf13d9343615f82b095af078456b448989120e7a681c64b0c9e20b25dac2fb05f21f82052c351069e01cc5da401b814a006a1efc03507bd0426206810899cf19846734cfd8cda364a666c651199933ce32e8dd69943198c650469d8cf21a72020c2470081234e5d588d2953b199c54e4c5b86ca316a00dc37500350f7e4c883de82130dac0844ce7858637aa3afc2c10ebd14ae204852a93cf0bd44f342b986d60ae2668c6611be933363308d9a8c3316a430c405f8582017a587c2cd161d2c163298b04841f0be410749238ca6248a09bc64b026d10b6019842c935b192c4d64ca985e22ef2652c67f1ae51166328845899430b146f348fb8b4223ea61ec65d187904d632981348bcb192c2f2451d8cb6147264ec65d1b79289e3308a2686bb0bf46d942cb85960d7264dc5f31ae9323e2f58d7898f30ffc1c54c73814631be145829698b70f845c9829698a3062405480ee98131254604475f8ebe04f2625c82513c128f635585b71c8e285250ec6670d5e004c2948a3d069e092450e4a3d95ea1304269866715b21abc1a783510a1e092451e80730c3d310e1368062986f1f2c2ae8870986b1f0c675880e974710d414b829d0c5e0a2c2c189d917461152614c0cf15f1309e1ab819318f5302601a8728971f2e3c422425d84ba1f12565c2bf1595300e60182c7027a09dc3ff4c0395761f025c7c2bf171d2f3e15f813c953b19bc338862915392f0626985d30d212b1656282b6976b057c38b43f583060fd25d7c36506d6159a5d3cd011b062f3a5c9c0190f352e3e1838cfe804f033c06d8ca1116d006e01d81cd004e006a5c6c5b312da07ca394c1b1017e0452386c5b3006a07da354c54507262e345ae8d230e1a1ca44ec43118c4e1aa41884b8d886a0c443198af90a1e38425bac6671186243c3fc898b159620524ccc495006a16c41ef49418afe004c1d08b7513aa26644a088630f5a220443e87eb100e10d43578d230d6218045af8b1f09aa0ddc2284b5f831a2d7a5bac57f074222144a0c495006a25025b0c55118752d5e2ce8b57086a3ac41c98471019e2dd45b086270d531aa42c04b618a1e142c00985290d5e348c3008b6096eb18d46154b61886a075c1558099172610d404c8a67175223145ed8999031a204c5afc26706a52d5e709891f116e350c459886b13aa2664420854506e225d453987f3101e19cc60081cd0442348c4718e1f06a52d5644087eb13162b2c4034b4b874225062d989408b4b15442d2497991660dc44ba898b038e25e44074b438fee1fa43f9837114e60e4c285850f0ba6284c6924b0f8fee204c565c1e112f12ad61b3836b0b0127e621a8570929718d462342db869227e433186670d4e1a5426b87c103ae0a9c18387c305b6252a4fcc667002627e43e685b308522ad43ec81e5054e1a5426b87c105e60c1c2a8813503e607142ef8a88956b199c3578693131617fc2e58d5b0f8527e63ea86670f961e7c758859d07261abc69186950d26180426985cb163e284c1b683710fb2075c58749e19d62) (ReplayFast.packedGroup 6 0x286c5028b0506ae007411084dd148a207a3bfca1b15ea134c2608667104a0c7c1908a05160a004c2948adb032628f45cf8b7717be0fd437c85b90b6e1dfc3568ba1086a253c319898316872e4c5224adb904a28145828a61147b02bc4c14825862e28144128a3d179e1fea51eca3d104a2814582831f06422bd4658898b0982134c56d819317f22f7c5ed82f30132277256dccb106ae099c5fc8ab917b528f64128a05063e0c8451e819315b62bd450d84c109a6172c5a1827919512d0e3f08bdd157233e44094a3d852220946ee8a3d0a8f02642a34b0983c22962582cb870cce227256dcaa3102d28f61ab8263062e20945028a3d14c2199c5c34a6186ae03d4037801d1ba928f61488ddd0ff6205c58e81db174d25de18589e8923f247c5cf8976943b2dcc1fa8e30940b1b140094977953a2e943584825831231441a88733819e1c6618b8d0c89f71abc27d86b08b0f0afc5c6454783ae296227dcb950a8d0f7e037861e8713054c0a7804500862b6a0cec1c712e9009e1ef8273027a009c0ce84fb113a1ef440b8ebd069e0d440398389109219cc3578b890a8d0e261c4858710610e262d781e3164a0db450780b507121fea27dc19d004e0e3429484fa8b0f0b3458244fb8cce302c27d419d804e04f4139838d0a520d2410b819d113a1ef42c388490ce61ac41a7835102be099470d8e1f025a1c6418989231061161e0ce87bd113a009c139838d058e0d3c1a8826704ca161c70f871912ee20c238cc0b518b6283a2c3c3510f7a22742948717014a056c50a8d49116d06760138667170e0e34294866718162bd426084d3069e0d44658826704ca2e240ce87170e320b6e3d5876a804f0e3413982db004e04f418b8b4b062e0b1c5948a1b0b961ccc2c38c348e6716bc0f18d4d1531161e403882510290e2617b838885b70c5c1638ceb16962ca445b888518962322013c66704e60e345c38587062e0b1c6758b4b1652302c399802705b51cce4148821104a20ba2c3c38d04e61ccc18b8021058e33ac5a58b290f6a1eb42c387ba8e6709cc1c6831f06420c7418b8733058e33ac5a58c3710d62094431427387be1f3c3e5879f0fba287413987c10fba1f3c3e5879f027a0c74190831f0f8e0b843e18ab90e661f124f0c8e3139302dc3afc1c905391cce57a84c109a613746398a1b19620d5c6c3892b0eb21ccc03388e30392081230cc5ed0bbe0f8a188c1d912c904f6188838d027a14a4502413d862222b43338619027a0e3429484fb06221d7a30cc3110fa604f41c686c5115221a43d98889115a1d7c30c882706a233a457a81311ac1186640682cd09ce3aac30c44e7859a16cc27346198cce21a4444869315ea174c2e684c503da1cb445281e110f60e7430c8b4311551d7e45686ed931622a22e2c56707e611422d2cd4911650c461ef83108abb29cc1108d6286230c44462889510de1ee42e24311939204f41c685290622247c1a789e10f7a212433986ed0d5d0c464e4875f027a0e3429485a513c21fec1a78263062216642cf88c91c422212188c2c703620a4418883390676018c217802f15c2010c40b81f90b661572188c2c719d62d2c59488b7062222124f0c667131613ee357834f06a209240398b8904d213ec0ce45a5827a169441888230f4a207c50e48f791ee0aca2d2c9c90ebe0b0401382c105b61fec46480bf0b490b6e16082da93931d7c1c689c9181623124e4c9e11392298406649c993921a9c1a482c1004e302c66888c893c3278405a8cd3181622146af8b4a93c325dc4e4cc0b106125de1608027181623242d488f71a3d1d7e3ee87cf0f961e7c2e2ca1d027b04f41efc6c5071904f61ef88ad071a2c4c09e43df871a04f425c83df15ea23121efc5c5071a0c5c5a585c5071a04f425c831715ea22141b88a7519d622da16dc3df05b517161c6813d16261f721c6c6a7069201a400987d2827b0c5c09e838d16961f621c6c13d18a60e32273c03512ed0e363e987dd063a1f1c4c587c31816139a139cc0b0fb904f6190831d062e04f444088c51152211460587f704e620b41c6881318e62bd42608a1b112a21bc3ec83171b0e1c3c06a82c719d62ca445989e1118509ce3ec82910582009c1ef88c2827b0c5c09e87d310f609cc1638ceb165222944558545139104f609e85c5063a0c5c3af8a3d10761e9c41c88491036167c1b8866715ea24cc60784d316ea33b251ec31704e628f44428831058e33ac59488b706230c444644a3d862e09cc18f83210cce33e450d8af5121e2e1c5e084c1130631cc5848467086a384c51e8b7510c61dac3a88709072e03542384b75886a0dc453380b7057218cc149856a947b119c7098c73170e15145ba886303da28f436f80b717452c263338b870a522c2461b8b870ed62e5c6fc4b0984e615146ad8b0919d621f2584c5451ac6355c3b98ceb10d5260e58487fe8ebf04f42e2831d062e1f1c3ee87c318161f041c6c983071a10922e2c3171c1234d4139855d931622144188371028509ce2cc859f0aba220a09ece01063a0c5c09e87d3107e20341788c02827b0a4418e83170b8a0b04013813d1a3e211a09ec2c10ebe09cc09e45c5863a1712700ce09062e38044c58d1f119138264c588ac94b70b0452d4e018522009c1608d3493930e4c4e48eb093ef16b44fb4dff8cfe0bd43524dfd8b66))) (q (q (ReplayFast.packedGroup 6 0xb6c32984670c721afc530886d11221edc45d8a3d117a0e6443f8c0518cd0e66530800906e2167c6078afd09a60d4467c81930eb21b443a98761073210841d54a3d801215142cc83730306064c1a7897314792c3631d863516190b6e16d8b4383120dca244c481091211ea56dc09911d10b6e35d82da86e700241a842db80120dcc16d8ab98d7e0df6530882b169e0df4144868510852aae423876f10292a6e60786270a8a152434a8ded0d250b6e4f282db14e300241b9c6bf11de22fa16dc291001229c43f487a10fda0d441a78c0f0306064c16d8ddd0fc21f94336861f057e078412182ab05a60b5c04c8631051a115436b836d06e60de43f587f70b663052538ca6114e21afc5f48a610cda1a4c2e585d516ae22ea538c2f314c21afc4214a61801223ba4a1c5511795247e1a782db844e303c26e4009882e002416d88cd14c20b6c20b891f05b6105c00488cd14e2250c2658bb09287250c0548a8494e30b6c20b8009119a2a6c3fe494385b6105c00488cd12862986327891e92870b6c20b8943123f20cc20b82db0012233448f8bb092870b6c20b8a710ffa02a44a18a6094e30b6c20b800915362332530c2db082e00244f6cbb11199247e20b82db11421efc48f494f819e31a248fc197123d250e16d841711720c5c4f68a7085b71aec16d492d85c2210a48fc0af082e247a16dc009113a1ef416d80af082e1afc45f8197123f0a5c1ab8289048e13ec67284648e770e4c44244b5886e114a16dc009096a1aec41840118cf21a144244009882e004416d800910651c8e20b8d51118202bc43a88a10f7e2bb45a784b90982134c26b828b0ffa2914507801906da1cec46f88190b6a109417b86f19b0a355216dc6bf0de21a1416d8d511722210a378c6bf05b60df66a887b710da2244057829715da18ac14484d309ae210c3fa8a45141e1a4c0e380190b961cec13f881085b7004435f882b1692004435f882b10460b6a004c0af082e1124070829715da18ac144828b09a6291427d8b77133e283c34980190aca1b4c0048acd0e821c8c3a5832906fa015c6d081d289f705745df4229911a08a2008c011082e12d442583190636105c425866d10ea22843df8b3d181e1a543fe84d3015a206418384fb032628f446382bf03c2250a27dc417103222843df8357057e078430f82a500de327a25ac3170cba2a3216dc197195e091c16d816919450b6e2648417129d02b665884dd17d624aa008c011015a22440fec197175502b620b809d8d7e228201fc4b51259004618b809d002206240cb8417007e37644f88824802302740c48417123e02740cb8189082e2aac04e834b0326062418b841705c607f416d88750ffa303c658822703da1bc4056801085b702741a581970326062416d86bf16d10b6e18b82e303fa1afc4368c0f1962089c0f686f10022175456d422990d61ed4495422789a60b6a01fc68510320b843fe40118452089c008803e85b7176434c409d94c20d5c27d841704ce0b446078cb1013a1a642ec82db15fa013c0b2836501e603bc6cc800b130502766588c0f05a2134c16d804f02ca027248fc6650d0a1a4c3fe80ad8baa2ae204ec0ef09a61324607809d015a32c448f88de95732ae44634adb957222ea555c2f315471ff435f87f485b70ca451f82db0e8113ee27d8a9d921e18a46b2494f8652253c3a244fb89f629861238356947b303c67c892b09a628162e9869889f713ec5df84fb05a2105c194874513ba1be43d182e10f4127761ab806f01e9260e60788de929f303c34a869915fa2f8433483f10db513ee18b84fb02d2105c6518aab104b206435f881089f713ec1688417003a28fa27dc417181e20944a78afd17c21a641f884fa929f209426484d309f6247e43686bf10e9209604c8dd919f22c243f08ab9102513ee02480ad17a5105e5028b05082e0d3c1a88073030613ec3338af51436209435784c109a616dc1248bdf015e1e9440f892a89f7105c1a8818303120d3c03984fb140a2c1400985290f7a212443986730d5e092448f83f5013a02b44714825882e0d440c1834f00e62814582866715ea286c35784c109a609242db8bdf0132151c4c58bdb0eff194c62045478c3e09a43d58d16882f13ec5028b05063a0c7c3d3883710922bd426084d30a8e105c40d80af169e283c5308b4307e9151e1908cb109ba309a20bca0509f60c744248af509a6130460587e5106e1e9c18f8321160a200420b8a61032624ac67c8b8e882f13ec18e8a051092302c3f2830715ea134c26088370f4e2c1404c809d015a105c4228cf911bd13ee5028b05002614a43bf834f06a201cc0c481830a8e20943de883110e6253c0578265153a13ea412c5470efe0d440c18189069e01cc5028b050cce2bd450d86af0982134c12485b717be02bc51e87a5103e13722a3ca050efe0d440c488250ff60bcc3de8183069e01cc00985291546205c1328547123d20963bf8351030606241a78073140a2c143338af514361abc26084d30b9609242db8bdf17f202641798825131627745ed482585e6098c5de8bdc8eff0c8418f8825129e302c190831f104a1dfc4a7ca05160a1ef44188873015e29145a78a0f00322d0c64083f506ae01bc232477f904a0c7c1908a05160a2bd426084d30efe32c44a7819317be02bc3d2881f18f5253e57a84d30982) (ReplayFast.packedGroup 6 0x199c50d8af519f2174c3ad849f0d5a18143c88c1589123212603c7bb10e22264190831f17521fe418e8847062e2b5400488ab17fe232433f864d194a0bec27981270d4a13d437d4bff8cce2f4e69b848919052ea6053818913ba04825bdc65917512d7e2dc8632924f110c2418926828b19440a24ad5813631ba4c1cc73130516ae01a85ab03ed2b161448b4f157719b4144898519f21a4c1f9875b0abe282e2508632844f32c41138c0f0eb107fe14486730c65046633982d51416046408d81fe8713049c1c445c1849a005450582d50d5e17040458b4c945318d456a457b870a2f4c2bd49af802a32024a7c295053a0a24053883505f61f9a37ac43315891ace014819501e5179604288608b930bcc3f345538d0e326a1f6c6690b9a1a42150c31d02e7199c56c86af17fe0d3a0b5c65f189104ae0b5812b0fae16ac514858f0faa17fc2828c170d6618a418b894f08dd05ae09587d707220e6c3ea850508e634c4067831718d104ae3eb857f04e60fb43e286550aa617243ee812b064a1f1c18e8d9d02e504ae2e487dd0aa609cc2bf83ed0f8a19543e687d70f8626bc6038b5f05421f642cf8abb0f82031437a836d18f215bc0a981550b9605ac09586a4854339140ab8b7b0cfa0a8468c85e496bf0c2c5af4c078b921f742bf83ed0f8a1f5c139894116bf2aec3e045c984e615fc1f687c50fae0d243538af509a21f046c18cd08aa715fc1f687c50fae12e457a82730caa1f7420085530f8e19cc18e86b10a0a1f5432f8443112d154e3ee867b0aa6178430482130b912aee5dc83171a3d0fb613983ed0f822aec25c84f315ea1f7255dc7d70f961e7c3e788e70f8e0fb43e08b5f15ea2aec5b0c4bd099a199c70c8cb109ba37e4296835696bf09cc3eb87cb0f3e1f3c47387c707da1f043e687dd0c9a19fc17d83251c8a1a943e187d90b9626bc4f7c59f18fd0fb63eb87cb0f3e1f3c47387c704e606446678d05177238641ab84bf0fba010432684b9064a1f0c4d7826707c22dca192c67f07d909ce13987d282c70c9416a81630d6126be4f787c5039626bc3ec49ef8a521f741c681c70f9e1f2c3cf8dcb0fb207344f78191057e3a6c3e3831d0ce6168c5af835304ca086436e82d70236238a4f7c1c70f8210561858414935f2d843ee45e58bca10044f78e450bee26ba602ccb118071a64266875897f319546204be99a4e1e125c9c2890cda2d2447088f50daa1a4c0e786ff0abe2e4a524c65d056628d45244bdf9316217a126c32305a609343574bd783ae207404c8bd3838e0a72512c65914492f3e35686b3048e3172468ccb119291d1632e85a9144902f607780f3001602f4047808d0c651be60cb853302d22eac00e86f90e8a1a5433683289013065c2688af5195e091c00e86d518ee14e45d5816900ee28fa370c80d09e604b40cb864d0d1a202440287a311ce200433f82fb0d4a1b8424e8445024e234427e8533111e137c3bb86db0cde1ac418b82e4825719fc33e812a979717545234bc199f232c44094bbf8d2a1a643368cac977b03140b6c65513d1037e0b680de8e6b1cd442d4bb792ea21125d4c68118a92e9e32a8ba5857e23a25d1c1b9034e01a25d0c3930b3a16125cfc2bd056505760ae8bb6972f0fbc2b34b95881e362c3034b93811e18ca46ac8d5039232125c8c36706d211c252cc6a7001222243d98869101a22b435f88a7168629644134b43832e0d5c133826511de32c45a186dd147e235405588f49687065c0b484fb111e14cc055809b165f12f446f4a59801222b4592883f0cda1a4c2e58b5714b12c9615f8b0d8cba344a52fca5f0fe51ce601480788bcf179c39c470b80ee035c03f85390e16127c3be8514957316cc0f18385164929c60408c4303e5299e06784fd08e5298668c8d7294bf39042394a59915a17544544a3d8b5e15e2503c7590cd6325246ac79b11a926d632884450aa230f248fc2bf1369235614b809b11c51c8e2ea81cb1a9d195e2418c1c8a432064170884a8913073c471441785c220621ccc8f30086018a092c52102490e5e0e3827e86e7266c3f0428f8a32122203ec15300fa053a004c417051e00245308a5e85bf0dc45084009851e105c4668b430ffa299c0048449072e20cc32b8b2f169e0d3c48f837309720a24131881902fe212c2f78a070e460bdc16f8150872f0a3c20b8b430ffa247c1cb8819013207841838a58872f105c1478a670ca6231c43a88a10f7e28f44658b430ffa2984460891f06e620640c181e1060e32f46078cf9072e22e41cc8887161a303446a4a67882e0a3c53089ed14430a3c20b8b430ffa22843df800914ce20cc5a7834f06e6247c315828904c6060c0c988191096187c3918a450d26090419d81c70b9628840314a67851e105c5a187fd13ca0c1c40c891f882e0a3c43a88a10f7e00241b98183123d165624d8c0685b717c437d428f85b60a3c14884490b2a156435d86568b2b165453082db0d7e22ec32588be8b2b0a3c1488ab8872f10d45d48a67173e1d643b587530ef60e5c2898c62851f298453882db0c6a18e414786bf105621b444887b70c9e22fc51e859511790df6464864f105d0a3e53082db16ea1afc147837c971f230c329882e848b09141a74b759a062f5c4184a7194c21afc5388b4b8d7622fa538ca711571122631d8635091129c616d864f14e2)) (q (ReplayFast.packedGroup 6 0x165425e84cd09722b54224889910e21eec36088cb0cce286c34588150eaa16dc2dc85bb1a56305c284852d116a227c4418d0913a21c4408f84250e170a2416c468b91aa23422e3c0ab0ebd1656084885d15ea155e36088ca8a97042442e86c70d82232468288ca872f193448a4109815a20bc1a48529113221c43dd810911ce1a9c4238069010a1f6c4ef88ef175210b43fc88c301320e5c46484f305f6055a1cbc109015a20bc29483490d4e01a43ed88ef1752230c3dd88711132277c3fc88e7108e2bd450d8a2d09722d842e58aab072e2052084c0ad105e226443887bb1196152c3ed819715aa10b41a88357014e02ac12387f90aae211c1448b9d0d7623243368b43130a1a4c26684bd0c3e01fc03780f30e1611a431985b902121d522abc7db119602b4417889910e21eec6f08b430b29152e2ab854a8b2b1aec4644557867a33122a5c595025a0384056882f113221c43dd8847051223d447080150aae0d5c1a7818703320c646b380590e06171c05d86bb011e23243368693172618cc2dc854a8b8f02b441788f511c2005443887bb18e6238a2abc0ad105e211c47081c70aad16563fc8bb9062e33122abc2630d6912ce19e8cea885b0a740cb80ef01ea0d441ab816500de003459b43ff9ca222d21bec66b097a1a42151c429091e3a7a147c16908dd08f62658aac815b02b415e823d108e0cac55f80ad047a211c1748a4306560af469d8412847b08f405682bd11920c04148837d119d08f6336823d03c2079440a8989118508f6336823d0ff22cf44558655051d08f611e80ad057a0bfc165894b054d0a3e0568c6b102a1a4c2ea85cb16ae230a11ec0ad0cc62e7c056829105460df419b88cb0656211c3368317179a0a8c0568335050e075c540863b051e08f433182bd03e200cc365859485470a3c45580ad05462ecc68d83010ff2232426b842d066e0ffa216c0ad0cc62e7a151c23d051e02b415e80c905fe233a147c0ad057a19541518847051e24f446442a38cc602b415e8d10851f0a3c24188bd015a36bc36a87f8851f198c05682bd05460a3c15b42a39b6e02b2147c28f015a36bc3fc84430caa198c17483010546211c464842d18be1b5445e88f10aae171c324442d815a0c0446482e9108e19b417e88151b5e1fe4331842d07020e1c1cf88c31316232c32b8535117910b633180ad085a2f44465442d815a0c04174828f0546037432a842d0b0e0e2a216c6a70886198c2a883850c920e7c48984b30b8e1a2a147c0ad0caa0af4474423d815a0af46a440ad90ba250445e80ad047a22ac00487db136e10b406d828e885b217414889b706fa2e3c11e88ab00121f6c4a088bd116a10d421684951106167c1b8845109ae1fe456588150e53175465c442d847a22ac42e8291136e0df45c780090fb60b040568941117a33cc017842d0e52220c63e87f8885b0e8421649b7815a250445e86bd10ba08f445580090fb60b044db80bf11d126de42e88c9047a22ac00487db058202b43fc84d7136e0cf452d88b515b62a124dbcad7136e0c4a56bc85d047a22ac00489570fb526de42e823d115600243ed82c1015a33cc02d802f156d08f642e8655136e1fe415f81d70556026406187db031208f24bbc027115502b6465885d015a22ac1fcc009004d02b642e80ad01320fe406187f90fb6062415f81d7047b1f6c07780cf05620c5c11e40ad815a26443ed40ad8caa217446580ad11922b5c4bb87f895af2de442382f513d102b642e86551196226443887bb0542211c6c187f903122bd41ab8351192e286c1f98247064202b456b8814928321744388529186e1a9c009806911561f6c4a088c918860a843fc8d83108d250642e8c370a52004c45582bf12821fe40eb8e9b1c0e211a61bcc37119531260eb8a6c986f30dc45589b70ff2195442e82bf0d7623240eb82ab01861f6c621c809177130de42e80090fb623b6679802f05820a1447646b5858e2c2c67943f9818a02fc45580090fb50f76161841285bb19fc464885d0d0a232c3228637113221c43dd8a2111560b7451688c307ba0fe423180991ac10f7642e863714420f74455442585c2211a1eeca2d11860f74441859f152a10921eec3dd07b6379c212c6450c6e0a5414e82890132211c231868509720ffe57a88ca87f30f741ed8a2d118619941b683fd07f2379c441859f0d26175440a8ccb04f2071c31282390d6a05d216eca2d118619942cb86930b96175440a85b304f210941b683ff1996071c16e8238884b199434a84b9145a230c34985d5102a17341f286450c6e226443887bb08c6026414b829d0516073c47188df192a131445e84250ff128b62d786370c8628b43328910944311245108026986b1a2434383e2984f1e242ed4c1d91ea0a2434a83f31306112c5af4c078d2a36cc34949df8312029c53d835706420c7c4ef829c84ff226443887bb04fe1fe4053818914f60c8418f8af506ae136426280ad07bf0f7c07a427f90e205cc18e8847063e002445584ed0a522bd450d827f15570c74423831f001222ac44c88710f76321414e8b7307ea02640328357028a099c555427f87e6172c0968559001222643dd81c704fe1dd43c483f509b60d5c1ea82210bb509fe00488ab10e21eec46a88150b5e13dc2a9827e97530c7c1908ad50012226443887bb1752301c45e86c51192) (q (ReplayFast.packedGroup 6 0x17c6242865e8b83096c42c87d7117e05ec415864f119e0bd418588430fea2d2c5bc88c08667121462f42718c9a10046f54083859e0acc1388333150207e40d3807b01062b821ffc1a7022505ee0bd885904b71b1c45f420f85f60e5a0bdc34915b622fc0bd820f1022096c3fa86bb118201a43eb83ff0f6e21b444889af1652210c33f839687ff172c2f58da51175096e1a4825b0d7601a212dcbb10fae1edc436889113bd083e32685f304f2096c41e840103aa083a12dc25b0fea210c35d834900d22a443eb425b8be613cc186891507fe19f433d884307c60a245178cbc82f722fc1a48adb02f617cc35d88c100d2009c10b87b710da22444ef87f510e2245442186650512238418e85c111e905ee0bd8811069219343db886d112217c435d88c100d2009c59489af04b61a922f8c3490f6e21b444884f30be12ca63db886d1122277c4d787f505f6210a37dc39b118505ee1a487b710da22440bd85f18fea1aec460806913be009a0bdc8110bd622ec0e5817b11c2210a0bdc5f10df611142f0840105f6049c6fb86bb0e0218844bf817b046112ce14484b310852c8e30e8617160f0adc0128b6a95e70cb417241b7836e249a56dc8bf15b61b1c42c4ae5859e0d6427c828695bf0d8c1728123050d2b6e45388bf00262ec256bc06500c52ac61638926955b0b1c2d54a6b8fb62c1c1594933926602dc15c412984160b840944a5f89921a62519c4d10d3126be4d78a3184ce2faa516c66d0d26261467e84a51b0d26be1448295052e2e744d7831904ca0d3a00fc01f171514262848b890a65289e24284768d17029c622459199f22b5466b89fd0d2a1a6414a82dd0cd61dca2bfc5a90c3a16420bac6670d1504ae2bf8174804f04ac013416b82d6009a512cb7b004d16ae2d580268e8b1d1401347358afe1cd2511ca25004d27ee5968026939f15fc52f49a999c2009a4c6cc69004d26065f9802692ef3474013496b9a3e009a493cb29004d24766a580268e271c4c01347018e02009a09bc137004d042e08580268ac315840134897912e009a485ccd1004d241e48e802691f723ec01348d79bb6009a465cccd004d232663380269187289c01348bd99ce009a0a3c147004d16362c6802681f703ec01348b59446009a455c9a9004d2266483802690e32b94013458b8b16009a42ecadf004d211e6068026905f32fc013481594d6009a3fccaf3004d0e0e1c180268fb72fd401345778aee009a3ddc96b004d1c7655880268cc328cc013465f931a009a1cdc39b004d183630680268c23184401346098c12009a2aac555004d196632c80268c43197c01345a98b52009a30ec661004d169e2d380268b1f163c01345918b22009a305c60b004d15362a68026874315fc1d0439f8afe0e7a30bc8d7004d16862d08026884f185c35c4425832a28c218ac9eb0032159a16ec0ab1865042625c8892804f042445e80270d96217213fc2831499084e639871c807f19b46698693016e3072013c027007e232a056c297016e028c38e4027804e211c5568ad71191009e55688c9004e00fc46582e1102a02b44c588c2815b009c08488bd04fe2ab4070803f119625dc06084ed05c22054248845d08922324333812d113221c43288387124e117c45a844507c6177c1098b230bfe1ab42858d92807f042435f88bc804f0d2455680ad004e0c5413b827e804f1fe42128027102a109c16e827f021222f42488aad11921eec516865105c60b942a881c1042200fc48585410c4218742ba47bb955a2324056882f19ae230a213c2dd021222f427484e1186a2cfc1f142dd862e1f6c19e88ca804f1fe455688c904fe042445e88711302009c18b8425092213a43dd89cf0372109c4fd402784fe038416e88ab004e232c34289f085bb0d2408488bd015a20bc27482dd13e1260661a89f1062e042445e86bf11961f6e55688c910e205ca3ddc1731195109655688c9015a20bc4e288aa84ff042445e827f0d8a232213fc0ad04fe217441787db021222f444c88710f7610943fc86bf13be232a212c27f10ba109456d88c2884b2cdc40a8425025a02b44178981021222644388abb85122aec14a4b37815a335c41749818fb6002442e827f85862cdc42380ad105e042445e8aad1192260442e87db1686230c13f8b0d11952d0e59b8847015a20bc3ed8b430c560a5c05387f9120237825a1cb37108e2ab446480ad105e1f6c44c88710f762d0c2ea881505c21fe45b0c0a70b9a174c56a829d039e237c2628aec96872ab434988c895b702b441787db021222f413f8ada966f260442e8aad1192042445e8ad715b71afc4654ad790e20a82556c1090d8a22f2555cac108f9283e2d781f2936f16cc0f9498182121b2c45e494195020aca49ec6730b812456186839691e30dfc00b80190535041e18d8319020e2612468c4931301220e32e82c7005e374a3afc0b7141e006414e471d91c6089a388c4890eb10f7619583dd14850ffe326883c823f048c652410982122174056882f023e226443887bb07fe1f6c36386c11192232c3338ad517a51656176832b0821155e2d78a4c823f047c455810910ba1b1c4648d6f0aad047e1ff811e8a97110c243845e87ff042442e86c7119221c436088cb07fe199c4e08c1715ea094c26684bd17e21c7208fc10910ba152c3fc88c30d8e23243ed80ad105e) (ReplayFast.packedGroup 6 0x1934020838d1c3223bc1ab8317048e009c72488370886198c33f82fb09ea225c4c7438d810a13cc32680910026065c433838c80830214279864d0122004c0cb8867025a2c9c020838d871a0c3419288790cf619f434d8d6b04f20f46022830d11e50e36048801300121b82020c197175600740048e1911de0d5c1238267143a2a843938769004e0d9c1b583c907a2276426f85890d5614ca013c19706ae099c5d5801d085a02ac640401381222c9c03487cb0fba1e7c3e787df004e0e3432688e70f8e19fc00987c109e60bec19286a51c8a1f0c2e58da50fb1004e03480910f961e7c3e787df11ce1f1c59387dd071a19340098027032212fc6678bb91516386402082470972133c19287c304ce24ac36e8c5d0c0215241f08c17039227421efcaf5097a133470c84dc84eb0b84402426b88d218ca0dbc7110ea9014e079801f00a6012c0ae835104d505ee0db8616812302441ef86c110b1024640587f504ea210c1ef8859012205ec4158799051222ec0f18297014e1f5c16788f082f70f7c42c809105fa0b240bd89f5114d05ee460880b0fea302c0bd47999182202c3fa817b0f32302c453479987be2164048887f105609d4421880b0fea05ec448886d0f6e1e6243fc2fd1b6d1e66144866d0d260a5c2e985cd0162027c64b88de84eb02441ef885904ea0bac0ea820b0f3208dc460817b1023172c50d480b812224b440587d701220f7c42c8303102220ac1ae82c90132236c31a8b07128d20461ef8859155221fc1ad881090ff05ec46e809107be21641818275165602441ef8859060609d42e58ac303aa2fba405c09107be21641818a031596202c415832b10862aa4408c17b01220c0c408804315012046599815480fb01f44d2814e87bf0f7c3eb82c706920f7c3eb8069161a0f7c3eb82c702f6210c1ef87d710220244448886d0f6e09e445e812d159620ac4ac887f007e283c45d403f807e2aea4acc5b31a1522f60bd884307be1f5c40880910fea2cf445388f1117622f41448ac7105523c613c8a0e917b210c0bd87f5167a229c1ef87d7192e19b434a869307e62044448886d19f21d6445e882b117f19540618a7c917b1fd443687b7052e0a5404f84889023075404843df8122075400488a707be22f44158811117604b40bd889110da22fc42188e9958a238245fc2e1012122f667d80909023002445386510122078c2d785ef13c50f7e5b487f5102220ac05387b7112203bc048821706ae0d44123816507bd204640888c10012229c32a80910fea0afc6188a9e90231fd415f865d08b30acc18b8a7a84270afc6974091812220ac0bd8811042622ec2ea898b0d2623043368b251085084e22c817b0d1a1b342d780911056079410982bf149234ba458c61d1a21116622c817b1022175445d85cb01222d5c41545958b5a25f222cc6c108b22302259c1d70b52330222cca1b02f50dfe2aa8744853716b422c427f8c4e15a2109c21300d20244476882a843b00bc6244213812220ac160817b042619b43338843161a2302109c09110560b0410e88e902f6084c3fa80911056030c48788a6843b20440bd82130fea024441586550ca6229c12d88ba8427024441581d70595051e54082b0812320440bd8147118202444c588ba8123204413f8147118201a410982c512e2204413f8147012216b403482c5096502462ac88c100d2084c10e8091066a0b1410982b0843b0b142b04091918201a4109817b0cce0e7c0488ca119ba210c45386950512134c2608163049a32c45f6847d15ad024643f82c502f6199c070889110da1edc45883930d2a3ac4285850f050e286c6c3870f00062be426b8c7501aa1fd404980910b2a0a6c421821d05b1000e285859d1962286c2ec87590e9a361c38786eb0a1e0e4c45e80d500060dfc6f948bd8726315c23886030c6222fc58f4213858a05ec448886d0f6e033c06c80db1162084c4c588bb117a21fc2ce83931d62142c62b847115f218043018a1b0c6217643ac8b1f0e9a22fe4788a12917b0b142d684b3850e2932109c0db0426169c01a88bc842705ec1ce898b123a22ea0a3c27f0426051c06c84b30ab70b1c4fd88d7006a0e720a3c213028e09fa259c0db028d084e109827f102205ec66b855a842709fc408817b10fe167439188bb058e0384448886d0f6e16bc25981c70392084c4538e510ca222c44b28393117e172c2be836d1a3237cc24e86eb1b0d12ce43f82c711c20a544218631096626f445880cf191122fe0bd88dd161a210a13fc17b102209fc66b88ba8f030b0c51a8a81124d09fe3eb817b1022224443687b70b5e23543a1827f1182199c57a8a1b196217643ac8c97093e12943fa8ad91b1a33f418b8843143a216419382c305060574573802512b109fe2d787d7102205ec346889110da1edc13f885914b226bc4218781166e026418889b5117d0c4632885af06212cde3288ad5052e0a7431581c703921a4c36f89650b9636f46c3478182f61edc43688d511221fd45b480a70f020d5c110829c84ff16bc161827e965b094c3034b2997b2346256dc5a10a9a288a45fc3e31a3217b42788d9688b319441c28c1f08b2118a2e0c4d70d31096e26b8d8882f705ec41581d702f620ac45f85c101c20b3412d88590c9e0aac061838d11820e3e32e838f0d6924562d4858e8b8305ec41582bf0b81)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c2114c65104520b3e026889d04e2103420584090a6212e426887ed018a118c219844308da2232114c40b08120db41c28877013a22841d5838510ee19442ce8229073a1fe2138c09d0b222282114c443144a153459441fd859a381209bc42908ea145c1cd88471bce0eea04ec04d1609015e2cc8545072d01561cd8a26809b2e6c0268069104601544f9885080ab013403488230c9e2eac0fe81910f9e274c3f6404d859e2e1c3148673107604dc04e88770b3e0f3c1e683c700ae0154026840d081610241d5846d06e208a4444862108861c0209bc3cf079a0f1c02b8055009a2f6c04e8877026204dc411409d84e2027441142718c3a169c31c86fb111a09c436388510c9e195c44485f70cf626443e7467b881a102c0fe84eb1d5e117a138c6fb111a18e432b88890c9e1b1c428840d0816030c3e7855503fa09c475786488caf1b1c4288449001204f42a681df135918e61bf88a08bef124c23a81fd0f9d0936339824c82c719cc0b145e586922fda2f0c021196916561ed8a6084e311d4138454180ba2e8a27bc5af09ed004e36380128a5314a436644978a52125a24dc529093506fe29481be893314a424c44318a5210c2291c5290a4508c629482308123150404841b9837202420dec1bd012106960d28090835306a404841ab8356024228bc517012113862708090837706ec04844838906024229fc53f0121125624a8090885f10bc048442b88560242214c4290121146e28d80908a7b14f404845198a32024229dc53b012113a627480908b231afc04844ed89da02420d8c1b1012106d60da80908b131b2c048449189220242275c4eb012115b636280908a4f1af404844af8d860242247c6c9012111d6247809080271aec3628012813b01a409888770f02027435d8012813b01a409888770b4e1034205809d170e18a423686fb111909c6322867b0cfa09c2167c6bb11410a8e32881e3102904c60988091054602720bdc283059e05ea151c13117362c12098c52902621a9c00986c7160904c645080690262167c56d8894826304c41b6840b08120eaa098c8a1026201a4305840d081618c4144846d107622344fd861308ea3272098c40d00d216a445084af11120e8c20586c110a207f43e782a3111a0e74236871d086618e409844af8816102425788950b3e3232257c0690a9a01a43a243d189922f8a098c40d081214c45d584b902620f4423142a3881a102424382a3113a14c425c84d108ba0f4606087ec8547110c24388a10c9a1a743dd413182620a5a034c40d08161024034862f0c5a151425788a107a2024415188770b3a15c444683ab0a4e1aec44e452786da225420684090a6212e426488890ca2110c553846285470f44048840d0812149c44482a3113a1324298452780d2151444a862f0a86149a2a4cc3d1075149e517859487a301a42a2889507a201a425788a10c5a18bc432804d0f5e10342058409073e21dc2ce8571111a196c32b8889052a0a5c5a78c730762005435444f5881a102c23644af80d2189c5c342a380d2151444a85431ae101a603488950b320e5a034c5af072e167443b84af0d4e2c1415183d112c601a2151c2910f9e1b1c42882a3002512be45086bf01223af43e781fd10a21b0445043d192b61afc45083d10d9621421e8c3f911110a8e00488890ca20e14151848f0742110c3a443978816103c2c04325975633642668c9284eb09d43f4426d832e2eac00e835711de09b434c86950a7233642c8866b07d623543aa426d832e00745d5842d01562b542668b2e843719b414488e111ba2e140db421999f2300a0abc1271aed021620d84cd0a71004e034809100261f2443085e5164e217c42687a910a22b5402087e709e60c9404c80ab072e0a540e38085106a168c339824d02ae0c3440181cb10b6320410c892104d908660ca884d0f52127429386d7070a0b6442782190436107439c426d8c9a2d4468c85f71b29055e034809100261f244308397052a0c9404c8b2710be179442887a9109a01043f384f30c9a055c42d81cb100621e433e8bc916a601141e8815502a609b451d408580d2024400987c910c20e5c14a8b2710be179442887a9109a01043f384f30c9a02121cbc32501322c9c009885f0bca024403488510f9221843d4884d00821f9c279862f05120a4c41a894f0cfe39141cb885b0b962f1c6da856c864b2c9c009885f0bca024403488510f9221843d4884d00821f9c279864d052e0a741448835010b19fc17d83251c8a200c0e5885a80832b543458a91014e062c14b80f5053a18ac0068041003e14144e08cb71b1a12ba020c4fb1a1d004e0488013032e00745d58041010a1ff443a80a70859021602080910026065c5d58e1911de0d5c56a8247010a1fa4724868b014e119c07a806f15dd0216048801311de0c5c0428b27032e00745d5804109ea193443389df0fca009c3f08bb5064a2c543f74027832e009a27ac7fb10e6277a020c0910026065c5938041119a21cc27a80279c3223bc1ab8247004d13d659380410122004c0cb88cd10ce0e3642482e1102d010600980090122065c02088af0c9a13cc1c68819061a21e42f9867b0cfa35541ab826307a10e360098009008222bc279864d10ea02440cb8bab003a26bc1a8884b062e19fc17d86a509ea178437840418122004c0cb808510ce) (ReplayFast.packedGroup 6 0x18b422985b308520f12229c309110e18b42d58991115e0ee4463845706f20ddc01a82cd04fe1ff4265882b119a0fb42298cdf022a1a642a085d5037e0d7440c445390ea1efc04c84b508a610e435e482b932222bc18488870c5a16ac13f87fd0996115c1b6803512d221840c8853908322992316c309110e26444578495091a22e4415827f0ffa132c54280990c5a23343278ba48c5b2644457827f0ffa132c1dc88c70d321754273881884ff264445783b9118e0b3405f862d13aa23344e5866d04fe212c0e38ab290570c2444380350772231c16685991045115e184888708ae16ae1dc88c70b320b340eb85aa904734b446b44578612221c22b80350772231c2b3856f0a8a071c2d38cee88af18b422b87fc8c5b0ee44638acb103217544ea88cc88af00d44c888af059a130c2288457086a026445c848d01b6044226ac5d70b9e1af2261c991115e135c26589ec8613264445783b9118e21d43df837110462334327895706120c2c40c87fd0142175c2e780b3099615b2050c59f06e2159c6c7856f17fa18b400a80a108a21b7c26184d503d9208e4c888af0772231c2cf837115fa135c3fe8acb0e522062165c2cb03ae23340edc64f03b5202e2d4882e8feb09445ca40b388a2115c21b843901661af212dc9570772231c12d87fd05e60c1c42586a1903219b44c4425b932222bc1dc88c70b3e0dc426b86a11032096c2ea8c8a8d430b346188b108d2f0f3469043b9859a07941dc8d29115d0ee616685af08920794329855118122432165c2c903ae0b2c3fe87f501b20a1c350835d14fa0ee440c86550ca60ba445788c71096135c2ea866d0d2d1a860eb86a08feb075c16482b115020a0458547498032005c14e441798e62782026c8750f7e004c4668c0f18e61d7c05684d709a61ff420b844b009a238c113404d8f7e2064170884b051219b446e8b5f0099105e3af88750f7e0a5c47a879b1096089c20b40ad98e6303c34a8afd0d3227f433483f1052a02b40db42d38e922032121c28905a60d3c1a888e111ea2b5412183f5002a238a3f7c59d189d1fb667c826c8cc3348c4718660836b06d4031432d865a0b8a3ebc1cd06ea15aa3e7c60d0c160d1a3ddc1e1057e16a469c47b7863630e23d7c31712d506f6491813c835706ac0de80628f330c5c477477989be0f443b84773915a24d44b3476b8baa27aa3adc42907851d66244855f051618cc04782968eab1874483474985c220fa3a2c3f30b6e102a03ec689024e01f239cc65112ca36c238ec44509c21e7238bc385113e28ac310c4e909c2355209bc4430c420e6c51385a7026d0156310844300a9086e1bd874d0731067e2aa816a80db01b40cf404d809a086a10cc04d04311c560268a068083013402043df809a0f7a0dbc04d036d00fe026803e8e2301344744003809a000a056c04d01591bf602689328de7013460346f1809a2d82370c04d13bd1b760268a2c8db701345ff4175809a05d236bc04d135d041e0268106885b013421646d1809a260a366c04d1809089e02682268d9701345e74119809a0462364c04d16e11b160268a9a8d8701346eb46bf809a361a35ec04d11bd151e02685468d5301346c9469d809a35d234dc04d18f50fd602683f4814b01340524121809a048226ec04d09b9187e026861e8cfb013470d42b9809a0ae2115c04d0455066e026819a8cf701344734661809a387a32bc04d0e2d18ee0268d668c7301346bd45f7809a34da2c5c04d1a6515260268ce88a3f013464a44f5809a320225bc04d18c911b6026871488570134611419f809a067a207c04d16e51036026892a881701343aa4409809a1d6a1ebc04d07ad0f4602686d0879f013436d43cd809a1daa0f6c04d03d90f1e02686fc877b01345504059809a01621dac04d0de50e660268758872f013436e42cf809a1dca138c04d14a108a60268a3e841b0134484414983b205220edc301150505263218c3a828304b4063413188560ef204ec09d017e01a4098820d057e172c0ed8307119e18dc31d894516422a4c11f82370282010c0a48207096e147c031420d817e01a418382bf1296233a098c0bf013a01a404c813105c220d442f866d0452216c138890b109a1ea4148820c84e308a442d82e1106a19b442687a905220dfc106c20d0a8a27ac67a8c0100321de2114c5af182108362cb85991822216a098c0bf133601a204ec0bf00d2112400482730fbe027435d87dc813b02742e580bf00120b8446e87c6813b09e405f800903b6112413987df060e08dc11f8a55040e08340a483e31bde0e64092863b14f101a63e180091005015e5408b9e80670afc0eb82b31a5a2a04143803303e10136138804d113a015c1e8888880af01a4114889500ae1552034c09d104601a409888770b4e013444e840d081e34ac51188a0813b0274114889504e20b3c2cb859f0b3221dc1cb8be30caa09c4026889d097213443f680c51b5e117c2fb8850872f1904222882f1bcd0b3e32a809d06da08a444a804d113a09c4206840f0816102402b8d2b075614c445088770972134430585a711921fb42c583b5018a223422f843309e9027604e806910461954167409d813a1d144504229809a2274206840f045234ac45042298452208c098887700d219840e3854d0ca2103420583970972227c446846d11c210cc2a4439797c6)) (q (ReplayFast.packedGroup 6 0x17820c2c9bb1955047e55786ce820b19cc18e8bba8203040449d81051042047c0c2801311090616041884f10c61eb466b880704f209dc35a8839110e0a2418e814791c224f447a411f820a208408085af1276071c041884f0f5a03840ea8807023e221c09e82af13d625d4224801707e206141458294823f0b1c32e82b311ca0a52082c1d7020216bc0828083109e0b1c070811f018604f403d865d14d9047e16382ab0c6a29b2082c083109e0b1c070802f03de33cc08241018106213c16380e1020220844aa802f01b633cc0eb8105910e2b1c09e41018106213c163811f020207e44b680d90352044c2488147133a221a080c2c702f6020c42788f90202036c07c8881034e201c13c81d50209047e16388f90202026408f896d00c607e447a80f9137620e20e0c28503f10406041884f058e038408081c101b206a408780db092204f4679888683830404041884f058e03844b681f3038e036c44081d519e6201c443813d131625d4248888506da21da080c083109e0b1c07080db023e25b403181f303f2071c470883919e61d5c4dd88870c6a190408083fb0279047e041884f02f6036c44082c701b2047c0d38d3f100d069e3d681cb055e2a5c0a1829513d620e43a4808d07e226f40c2888d110d047e13182791516201c3f58a9719ae0d3c41c8885062e047a0bdc5970b3a166406d8880828f0fe443d40db858e07642588a4d04aa25b413c80d91a5a0ac431a833b12ca0852041c17b1176069c01a81d913320b1c0bd81a7006a051c06780db01f222ec0f5802f150207540ec84f900c6330c0f780830c82040431a83fb07fe070413085ff038e0a1c45e8d6311650a1e62b8393110e201c143888087ff229445488af101a0a1e4c588b4834f0b1c6a482c709f20a1c0fc85b3117607640e0847d0b12125c1ff80cf058e13e414381f90b2e05ec0e38af70c2a069c08a809911822be42038d58918322cc5ad887c834f069c1ad8260892f11f42248937092e162223ec47d127113e619a84f888fb16cc23e43ff858e0ffa391c975176e2864416447d88fa1c8c0bd82c71a92229457b88a7115d1c8e23e88c102f622ec0ea81d903ae2bdc40c88c70e4620ca460c17b073e337423e88bb118207540ec880f1166262c36388b68e471b1c39188cc9163094430347f597f61fd462b447d9176076445d888115ee221c0ea8807131622c21ffc47d07fd051e163802f028d236e2d7882c91a3189c2c148c9872616745fd48bd858e00d401783b910f922ee0bd82c701c22b940f98d4903e2165c01a802f19e62a0454c82b10c7e033c06c8063117622f446481c5040e203c4c585af116523260bd82c71a922b940f9859703e200d40178cf315022a6431f82b1019e036403180e1117622f446081c5040e201c4c5893a918305ec16388a6917b090445c8875110e0e4c68381c51096081c336881917f61a5423989d911ba127c39686be91770d2445d8b99119922ee45a86c71a4922d645388b18d8e2212453ceb70b11228627d8228905f1a542cf84cd0d26173441787590a3d227614e88979962072435e4895837206a4031462d8c820b1c25a83930de9042e01a8e5111a20e8408544178a92073c3164227882e089a448c4c9015918ee3db88e3111218ea446c44907f122261338265072d18b631685c090f31934325813c90ef13ac22e486d892a2cd21ecc7d30f8e0f643e045c990da0ba42e4486d983220d2428c8510a6521962db860490b30bd418088348ee700d4249811480d71dcc3e9406780ce01ac29b485180ea14c2423c50500fd210e25c8d3d09d520ee32a88da80db03bc03680f0905f2bc42e682951996318438a482b839617544f746f1858622c22dcc01308af01ec41941fb8d1a115c0fd886088af1efc2dc8af1039e17042cf859908ad1706349862b0c4e19a433582970ace1a642e0809f07de162c0c245b999ae21d43df85cd0ba616e443a87bf0a9107ee46688750f7e335c40c81fb0d431524316c5d30b9a16e664b8ccf036d07ee46687bf0b7207ec44345b98b3e1a4c31586270cd219ac14b8567013e162a0fdc8cd042e206443a87bf03f61f7c00480a7115e0a5c55c862b118e1bc434941fb903209e42d988750f7e00d416381fb134e071c2a488c68b5700d442e44118656290c2088412898700bc46b44b58c3a389445a43dd8ca2198c6d543598cd21a4c12dc5b90b6e1fba03dc1d7057e096c3ef807b001222bc32a8a7d013203143fe81891232098c5be81f084ff02640c482bf14f60c5c56082b080f70afc12d886107ba36bc13f82ff115e18d432786531ada2334463884b0cda12d449482b307720d640f8807b154a272c2c444b590c20f7413f86351ada212c32988c70c9e23340f086a088af1e0444343dd90c20afc25a88cd08ae0f7431b81d714810f76174825b07b912d64f9886088af21843fe884b08a71b542c443b98cc62502184c4ed0ff909fe17f8a8684b7264445783090cc622e421a863504fe221c12d88cd13aa1ff41dc88c706e2130c22842cb872615141b889f915f22abc2c08a1302ce094450b8b9484ff0ee44638991115e00d42298495091a22e421a84570b320e8413f82cb0ffa2184265819108a214e41b684191bf9115e30e830888a70c2430e899108a600d41dc83a11cd9114e33183098612221c01a845706da) (ReplayFast.packedGroup 6 0x201414b8295002a071c1428545155e0e4c3f78dcf034d0a1616381091006187455889d7062e00bc73081f08213200c3d18801021220341fc8069103204bc233829b050a201c1ce859f059627ea142c069025e08e41448435127e20143d18035050a0a540e38aad18e6151436f86330cee19d40f683770b890a6e084880d0472200414488050f460a5447a8c73016e1b3a084c23910020a2440287a302121f0c097846704ae205c20188130216201c1ce891d052e0e4c14a80150535100e11c84070806201a203c8010cda20143d1882f007e1a84349440390020b1c11c8289006a124c14b809919be23840e38b8c850b1664679828513510a6e6e786ce84ff0a5c055809b0d9e2382084c10904af004c11c41098472200414488050f46205c3368257100e042414a81c7052e1a5404c84b9053609fa084c807100219b414484750806204c14b869501320422201c80515221c4213fc2970d2a1ec426684bd178207b212bc8010cda23841448297014e20143d1809b0156095c01f86ce84af20143d1882f0d9d095622186410caa0afc0eb82ab018624a211cc8030ffe09544068257047209fa1fec5050ad90e2e494830f8b4e1bea11cc2bf0f86372417a8801047229ec5d64239862e0c7411c82b284ff200c12a880d04ae1f0c3ff8dc9061e377413f8ba6861f1ffc12a880d1b92195448f831284bf10a423a871307423a7a12bc9910ffd09563ff8069100622344768818833714043388b651b1a2144284819a8473197440c420f81061f0a0f7c3c5090a0e820dfc2eb1a2206e6209897e835323e4679419d8b66125a098c27912b1044e1b6897481f7018c6e881b90262044c1c88c2881ef15040df40878caa194c09e406188520242023c47d01c2011c09e8833041e1642023c47d105a083c0978467058e018406082390352036407b8ab70ffe03ec02382b30cba0e2c4194047885e124414280870806011c04883db0d6e149207dc1a901b20184097846700c6067430e855501f6097c2c6419d841e11f44168239058e01840d480d9156e1ffc0608cf31066018c203898b106213ac32680990922020c0ce875715320c3c12b81f1038e1c8c1b6845b0c8a2cea0cec20f08fa20b411c82c70352036455b87ff19e620cc031898b106213ac248863f14520db40ce81f104aa07120d4c239041e124423e882d058e07bc0898cf3035220cc55b87ff0717262c2b688308473018423e882d103e04bc1638025006a00bc07c882119e6158441985450b360e4c758850b16ba16041d786030c020dbc4ec81f98e5a07b2030c20f09220b1c2ab802f00c2018c06c81a9021d01862ab8035041e124423e81f907fa01844df81d5040e071411c8c1a83f300d424882c7036213b4087845d18f20e2c0a681f907b6294a1fec7ff0aae156c419847d105a083c1fe898b1061156e1638cc287fb00d424880830c9a13ac571845d03f20e2c18783fd0d49155e107849108fa20b404182c719be04540d881b900c62adc67987ff1066101c4c588310c9a13ac571845f0c821d5c1878b3a89f30f346534497806a12543ad447d8ab2236c06d420f841e0ffe2d780da841f083c06c847d00c6061409783ff1066141410780cf058e11bc31486b1062e125a23ec12f07fe20cc10780d9058e11f45b7881b0672125e5588eb7132911f60978467058e101c01a839d10423adc4614407858e399a1ffccf3030a16cc09785970d4e20b410780d9019e1e9423382c71042156c4b6839318ae11cc2838cf300ca00bc3fa81f10b6e36a2107c2c7041e0ac2143c62f0c4e0b52107c12f041e0ce41a18286841f04bc16382b70ac21974107883307fe0cec031802f0a82044c2498eb710410ffe097828790662dbc40d420f904e0fe441941ef805e06e4089408199d60202097ce5101030b1c040838f161a071c0eb812f1081070632a8a7c830b00bc16381c0825f238441440fd8cba0b1c0ec888314d90206041885710d61ed416380e1117203f41438829025e22cc0f783fb1082061406c81d90aa2341c03185af010104be07e87f30106215c45c80e10ab204f4060812f041e167c2cc85ab10f9083e09780fd0fe6020c42b88b901c2156409e80c1050e20a443587b507f62104170880f0396335c63f88b70b26172c10743fb85120c74339867b0d620934052412f81fa1fcc0418857117203842ac813d050e20a443587b5092219ec420812f05c2203a097ccd7025d0a1e04188571172038414340fd8106215c45c80e101fa20a4143c287132204f2143c08310ae194c62080c303dd03f60418857117207bc07e84911a0a04be00988b681fb020c42b88b903de04bc04c80fd11ea2102097c08310ae0a1c097885c850f020c42b8035073a04bc108c5a9118503f60c280d9058e030c06080fd01f220a43f98b0d11ae020c0978856830b020c42b82c7137a26ec158833b00c600bc2a0811309223a3c3f982c71d1504be45c818501b2041442081ef10d61ed41638277101e04bc1ab835104c6099c13283210242155c459412f82fe04bc04c8297053a18ac14581c90cc104be163811503f2378a082c867020a04bc47a41f9858e1d5c108863f0c6a19040e281d912f1061616382b1062e0d440bf8113021e00bc04c88f5030a21020f7c3f9114907ae1c98b9108e218c421e829701622fec62b81a784a2))) (q (q (ReplayFast.packedGroup 6 0x149624f8536882705a403cc0790a6d0d4e0c381990779019e2cf85451ab6088c1b2837106de104c1a986010432019c3b484df0a5e061c29285328a5f34f46ad8601078e0e5c3c187270a2a14c403cc3a50805019e6ad87250ef614bc28a83bd00ce099c0cc841d196e01e2297c18708060e9429b852582d20d421a9c3cd079e0d4c3c7877704ce181c26f89510819104e10b85590baa262c1be8bc10d2d086611183650a8a167c1c98add0826175410c84bb8e4e100a209c59f0a8a088c1b2837106de0e4c2c08add155e0dd4209876909be34f421ec3930b0209446ad84030bc21cac21e805908e210fe0b3857086a70f341e781ed0f1e1ddc115860709be0d4c69e869a844715142cf8d5b0ad6159c0e381cb039a173c2eb82230a4a06440cb852f079a1b4c21f84510b260e4c56e445189761142297c197033206446ad86e51be600ac1c983b30a5e16342c9c12f0fa61f143e080c5038116362288439086e1af21ecc3d90f89094e1298a688a4b15142cf85670ad6140e11083568957093c4ec4415880637cc374872a844717542e5859f0a8a0d9c1b288730ad60eac0e58221103e193c11184b90a5e1aec6ff835300f60c7441b42238b3e15141b2856b0396207c0e385d510e6088c5f087e9082a21a2111c59f1a7a173c2a28d5b032214e4299822306ce0d9455a8b5d0ad60944110835302d21aac5ca42238bae173c2a2859f1ab6140c1d2856b039a088c09c813b0956022c26a45038a8a356c5ae858104a22d643038b950f1e140c1e643058bae173c1b88be10165070e366869311c618ac0e48294836b06940da40ed81da216c6e584c281db1a7c3518013103a2164076864d173215b453f81c310ae19cc2ac8c170bfe0a7c39a836d04aa118a14fc5550c3a16320e1c4430cc619240e18a7c81db0c14009881d10b21f9c04c829f0186075c5cc856d0f92062c292802501da033c15882b7062e198c5b188568a4b252431181f0860b0c143638854848b0b0c122832b15bd0c1629283050616130a2b9c463091e1172292c6c7177a130e009881c891f110c24c44538cce286c2e685d3052a2bd43ac855f14160e62225c0770d911046221848308bd0cd623a871c802f16fc2de400f86f6005c00780f484af030c16687728473002409e420f80ee1a720edc6110d710656336882e830b0fb434885d303d904263368651122204220a3c60b0d7103ee2258632812319a4335839880d313f4048405380a60b0c029820f028e071c4a68a4500d100c621a849500ba00c407d88ff0229051e0348053030a0cac4008147032a1ffc5f281db167a205a0a3c23900a6061419b88190656200418b80690d8e205c0a384c90ffe2a0c15286530132204c029833500d2161c5318806847316240294185830a1ffc11c819580a601a40ca82970512200417782ed102e27143f0419580a606540344239830a2afc3ff823900d21f8405a8053168a205c4c3848e8473014c11c880115be09161b0841084731ffc144805300d20a5c0cac0af041d0616029818515922a0a0c2c05303b6205c17488010cda01a4148890f17c901a602980690ffe20346e48301102e0ba44008daf08a61f82034c069030a2064029832b10020c5c0a3c289100a1e8c0a341858a4a01a440c8053030a0b0c4938195100e08e4453880e8473014c1618b38832b014c1a489450586249c04187c30b6616240ca8b39101d06562e58667182e14142ff85b70c06189420c85310a6e0fcc25e819517122f720fbc3f107d60eca0c2c06914362062084c8e111ea26140e3809909722fa2034c6c100a704244018239030a1f0c03481f7102609144038257102e014c40c8685067a197440287a315aa30543c88cf90b3e155c64e84c30ab627ec3058de90739156e2a2858312e6093c1a74557895a181a029c8050f462b5460a87910eea1cdc67c859f082e199c50d8af50db6174c26d849f09421ab46c68ad90c0a0fd4207857106ae342403780528a83120c62f424584720914292c013102d09160fb8813030a01a43e18803047220143d185b315aa3054122861d098614941a78caf063e2092292c805048e23bc0b9882489871cdc0c287c310061e8c1fa835706a209a418b806f19aa0aea122cad5182a1e4467c83a30b32151416581cf0da61c9412285830bfe12b41fa860706ae286c36d82630b9610a431244ad84a609241a7424593b2093c12244978da61d44392847d872a100e2c084030b09104e392840384a227620fbc2390212061403481f70026205c2d7880d0ca2286c2e584070806190c2a98572880f16bc22284ad06223462201c18500d220340fb82390f4620143e18013102e2bd41ee880f14360fcc2e585af0ab2232c1e0863f1a9a27dc0e38807190a096c61343c18ca2336a14dcad50bc107de40c818500d2203432881090b5e15440ec8c3d088a1ce20c2c1f7102616bc0fb8813058e042414d863f030a2c6c525429b858e275c017895c850b0b1c30e85a1149e275a0fbc2c702120a1440381f70c3a169c47b41f7850a201c01a8559025e119c16380e1100608e42cc83a10536206409e84930b6607da165c295199631fc14587491d0907de0fb83c1038e2a5214dc2c7161a0422142c239025e167c1638109100a0a14317828b1aae069c30e89d71a5a130a0d3caaf034e1fba142c239025e) (ReplayFast.packedGroup 6 0x14a2f9cae900a517be4df80528bcb2c5402945e3963a014a2f0c2171511171652a80528b83276c02945bf8ede014a2dec94700a5010e0218052845f08bc0294207840e014a119c23300a508b611680528417082c029430d861a014a10ac217042916de4798052847708ec0294045808a014a11bc23700a508fe11f80528627085c18945b18bc6014a2d5c5f500a5166e2f9805285f30be402942f185e2014a0eac1d500a509e613c805283c30784029427b84f6014a181c30300a50bde17b8052860f0c1c02942fd85fa014a2c2c4c915f915766e883be8a9f0cf4493453b859e170229ac5d911c60242292cca900a5091617682450c7a35b228ac66d11ba1a542e885d919fa1294204446585121452038c0af12de1324232800d00e1145614a88f50dba072445145118bca014a104c20900a510061b3836b0b090fee580853687bf0f1c3b342a382661f2212ec25d0d8e1f22139c5a914d5097609986bb0fbd08ae5e18a1483cf166400b81cb059507760f3805282671e7c3e58273026608ac3ee887904ba1f1c18e81050f8a0a8c0ee83df0f8213cc0628b6306a21f540bf8443138e35e40aa43df84ba1f1c18e8bb90265077615187cb0f3e09743e381050f8a08ac3ee887904e614540ee854f08010a8e3e5879f04ba1f1c08287c504561f7409986a706160a8c3e0425d84561f7412e85248547157429d87d884bb08ac4f387dc8457199c099879f0f9614d464c869514361f040c6805304560a8c12e835085470d2c29686b0845713341a78357033214b434d85b71a5506360c0866707be1bcc1158356826715b43ee83fb00a6199c3cf87cb030204cc3e0818d04bb0c746a3418d814a1ac20c0c6671a460c7c0b941338f961e7c2b687dd07f6199c34a84c5143609cc0c08351063a04cc35080530f8a09740438a788267286c1f985cb00a6199c22487cb0fb2102c3a28ab9094e0a8c2cd86ad073e1f540998c70830315b43ee86670d2a131450d83f30b960fec02982730f3e1f2c0c0818d078e10343c185cd0b6e1f6435685110b372ae415183590f990fee2b687dd143617642e5898b0fb232c43338695097209cc224879f0f96101c2d783fb0f8a166c3e6845b090604cc1ce891d00060e4c56c857108e62f54190809501aa1c3c35f445b8ca2116c22f8c8701320a2c14e81c7039225946dd86bc8b3711d43ce43fb857e07942d88d9a820b04141fd45938bf2014a1d2c66307491636221895b073915763ef81910f3e1f2c1ab8e1906a20c7c18e87c705ea0be43e2805304ce048229dcdcb0a4b004c3e245158292390a286c5ef00a512c610584b0855319541538bd7055112de41380090431129e2d7878a891700243ec447791fa014a0f1c1e300a510fe2838eac883b0d3c1338cb10cfa0f1c64b86bf091607b2034c17f00d1104e416859f10410c9e0f68747064d0ec63318476874f363442883bc86eb00243e2427d84fa014a175c2eb00a505865488e2680eb00a41d8807501e5019e2a280670726167c5098aaf0b3e15141c9858104a2356c201843d0e560da45c8843f00b100ae2a2859f0056073411085670a8a167c0b08aae8057104c1d3837506de0d9413283930a8a167c6ad858113d60ec42e7841d0056110458f8557172a1e3c286807888830e4c2b884730876034c206441d8b9e0dbc1b286e50dce01e4612843b0ae1104e2a2859f0ad50e9e00b836f08421d843ae876306ca09941c985450b3e356c2c089eb0d3a173c03c86070a1a19c419086b0812715140498067155e167c1ab8267074e08845d7843c874f167c1ab826701262abc2a2806712ea05861b2843c8127024c2ae83568127005c2a2859f0746356c033835706a2099c0498161074e22e44c5856d116d0e9e00b859082c3005c2c88160874b120c4894161802e167c1d183a500f622bc419882b02c10e9600b859f0746262c0b082238ada22b20b0c39f0906110c2b686631226249429d80cf16fe117422f836d0caa050c4184093873e0c5c049812f0fa61f5409986631226146454687df0f8a103c0e589fe82671f4c24187d4812704bc3e540798b9e175c1e640678b3e1f5a00bc06717720e9c13280670322167c111837506de0d942a28079082638640b481610a6e0e945ae8581002e27ac2e783cd0f1e2cb200bc21f13b217840998725011a023c00b83cc80f3167c2a284a900f2024a209c5450b3e356c1d3826504ce0e5c39389d90a8a167c6ad83a704ce09941e3878300ce06441118b5d155e160c1d284130a6e1aac28a43a79516019a10cc0470f8908161e687250955024e1d2858080cf167c03382650a8a094c1a740678a8a167c03385831966167c111854500ce16041d383a504320dd41b7837106ca356c10284a70e561c9c396841d0c661b4c1458093088207b4254818703320e5a254c5250a7111062e784a8883b107422083cd011e02542e782af095327ac0e38b310b25129e2cf854500ce27642c142058ed208141e686690cde137c29c8531030e08ac581441d894e128429842058952128c29840678b3e088c1b7821906ea0dc42a28d5b00ce0f5420981870332065c1a98b95096e1cbc28086710d620d2c18e8205038e072c2c9441384460d4403cc59f083a0f542a28d5b0a5e1c9c2098b950d5601e2209c59f0a8a104a297c791081e181a20ecd3d083a)) (q (ReplayFast.packedGroup 6 0x16a437880830f020b0c3f287c10fd607cc2c481c7016e1fec2648a5d089a02e43f140c78cea1e4a05bc0b70d8e1f9a05bc44907f21aec3fe4031818e1f9c22483f90ffa00c400487c1071e075c3f14031806202b600987fa8063031c3f380090f82112405683f914be1ff446e87e50cba0b1c3ab812f19e6225405b805b006102e60f287f6816f031c3f3844907f202b43f487eb1c7e27e457c86990d26303c0b384d30cd213e2056c7e90f4202dc05c80ad0fc502e605b80c70fce11241fc87fd052206ec0d589850fc902de06387e708920fe43fe868d00121f043f487a1016e17543fb82270fc6194c0f282c1054e2c3418940b78fd21b1406387e70f421a3c13887e501461f8c26084d30b9600243e08c01016e18c416080b901f6115404c801512ea1fdc32981dd055503ee1b683790fee194c0ee8a3681731f8c26084d30b961fa43d086bd0db2173438287f70172194c0ee894308a902de06387e700121f043f481590c6611b421a831714b61fca051c4c109a60a2414b80a3016e03ea138c0c70fce00243e082c7018e1f9c22483f9161a1ff20d5c33d0d0a377431140fb84e203ea063c1ab0fc60b240634245865606fa063c0c70d8e1fec50d81c2818f031c0d587e30d8e1fec17e81bb8baa35743fb40c783561f8c0638cff0fed031e06386c70ff606ac3f185d516320d72063c5cb0d8e1fec0e1866703561f8c1a487e90f42038467f87f70a8a17542e685d304fa14943f28589099216146008379018d06ae36387fb0fd21e8411386c70ff614440bf81bb0f82091403881aa848b1b1c3fd851103761f04057817f155506ee36381bb1c16070e36087fc83370ae4367411f8a12047c28086d3074d047e1cc879b0a120f343c683a6818f066c35e4085823e231c04280c703161ff40cb88610b72233443a87bf00f620cc6a888af03861194122884a838719f4202411f810a031c0c587fd0b72233443a87bf00f620cc56a8cd70bee0b8424488e11095031e06388c70b722334042807b1066162443081890ffa21d4388884b19ae0b82063c3c303b216bc042811f115e0e0c32880c70b722334372893100f620cc328836d1a32070c20883dd01321a2452b41c38306064c44387bf11720e7448e859d07260d641d780e70fe9052e14182c31645031e042814b10c2031c22b414b8012062418488ae818f16e44668349029622bc27686210ffa029c328829d038e1b92042c457018e16e44668cf100e21ff44578ad5038621846df8c9910ea1efc0a282e1109623744c288e1099a06dc2e688c70cfa21d43df8887010a101465888e30e2910162d78651050613dc0f183030a1a19141c386e50bea08dc218812b0c49070e06385b9069214a20abccb111c60c920a2c1c31962238c29a851e818f031c457811f80120f0a063c3c3023e055c4638651018e221c43a87bf06ae1b5c133826510960d4468484e109f6101414d80990b9617ac2f685df119a18841f186930822051422286270de62e8446544e18f7e08a2202c65110ea059427d829b0132029c3fe840709da10440a288b91192232a08fc157118e1944063888710ea1efc2c4886106ae0d4468484970132029c3fe84ed082222e42908351048e2b5428688e1038e205414d811e82af0f0c06388870b3e0d5c1a8840519ee055a202c8750f7e125c05387fd0b7210144664497848e03d427d80290c3d101638885208787162443040c7889221d43df83a30706231c2d980c708ce04dc2cc854515aa0b2c0e78496818f031c0abc0131199031e06384e10706231c23a8875078602640538ae30ffa1624430871106a2335c0ab884a87870a7407a81c70396009413c81f4818f031c1c188c708ea10a443a87bf074216642a283c3077600941b68de712ea16d40e78ad501ea1ec447186d30f2e1cdc3928589082e156c43040c7818e379c304829e818f0e0c4638475018e101414e81cb0b5616c46aa44058132029c184845c818f11d42148383118e031c30486250b12098c1ab8860818f0a4407086211aaa11742028099018e0a740e58044870711d421486510b5a0e1474f83350e2e28ac6aa83a10bda0e0a38bc6510e2d1c4e56a87128bc7178c17b898e8e2730542fbc5f71afa02420abc31702ad1c3e3ee800911591bfe3e6800910f51bee2dd870a811f023c37b46f3916e199c45c455b8b3215142ad46e9839e15142cc8d5b05161e6c36987370f221c94368c4170ab70d3c1a8897300e6331a20bcb2d0956160a046c59919f215146ad8cd713d625d414e82950ba60d943a4808d0f361b4420b87910dfe155c2ad829b0b051b962d7896489630bc417e8834891722a4245885a813b2cf404e87e680a712c402944a7894e014a0dfc1bf00a51b7e5008052826304c402945fd8bfa014a36ec83b00a51b6e3dd8052842f085c52c41298252014a0abc15700a51b3643f80528aef15dc02946b790e2014a35ac89900a50e261c480528d47085c5df46a19346014a34fcb0900a508d611a80528d3b29e4029469794e2014a2f3c5e700a513de27b80528cfb2ae402944e789ce014a33dc99300a519de41e80528cdf266c0294661956e014a2fdc5fb00a5191647d805286bb0d7402942e185c2014a311c9f100a5184663580528c0f30c402945f99842014a2fac90500a509be137805284ef09dc02940cb8196) (q (ReplayFast.packedGroup 6 0x3dc34286830d0207743f28d1902121f8a07bc65b00621fc422183c0815b00c43f880810fe6110c3288a1b0d261ff4332865b19b502066588c990fd2119c04087eb073a02b450d86930d321ff431384cd07ae1e5405ec7f9174222c43f740ad88ce02043f58cb1193200c43f88651001e1fa42ec80ad0cce14146fc8eb10ae20af416284330c621f8c24c8c86815b070c007408180621fc41c28c990fd21e8404087c1015a1f8c05bcad50b8e0512056c0310fe219440078349057a077c67f8a371b3e1722040c083001f056c3fb80ad0ffa02044c587fb0ada1f9c05687fd0102056c3fb80b70a8a16643f487a1002e03dc3e08197001e0c5405e826504ce38641de820d0da6360407a40bd8fce03dc65787c0801f1f9c07b87c1032e02040ad87f7016e005c01885d7017a003c2818974817b056c3fb80810b9e175c3d080310fce02dc05687fd01ee1f040cb81e70fc615143f4874b0e9e0f44383867113861ccc05e40f782b61fdc05b87e701021e8401880170fd6079c3f187f1015a030c24982cd04ae00d466f80f6815b02b401887f10fce056c3fb808103820dcc57f87fb0c9a02dc00b87eb0a8a16643f48da50ad2159c3f181cd06da044c6dc85b506f60de43f9848506650dee01887f102fe065c12b87c086f314e429983e709fe086a199c0310fe2110c32d84610132030c3e0819715d5044e0ad87f7016e15142cc87e706e6159c1b680310fe202040e08aff0ff6193400b87eb06661f9c040815b0fee02dc1b980170fd636943f180310fe2197408982bf092624a21b9c1c10102056c3fb8aff0a4e1fea0e0c1c1015a0dcc25c808102b61fdc05b85450b3200c43f887e91b4a1f8c32a8567062a0db41f783130a82136c1d187f30eea38fc25d43738102056c3fb80b70a8a16643f380310fd2005c2b48567039a0c4e1f7837b04361d343ba8cb109bd044e32e8c470caa030c61f845d038e044a0e0c4a3015a1aec34987fa815b02040ad87f70baa1aec3fd408182b61fdc3f380310fd2020405683130ff607041788cf90fca237433685d30d2a102424f8b8315450c4e2b680ad815a02041b987fa8383020401887f10caa1a72056c081015a1f040f08081006222fc3f840ad8fd202b40ad87f70fce0204189868f0bee1c0c01887f1052202dc2a285990f42065c4778caf017a094c0b2861f00de078407a809903810c4e3f3808100621fc405b815b0fee27ac34981c70cca19b43f282f10bf2188c3cc87c0811b030c04640ad8d321f9c04080310fe2172c05680c30f82065c34a83570cda098c29287e4815b020401887f1011b07840e0408182b61fdc05b85450b321f9c3f487e3062602b467c808d0bee32646be872703da0f3439e878f01022bd44fe86d1052902063d087e902b61fdc38987c11afa32642fb80b70b3200c425c80810d1e20bc136c759059502060ad87f719f2020405b85450b3200c43f887e90f4215a418a85670d2612241b6821b0c52022422e83a3090e09b43f9408d82b61fdc3f180ad19f20c4c05b85450b3200c43f48379011a159c34c83ef081102363f18313015a0de40ad87f70fce33e405b85450b3200c43f485d3081207b41e68af50e5a1cf43c786d101190de6040815b0fee02dc2a2859900621fc43d0866b0d2a12e424f84a10c660a4c4ba82cb06da15c422e84830fe502b605687e28627026405680818fce056c3fb80b70a8a16643f487a1052e0a7467c862b0c620a2c0e784890da61ba439b851f0e121c942ad8403062e0c841c883130f820354040819d04d90c4e05b815b0fee1f9c3f4829d052e33e437487a10516122439b855b081e0604184c3f513b90ae650d86670d5e2b6424f874484e312e45768db884db38fc238425f8306187a0adc15b03c600c43f8865102bf14342d789e282b71f9c0ad87e302be00c43f8825f0132030c3e0819701ea009415f85af1291097e0ad87e300622fe43f8415f82be2a8a121cbd508120fa46e041dd80621fc432186650d061a043498d190b96077c3c2415f8fce15b43fd815b0fc600c43f88651016e1fa457a86a90972127c2508ad9063a1f940af848316aa0f720afc0310fe21fcc12f85710fd5056e3f487e702b6004c3fd8cb104da07720adc7e70fd21e840af815b069e077446a8193081e2a8a0eec3ff0f8106ee32b81ab91aa0e5a0afc7e70fd21e841a8835702be16bc44488d501b61f020afc3211545056e3f3803100261fec05b87f10fd21e841a581a90306056c0af87c11ca2256c4e741a984ca222446a841c82cf143440a41058172041205bc5550fce02dc3f187e90f4216a41bf87fd0afe1f6c2ff816708ce0e740d481d50d6e2ab43f280b90f8106a60d48667015906a601887e9182e1ab41fe850b0d521fea0b3c5a90fce02dc3f187db0bfe18741bf87fd00621fc43f487a10fe604bc22187c101721f9435b87010ff606343548af50cce127c35640b98ce60c7412140b7857e02da02cc66703022bd4190869b00b2127c3ca86050d5902de01887f10caa233c05b82f50ff61b6c2a787fd096a262c3fb40b78b521874493897702ee1f3c4c04087888617c2018c0b70ff611243f487a101721f9c01887e307f22244551403181721f9c00487c1006202dc3fd82cd010e03ec3fe40878012021c51040fb8b5206a2038c07102fe032a05cc2830062) (ReplayFast.packedGroup 6 0xb423786eb0c5210ec35f869283d3160c468862f0d26088414a41b186a203840848357048e098c00e80bd02ca06ac0328267006e16bc0f181f4835706ac30f40bd80fa00241b383690f560d941e4886910de194405e810910c606c4142886b08e2034c07180e506ae0d441d68247041d06c6004886900fa21bc05e810910c619441e4836506ce0a5c14e862b038e0cb42ce8a13156a10041d783ab095a07a43b284208213194419a8475070a16b451583e30b2a191c14340d18cda0a245c240bd91de065c1ab82471012003c03e886f001221a43d5836901a221ac724843f006202f41c28109106e08a4342806504ce16fa05ec03110d60f4c1b583650f560d9c431839d017a1fe43cb859d14260f1a068c8ef101201f4437800910d21a341a481b110c6034429441b18ca20e142d6889f036228ac04c827081a3065c1ab826311de0c5c03e886f01a2167456d40d186ca0d9c1d584190b5e034428e86190c4903462ff8ab50c1501f63468009069203441b387ab06ca0dac434807d11de065c1ab8263048e335c167827510c6167c24b8a131996159c149871b170a1a3c37c42cf862e0da41b3886b1c9211c4067898d07a6166455a8401165a350c4ec427586d60d9424282750b3225d455a8567038e17fc2e585b30c4a07d420c8529076e14dc32d8c7084eb121422185a700aa0e6c32f84fd019e14dc0798419162d03463f6807d81c2335c06887ab133e0b3c315828913fa1a4c41b84b90b9601f413a8189061329ec1ab80f509f6091c181c06f0c3d01f6144883706ca02640538293001e377c665897500fa167c35a83e30606218a167c0d119ae0a5c5c280a70cda09d441b40d181a20a5c1e1804c81a333e4004862b0c5e0a244fe86930ba60b3c14e80a70812127c1e0869315b21ab4190829d014e003c66b80d105c21e9a068c181053a02ac56a8009182a13d43c883f510ca0d5c2cc806f059603cc068801e859f18ac34989fd19f2335c56a81cf05262ddc60a82cf093e1644018818115b20c2420743c3825a002414a83b90cce0f062c88030877333e434a86930ba6157c5058408871f1ecc71e8651050a1ed21c1c51900610e063dc886f020a00c21bfc1df0b1235bc454437b967a21121bcc6550d4105560aa800e86e718342c7435987be107a199c5cf0b8507be0f783be86070e04181432d92222052182c745143501660b985d90ba20162181c4f1008a108a177c667182d0b5e272800e858b0794372428d85860ee2143c65109d228e2142c099014e02d4208427b8e1e217a0d3c60d122903461c98aaf0b3e069c21e80d100e9006e146801b11c50806339849d0d6213f43b6811705aa0a1c16b828d0ace08042c5420d873a15fa0f9c5a903e5080e3d4884d0a8a166439a856703f7073426a41f98bc207120f5c12f06e229d20efc85b047222a20eec5ef15c1074e40e8da310bd0316062800e83870e4c5fd41bf992e32c42ea8aff17961a4c26c81cd0c4e086c2b341b18886121462c40a1860a02820bdc099017e29bc0074115813202fc54284cb001d043e2a185450afd042e2dd8b4c81ef06c400740c18182003a042c303001d01ee0a48592806301ec41988750f7e00c42dc88cd010a22444574085810a1f7c07b83ff118d03de04287df00f620cc01885b9119a042c44388750f7e065407b410b810a1f7c03d88330b72233401888750f7e042c4638b9301ef335c13b884a81030c5c493403f923a163446540319762020403d8833119a21d43df82c70062125401a803f118e07ec00781b110da338c06088af044e198201fcebd006300c403d8833025e233443a8887052e2bb4315862f05121a4c42583f3007e231c142817b07260d642018bd503f100fe03d883303f60abc051403180f620cc4668099007e212c01888c703f6335c051c2e1001d00c603d88330146221c04c803f10960a140bd80f7006222ba07bc285025e0b1c2488651015a1d5c4dd8641019e117c0f580b589da003a051c099007e212c03d8833025e119c16388cd092a00d443680ad03621d5c007861d016a07ec1d088af15a6231a01fc07b10660b1c4668289007e231c051810b10da22bc0d8847f001d028e46682c7007e231c336807b106604bc23387bf110e0e7448e86950972028c45784910ca218b422f403f80f620cc43a87bf03f6003c01f81b110da221a056c895022a33240874081810a1f7a026c0a7001d00c603d804d1065003e007803103861f9404082c3010606fa040c1c30fca0cac0074031815a03dc04087f700621fc466b87e30caa074a056c1c30fca02b43fe80810fee003c17782eb13161fea0e1c1c301ed074e543800e83871e843f480810fee02b43fe81c10fc6262c0f080310fe21e843f480810fee02b43fe81c10fc61954007898b0c210706144845282b7238433686930eb217da040c08101ef1fec363800e810302042c4800e815b1b04007408181021434040800f02b602b401880f70fe1056e0408559001e00c43f8815b0fc62f9416486dc82b71f943f487a111ea238400a86cf002a2374336808b03a61bec390851e8227080c38540f785d6194451b820b0aa60cb413d8236815b078c040c0ad0bb2172c04087f301ee1ff457a84b902262d5c3f141138cce00c43f8844319621fa43d081750f82121c2d7845a81ef02043f980310fe2))))) (q (q (q (ReplayFast.packedGroup 6 0x49603f80fd04ca099c43787b901b606ec1a840fd869e21bc3dc807f11aa1ee41ab8193081e2f9a063c66301ba146c23d407f81b6003c03f87b910de2b541708845017323d447080ab0d9d01fe05c801301b6003c004801900fa1ef443980fd085a0264063844509ca1a0c092807f10920bdc1c4407f80fa1ef4439842d0156065c1ab8351048e0c5c3db84f50cba019403f806309fa183c35c40c7802601f43de8873085a02ac0cb835706a2091c18b8ad50d4e002409e87b70512238424484f50eea1df43c88cd90cba01dc037807f07f612a407984fd08d611a426f80c707ca155c1f1895f0d02076a09ec01300fa04f207ec5910173036c01880fd00fa051c0b2856d00fa1ef443980b882cb036c00780fd00fa0e3406d80fd00fa15b40a3c031032e219c009813d871a003a07ec0db001e0e04170884481b7036c07e87b90312029c18440fd81b621bc3dc80fd02570624053835714f61b5c1338265114103f606d886f0f721b8206dc18906ae06240538a7b048e0abc07a84fb16ee0c0a06ac64d09de17f204fc0b1013e1af2064c0a9031604ea048c04f096e024406a801900120324095825c81ab0064004825d01fa03540c3835102ca036a07ece3d025d0356004825d01aa0d9c631812e81ab31cc4e4800904ba1b4c38480d501b728540974051852a1e6c36986ef11120d5c1a7819906a6092c112404f8122006425b804f00121f743de887300a227241fc8c73006218ec424865d067a0b1c115812e80a3013c00c8091096e036c42488e111ea394c3db80510061036e00c89870145024625b804f01f602444248019130e003c170809100320fe44248997006200243ee84fd130e003c32e833d0c26109c0a385ff0c1e1854738817d01fa231400480db0fb903f62cc80170286257c442836d0722157207dc013096d03264468030812300641fc803111ea1d7c63987b711c2004c3de88730c7601460e3800910e61ef43ee82c7025e287c07d8131086a1cec238404f803213245f08b4907f21a5464c8a5f15fa19a41f88091079a1d0425b80c9009e014419440c989922f8444840918992002434a8c9914be2bf43348b4706ca0fc41a883cd030e1c2463a809100461e7c57c812e81230024448821880a7238c444401981221f4c029801901fa06043298c41027a03220c0c83f0032156443487b3104e0a2413f413d857e0c1c67f40fd81221f4c029883f003221a43d986d70302209c32582bf18822a3c67f4091812200c407e801880a7006404880310d7604f402941818122085c018413d812200c458682c7042e1f4a029c1e300a503a617b800e81c70bcc007401981c602440188019025e1f4c35d82168033038c048803108ce00644fd839d14920afc16388270fa6004c10b40199152038c048803110d2166409e801701d217543948a4715fe32640df8019062504f604883c081c7038c3e98091006204ae1638cf300b600bc33040e3812200c407180e98d7622b2071c09100621644621800f05a602440188591032e0d44454807d104e024401885911886003c183819710d21ecc18d8319195e33e464c8d7d081a01bc07180f4812304ac07488a9027a01f4048812b0dda03a60c0812b0d1a1a9c1a4852901d106064348181025503a6434812b0ab207d40de80e90cce0ae434a40e98f6621a409581a9036207d40de827903c61434074831703561b8400741bd8f6621a40d481b1037a07de46a840e837b1ecc43481a9036206f41a841f58352064c1a88317063a20fc0fa800f03ee14340f18279035507de51881a883eb06a43d988690dc206c20d5c5e305ee17120b9c6670d261a541f981f50642103c1da81ab11aa1dc43c3835702e6062426d41f58cce1a541a882b9037b29ec0ddc183037502461a4812b0d1a1a9c294809101d106c641385af0256199c34985cb026906a61ff8132825722b40958013104d04ae456812b13ce20fa0b3c4471ad104ae18e822311de22b400988271b9604f2074c0e9107e0c7443487b306a206040c981830c3e0d3a074c83f0ce61a5418e8869027a156415c40918b2200c42b688ad0cce244441382f10b2200c404881bd0265024641382e1001e062417887b314f60d5c048887b092e038e04c869e812316440188827085237ec09e82f105c2003c0c48a7b06ae0c5c13185b303c21b6c2f28625025608da02cc0a7013602ac05e8109050a0e740d8819301d2038c02c81a902ce238c0c180bd00fa00243be83f5030207d434986990c5219ac048851307de0fa4237887d0b3a0eca0fac7890efa1dd40b9851303ea024426d869483eb0fcc34a862908de21f42ce81f682e70f2c1ea85da82cf059c3fc81c70062321420781728353008c01087b50f5a11c44648631145e059a02cc1b103260424142839d014e02f400481a90ff200c450d86a915ea016424f838e8353038c0c18109050a02ac05e81f5069e09940d4829b0f6a23243d641f5814e0a1405e80090a2a038c0c1819303ea167413888d50376103c12780310386083c4204271804600845fd87b4841f16740c18193017a06ec256824f04a623442a18693187a172c20341f5832604243d688d503d3103c1e041b182120a141ce80a7001e02ac05e835706a2007412381b101e601bc0d58b9d064205a401887f91cf20b8446a8cb10a5e0a6c0f4859d10fa) (ReplayFast.packedGroup 6 0x134030813b06ae098c15f8df080c326443ee821f10920c74729835111de13f40bf8475016a018210fc0c50caa038c4f4413b82fe062412b87dc80972644025413993d60d441ab81cd063e0c84133821f072e04e409d808b11c50a3e09981798012006202ac08702f2015201ec5d7099e00f41b783f682bf020c3ec41418586249a03cc4e3088a193424e83db104205044168413185a15b400b815f0a8601e4023849883c7086c3524079903e1e9424184870f8a065c477831706420c7c4c680cf01de1acc04c83bd08c601e4636415f8c3a35a20a0c55911b6011c0a087c480a7078c2fd86510bce2db4222868900a6336a0a0c0090032076432885510ab215d42e58bc5143620c202dcbd701f209e402d805d103a05040af8835041627340f4415f909a1ea40af864d0ca2217c0e0885a82bf2f5c147815f10b5017632a82bf0c0e07c41598d2d006e01740f7405b84f22f5c07c863f0cc6014c0e2885b0416081c41a828f103a0afc0f8803700b607bc6bf428f909a1ea40e082878026217a07ccbd7018604bc163881d01f20a14143884f056e15840b28eb7051e0a4e2b6885e81f30b1c5eb80f90e1a213a07cc12f08ce0b1c1d1839d01f20a4c10840f9858e2f5c0b282b701f229b2149c12f1d6e15b41ff885f1316216a147cbd704ee20d43368289050e0ac415b83170c7e29dc0e2428781b203e43304285892600d433081f101b2338c46c82b084ff06a448a4275891a0e82138c04302a9097e060854a84a70b5c4a9424f818202d422e41e981d2082c094812705cd076e19d81da82f305e40f4423983362ac2118c635153206ec03141518caa207442687a90b3e325c0a886271aae33e467b8549199e14ea115c19b0565054632a881d19f2325c42687a90d2a1a4c26c83990eb21522007c151001d05360a6800e82a7054c007414f829e003a112c307001d088e186800e834b069400741a18342003a0d1c1a3001d010e021800e836706cc00741ad835a003a0d7c1af001d0886279800e84370bec007421985da003a10bc30b001d083e17f800e817f02fc0074045808a003a0fbc4f1001d049e093800e8247048c00741f58d4e14a20f7c6a7068d07a6353852283b71a9c11840318d7200c20e1c4af006106fe19f8030837b0d0401841bb868600c20dac345006106c6198803083570cdc01841a98c1600c20cdc33d0061060e360803083031aec018417d8cb200c20b9c65b0061059632e8030828f1a140184143890a245a09ec679006104b671e8440825714241d3406d96ee01b207ec545062903b625286c281cf0dac0cd4041801a0102072c6410de9036e00e88aa8057099c01540d7889203b2064c4cb019102f633a8332815b0b1c05640b986ca086a055c43708a101fe33386ae80fb0afc411406b80d6009a037c65116a9014e28684a680a31874405404d84720062025c3f90031009e00c8854803b04bc48e8467073900460da800e801b009c006800900320044276801d00a219440258463088a323c203404b804e002400c80510ca2026414e8551038e28f2013c0090032012c00e801310e61ef4028836d070e009c68086d71091009e0288027001200fc00c402780260074004801900a2004408488850b3a0f7445b8393075e004c00e8009003201440088109110a00a402585c715aa167443987bd004e039c07280d3052e014c317834d04a613d2013c04b00260074004801900a2004408488850b8e167443981c318ae094414d401180960034096801d002621cc3de80090032014432880e1032e009c1ab86d70062099c132884900220d4421685af013208a401f815d02d20c4401285371116106402683851a32254c6f28498809b118c22e81ef091d012e028801d00262b5400688730f7a156417080b91091003600e801310e61ef40288559001e029c0c4804b15aa0a7407a800d0d9d012e00e80130f7a21cc00786e1025500760268ad5032e007464c80bd085a02ac0a280510ab21b3c0268ad5032e007464c80bd085a02ac0a28caf11de091c0288559190a238414a87370e86336431582690d261b4c025806f0e8a1c2419480f305de035a02cc6510c89013605e8009003201443288559009a01645bb829711ea0a74315862f038e0cb42ce807d06ae0d3c0c9818304a605cc114407d809a002400c80510ca2016414b862b053a071c196859d0d2618bc5bb822112e601f40c9825e80fb014400480190ca2016414b862b0d260a741108b77009a125c1a8404d80120064028865100b2014402682970c561a4c2e5829d038e154400480190ca2156449d8574809b002400c804d00a2194423a879d1126191c04c857b052e172c567404d897213b40268aec80a301fc07e89010c5e0abc04c80510ada036c0078009003213b40e5807d027a22dc241845d06da15ac4ba859f026e221209ec07f01fa0abc055807d00a215b43de887312021e6c09e834f06a2060c444413d80fe03f415780ab00fa01442b687bd10e624043cd8631027a0d5c0c981e8827b099c132888908560a3a028c0fd00fa0144009887280a301fc07e82af0156065c00e8ad506a20d5c13381cb01b60144566815d02d21b8c01685370b3e0ea40a140fd80fe1ee443780fd032e0d5c1a88ad5085a02ac0ab801311890496121869481fb2f9c092807f01fa099c43787b903ed)) (q (ReplayFast.packedGroup 6 0x45c46e82d505b2092c085417390b602140a381b10c45041600c882d10de1ee40df8173108a04145f34173803220b40df800d0fb205cc05a81b882e706fc1a481df02e6063a0dfc58910b506f613e8b2a837312440608ae303d1063e07481470c4505ce1a481df003220b400687d901ee06d40dd8063008610bc0ee405f8032004c416401980be231400c885b06020a445ba8a8682c7020c42d405f8032216c15e805e822b07dc022815480db01b45c480ee80bf006442d858903ae058c08a805f06fd058e00c818310b504f6579812300c5045600c885b1a0a083a06cc1b300c5017e32a82a68033017c06c813d0032045446284d70d460d2409e848b03be059409fc19b153104562b6813d00320d24245864f025e0b040eb8115055504f609e899102c60594623413d93221f640b180d9027a05cc1c1413d82c603644c887d9027e195409e841102e7310c0c088c4827b058c0b9844301b226443ec81890caa02640c78483090a310c462813d0c9215541cf8ac10901063e0b9844303122b0423d416382c626443ec41638056017c06c886f0f72246457a84d9098a29ec19084dc818f031c2c3413f827e2f9c09f84eb1626231209fc0d913221f6462188c50056138c27783e3027a195412a8165125d03661a480d90916058c5d340eb832e23bc46e8c9906ae091c18d85d10bb2099c20640d98692058c0fe834902c60b340ef80eb11d630ac06c821d046103ae1a4899103be0592061c1bb0565017e1a4805f0caa0784061822502c60ab2061c1e100be19540c78845057e29f404c80c30fb2062409f81f1004a06e415b80cf01d506e64338164833f078432a82bf0d3a350434b822d08f234b20c7c05f02db1954178869c80bf05b400c805f044a0bc41bd405f8692122c0ef801902da063c0f08b3d108a066c02f418f86922c3c245414d828e06f40a64079828e06fc03c416d918a00ac0c04163817e0314245414d81d2048c172413b8086018a09cc17d035216a44c041338a1e142c58f83c70ba62e5c0c2410d858204343bf8138821b00d40998c3f0c6a04ec15a89b3021904ee06c85868273221400b88c48267098c4ac4127817e0a92090c885062e1f74387800d10622a3431f816512f600aa018c55900560c5c01887dd001a20c4088c165151900c62ac802b062e04bc1c9895f0bfe05941638abf0562299c018403d883600f207ec39512bd035642b800d105101e610482e280e706e43ab405585d227d200fc8c50056217c3de801f00aa0b2c522802e80ab217c161804b839609f40e389b7110900be04187dc803f007c462802b10be21cc3de86f110920a2414b8295152e0b0c040893c803f23142a28d570056217c43987bd01061f7456a802f116e012c4248289049a058c00f84f50d661622025c66301061f74161832b051a26ac14080cf0b121a2c0d9821906c500be2a28aaf0fde180c14d402b809a012c02a88c5106200343ee80791092035409782c7005603f42a2802f1d621aac3f7402f8f7a112416581cb04ed00ae418800d0fba1ef406a8449058e04bc03c884906a20d3c039802f0a8a25cc01588850596071c0e58284805700ac758850f0c3d00be30e834f04c60b1c4eb802f13510356418800d0fba166406a80fd862e2ac206ac8310b3200343ee859f110a00d41a78263135101e641888730f7a041202ac04b009a01540098413105a1e9441080d50b96166c16d807910360c7410040d58ada208432680fd105214145b7881b0cfe035411081e281ab15b43d2881f032212fc0c78537111e035420c80171516386413186cb0b52282207ec8210ada1e9440f80fd032212fc08880d51c0e206a06ac56d0cfe048417c80d50972138c42185330a720f8c20d85b50d6a2d6434d854512e60d52088c8210ada193400b8e07103619fc0cf40fd8c9a088412f813311de0c7440d867f03c501562b6804d00960444099800d032e20b402a808790ce206a02ac00d0f4a207c0cb83a3089219fc093808705f2035409084b909c6088429c805507c612fc2cc85450b6a14ac2b380fd07ce02e2043c1970c9a021c25c84ef09c6088429c805507c612fc5458bb9027216d403b85d70d35021e2428ad118be02641b680ef019e021c2cc854512ea140c2b341278cfe00343d281970c9a20a4282891b0a6e223c25c81210276086c35282db024e1db40ed82e4824319342cd8676822301340258111029a011c249816d025e0644233850506ae392471e8e191772211c18f8120829b0134249811102da39440a688b282db19fc32682210182094c10d82db0d49053670c850510de1ee40c88bb91516223c18b831f108e1b2c4698ab08223012c08887b910de20b4082884482230134249864d006a04bc02382c70a0a394c06682210182117c0888433019e3a4a025c04b029a0134062821702da01320a6c14d043e012a12bc9910545087e5dc856c829b0534025831d062e19bc15f892713ce20e442280170ad90536025804d0ada0afc4c88133032e37d41ab413b95162ee4423826506420d62030c0c5044a0de2025c04d00c20d5c1a7831d1092012c3ee8189043d01860308885118a013432a813b063a1ebc1a5809310a61a7209dc04d13220134462806106a205fc44286550fba23bc0c480b5018a09542088463116e31e40a6815502e20894015897680c3) (q (ReplayFast.packedGroup 6 0x43de87dd000e1124163812f011a20c400c85990046221416581c70261008e2a287bd00621fbc1a8834f049206640c3861e803304bc23381a9053d001e00087dd00be0f040018027009e078416680ed0996139c0f588848003017c1e0800300f200042cb80070f961e7c0cf87c50276001c00c856311c2373200cc8dd1b99001e2cf8279058e25846a48106800301e4000800700321f2c3cf87cd0b66008c04f819f0f89008e22480230f3e1f2c16585f70eb219b404440198002001c2e985cd017600640468046803306441ab8bb9048e134464c89fd052a071c024801910c501260f6809f0e7a012413440bb800e112413c80ff008e02ec34780c110c6042e1638960818317dc38180c1038e157c3ac87ad1ab62ab2060c29505960a741458e02817703fc023898513fa0a540e3810b107200661638130800f112400380190f8a1f342d9819e803311240038a330251001e57886990d26073c26684bd0c4e19a4002c0b90acd000600c85cd0ba600140008007004701843e240078f3e1f2c2e685d3000a06540444001803217342e9800501fe0002002c4d103222a2c5dc89031a7a326412381690a8d000600c844904f2011c060800106ce00141b2836b075e105416380250c2d00062fb813d0dce1c0c0118001000e37cc05d8565053903064c2869513fa189c14a8d57038e159406085f706ce20dc20a8238818309e43738df3058e04bc1c981f28033006451988dd0113042c3e34019946603fc46e84490d3212e400c8cf90d2618ac14b862915e2073c266837d11ba2ebc1cc81ed0e061d1c05d8089025e11bc296850706ae0d4412383288033030440d80e9003101e6013804f016a172c2e685d303c209e45a48dc5027e03fc11287c7047e010c03c413f89922f840c88a8b0a723264225412981fe011a05aca5f004d017e1e0800310be017c05a81290caa018436a84b10d3904a602f885f103a04a40a3413d8d1e20ba094c81d19e2042a05ac3c1004e2a74013894500e2207411280b50d3d017e3e48129004e02343e4885f00be13440b286950cda04fc41a413b827628ca02fc81d0f9204a40138147128a03a409e81f705ae2d4410585b10476010c02f414790be21343d4815b106904f607480c1003104a642f84c90252139c6e1884e8253207442f884d0f52224200cc129003104ee2b18548825306b402f40cd819a206a093c0c5174d045e2cc85451ab6027c1b3800506ca1054431406787460dc41ce80670421041e1ce810104fd04162cf83710e51017e074805e81ff078416680ed844a049a061c1650185039e4268835051219b41dc88e0816b02740858834813f02042a481cf192e33e435e809f18dd02c641b87a70819020626c8a04802b0dc42cf8d910ade159c5fe80150dfa0f4438f81d080f3089402fc079029a018a00cc14d00f204ec0aa40038162006402f88c5105a000c0408cf102bd02c602f88c5000602042688019105a21bc3dc885b001a06443ec812f14663264667869515da14e41ab8bb90c5219a405883eb00ee055c123843f0a8d02062c48081003220b442d800d0fb20b1c01a8e51033a0e8430e832f11ad02065f3805f118a0064416800310de1ee4440808110b6020c3ec80a715ea333c14b84d9098a0a24422829d112e0cac17586cf037a05fc684408191022f9c02f88c5003220b4001886f0f7200343ec812f058e2bd466784d9098a286c0408cb10732354c1f040818e8a102c03f825b010102460cd89268007024400c882d00be231443787b901ce000c05a885b010603b205ac00301ce024402f88c510de1ee40c640038b12017c46280e701220064416886f0f72216c0ef800d089202d43ec80f7025e0b1c060849108ce1dcc4dc839d110215fc0018eb081db05d43ec40e78122017c4628019105a21bc3dc816501ce06ac04182c30fb2119442281470eae086409e81b305020d8a073c0e7115203fc00c882d00be2314048886f0f72216c00687d9025e0b1c0608cb1027204143b988810726041c42286a3051219b40ac88f511c233f46e781c901d9041e0b2822a820b0064416805f118a024407f885b001a1f6465882c702ca21bc3dc817f035a06841ab835100c6099c3ab8107108903fe0b28019105a070c42d80ff001a1f640608491015a06ec54c40ff9152039e048805f118a0064416886f0f72089a048c019105a039c00687d9020a017c462886f012204bc33382ef0d2a32641824091822e006441680e7001a1f6404881ad0342018c0858845037623840e382b101fe1b7a048c019105a039c00687d9022e16940738019020a02440858845022e017c462866d105a00343ec80c110de238434a8c99038e133413c877303e62374440825b0815045e00c882d01ce003416387d88217051c0f440e780be231408b866710b6041400c882d10de1ee409488450512042c0d7835f06c206cc0d187d900c6090414a8695052e32640e384cd002a026c46e829b01ce1d140f98b8d1332160a085c05f118a0064416810b0253216c042827d041607a434481290b56011411d4129810a0f8c3438128822f216c08b81b30346018c137805f118a00644168173108a0a240428295038e23742e58207046d045e02f88c5003220b40b9810b908a19b4144885b010a21bc3dc81630fb20a5434a8297002a12e404c809b029e) (ReplayFast.packedGroup 6 0x2618b800105460014001881d103e2084190800901d217941f180450be500262cc85451ab6062404080f3192e0022019c001006200ca01cc0050002078402e403390360c7440e401b8006166400085450546356c1cf8667000a05fc29f853d1b4e00cc00d816d062e0cec19c80d500fe1ac403186030c0201941a8884d026500de0c480368053000c2cc80010a8a0a8c6ad86670892001401880390caa07840308a7d01321a5464b8cf909b200ec691818916f229ec19080b101ea00a441c403b800a078432a8a7d00b6000201cc0030b321514000866701aa206c00f881d103e064c6918e5319f204ca00dc0030b3200cc00085450546356c002801b01aa00ec006884d109e027c3f780110bfe00e201dc17f0002000c2a28005103a207c41083930fde17fc3008037002200e61048260806f000400185990a8a356c1a88081192e0d5c34d80771b8d00ce0bf800108920014018801f0caa078415f801b14fa05bc08186df03dd00c600082a3000600340b080e6803f021c40e401b857e037c1584015802a35bc0004015802a22b43638026802b0004026801b000a000c4a280330746007c01886c70f7a1f7441880151a8a0bf40f085cb047e010c01b85bc803f0014001801f0d8e20c40bd835c8067001401886c7110a20c42d981e1198100c6002885f005f19bc40e401f90be19ec40e401b8002000c026801b003e004c16f87dc803f020c143401b800a00040268945000600bc143801b015e052c2cc801e805f020c085884e802b000c2cf8005175e005200dc25d0fb90016001803d000a001e000802b0121001601980051a0a0002002c00700be0014019802f09660b240c58001000615142cc8d5b097e27cc43988ad006221242d180390036221201cc283059237c2018c2c900a900be02f8005000200ac013885f057e035c154400780be001c4f9802e800f000402f800504ae01aa002c033000234140018033000e02a4537800500621b1c01ac781110900c600380030066062c26580a9150a29bc07080050892017c5b38533086613f4018849b073e0ec443e403185921b1c51a828d116d001e001803d000a001c36387dc800f020c002c001089201340018bdf00be193c00289e500bd00160008449009a000c019884d0f52001442785b30062132c0548a8510ae017c17a8859000e0e6c4bb896b02ee0dcc0f740078316000c0008449009a21343d48005099615142cc811d000e03245b3823d0a6600ec01c863102321b2435580bc8063017c32780010546255c0008449009a00cc02f8859000211240268003109a1ea4002884f0b6600d4018861d00f900c6000867308920134001884d0f52001442784cb0a8a0474600820306da00c420c8c4d025d00ce0448032807b262c000403380be00f410780330d8e22b40628dac806700f401984b300bd00ce019805f007a083c15e89b08067023c43980030b3215146ad805f007a083c04c8b810142071c16482a70c6a00cc4428a73157a10e40fd40a180be000c1078d63110a279431a8032811f1b1c01ec05f000200ac42f864f042e279200dceb7007a0284000867300060e641e7801b0c66093439f808f081a046c2f440a18c0202f2020c7bd10e601043ee4079909a1ea402082a280bf000403c805e80e7000c2cc87810825008e039802280bf017c000802b103a1b1c4184007898e175c00340938c3a09ca02fc00100f2017a044c00100f3262c001405f80f2000c02f86c70de20222048c56d0b12217a044ca97109101e600185990002007e02f86c7003d019e163861d1341017e000802b050d0126062835c8047068c06c40018306000200bc18110bd001626580a08003000c002802300020f040c0885f0baa28ca002c0490782001401180010006017c0c08067002e1ebc5dc4067910a310c3e6405f80920f0400180050002017c0be82cd00fa2ac406181b51bc5017e00b810080930f040018023000206440c0804900ce175402f4067832228cc02fc3a300f1012600183c10002008c00285b3032200d44c880270092175c2e7805f00cd012601a85b30322132c024806782fa01f202fc4cb0a8a16646ad8be10a7202cc20c836d006101262cc8c1306da14e420c8031878a09d41df400580020f04001818100be00143ee800d1061008e0c080010782000c024802300621f740cb806700f304841a84067802e04e2018c5d5000a00c41d180b50892019c2cc85d50ed61a4c34c81cd0cd619a426680b90e51019e22480670f5e23ba033c291057e23741ec4031824e009c08286fe800b1754027844900620e8c09c85450b321dac3498699039a19ac33484cd000900c6018800d032e2084049813880631f1441587cc80470f0402480010006017c4c8802300060f04000804900be02fc0138165025e119c0338885006a01f40eb810c8047000c1e080010092017c16680bf004600c202fc04f008e11240e58cd70f7a079c16388e101222122024c0010782000c42f8cd7103a049c42f85d5016900c670280268047175452f40018302000200ac3710156304c26380148033033c4c6400980521032003c3771825000602f8001001a002401380071062018415f816508b1001e02f80010012009c1e08197001a000c6218061103e04e42a2859906a233e464c85f70e4e35f41e6878f082d000602f83c10006)))) (q (q (ReplayFast.packedGroup 6 0x2025cdcb000101265268000808f205400040458efe0002021c4f7000101062278000807b04d4000403b9a32000201cc579000100de0ec8000806b15d400040338afa0002018c551000100be23b80008057143400040298b5e0002012c1e50001008e3298000800b194400040039062002409c8001000620743d2854d0542063440d8b13000a04241064021800219442b94015888a35a2004c0010f020b0c06d4007800216844b2400580021534328848300de05aa001c0590003000c0038001002a341401540038012000c0028083004d00160108003000a20740098022800b001404640218106000e0018015000e000403c86c7002a00040038d050081000e0048003004e001441382fd002a226c34f40038006207400280210cde217a010c007002a001436a816d1069000e3638003000e005400286cd10621b5416182450199005600a800500020084346802b002600ba011c00703ea0002010c007000207d400ac6c7002a21cc00a8005001221a4024881f0106008c00fc0d1106d00563638001000e00a400a800501c2021413e82c3004621243398021192222dc3318033003e180468a401f800600a400a80330a8a001c0008005010a0b0c01880e1004621243398009115a09f40108c91116e198c01e8025003e27ac2b381c707ce0dbc298888509fa050c06e8b8c803f001413e8007000602142e5852b07e214e44ba817f038e06f400f823e80670024456803300a236e2018c5990b3e00d2012c005010a00040038029002a002445680491062008401e800301c2008c424828905ba0b0c339827d0f7a0f441eb83cd0f0e1cac09585dd0f1a026c59182990a8a166402581ff0ace100c04a87d0804300a40018015000a00244568049106200040708023109219cc25c80330a8a16640ff84a10042137c3bc87750c021c9c2c184ab0d5d00861f98b96802b002401087b30052038400280010006008c41f80150382209a00ac005010a0b0c13e869d0c6a350462380150c36010c2db4021804200dc0018001000e00a433380390d22174c1f680050a8a16646ad827d0382038404282c3004600f4648818507320f34420872d0ea604ac221866309fa00ec018879b013618cc2018095072203c4240802501ba198201dc5451aae11f201cc003000215142cc8d5b0cce1a4c00384cd097a000433380090006173409e826d073100de01480e1000a00dc011803316661e9a01bc0010052008400181c101c20014011803300a207dc16b8d6a80670014042814102962a041ad809904e1008600286cd0002199c014800700060384042803304fa0b0c01b80231036168c010803b00722d0464885d31052198c01e840d00ca250201ec007000a000428089c30a660c5c0bf81bc80730004014800700e600140708023103600ec01085a3097a133401c403b99f2000a01cc0030a8a00040148007058610341eb80650e562a0415880cf0d661094617840280470b0c042832b004606f201bc2c301260002019c0490f4900c60018001000e199c5a083ed0ba6047a014c6c7000200a40018545000a0214004800701061f4c3cf87dd0cce1b343e2827d0586373457a84b9097a13340ff80210b46237467c8639079e0f5c0328731150206f40d182b100c600cc0db86f7143202640184033812e044a018c007000a00042338eb7182e05c43e685ff02a62e3411782608053001413e82c303aa07ca00ac66300ad00262248015000f001c0048589004d001e0008007006600240268589103a1ea44268029000a000c4a280cb02fe03dc00882a3015e070441a80ef01d2033c2e08339006100ce0008009009a16241498029000a0afc0f08225054a027446788350c6e07a2018c63d057500a62c480090002013414980010012302c01340218646180c03f401f80862a0200dcaf51232090a004c009000a09e41638961001204bc2338005011a16240038003073a043c00d804704220b1c09780e10002000c0808eb1022e2abc3f7802104a21aac052401b800604bc233839d021e0b1c248884f01f202b412081a70002000c2cf87a9109a124433383931d62160407286010266284c1b6846102a2093a004c0090b6611d421480010b120a8c0028279000e007c018800d033e20a440f8029003500c600385890012007c2d984750852001413c8449109a215c01486db00622072014c0010cce000c2a2859907420eec1b685670b9617342e986250bfe01fc2c186ad0a16081200fc475000a110c00f81e1018d007e09b84670b6611d421483a300020a8c00282790052003440f8b13003e028c00080031436325c67c80810b960e6431287530bfe03f200fc81b003e01a4729402980060004002884d0f52207404f81c1014620d2004c589000e001413c8009000a1b6c224802900631adc01840298002001440e881f00370a8435b881a8013000415186670006112400285450b32356c004802905a205b406a801b001a2134427809f0fde355c1c986030c02090c5a085d30066142c099839900ea1e6c135403387262b642b884730876034c193401b8006166400085450cce207440f882107261fbc30080370249002600d80030b3200042a282a31ab60e7c3338449000a120c33189251b4e033c27e85170d5a2b646c68601062e00e40198009001a213404f80e900da179404c811507c5) (ReplayFast.packedGroup 5 0x2e6442f80090f92049c02c401b80121f2401980270052010c015836d14222072003c0e3006207e46a04001801200040148007051e007400d8292805700c4017401d8012001c00e827b0096000200ec009000e35bc0134007800e01a400080250052084a00dca1b0023172c01e4007801200041518007032e011404c80c501de033c38c8bb8800f002400380010096217a003c0011a0a049a000c00905460004013828f008e21343d480af000e0a4c605822711ea20d400480e900560a4c0ea8279019608dc1048010800f001c009c0130091001e02c805280030024151801b009215b400e800d0f4a207c0cb80290002001c06a85050a6e223c20c8e1906ae098c13386cb0bfe0102003c05b000a198c221805e80030034003800116f2206a00ec0090546006c26180488037002400182a300c201a401f859d0cce1124019801d001a348c40f87a519621a4c2ec803901aa0e4c00d8267163e04b201cc003005201a41cf803907490076004800300d200fc2ce80330052112442687a9103a286c57a8cb10bb212e403180d507262f5400e824280c7000c0048069073e00141d284110a2e2f5c0188056806700a4002802b00650186004868d03e90166004884d0f52018440e405384f201c2024c0091062003442f403f80122084006884e803b029c00e40398a2e00c401b8056806b1f1c0308848803f326400f8061028a1f1c0458cfc806700c40ea803480130b0c0148008803b333c44e40198b9600ca007c023006200e2004c2830091000e00180190039000e0018009001e03ec40e8013001f0064007801d8c3a014c15f838a801f003c00cc0670039003e09c8003051e003c00480271816217a007c03f00060a3c004802710be20740e982a3109a1ea4057822711ea20d400c80e900b216a400781d5034a004412c8a0d04690066001802705460164108830f0bfe0e4406a807f15f20c5c00c403f801200fa023c3751039003e00180cb0bde048c0078cbb0466019201cc039006a0db42e584c915f6272a01fc003004e013c6b7885e800f088411180628007000c028801c800704e400380030f9600fc0068009109900fe0018873000a207c50d85cb004a011a001c003000f016c01f400380d6000c006806d006e001a036c00910bd01ae00482a280c3326405b4007800a2044023400380061b6c2d4861d0aaa001401287db038a001c02b860d002a0852029c2bf00c10006029800080d30424000401d803a000201fc03f000101962bb800080c701ec000406181b6000202fccdb000101761ff800080b7052400040598eaa000202bc73900010156162800080a3256c000404d8622)) (q (ReplayFast.packedGroup 3 0x3140228003801e000c07d804f0021000e0088003002600040c0400380061f2c019879f0f8a00140008029001600c401b805702ca0052005c68d006a238447a81c9003d000e00180090066003c0028001001a065c477881f0f4a0d5c075816504ca099c40d804d04521be4658815d09f605a425c84cd064a002c04c80510dce00b4010812d007600c40b380d4802701243ee4007804a008c1538055000e00aa007c00f002300041e0400f8012004401380010f92006c004802900262e64012800f10bd004e004881d00b2004a008c00107820024000801b0f92007400480170052016426880110d310076004801b0002) (q (ReplayFast.packedGroup 1 0x97413d4003801200040138003004a001426b8afd0d3200a41b68018800b000c01482bf000d0006008800f000600140c8800106a20c5c08840058006) (ReplayFast.packedGroup 0 0x5d0012000400781790006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478369 : (runProg 6 (evenMask 217) (s2478369,get4 s2478369 0) p2478369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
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
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h58 h59 h60 h64 h81 h84 h91 h120 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u83 := (R u91 (R u84 (R u81 Z945 81) 84) 91)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478369 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4001,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1032,(R u101 Z1939 101),Z2817⟩,⟨⟨(R u71 Z366 71),Z4108,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1225 84),Z2222,(R u121 Z3142 121)⟩,⟨Z581,Z1539,Z2385,Z3413⟩,⟨Z761,Z1749,(R (R Z2615 u59 59) u179 179),Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4022,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1089,(R Z2035 u56 56),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨Z447,Z4130,Z447,Z447⟩,Z1328,(R u37 Z2281 37),(R u128 Z3199 128)⟩,⟨(R Z625 u5 5),Z1563,Z2424,Z3491⟩,⟨Z785,(R (R Z1817 u67 67) u97 97),(R u120 Z2674 120),Z3897⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4057,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1129,Z2086,(R u121 Z2937 121)⟩,⟨⟨Z479,Z4152,Z479,Z479⟩,(R u91 Z1423 91),Z2335,(R u128 (R u120 Z3299 120) 128)⟩,⟨Z683,Z1595,Z2483,Z3608⟩,⟨(R u81 (R u65 Z843 65) 81),Z1868,(R u37 Z2716 37),Z3939⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4078,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1177 u83 83),Z2167,(R u121 (R u91 Z3040 91) 121)⟩,⟨Z546,(R Z1494 u89 89),Z2356,Z3328⟩,⟨(R u7 Z719 7),(R u128 Z1652 128),Z2551,Z3689⟩,⟨(R u84 Z901 84),(R u101 Z1896 101),(R u120 Z2781 120),Z3961⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z4006,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,Z1051,(R u37 (R u7 Z1962 7) 37),(R u120 Z2833 120)⟩,⟨⟨(R u1 Z389 1),Z4114,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1242 57),Z2254,(R u121 Z3150 121)⟩,⟨Z589,Z1544,Z2392,Z3424⟩,⟨Z770,(R (R Z1760 u66 66) u97 97),(R (R Z2620 u59 59) u179 179),Z3813⟩⟩,⟨⟨⟨Z159,Z4026,Z159,Z159⟩,(R (R Z1100 u30 30) u150 150),(R u120 Z2054 120),(R u57 Z2924 57)⟩,⟨⟨Z453,Z4134,Z453,Z453⟩,(R Z1337 u89 89),(R u37 Z2290 37),Z3225⟩,⟨(R (R Z647 u69 69) u73 73),(R Z1579 u27 27),Z2435,Z3503⟩,⟨Z791,Z1831,(R u120 (R u84 Z2680 84) 120),Z3909⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4063,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u7 Z1139 7),Z2117,(R u121 (R Z2945 u89 89) 121)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4160,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R u84 Z1431 84),Z2341,(R u128 Z3306 128)⟩,⟨Z696,Z1606,(R u57 Z2499 57),Z3613⟩,⟨Z881,(R u37 Z1874 37),Z2748,Z3945⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4085,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1205 u20 20) u56 56),Z2183,(R u57 Z3110 57)⟩,⟨Z557,Z1527,Z2366,Z3357⟩,⟨(R u7 Z725 7),(R u37 (R u1 Z1677 1) 37),(R (R Z2563 u58 58) u178 178),Z3697⟩,⟨(R (R (R Z938 u17 17) u20 20) u27 27),(R u37 Z1907 37),Z2788,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4010,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u81 Z1060 81),(R u101 (R u71 Z1988 71) 101),Z2843⟩,⟨⟨(R u1 Z398 1),Z4118,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1288,Z2262,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z596,Z1548,Z2404,Z3445⟩,⟨Z774,Z1765,(R Z2644 u83 83),Z3821⟩⟩,⟨⟨⟨Z185,Z4032,Z185,Z185⟩,Z1112,Z2059,(R u57 Z2928 57)⟩,⟨⟨Z457,Z4140,Z457,Z457⟩,(R u91 (R (R Z1388 u83 83) u89 89) 91),(R u101 Z2311 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z665,Z1583,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3524⟩,⟨Z797,(R (R Z1843 u44 44) u164 164),(R u84 Z2689 84),Z3918⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4068,(R u7 Z312 7),(R u7 Z312 7)⟩,(R u7 Z1148 7),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2980 121)⟩,⟨Z497,Z1447,Z2345,Z3318⟩,⟨Z702,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u121 (R u81 Z2523 81) 121),Z3644⟩,⟨(R (R Z885 u17 17) u20 20),(R u37 Z1882 37),Z2762,Z3950⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4093,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z1213 84),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1531,Z2373,Z3380⟩,⟨(R u71 Z742 71),Z1726,Z2582,Z3742⟩,⟨(R u84 (R Z1017 u83 83) 84),(R u37 Z1911 37),(R u120 Z2793 120),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4016,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1077,Z2011,(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z440,Z4122,Z440,Z440⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2274 u124 124),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z602,Z1555,Z2414,Z3470⟩,⟨Z778,Z1791,(R u60 Z2649 60),Z3854⟩⟩,⟨⟨⟨Z261,Z4053,Z261,Z261⟩,Z1125,(R u57 Z2074 57),(R u121 Z2932 121)⟩,⟨⟨Z461,Z4146,Z461,Z461⟩,(R u91 (R Z1392 u83 83) 91),Z2329,Z3263⟩,⟨(R (R Z676 u30 30) u142 142),(R u91 Z1590 91),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3548⟩,⟨Z802,Z1859,(R u37 Z2706 37),Z3927⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4072,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1165 71),Z2145,(R u121 Z3036 121)⟩,⟨(R u91 Z525 91),(R (R Z1472 u30 30) u157 157),Z2349,Z3323⟩,⟨(R u7 Z707 7),(R u128 Z1641 128),Z2541,Z3665⟩,⟨(R u84 (R u81 Z894 81) 84),(R u101 Z1889 101),Z2773,Z3954⟩⟩,⟨⟨⟨(R Z360 u136 136),Z4104,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u120 (R u84 Z1221 84) 120),Z2218,(R u121 Z3132 121)⟩,⟨Z574,Z1535,Z2378,Z3386⟩,⟨(R u71 Z749 71),Z1732,Z2591,Z3749⟩,⟨(R u84 (R Z1021 u83 83) 84),(R u101 Z1932 101),Z2797,Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4002,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1046 u5 5) u17 17),(R u101 Z1940 101),Z2824⟩,⟨⟨(R u71 Z367 71),Z4109,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u120 (R u84 Z1226 84) 120),Z2250,(R u121 Z3143 121)⟩,⟨Z583,Z1540,Z2386,Z3415⟩,⟨Z764,Z1750,(R (R Z2616 u59 59) u179 179),Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4023,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1095,(R u120 Z2049 120),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨Z450,Z4131,Z450,Z450⟩,Z1331,(R u37 Z2284 37),(R u128 Z3200 128)⟩,⟨Z628,Z1568,Z2432,Z3495⟩,⟨Z787,Z1818,Z2676,Z3901⟩⟩,⟨⟨⟨Z287,Z4058,Z287,Z287⟩,(R u7 Z1132 7),(R u121 Z2093 121),(R u121 Z2939 121)⟩,⟨⟨Z482,Z4153,Z482,Z482⟩,(R u91 (R u84 Z1425 84) 91),Z2336,(R u128 Z3300 128)⟩,⟨Z690,(R u91 Z1597 91),Z2488,Z3609⟩,⟨(R u81 (R u65 Z847 65) 81),Z1869,(R Z2722 u181 181),Z3941⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4079,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1182,Z2168,(R u121 (R u91 Z3041 91) 121)⟩,⟨Z547,(R Z1495 u89 89),Z2361,Z3351⟩,⟨(R u7 Z720 7),Z1653,Z2554,Z3690⟩,⟨(R u84 Z903 84),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u120 Z2783 120),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4007,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u81 Z1054 81),(R u37 (R u7 Z1971 7) 37),(R u120 Z2837 120)⟩,⟨⟨(R u1 Z392 1),Z4115,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1245 57),Z2256,Z3155⟩,⟨Z591,Z1545,Z2394,Z3425⟩,⟨Z771,(R (R Z1761 u66 66) u97 97),Z2641,Z3816⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4027,(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R Z1102 u30 30) u150 150),Z2055,(R u57 Z2925 57)⟩,⟨⟨Z454,Z4135,Z454,Z454⟩,(R Z1338 u89 89),(R u37 Z2291 37),Z3231⟩,⟨(R (R Z651 u69 69) u73 73),(R u91 Z1580 91),Z2437,Z3505⟩,⟨Z794,(R (R Z1839 u44 44) u164 164),(R u84 Z2683 84),Z3911⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4064,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1143 7),Z2124,(R u121 Z2977 121)⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4161,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,Z1432,Z2342,(R u128 (R u120 Z3310 120) 128)⟩,⟨Z699,Z1614,(R Z2511 u17 17),Z3632⟩,⟨Z882,(R u37 Z1875 37),Z2753,Z3946⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4087,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1206 u56 56),Z2188,(R u57 Z3111 57)⟩,⟨(R (R Z567 u28 28) u140 140),Z1528,Z2367,Z3359⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1678 1) 37),(R (R Z2565 u58 58) u178 178),Z3701⟩,⟨(R u84 Z1008 84),(R u37 Z1908 37),(R u120 Z2790 120),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4011,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u81 Z1067 81),(R u101 (R u71 Z1997 71) 101),Z2858⟩,⟨⟨(R u1 Z401 1),Z4119,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1296,Z2264,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z597,Z1550,Z2406,Z3446⟩,⟨Z775,Z1773,(R Z2645 u83 83),Z3823⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4033,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1118,Z2064,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z458,Z4141,Z458,Z458⟩,(R u91 (R (R Z1389 u83 83) u89 89) 91),(R u101 Z2316 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z673 u30 30) u142 142),(R u91 Z1584 91),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3525⟩,⟨Z798,(R (R Z1844 u44 44) u164 164),(R u120 (R u84 Z2692 84) 120),Z3921⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4069,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1149 7),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2981 121)⟩,⟨Z500,(R (R Z1469 u30 30) u157 157),Z2346,Z3319⟩,⟨Z703,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u121 Z2525 121),Z3645⟩,⟨(R (R Z887 u17 17) u20 20),(R u37 Z1883 37),Z2770,Z3951⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4099,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u120 (R u84 Z1215 84) 120),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1532,Z2374,Z3382⟩,⟨(R u71 Z745 71),Z1727,Z2588,Z3743⟩,⟨(R u84 (R Z1018 u83 83) 84),(R u37 Z1913 37),(R u120 Z2794 120),Z3972⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z4018,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1082,Z2022,(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨Z443,Z4123,Z443,Z443⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),(R Z2275 u124 124),(R u128 Z3186 128)⟩,⟨Z605,Z1556,Z2415,Z3471⟩,⟨Z779,Z1799,Z2650,Z3866⟩⟩,⟨⟨⟨Z264,Z4054,Z264,Z264⟩,Z1126,(R u57 Z2076 57),(R u121 Z2933 121)⟩,⟨⟨Z462,Z4147,Z462,Z462⟩,(R u91 (R (R Z1393 u83 83) u89 89) 91),Z2330,(R u128 (R u120 Z3292 120) 128)⟩,⟨(R (R Z678 u30 30) u142 142),(R u91 Z1591 91),(R u128 Z2464 128),Z3550⟩,⟨Z803,Z1865,(R u37 Z2710 37),Z3929⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4073,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1169 71),Z2164,(R u121 Z3037 121)⟩,⟨(R u91 Z529 91),Z1475,Z2351,Z3324⟩,⟨(R u7 Z710 7),(R u128 Z1642 128),Z2542,Z3666⟩,⟨(R u81 Z895 81),(R u101 Z1891 101),(R Z2776 u56 56),Z3955⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4105,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1222,Z2219,(R u121 Z3136 121)⟩,⟨Z575,Z1536,Z2381,Z3388⟩,⟨(R u71 Z751 71),Z1734,Z2592,Z3752⟩,⟨(R u84 Z1022 84),(R u101 Z1936 101),Z2798,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4003,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1049 u5 5) u17 17),Z1957,(R Z2829 u56 56)⟩,⟨⟨(R u71 Z368 71),Z4112,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u120 (R u84 Z1227 84) 120),Z2251,(R u121 Z3144 121)⟩,⟨Z586,Z1542,Z2388,Z3417⟩,⟨Z765,Z1752,(R (R Z2618 u59 59) u179 179),Z3773⟩⟩,⟨⟨⟨Z141,Z4024,Z141,Z141⟩,(R (R Z1097 u30 30) u150 150),(R u120 Z2051 120),(R u120 Z2908 120)⟩,⟨⟨Z451,Z4132,Z451,Z451⟩,(R Z1335 u89 89),(R u37 Z2285 37),Z3209⟩,⟨Z629,Z1569,Z2433,Z3500⟩,⟨Z788,Z1819,(R u84 Z2677 84),Z3903⟩⟩,⟨⟨⟨Z293,Z4059,Z293,Z293⟩,(R u7 Z1135 7),(R u121 Z2096 121),(R u121 Z2940 121)⟩,⟨⟨Z485,Z4156,Z485,Z485⟩,(R u91 Z1426 91),Z2339,(R u128 (R u120 Z3304 120) 128)⟩,⟨Z691,(R u91 Z1598 91),(R u57 Z2490 57),Z3610⟩,⟨(R (R (R u81 Z859 81) u83 83) u89 89),Z1870,(R u101 Z2742 101),Z3942⟩⟩,⟨⟨⟨Z334,Z4081,Z334,Z334⟩,Z1184,Z2169,Z3105⟩,⟨Z548,(R Z1496 u89 89),Z2362,Z3352⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1666 1) 37),Z2560,Z3694⟩,⟨(R u84 Z905 84),Z1905,Z2784,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4008,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u81 Z1056 81),(R u37 (R u7 Z1973 7) 37),(R u120 Z2839 120)⟩,⟨⟨(R u1 Z395 1),Z4116,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u57 Z1254 57),Z2258,Z3158⟩,⟨Z593,Z1546,Z2395,Z3427⟩,⟨Z772,(R (R Z1762 u66 66) u97 97),(R Z2642 u83 83),Z3818⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4028,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1104,(R u120 Z2056 120),(R u57 Z2926 57)⟩,⟨⟨Z455,Z4138,Z455,Z455⟩,(R Z1339 u89 89),(R Z2299 u173 173),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z652,Z1581,Z2439,Z3506⟩,⟨Z795,(R (R Z1840 u44 44) u164 164),(R u120 Z2685 120),Z3915⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4065,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1145 7),Z2126,(R u121 Z2978 121)⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4167,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R u84 Z1434 84),Z2343,(R u128 (R Z3313 u124 124) 128)⟩,⟨Z700,(R (R (R Z1627 u28 28) u30 30) u160 160),(R u121 Z2516 121),Z3635⟩,⟨Z883,(R u37 Z1879 37),Z2758,Z3948⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4089,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u84 Z1209 84),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3112 57)⟩,⟨(R (R Z568 u44 44) u140 140),Z1529,Z2368,Z3372⟩,⟨(R u71 Z736 71),Z1712,(R (R Z2566 u58 58) u178 178),Z3703⟩,⟨(R u84 Z1010 84),(R u37 Z1909 37),(R u120 Z2791 120),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4012,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1073 u69 69),(R u101 (R u71 Z1999 71) 101),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨(R u1 Z402 1),Z4120,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2267,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z598,Z1552,Z2408,Z3449⟩,⟨Z776,Z1787,(R Z2646 u83 83),Z3824⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4050,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1123,(R u57 Z2067 57),(R u121 Z2930 121)⟩,⟨⟨Z459,Z4142,Z459,Z459⟩,(R u91 (R Z1390 u89 89) 91),(R u101 Z2317 101),(R u128 Z3239 128)⟩,⟨(R Z674 u142 142),(R u91 Z1585 91),(R (R Z2459 u64 64) u176 176),Z3545⟩,⟨Z799,Z1846,Z2700,Z3923⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4070,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1158 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2982 121)⟩,⟨(R Z514 u27 27),(R (R Z1470 u30 30) u157 157),Z2347,Z3321⟩,⟨Z704,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 (R u81 Z2529 81) 121),Z3661⟩,⟨(R u84 (R u81 Z891 81) 84),(R u37 Z1885 37),Z2771,Z3952⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4101,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u84 Z1219 84),Z2214,(R u57 Z3123 57)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1533,Z2375,Z3384⟩,⟨(R u71 Z746 71),Z1728,Z2589,Z3745⟩,⟨(R u84 (R Z1019 u83 83) 84),(R u37 Z1915 37),(R u120 Z2795 120),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4019,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1083,Z2029,(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z444,Z4128,Z444,Z444⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2276,(R u128 Z3187 128)⟩,⟨Z609,Z1557,Z2420,Z3472⟩,⟨Z780,(R (R Z1813 u67 67) u97 97),(R u60 Z2655 60),Z3868⟩⟩,⟨⟨⟨Z267,Z4055,Z267,Z267⟩,Z1127,(R u57 Z2080 57),(R u121 Z2935 121)⟩,⟨⟨Z465,Z4148,Z465,Z465⟩,(R u91 Z1421 91),Z2332,(R u128 Z3293 128)⟩,⟨Z680,(R u91 Z1592 91),(R u128 Z2471 128),Z3551⟩,⟨Z804,Z1866,(R u37 Z2712 37),Z3935⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4074,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1171 71),Z2165,(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u91 Z538 91),Z1482,Z2353,Z3325⟩,⟨(R u7 Z713 7),(R u128 Z1647 128),Z2547,Z3668⟩,⟨(R u81 Z897 81),(R u101 Z1892 101),(R Z2777 u56 56),Z3958⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4106,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u120 Z1223 120),Z2220,(R u121 Z3137 121)⟩,⟨Z576,Z1537,Z2382,Z3390⟩,⟨Z754,Z1735,Z2593,Z3753⟩,⟨Z1023,(R u101 Z1937 101),Z2799,Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4005,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u81 Z1050 81),Z1958,(R Z2830 u56 56)⟩,⟨⟨Z386,Z4113,Z386,Z386⟩,(R u120 Z1228 120),Z2253,(R u121 Z3149 121)⟩,⟨Z587,Z1543,Z2389,Z3420⟩,⟨Z768,Z1755,(R (R Z2619 u59 59) u179 179),Z3810⟩⟩,⟨⟨⟨Z156,Z4025,Z156,Z156⟩,(R (R Z1098 u30 30) u150 150),Z2052,(R u57 Z2923 57)⟩,⟨⟨Z452,Z4133,Z452,Z452⟩,(R Z1336 u89 89),(R u37 Z2287 37),Z3211⟩,⟨Z635,(R Z1574 u27 27),Z2434,Z3501⟩,⟨Z790,Z1822,(R u120 Z2679 120),Z3907⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4060,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u7 Z1137 7),(R u121 Z2102 121),(R u121 Z2942 121)⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4157,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R u91 (R u84 Z1428 84) 91),Z2340,(R u128 (R u120 Z3305 120) 128)⟩,⟨Z694,Z1603,(R u57 Z2493 57),Z3612⟩,⟨Z864,(R u37 Z1873 37),(R u101 Z2746 101),Z3944⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4082,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1196,Z2170,(R u57 Z3106 57)⟩,⟨Z551,(R Z1498 u89 89),Z2365,Z3353⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1672 1) 37),(R (R Z2562 u58 58) u178 178),Z3696⟩,⟨Z908,(R u37 Z1906 37),Z2786,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4009,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1058,(R u37 (R u7 Z1974 7) 37),(R u120 Z2841 120)⟩,⟨⟨(R u1 Z396 1),Z4117,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R Z1256 u17 17) u27 27),Z2260,Z3166⟩,⟨Z595,Z1547,Z2401,Z3430⟩,⟨Z773,(R (R Z1763 u66 66) u97 97),(R Z2643 u83 83),Z3820⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4029,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1108,(R u120 Z2057 120),(R u57 Z2927 57)⟩,⟨⟨Z456,Z4139,Z456,Z456⟩,(R u91 Z1386 91),(R u101 Z2310 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z653,Z1582,Z2450,Z3519⟩,⟨Z796,(R (R Z1842 u44 44) u164 164),(R u120 (R u84 Z2686 84) 120),Z3917⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4067,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u7 Z1146 7),Z2135,(R u121 Z2979 121)⟩,⟨Z493,(R u84 Z1437 84),Z2344,Z3317⟩,⟨Z701,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u121 Z2519 121),Z3641⟩,⟨Z884,(R u37 Z1880 37),Z2760,Z3949⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4091,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1210,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3116 57)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1530,Z2372,Z3375⟩,⟨(R u71 Z739 71),Z1724,(R (R Z2567 u58 58) u178 178),Z3704⟩,⟨(R u84 Z1012 84),(R u37 Z1910 37),(R u120 Z2792 120),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4015,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1076,(R u101 (R u71 Z2000 71) 101),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R u1 Z405 1),Z4121,(R u1 Z405 1),(R u1 Z405 1)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2270 u124 124),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z599,Z1553,Z2409,Z3469⟩,⟨Z777,Z1788,Z2647,Z3825⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4051,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1124,(R u57 Z2070 57),(R u121 Z2931 121)⟩,⟨⟨Z460,Z4145,Z460,Z460⟩,(R u91 (R (R Z1391 u83 83) u89 89) 91),Z2325,(R u128 Z3247 128)⟩,⟨(R (R Z675 u30 30) u142 142),(R u91 Z1586 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3547⟩,⟨Z801,Z1851,(R u37 Z2703 37),Z3925⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4071,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1163 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z2998 u124 124)⟩,⟨(R Z519 u27 27),(R (R Z1471 u30 30) u157 157),Z2348,Z3322⟩,⟨Z705,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 (R u81 Z2532 81) 121),Z3663⟩,⟨(R u84 (R u81 Z892 81) 84),(R u37 (R Z1888 u5 5) 37),Z2772,Z3953⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4103,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1220 84),Z2217,(R u57 Z3124 57)⟩,⟨Z573,Z1534,Z2376,Z3385⟩,⟨(R u71 Z748 71),Z1729,Z2590,Z3746⟩,⟨(R u84 (R Z1020 u83 83) 84),(R Z1931 u166 166),Z2796,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4020,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1088,(R Z2034 u56 56),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z446,Z4129,Z446,Z446⟩,Z1326,(R u37 Z2278 37),(R u128 Z3188 128)⟩,⟨(R Z621 u5 5),Z1562,Z2421,Z3488⟩,⟨Z782,(R (R Z1814 u67 67) u97 97),(R u60 Z2661 60),Z3895⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4056,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1128,(R u57 Z2083 57),(R u121 Z2936 121)⟩,⟨⟨Z478,Z4151,Z478,Z478⟩,(R u91 (R u84 Z1422 84) 91),Z2333,(R u128 (R u120 Z3298 120) 128)⟩,⟨Z682,Z1594,(R u128 Z2480 128),Z3560⟩,⟨Z808,Z1867,(R u37 Z2714 37),Z3937⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4077,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1175 71),Z2166,(R u121 Z3039 121)⟩,⟨(R (R Z541 u67 67) u73 73),Z1487,Z2354,Z3327⟩,⟨(R u7 Z714 7),(R u128 Z1651 128),Z2548,Z3670⟩,⟨(R u81 Z899 81),(R u101 Z1895 101),(R u120 Z2780 120),Z3959⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4107,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u120 Z1224 120),Z2221,(R u121 Z3138 121)⟩,⟨Z577,Z1538,Z2383,Z3412⟩,⟨Z758,Z1737,Z2594,Z3754⟩,⟨Z1025,(R u101 Z1938 101),Z2806,Z3999⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478369 ok2478369)
