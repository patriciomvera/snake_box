import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2478469 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 126456320278586) (lf 286725) (lf 286725)) (lf 97318121824421) (lf 53332555817045) (lf 3227913)) (node (node (lf 5436219409) (lf 138554572243056) (lf 5436219409) (lf 5436219409)) (lf 3557187603) (lf 130307766132901) (lf 3506497)) (node (lf 18143619751945) (lf 565315) (lf 8389501035) (lf 3482023)) (node (lf 6509830169) (lf 1827023) (lf 1761463) (lf 100065759117336))) (node (node (node (lf 78582687194285503361908741) (lf 16107044931) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3959775267) (lf 139103053766869) (lf 3408153)) (node (lf 84672462880915) (lf 103366442524820) (lf 1071984270166769830) (lf 3178833)) (node (lf 7969822190145161560200) (lf 125908377247941) (lf 1135039063399416036) (lf 3219847)) (node (lf 93469629776035) (lf 6107603027) (lf 8255135803) (lf 102265856147496))) (node (node (node (lf 1140924421) (lf 16107044943) (lf 1140924421) (lf 1140924421)) (lf 1351139265060618276) (lf 123710025195735) (lf 3375401)) (node (lf 5704687637) (lf 101717107875993) (lf 66527500738601) (lf 3277151)) (node (lf 6241296397) (lf 1477237857080344584) (lf 1076488969238724782) (lf 10201653272)) (node (lf 55528894275589) (lf 120960776315028) (lf 25636585582) (lf 13087703092))) (node (node (node (lf 13691363460) (lf 131955757547606) (lf 13691363460) (lf 13691363460)) (lf 401449) (lf 9445746397716005191840) (lf 3522869)) (node (lf 47830836387863) (lf 104466222637226) (lf 1080992019110461608) (lf 3539301)) (node (lf 12819112095) (lf 6241787981) (lf 8892402629997261095088) (lf 14362001415)) (node (lf 88858040197222780681601030) (lf 136904298930391) (lf 3252619) (lf 116560447045686)))) (node (node (node (node (lf 1335429) (lf 1695811) (lf 1335429) (lf 1335429)) (lf 128105521160359) (lf 6241869909) (lf 3260687)) (node (lf 11879587985) (lf 3959840803) (lf 127558718357668) (lf 3342663)) (node (lf 1261025489527668744) (lf 1614019) (lf 8389533805) (lf 3424627)) (node (lf 88521290481808) (lf 7583965261) (lf 3080313) (lf 10201194520))) (node (node (node (lf 13221666949) (lf 16912449603) (lf 13221666949) (lf 13221666949)) (lf 129205167022243) (lf 139103053717709) (lf 3277083)) (node (lf 46730922074131) (lf 1499191) (lf 7047274597) (lf 3424597)) (node (lf 3959644179) (lf 6912925767) (lf 1135039063399366860) (lf 3441021)) (node (lf 3557072931) (lf 1744981) (lf 208915598884956) (lf 13892911144))) (node (node (node (lf 1677860873) (lf 16912449615) (lf 1677860873) (lf 1677860873)) (lf 3288719399) (lf 53332690051105) (lf 3522857)) (node (lf 117108257235091) (lf 136901614280873) (lf 7584161833) (lf 3375457)) (node (lf 1279072873453092876) (lf 12175328519692063703106) (lf 62129722499121) (lf 12080701492)) (node (lf 99517145063557) (lf 1761367) (lf 141304224751857) (lf 117659824472116))) (node (node (node (lf 1302673) (lf 126458870415456) (lf 1302673) (lf 1302673)) (lf 925745) (lf 7181475939) (lf 3473719)) (node (lf 84022336846697872777953286) (lf 12685099188) (lf 7449960547) (lf 3457383)) (node (lf 1318945) (lf 100344827939109294114897932) (lf 1007715) (lf 15301640199)) (node (lf 127004935774371) (lf 123709622493337) (lf 3350935) (lf 126456051843126)))) (node (node (node (node (lf 1335443) (lf 14362001475) (lf 1335443) (lf 1335443)) (lf 6789194545579406164104) (lf 6510321741) (lf 3457297)) (node (lf 1204243) (lf 169328347856932) (lf 61029808365607) (lf 3457353)) (node (lf 101715631349909) (lf 6778626117) (lf 8389501005) (lf 3375481)) (node (lf 1335331) (lf 7584096337) (lf 1024123) (lf 123155503644696))) (node (node (node (lf 188423) (lf 14362001487) (lf 188423) (lf 188423)) (lf 3288686605) (lf 6510338139) (lf 3522845)) (node (lf 1677893637) (lf 1396146124410372118) (lf 62129454243881) (lf 3359063)) (node (lf 120409073868947) (lf 8486466157489704943750) (lf 62129856897071) (lf 3359103)) (node (lf 2751766533) (lf 1531270608053633044) (lf 139104127525053) (lf 125355600674856))) (node (node (node (lf 92919001325701) (lf 125358553464916) (lf 92919001325701) (lf 92919001325701)) (lf 11879702695) (lf 12986944728738600452128) (lf 3440941)) (node (lf 117110136316053) (lf 1116994424628740264) (lf 128108608659625) (lf 3514795)) (node (lf 2214846487) (lf 1925325) (lf 13577312604388730732592) (lf 12483354682)) (node (lf 1026913085091496068) (lf 1540282755446358038) (lf 141304157634800) (lf 131953475846196))) (node (node (node (lf 1433735) (lf 126459138850916) (lf 1433735) (lf 1433735)) (lf 7583703057) (lf 106993846205060452603936802) (lf 3391803)) (node (lf 100615582834835) (lf 105015844126878) (lf 15906726059) (lf 3244399)) (node (lf 6509830175) (lf 15906611405) (lf 811059) (lf 16107044871)) (node (lf 8486322024707295297670) (lf 6376104027) (lf 3449251) (lf 12482797626)))) (node (node (node (node (lf 2483101701) (lf 15301640259) (lf 2483101701) (lf 2483101701)) (lf 8560118009301034123400) (lf 8389369941) (lf 3227927)) (node (lf 1812127763) (lf 169328347742228) (lf 13208364209916567371814) (lf 3244363)) (node (lf 7969714099905612644488) (lf 6778560517) (lf 139104396091621) (lf 3473785)) (node (lf 6644097059) (lf 101553901350691461298487312) (lf 1007723) (lf 136349643374616))) (node (node (node (lf 1237127) (lf 15301640271) (lf 1237127) (lf 1237127)) (lf 3288637453) (lf 6376087639) (lf 3227943)) (node (lf 46730922074117) (lf 855785096552431766) (lf 66528037642341) (lf 3490135)) (node (lf 6241394715) (lf 7047094341) (lf 110620845065368920025317422) (lf 3473791)) (node (lf 55528088969221) (lf 121510599237781) (lf 139104060407996) (lf 138549740404776))) (node (node (node (lf 139277) (lf 138552693194836) (lf 139277) (lf 139277)) (lf 1450033) (lf 123709890896033) (lf 3391797)) (node (lf 1237015) (lf 1414197357163462698) (lf 136905372803301) (lf 3391845)) (node (lf 6375596055) (lf 1925315) (lf 141303419347121) (lf 1105999)) (node (lf 56628003282983) (lf 999917878962077846) (lf 3162371) (lf 12214362166))) (node (node (node (lf 2214731785) (lf 131956831289446) (lf 2214731785) (lf 2214731785)) (lf 131953275027600) (lf 13134550210374361710628) (lf 3375425)) (node (lf 6715326495144419672198) (lf 2621472) (lf 68727060930667) (lf 3375473)) (node (lf 270353) (lf 778319) (lf 2040023) (lf 16912449543)) (node (lf 10920940892388331929636) (lf 14967087323) (lf 3547567) (lf 116560715481146))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131953878499386) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104447402149) (lf 68725987057755) (lf 3162383)) (node (node (lf 82209907429036952849055752) (lf 138555109113976) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3959873587) (lf 128108474179749) (lf 3522881)) (node (lf 1261025489527685140) (lf 581699) (lf 68727060930661) (lf 3539313)) (node (lf 6509830161) (lf 1958095) (lf 2039929) (lf 102264782405656))) (node (node (node (lf 10000343173) (lf 16107724912) (lf 10000343173) (lf 10000343173)) (lf 7181131819) (lf 123709890928845) (lf 3424537)) (node (lf 1220629) (lf 101167217803412) (lf 1908841) (lf 3211601)) (node (lf 1269787) (lf 125908377182341) (lf 1080994218402152652) (lf 3375485)) (node (lf 1351717) (lf 5704933395) (lf 2072701) (lf 11274838056))) (node (node (node (lf 22541666164741) (lf 16107823216) (lf 22541666164741) (lf 22541666164741)) (lf 1351139265060618252) (lf 1008928926708908190) (lf 3408169)) (node (lf 46732801122309) (lf 136901614297257) (lf 7047258153) (lf 3293535)) (node (lf 1279039888104259596) (lf 1477237857751449608) (lf 1974385) (lf 11274616839)) (node (lf 99517145063587) (lf 118761551593620) (lf 25636585566) (lf 12080242740))) (node (node (node (lf 385055) (lf 136353804124246) (lf 385055) (lf 385055)) (lf 3288670225) (lf 9445746397716005126304) (lf 3359031)) (node (lf 47832447000599) (lf 104466222637210) (lf 1117024664621465768) (lf 3359079)) (node (lf 14966595743) (lf 7315529805) (lf 9445818464107209818288) (lf 14362402902)) (node (lf 88859811084653856798556166) (lf 123709622509721) (lf 3293443) (lf 117659958689846)))) (node (node (node (node (lf 1597573) (lf 1695939) (lf 1597573) (lf 1597573)) (lf 101716705222821) (lf 8389369947) (lf 3293455)) (node (lf 14027071633) (lf 3959840787) (lf 129757741613220) (lf 3375433)) (node (lf 84122774184073) (lf 1630403) (lf 7584194637) (lf 3506547)) (node (lf 123156108132504) (lf 5436448785) (lf 25233924200) (lf 13892780056))) (node (node (node (lf 13221798021) (lf 16913031292) (lf 13221798021) (lf 13221798021)) (lf 128654538793122) (lf 1135030266232520908) (lf 3391773)) (node (lf 3556941843) (lf 30239992635415) (lf 57731273498665) (lf 3473749)) (node (lf 6107389979) (lf 98531217821735768159698950) (lf 1957999) (lf 3473789)) (node (lf 6778298403) (lf 46734814781461) (lf 1711436586065690716) (lf 116559507521576))) (node (node (node (lf 2751602697) (lf 16913129596) (lf 2751602697) (lf 2751602697)) (lf 7449485359) (lf 53332689952801) (lf 3309867)) (node (lf 117110136283283) (lf 136901614280857) (lf 8121032745) (lf 3408225)) (node (lf 1279072873855746060) (lf 1695949) (lf 13577312605488510992432) (lf 12214255623)) (node (lf 125906229469349) (lf 52232641470487) (lf 141304224751841) (lf 123157382692916))) (node (node (node (lf 1433745) (lf 131956428636256) (lf 1433745) (lf 1433745)) (lf 3288670225) (lf 6778806307) (lf 3506487)) (node (lf 84023517438318590189256710) (lf 16912982202) (lf 8255299691) (lf 3506535)) (node (lf 2214846489) (lf 14027432133) (lf 1007699) (lf 15301927012)) (node (lf 100617059377319) (lf 136903762026649) (lf 3391749) (lf 131953610063926)))) (node (node (node (node (lf 1597587) (lf 14362894422) (lf 1597587) (lf 1597587)) (lf 8560118009301034123428) (lf 8389402717) (lf 3490065)) (node (lf 1543675923) (lf 169328347856916) (lf 56631493189671) (lf 3490121)) (node (lf 101715094446217) (lf 5167947781) (lf 132507057873125) (lf 3408249)) (node (lf 2617548835) (lf 6510223377) (lf 8389615723) (lf 125354526933016))) (node (node (node (lf 319495) (lf 14362992726) (lf 319495) (lf 319495)) (lf 7315267627) (lf 6510338135) (lf 3359007)) (node (lf 3556974613) (lf 170427993604118) (lf 8121032807) (lf 3408215)) (node (lf 119857371898002) (lf 5436399685) (lf 7584210991) (lf 3383707)) (node (lf 6778331173) (lf 12544200348022960848916) (lf 140754468831452) (lf 126455112319016))) (node (node (node (lf 92919001391241) (lf 126458065109076) (lf 92919001391241) (lf 92919001391241)) (lf 16040468655) (lf 1585320401457250336) (lf 3457325)) (node (lf 117110136283269) (lf 1116994424628641944) (lf 136905372803303) (lf 3539297)) (node (lf 6375612447) (lf 1794255) (lf 132507192107185) (lf 1105987)) (node (lf 1368103) (lf 1540278906820018198) (lf 141304157634784) (lf 136351522422836))) (node (node (node (lf 1695903) (lf 131956697071716) (lf 1695903) (lf 1695903)) (lf 132503030849705) (lf 1876069) (lf 3440955)) (node (lf 118207768879251) (lf 105015575691422) (lf 16040943787) (lf 3285391)) (node (lf 2214797329) (lf 1695823) (lf 679987) (lf 16107233392)) (node (lf 1384489) (lf 6376087579) (lf 3482023) (lf 13087752250)))) (node (node (node (node (lf 4630618117) (lf 15302418532) (lf 4630618117) (lf 4630618117)) (lf 8560118009301034107016) (lf 8389369933) (lf 3277079)) (node (lf 10134659219) (lf 103916265447573) (lf 13208337187768711561254) (lf 3293515)) (node (lf 7969822190145161576596) (lf 55531042086981) (lf 132507057823949) (lf 3506553)) (node (lf 11208532131) (lf 132506252353741) (lf 1007707) (lf 138548666662936))) (node (node (node (lf 1368199) (lf 15302516836) (lf 1368199) (lf 1368199)) (lf 7315267621) (lf 52232909938719) (lf 3260711)) (node (lf 46732801155093) (lf 101717107974313) (lf 7584161893) (lf 3539287)) (node (lf 6241345557) (lf 5436383241) (lf 132507192090855) (lf 3506559)) (node (lf 3557072901) (lf 119311307415701) (lf 1153060608667254972) (lf 100067638165556))) (node (node (node (lf 5167521805) (lf 123159664394326) (lf 5167521805) (lf 5167521805)) (lf 401455) (lf 141302345474209) (lf 3424565)) (node (lf 30238247673875) (lf 1414197357163462682) (lf 132506789388457) (lf 3424613)) (node (lf 10551960966121102983190) (lf 1925339) (lf 132507057660081) (lf 1695879)) (node (lf 56628540153895) (lf 123709622509781) (lf 3187075) (lf 13087719478))) (node (node (node (lf 3288473609) (lf 136354877866086) (lf 3288473609) (lf 3288473609)) (lf 3691421747) (lf 13134568224772871192612) (lf 3408193)) (node (lf 1253401) (lf 21475229728) (lf 7584194667) (lf 3408241)) (node (lf 6509830161) (lf 909391) (lf 2039991) (lf 16912539772)) (node (lf 89464347790445215167578120) (lf 14832853147) (lf 3383707) (lf 117660227125306))))) (node (node (node (node (node (lf 1106053) (lf 136351925076026) (lf 1106053) (lf 1106053)) (lf 101716705222823) (lf 6510321755) (lf 3211535)) (node (lf 10805715081) (lf 3691405347) (lf 129757943210180) (lf 3547567)) (node (lf 1261021641035644936) (lf 680003) (lf 7584194661) (lf 3359091)) (node (lf 123705863954585) (lf 1712209) (lf 25233924200) (lf 10201096216))) (node (node (node (lf 13221568645) (lf 16643981379) (lf 13221568645) (lf 13221568645)) (lf 10994736881380318601250) (lf 139103322218709) (lf 3490073)) (node (lf 1677893651) (lf 103366241058964) (lf 62129454243941) (lf 3375445)) (node (lf 2080595987) (lf 954875284410613892) (lf 1135039063399416012) (lf 3391869)) (node (lf 2751766563) (lf 6107619411) (lf 1711436586065690716) (lf 13087604776))) (node (node (node (lf 1677795333) (lf 16643981391) (lf 1677795333) (lf 1677795333)) (lf 1351139265060569100) (lf 1843297) (lf 3424553)) (node (lf 83418980840614172431630340) (lf 136901614297241) (lf 8121098345) (lf 3318163)) (node (lf 1279072873855795220) (lf 876621) (lf 62129856946257) (lf 11275395112)) (node (lf 125905424130211) (lf 120960574849172) (lf 25636487262) (lf 13893009460))) (node (node (node (lf 9961593105864873607174) (lf 138552827412566) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7583703081) (lf 9445746396616225063072) (lf 3408183)) (node (lf 47832446984211) (lf 103366643761306) (lf 1925227) (lf 3408231)) (node (lf 10671579287) (lf 6241755205) (lf 9445818464106941382832) (lf 15033171975)) (node (lf 88859811120685952352403462) (lf 136903762043033) (lf 3318163) (lf 123157516910646)))) (node (node (node (node (lf 1204359) (lf 14227767363) (lf 1204359) (lf 1204359)) (lf 101716168319113) (lf 68725987057749) (lf 3326223)) (node (lf 14027202705) (lf 1482805) (lf 1892455) (lf 3408201)) (node (lf 119307280507029) (lf 1613893) (lf 8389501029) (lf 3539315)) (node (lf 123156108132496) (lf 62128917192781) (lf 25233924200) (lf 116558433779736))) (node (node (node (lf 1105927) (lf 14227767375) (lf 1105927) (lf 1105927)) (lf 128655344124075) (lf 1826911) (lf 3440925)) (node (lf 5704425491) (lf 170427993702438) (lf 66528037642343) (lf 3490133)) (node (lf 10404369013426501148690) (lf 963883583311200390) (lf 7584211051) (lf 3506557)) (node (lf 55528894275619) (lf 1531274456545771588) (lf 208915598770268) (lf 117659019165736))) (node (node (node (lf 2751668233) (lf 117661971955796) (lf 2751668233) (lf 2751668233)) (lf 7449468967) (lf 1585320401457348688) (lf 3375405)) (node (lf 99516071190661) (lf 136901614182553) (lf 132506789404901) (lf 3440993)) (node (lf 1302559) (lf 1679555) (lf 13577312605488510795824) (lf 12214919222)) (node (lf 125905424130181) (lf 52232641372183) (lf 141304224686305) (lf 125356405981236))) (node (node (node (lf 1695889) (lf 136354475212896) (lf 1695889) (lf 1695889)) (lf 7583703081) (lf 7181492323) (lf 3522871)) (node (lf 84023517546408279781031942) (lf 105015911309487) (lf 7449960491) (lf 3539303)) (node (lf 270367) (lf 14832738501) (lf 1007667) (lf 15435874311)) (node (lf 127005875314855) (lf 136904298930329) (lf 3416479) (lf 136351656640566)))) (node (node (node (node (lf 1597603) (lf 15033172035) (lf 1597603) (lf 1597603)) (lf 8560081976655523119240) (lf 68725718556749) (lf 3326229)) (node (lf 1812111379) (lf 1387137825643986964) (lf 61029808136231) (lf 3162443)) (node (lf 119307280490633) (lf 6778691653) (lf 139104396091627) (lf 3424633)) (node (lf 2886000675) (lf 7583965201) (lf 8389615707) (lf 126454038577176))) (node (node (node (lf 581639) (lf 15033172047) (lf 581639) (lf 581639)) (lf 2885984269) (lf 53332690001951) (lf 3522847)) (node (lf 5704458261) (lf 12819308727) (lf 66527500754985) (lf 3424599)) (node (lf 119859250970779) (lf 4765294601) (lf 7449960551) (lf 3408255)) (node (lf 29139809902597) (lf 1531274456545656852) (lf 140754468831420) (lf 131952670539816))) (node (node (node (lf 684626317392527492) (lf 131955623329876) (lf 684626317392527492) (lf 684626317392527492)) (lf 11745452199) (lf 1585320401323032608) (lf 3522861)) (node (lf 810731505810817156) (lf 1531963) (lf 132506789404841) (lf 3195235)) (node (lf 2080595991) (lf 1925327) (lf 141303419347177) (lf 1597575)) (node (lf 30239321546787) (lf 1540282755446259734) (lf 141304157569248) (lf 138550545711156))) (node (node (node (lf 1695919) (lf 136354743648356) (lf 1695919) (lf 1695919)) (lf 132503030800529) (lf 13134568226422340206660) (lf 3522875)) (node (lf 100615985504407) (lf 21475229728) (lf 130857723322538) (lf 3309935)) (node (lf 270361) (lf 663631) (lf 1666398938913718322) (lf 16643981319)) (node (lf 26940786663461) (lf 8255135771) (lf 3514795) (lf 12482895930)))) (node (node (node (node (lf 2483200005) (lf 15435874371) (lf 2483200005) (lf 2483200005)) (lf 1400875) (lf 123709890978005) (lf 3293463)) (node (lf 10403094675) (lf 103915996881045) (lf 13208364209916567142438) (lf 3342667)) (node (lf 7969822186296669536392) (lf 46734412128261) (lf 139104396091597) (lf 3539321)) (node (lf 11476967587) (lf 1080978823360118928) (lf 1007675) (lf 98967321215016))) (node (node (node (lf 1630343) (lf 15435874383) (lf 1630343) (lf 1630343)) (lf 7315267597) (lf 6376054815) (lf 3309863)) (node (lf 3556941829) (lf 101717107974297) (lf 62129454227497) (lf 3359067)) (node (lf 2214764557) (lf 7047094281) (lf 132507192090799) (lf 3539327)) (node (lf 6778429477) (lf 121510330671253) (lf 8255299679) (lf 102266661453876))) (node (node (node (lf 106501) (lf 125358687682646) (lf 106501) (lf 106501)) (lf 3288719401) (lf 9445746397716005191888) (lf 3473717)) (node (lf 47830433718291) (lf 1414197357163397146) (lf 136904835899561) (lf 3457381)) (node (lf 10805829787) (lf 1053962173398220994) (lf 9445818464107210014928) (lf 14227767303)) (node (lf 56628540137507) (lf 136903762043093) (lf 3195139) (lf 12214460470))) (node (node (node (lf 5435957257) (lf 138553901154406) (lf 5435957257) (lf 5435957257)) (lf 3959857203) (lf 13134568226422339960868) (lf 3440961)) (node (lf 13745439023113) (lf 21475229728) (lf 68726792478821) (lf 3441009)) (node (lf 794657) (lf 1712335) (lf 1892567) (lf 92369177608216)) (node (lf 10920940892388331929608) (lf 122060556427418) (lf 3178761) (lf 123157785346106))))) (node (node (node (node (node (lf 1204357) (lf 138550948364346) (lf 1204357) (lf 1204357)) (lf 97318121824393) (lf 68725718605909) (lf 3244303)) (node (lf 11879456905) (lf 3691405331) (lf 129757943210148) (lf 3227975)) (node (lf 1261025489527685128) (lf 811075) (lf 68727060930637) (lf 3391859)) (node (lf 123705863905425) (lf 6510223437) (lf 25233924200) (lf 13087473688))) (node (node (node (lf 11074183301) (lf 16644595832) (lf 11074183301) (lf 11074183301)) (lf 102816082649251) (lf 139103322218701) (lf 3522841)) (node (lf 29138736029715) (lf 846777897163456660) (lf 66527500755045) (lf 3391829)) (node (lf 3959676955) (lf 1026932878448541828) (lf 1135037413930598604) (lf 3416479)) (node (lf 29139809902627) (lf 5839151123) (lf 208915598884972) (lf 11274936360))) (node (node (node (lf 2751537157) (lf 16644694136) (lf 2751537157) (lf 2751537157)) (lf 1433647) (lf 53332690051153) (lf 3457321)) (node (lf 99516071190675) (lf 101716973658265) (lf 66528037642281) (lf 3342687)) (node (lf 1279072873855795212) (lf 876635) (lf 62129856946225) (lf 12080021511)) (node (lf 125906229436579) (lf 990910679573102740) (lf 210014909087838) (lf 116560312827956))) (node (node (node (lf 1187975) (lf 125359358771296) (lf 1187975) (lf 1187975)) (lf 401425) (lf 6913040483) (lf 3424567)) (node (lf 47832447049751) (lf 139100906021045) (lf 7449976939) (lf 3424615)) (node (lf 12819095707) (lf 7315628109) (lf 9445818463007429755056) (lf 15033491552)) (node (lf 100616656707747) (lf 136904298930389) (lf 3326211) (lf 125356540198966)))) (node (node (node (node (lf 1335431) (lf 14228676692) (lf 1335431) (lf 1335431)) (lf 128105521160357) (lf 6510321749) (lf 3440913)) (node (lf 7674638256168252833928) (lf 1387137825643986964) (lf 61029942616103) (lf 3424585)) (node (lf 119307280507017) (lf 5704884293) (lf 7315693645) (lf 3252619)) (node (lf 123156108083344) (lf 53331750395921) (lf 1153058409375531192) (lf 117657945423896))) (node (node (node (lf 73735) (lf 14228774996) (lf 73735) (lf 73735)) (lf 3288686629) (lf 53332690034775) (lf 3490077)) (node (lf 46732801122323) (lf 170427993702422) (lf 7584161895) (lf 3539285)) (node (lf 102815008776339) (lf 1035941177349128326) (lf 7584211047) (lf 3539325)) (node (lf 3557105701) (lf 1531274456545771540) (lf 141304224653501) (lf 123156577386536))) (node (node (node (lf 79790579942186610048679940) (lf 123159530176596) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879702699) (lf 1585320401457348640) (lf 3391789)) (node (lf 117108257235077) (lf 833265998702641304) (lf 136904835916005) (lf 3490145)) (node (lf 2214846491) (lf 1794253) (lf 13577312605488242360368) (lf 12482723847)) (node (lf 125906229436549) (lf 1540282755446358086) (lf 141303956250849) (lf 126455917625396))) (node (node (node (lf 1302663) (lf 138553498501216) (lf 1302663) (lf 1302663)) (lf 62125695639569) (lf 6913024035) (lf 3359035)) (node (lf 87421443301523) (lf 105015911309471) (lf 16040960235) (lf 3211631)) (node (lf 2214846489) (lf 15906480325) (lf 811091) (lf 15436144742)) (node (lf 6715398561535624495238) (lf 1117015867454570708) (lf 3424517) (lf 138550679928886)))) (node (node (node (node (lf 873787397950718084) (lf 15033983072) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118005452542083208) (lf 6241820749) (lf 3211543)) (node (lf 3422724115) (lf 1387137825643986964) (lf 13208364209916567371846) (lf 3195211)) (node (lf 6789122479188201341064) (lf 5704818693) (lf 139104127639781) (lf 3449251)) (node (lf 3422871587) (lf 62128917192721) (lf 8389615675) (lf 131951596797976))) (node (node (node (lf 1122439) (lf 15034081376) (lf 1122439) (lf 1122439)) (lf 7315218469) (lf 6510338079) (lf 3211559)) (node (lf 29138736029701) (lf 105015642742935) (lf 7047274537) (lf 3473751)) (node (lf 2214813717) (lf 5436399625) (lf 7449927727) (lf 3441023)) (node (lf 55528894308389) (lf 121510599237829) (lf 140754468700348) (lf 136350717116456))) (node (node (node (lf 756683911430455428) (lf 136353669906516) (lf 756683911430455428) (lf 756683911430455428)) (lf 12819226795) (lf 141302345474257) (lf 3375413)) (node (lf 954846693886673028) (lf 1414162721943142426) (lf 136904835915945) (lf 3375461)) (node (lf 6375596059) (lf 1794243) (lf 132507057856689) (lf 1695751)) (node (lf 30239724216359) (lf 12617996332616565440534) (lf 141303889133792) (lf 102266795671606))) (node (node (node (lf 927837191354318982) (lf 138553766936676) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318457376912) (lf 13134568226422340206628) (lf 3350935)) (node (lf 118209782161559) (lf 2621488) (lf 1941613) (lf 3342703)) (node (lf 6509830169) (lf 647239) (lf 2040039) (lf 16644104312)) (node (lf 10920688686960707141640) (lf 104576584825608357357961242) (lf 3522821) (lf 13893058618)))) (node (node (node (node (lf 4630814725) (lf 15436636262) (lf 4630814725) (lf 4630814725)) (lf 3959808043) (lf 139103322218715) (lf 3375385)) (node (lf 10403111059) (lf 103366442524836) (lf 13208364209366475784230) (lf 3457357)) (node (lf 7969822190145161576584) (lf 55531042021381) (lf 139104127590605) (lf 3187075)) (node (lf 11476983971) (lf 5839167571) (lf 8255266875) (lf 100066832859176))) (node (node (node (lf 1122313) (lf 15436734566) (lf 1122313) (lf 1122313)) (lf 1351106279309082636) (lf 105784551419033653416149022) (lf 3326247)) (node (lf 5704425477) (lf 136901614297269) (lf 8121032805) (lf 3211615)) (node (lf 6241394709) (lf 1477237857751449668) (lf 1080995317913600174) (lf 10200743943)) (node (lf 6778298373) (lf 120960776315076) (lf 210014909087838) (lf 12080144436))) (node (node (node (lf 630797) (lf 126458199326806) (lf 630797) (lf 630797)) (lf 7583703087) (lf 8302034753247350751392) (lf 3506485)) (node (lf 30238650343447) (lf 105016045559979) (lf 136905372803241) (lf 3506533)) (node (lf 10805829783) (lf 5436448837) (lf 9445818464107210014896) (lf 14228185172)) (node (lf 56628540203047) (lf 119311441764505) (lf 3227907) (lf 13893025846))) (node (node (node (lf 3288604689) (lf 136355548954736) (lf 3288604689) (lf 3288604689)) (lf 3557187619) (lf 130307766132933) (lf 3473729)) (node (lf 18143619768329) (lf 21475229728) (lf 7315742821) (lf 3457393)) (node (lf 2214797329) (lf 1695943) (lf 1892535) (lf 98966247473176)) (node (lf 10920940892388331913224) (lf 1810525) (lf 3211529) (lf 125356808634426))))))
set_option maxRecDepth 524288 in
private def p2478469 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeb250ac39f07a5284e286850910e5284632d8292940f162444d8a06941f1644506c7250b51196e32d818b831616a2505c1cd090d282613e8296940f25bc44b442f874a10bc1e74a058b22170a2ecc71f0bb2000a501c7150e2e1bf2300c70f0c0124ee49d83ac94030cfc1e786b10d151ad622785f18be21ad24ffc51d0b6527f616482a69247248c08349fb852627e646e83ae9273137c49c49f78b121c4c39386a70182279444b469d8d3a0d224d9c9b3020d27d623384ab1346190c23b48e38212238c14949f389ee16e24f8c27b0561226621083fc8e4b1c9444c858889e713cc2b049ef916e16222d5c56d0ae216ac4f6c62708ed11be1cf83150762252c23a446d88da11bc45249eb85060bd445d895293d309ec14849e781be036c2f04935862a24d24f2c573075d25c64b883ae92a7038c15746dd8652126a313c9530db9188e38b86228bf317e431346058c0a01924f1c8e30211278619489df88ce125a4cec99d0b1527761e2830d0681191e33e8667135517ce2f9864693b705f44aa46458e2e19124ecc4cd090d275e489845493ab0a0c0ed89ab0cc607f24e9c1ff11670bf4459864493a30e4422a413582ce04d234cc6990691238647086a68c87250c321493588ce11d2382c467073e0ec449a86a50e661c124e7c315097611f24e6c1d303f1272e0c081029393103c4e149c788f215bc1d849c5862a25024e1c315076905de0bb89c1809a04224dfc4d1090d26f605d83b0937712cc2c54897912e16224dcc8970b1926de0d881fe8c4b1b4431249b5820626ce17a89b19166188a4d7c4d1131d26b64c981cd042e121c244836f004a0c9246bc18511ad26ae0ed82ac912f225c14949a98b4e230c17b49a7806200cc15849a588ee15a42d349a38956076c0fc49018ada24024d0c27b1179267e48a85a6933b225c148499b88420f124ccc42507ce0f1a4cbc0bb05311ac639986b087f702741fd8132932b13740e68216932707341918488932305a417c498f838a121a398c7310e66195a4c6c27300ed1a5628984848bb7176c34a8348931714bc21985c4931309f4148498788ce11da4c2c2af055a03940ef81dd0bc1260e39085dc831f16442d3418b8e2e1ca203dc18b00d2063a03cc07b00f20bf24c0c4e709d211d24bfc39f07a101f61a0807d067d25f605d82930ae60ec24bdc59d05b125e62b685c292ef15a42b68479115e0a424bac4cb0b1925ce42a85cd109d25c639486a98e2e1aa24b7c56d0b5118be34b83488beb17d4317496d83960a8a2f6c5ed0d4e0ec2468c8d10b1125ae21985c292d307ac17682b892cf23dc3914331807a0cc2315c7270c55259649e829892c71464243496189ee257e1ff85b2831311742328163031125761b7836d0b65256e32c8298921b0fb44994659921a19624acc6dd0b0e17cc38c49578b2214342d349558d060bfa2cbc5970b510cc62bb85790661251e12289470b4d254e380872a92a3079c108494f88ce129c23c494d915e11e24a5c6dd0e021aaa4a4c1e7057118c62fc8630928f1cac329c7010ca51b6644c86d8928b1bec4a1c7270db118760e1829e8bcb179430e45f18be21b324a0c39f0761234645a82fc8d071a0c46885868c9f1c9c32746518ca2196a49fc0c70541194638b8650921f243c353428f85ea0a3c49ec8950cf524ee4538712927317242c74937894e161a407c80f002d24d61cf85749267172c2c74931895a161a497c75f105e01da3f9c6510db71c5c36d47518fe61d4400b490d8bda2432496c2cb058e1eda31dc6f30c75240648082f692570b2426e858e925323dc3644663917219022fdc6630bf6249e33c890a924b040c491c6630e66187a490c0650692181448fc7210d2d23d647a8662923b22a417f491b85f222ec157491987ce245e21283c0922b230c17f48bd917a0bda489c6810d9f1b443674911889e1c94487c7270d95243633d82fe921705d417c490991821bea483c8f70df1241606582a0920723d439849018b82239647287308dcf1c5c373466d8bf219b247fc26905f523f626e848691f7103c47cc17d089d23de399873091eb17ec33c82f891e71b9c38b873682cb1c5c38a40f98dc61c4204fc165013e03e2478c52f0a9523be219844e91db05d417f48eb8e6e199e38b866691d31cdc473c7170d69239639986788cc317e433048e38cb22386393862091bf15d42d487050e661c8a46ec6ad0cbd236e06483c091b310642d448d7830e01da344c7050ae9183634485e980ca17a430648d5835e0a42469c1bd052123462fc871c919f06dc14848cd83020be2465c8a10e511ab62fa86ac919309f414948c791860be2462c2f90b52230e33d88c18e4e1c92371c7330dc522fe13081db05ea22f615688bb8cf222e63998662916f0be445ac71511671c5c33e48b18296051402e8129024e178600180650bba1c8430245df800617842ef48af8cba22b638086dc915709ec14948a98bf21a0a453c7270d4d229600183490bbe1c3c34c48a3884a16ca450c5f10cb5227e2d3889d8b0e226e39288998e4e1c4a44bc713112b1c9c32c48938ffe1fe418a83ac86b30d6400b489183b61264447c571055914c60ef8531093110d6073843507a215cc157488d871a104422a488b880a10bc2274889911221c42568872911312e42538878910f21fc442c26905ed) (q (ReplayFast.packedGroup 6 0x241e483854a902705d44094a858a2e16e252ac21d04850b5e16b8a55150715ec3f045e38016178a476c1b304c207fc2f9867f11d92a06018802f020929fe49e82f894fb06bc4ad4a5585ae295253dc2ff14f319e447b8a6894ef119c255847694bf013413081b314bd29564058a5494eb1b8423c4a7384da0bda362c7c50d8929c60d9847694df1f7c00a800b00261b42536c8a9103529ae358861e928b25142a54a698b3a25aa533c1b310b9133e267848694cb16745264a638a5e16742e088e51035298615f829e94bf07fc2f9867f103529764b587e294b716fc47483ce94b3167452bc2f711ca293252ac57b0f0123c62338505036611dc4a186fb11e1294e1c983871489275e4eb82fa94a314b43174a4f881e05f422a4a4d8a5e1702525c68f0df929260ed8a4788ce126a386c00b0e19205e0058816948b10c421b89209487013426481fe84c7098c02c82449483004c35c4a3f87460eba362c0150026002c3624a3d912a19ec17b4a3b912a19ec40d49e7903619ec4e7c89511a922fe05d8292905714144e7482789da208e03286f50a71207e1c689209037098417b42d785520b5a3a8c28314721dbc156470d802a004c3a845e3802a1c320d8c0bf00ba0c5c02381b10bc51dbe0eb876e902f005400986d48edf07544d6460d86ee183419542d78ede0b5c3cf880b0f01204e05a89c0901f09a42a847c18aee15e442f459f8912121c1fac36f06490b5e3e087a10f4e1d0c3d1877d0506242c05a81750cf219ec33e866f114e188c0818109008a012416b822112f50b5e06d80b50506179c4d6821f05ae0b641fa856b0b3e0ebc20b869c8f83202c3e08798901702d40ba82f90cfa1f6e31189c08f831e0c130828305ee19e445c89ab0ef715dc3ca476f8ff21e343d5885910ae1f843b7882d101a242c0ba82610cf219f434089eb1172188c322884d0ee60f84427804d02ee041c05887a50ef626b23d2c0590726180a3c3c1b303fd1dbe3d5878d121605d413086790cfa1a0445c86230c8a1dcc026876f0ef707540d281f68edf20b4406804d0212041c3b780b113591dce14181d705591dbe02c8603070a0e541c9884f12e611923b5c7a70f461782089c2150226084a3b1c815106a1d942f0475f84be13e4490475b8b221c4438e871311ee22a44608a0505f20bdc2d4815307e210fc03f85e90d8d03be06480f101de045c4b4805300ed1d5613d871f05261cce44a86648e4f0f642be832e8e4309fc14085de8e1f1c3c17140ef81de04bc050471f84f60aba38bc27b05591c3e09883568e1b004c383470b86120f12384c283117d0c2e1bf830a802f1dcc00b47018ece1c0237fc77b0dfd1ba63a086e88dab1ddc36a46d18e9a1b42362c7490d891c1e3af880e8d871d8c36146bd8ede1af235cc76b0d711a7e3a2869e86bb1d6c1ae432d86fe0cb2197c37f065d19de3ad867686570ddc181832a86bb1d541ae4015802a0d72005c00b06b9004e009835c802f208c00b4701902e005a37fc82b002d1ba63c380168dab209c00b46d18fb6005a362c7c1002d1b0e40980168d7b207c00b46b99036005a34fc7a5002d19de405801686af0d5c00b434d869a005a184c309002d179e33b85e68c7f19dc31f46158cee18521a4c6c506910196362806480071b1400146878d8a1b0a31cc70f0c71186638786188d0b1c3c34344718e4211c2317c7210c5d177639085dc8bef1c7c2fb415b8d0a056a010c6850041192634286488cab1a1432a46118e2e18422f5c7170bd51a3e38b868e8c1f1c9c30745e38e4e178a338c7270ce1180e36886028d371b4435c46938da21a4a1b4c70106d1181e38086068d231c0437f46358e021ba2319c7010d210fde39983f68c171ccc30545758e1615d2309c70d0ae9184638485748c1f1c1c2ba44718daa11c21fbc6bd07ed0da634f836886931a6c1a4415b8c6a056a305c63302b5020e30780828c0f184404146038c26020a032c60b00c917de30180648bdf181c03240218bee00822f5c5ef0041178e2f580208007178c00145e78bce000a4d6c03113cd1a5e00589ac88db0dec34b4331860e11b2185c30b0661261e253898694730a0c15741e5806607920f0c03303c103a601880e883c700cc0f14471860e11c229cc37b0a7110fe1bc843e809f00bc027432b806a0caa1ccc375073103b601880ec81d700c4075432586120c9202bc03700ad015601b8054873b0df41ce41ef807607ba0f8c03b03e1110e1c08442864f0c24193453f870614fa196c30b065915061c18540865f0c2c197409f8072027a51bc52f08ce1262304c60900c9260e00189830c2d284620c8a10923f0d2448f86be8bbb17740014a358ce21c9c39a46758d0a19d2337c7330cdd1bbe2c887250b490a562b882948d131ccc3444697869214e434b87210ddd1c5647b871083171c542c8818a93cb27941494a3391960a624b8c9710b5128c607b83d8945f12fc2c54a2d887a10e449043ab87560eb2515c1d304310cce2268333079d28a629788009423030450846f38b2216a2304c6f30c11289e1e6849a944b09ec4d54a238ffa10cc3fd4a21898206dc4ce493b873e24ec2c44a1f807e04721d5c56f075611e232dc5910cb528760de81af0f61286e26584b30f6528663588710942f0e0c1be85648d4f1c5438987170e4e1ca435385a90ad6) (ReplayFast.packedGroup 6 0xb143c18b578af21fec3fe857b14461f5c5aac0e316112d4e13089d296a31364242836b0a83159c2ae82530a812cc613082fe94ef06dc53b4b09919a19e435888f714530f44449c56b12d50b165a68a29100611fc44987f907d60b1449c857b16110b1623f82cd058a2c263d08b310fad224e51488030752224c3ff8a0189b21464242848712ba25de015832492c3195c45c89aa91270c54254847308fe1ff41d4874f0fe21fd42bc8a230ff60ca41cf8a01079e0e1c35989771286224c4b08934945309a423f87fd072215dc40084af1452153c5848702945315dc5144b4f927a0a4a5a3c5050a95233e13d88ce966b068c151491d923a1b4a499c8a7075d1bae0be87fc8b7f125c37586e70d361cdc1e7856b0b7d11fe2e5847f0af21fec49987f907ce10942c7857b0aee16dc48c87d71002028c14d87bd0eaa09ec07182930f06195c16688b913561e82499cb4d0b9615e43fd893309ee2d1c3ff8519100609a42578b34968f12a45a34b4981761d525a2c26113e92cd62978b4505ed11fe49984f70b96128c2bc87fb08fe1fe45a48b350ffe15dc4008b4788ce0e7c5a3831507fe11d44a5c94b07592d265a48b4d8aee20025a4c9330b6211fc3fc85cb0af21fec25184f706522d1c3ff851909ba200c3d082690af62d243eb4b4786520e7c233831508de11d436b86df0d621a4c1e983cf067e0d04216838501fa11741f6878288ff24cc1f38425077e246423f836f1629234e370866111a524ce2e5893311461fe2499cb4712652b5e13d8a3d052125de35588ad0c661a9437186b108ce0ca423a83cf092e01f42738537145924ce2e585790ff60e7c49984a30ffe1fdc3a787f10fea15dc2d9880107fe109c20f846715ae1c3435286ab09ca0c5419486b10dc618cc4568475079e125c19f807d087210f429b8363124124ce1d487ff0b9615e43fd839f12ee257c49948e191c2040a4bbc5790ff60e7c18a8b4d0f060b3416582c50f421ef43eb84c3036e15dc4bb827b10020a4423386890cad2d3618a80b502ea250435785f91026040c3d080e305861f5a56bc39f0752224a499c5790ff624cc2bd857707da1f5c40087831126038c1948ad70d492d2e2bc87fa968f172c59a8b4b0ff22d1c3d084dd090e072c1744b4b8b96228a5a3c3a91696200c26c8487090a00ac2e58b46969709b42bb8801096215e42bd87fb0fae0ca45a4c52f12022c6a323c26d0c8e0bda5a3c95d06492d164cf854a96870ca452d4a6b87a229ac08145318a6226b2591c39116452cc62bc8b30968314642da4b3f8d361baa59ec2c912d92cd62db85b5083e2cd259dc4250b9616da521c26d14852ce64cf82fe966f0b2449c4b358fee145c28f870c96670364216872696631fec5118b2f86522c0a596c4db12c52cae3088728965305c417c4b2791ba0a4a592c0a302d20482591c2fb0aa2267e348867e84ab09a4284899e833f09540cf498d81821d520cfc19f045509d613a898c964301142f04545862a119c194846f12821a9435586e30c66125c2a2833e963f19e433e867f0dc6188c348849702120cdc2a7497d912a229c4be4b1d81c6040a58dc1db1356127458cc6350cd12c5e1df83c1162b00a419340b188460e6c2324043808602c40844b138ada1702588c3a5074e2292114c22903412c3e34c843b0bdd2c3614282870bb927d60d989f4960712dc58685710ade26ac58183ce961b076c24d86ed0dd619b434d89ab161715cc1e74915922a16b2484c18f1212152a584c8a905ed2c1e583850d115a1cac2d345bf886616fa465c5a711960a42583c50d14e12c1623a856f07592bf657e85a896071a6c3354b0189d21a220b5c12702d6051257fc8c10b510fde09583f68e2b1c542c44afd8e521aa41d64adf906a2b7a57dc3a307612be638a85c2829f053c17c4af7870a119257ac28b0746183a0a7c14f05b52bce125846c95e314d424b4aef8506037c1574aed8ade126a235c69908d6177a575c419141d2ba620c87f895cf097417b4ae58e262b8e46088d895c314042d34adf8eca20544904add934e1d2a552c5090b4d2a065408aa512412b6e41c88190ed2248256cc8b505ed2b5e35883d2936f2b542ef8043136d2b560d281d503f12b4e0bf85ee95a307fc0c981fc959f07940fe4acd9096005400580130dfd2b2e0c088b68bc720bc2f142d785ae2b262658ab4958f14642d94a4194822b1628c851f108600540058013002d2906439883b0a3a00540058a4095871f4428c87cc958306044aa4abf82ea255255ec17b08a92aee0d181f8871b15441c683970c092ae60be82f8956f131c55ac587156729b438e401983f200640fe4ab1806200bc0834aaf86c20d7c1da4aad898e09b44aa4aab86ea0de42294365875e0d941d84aa98bba18da553c401087d2a96182830107612a8e2c48aa18e3a2a7e454890a953b05bc0ac810288030e841f883ae87ef0e84200843107ed260e4c180ec953716740ac85c282a7054c2e14a9986f60de42df4a97860a0c1c3444a518b3a10dc2e1438d8aa2152c1c68a50952b167429985c095270c7c2ee42d785ae1e843db857b0f3e0a0c3be890b0cf222e44a98a918af21eb2544c7a915112a3e27b85b2951b08ec23c4a8b94ca1cf445488fe9513002c00a80130d3d2a1e4818a6885af0b5c3cc880b10ad0ff6091842d07f9))) (q (ReplayFast.packedGroup 6 0x28c14a8478900f226c0c747f592de0a4236cc6d908ed1fc620789f682bf04840af811c8f7b0f041df80a3061a253414c474f8496092424c43d18ae22882199c1ad03821c842ee82c581560a4a10cc4cd090904060db847c81ff12d42c340b98ada254a03ccbbf058a201c2c88b4d0f42040403c84d709be137440088030ffe17544b08bb880f303fc08082c5100e164405c83330e9e1fc43fa82190cf21c8c17b88cd00f20be42d487fd178205bc1b384070b9e2e5440142198af61f5c07f80b9007e2d343d088b90432096417b867b112a2d2c0e9821703460f444f487bc87a32d343d082c507a2201a5a5c57b0fae0ccc15980e3169508662bd87d7017200fc5a687a1058a201c10d821903a61c5c3de83d183960f4207fc57b0fae0b144038591017200fc5a687a10666169c39188b916ae096410c81d316f603fc1594b57858a201c4d4c591135104062bd87d7058a201c2c880b9007e2d343d08333020222e447b85c117562d5c5bd85a701fe1cbc15988a903a60bdc12c821896af0b1440384f707a22d343d082c5100e164408088f70b822eac2c783330aee20045ab8a4d090a121c1f3880300560f86192835116a104062bd87d7017200fc5a687a1066619e4352872305ee233417c8b8304b22f0407f81010b1e086c1f08b490f7a0c540e587fe97070b144038591169a1e845c185a695c3164c5704bc78d32064c2ef40b9969615ec3eb833301c602e45e2c17513652f0e2528b8e97730b1440385cf1006140c0c743d18a1a1ffa05ccb4b17720ccc2bd87d701c60f443a787f10fea15dc4008ba90d7622a42fc866d05f2041415782b302fe02a405c8285049217825dccbb917831fe43fe8bbf058a201c2c883e7169a1e845e088f70b822eac2c785cf04d2200a5e0c92706652efe2bd87d7169a1e8419982c90f7a2d2c5dec0e301661d525ddc06b00a92ee65a58333030215ec3eb8bb781c626c23afc2710a0e1d7a1e8cb4b0af61f5c5db85730666037c5dc81070c3e1ac421e83d0977305bc1994bb78af61f5c19989530cce1cdc1628807087a28125dac1d703aa17825d0c293174216a25d9c30d077d2c66071832917620f4c2b9856f05622c6424d4bb18d761adc3368635056215c424d4b5992d61cf439d866d0d362d625a6c26116992ebe0c0896b020e17e439e4bad8ae60f4a5c8c5c31252113a5a6cb91096e2d325d4c0e3065228525c8c333009a15ec3eb85790ff6038c5c881db16992e9606c8726920f241c2e04b9183fa198c1594b8f949a14bc48349cf83b609ec38b89cf0cc907d613d88a90cc219b40fa82f6960723dc5264a238b4e25864b38a4c86671e0c4b087a114460cca375c595085e2e942d44333859a0b14403859106661bac0c7872311ee28142e08bab0b1e15dc2bc8b9110011bae19982c5100e0be458185091006173c3754b83858a2e0c4034b03859a0b144038b030b1e1ffc26f850310052e0e26f84dd1706200a199c2c50666201a511c78312c21e8433c88f7059a0b144038591140a17045d48bab0b1e15dc2bc8801144614bc5c74bab89ae137c400852f10052ea61f283ed14452c0e16682c5100e13742c7833387ca0cca574c5950b51100e2d485a706ce100c34c41f5855a07d4148496195d21e0c16587bd0aee20040d7896095ff1b9445383ac86670fb41f583330ff1258616587bd0af61f5c13d896105212ba63c18b4b169a2ba419484b70af61f5c0ed82c5100e164458183ed17521ffc233849b15fe1b925d4c57b0fae191c4018ba78b9e13642c74ae9858a201c5d38ae8971314bc5c44ba7858a201c1f584b70af61f5c2c88b030c8e200c2e7858f09b21ffc2338b068c8f191c297826d12012c0e19483c914462c0a5d2c8c10d651aae31a86aa974702cc0ba89e393c60a625d0c0a307fe0f025cfc299052202dc39049f9817627e439787290cc21aa44f249f9817625bc2d488bf0ad627e25cec4fd0d310f86162880712820ed43fd840d07c21ff25cdc3ff0de52e6633081bd132d2e5e051829896870e9421c852f16852e5612f875f1242164c2d34b938a6614b44904911922216a24d8c2f91362041a011c023004e085a5c8ca4d14462e3e2e78802971b23dc5024b8b89fa063a499c9330d952e1628485ac9497012c1ca8b851496153a0ecc52f03b22e26526849d91e612725c3c09301d12e16257832906850cce3fd839f0ffa103451185910b521c8c394872d0d621aa4367833307592dfe06c803f16fd277e252852f13bd28de2528a3693c314bc4f04b838a061ffa5c0c6270b59224e44983ce96ff05a408f4b7d89b212225bdc8c7031d2de62db85550b712dde59f83d496eb1224243851f06492d3e5a788cc8dfb29342b48496871b19f436686fd0e6e0bf42e2896b02e2060c299852d0b3624841c6839706ce1132514c66b0cce1a6c39b8a2896e706bc0ff4b71947a2352489c91308a525de4bb848496df0e442294b6d8ad6170a5b5c8f712d5153617e899f0a99243e48783ac96c716645b14b69873e0f3a5b3c33f092e2d96371868a96bb09a42a7447f81b2047a162c2c508fe17245ae4b638b3624825b0c25904212d7e2b78496903f10841e04397872e207a5aec5770af220043fd8a230ffa200c4c5873b0d361ce431a852f06520f3c2b784af092d2d6e0718b5992a615cc1e842c588fe) (q (ReplayFast.packedGroup 6 0x67c0ce84f705c61ea40d9836906fe20fc32889430e261ea403a806d06fa0e0c13b85650b9203fc423465180ea01b44c388470b920f4613b8a1686d31ea40d984f706aa15541e8883f0ca2211c1b485b70caa29dc49a87c5105e29845a28c248cab1b8432a81b304c209021b4c2e70f8a29dc3f983688ca31ea44c389430e2603fa1e8c4a30366134c2bf857d108e1f7c41985870e3a1c4c2fc894314e211f418a882f0ca20f443e2465185ce0a942db80a301a210943c58669106d0b8e171883f07f713541bf42e389ee01d403986510946137c42389590f8a0b9c5bc829f054a0fec15d82e292b306f4395c959130d194627b872b108e172450b857b04b21f7c48a87c5037a27a43288240922b0b9c624472b802213dc03a8073094e161c3898943130e06f43e282e7053e0aec39582e385e60b8a395c35300e604ca11cc4f710860d541a5884b189a149c11c88470587063c3948165137508e61aa80750456067c0ce821d09ee01b41be838316fa136418682390f8a0b0c3d4827704c21594225c5cf106e05f420989148587136416482130ab20eea11cc4d909ee314c2ac85cf106e063c391872f0e5623dc330865506d21ea416182390fbd0da613081af04810b0e1618212847316445f188090eae26a44f48b7b0b82281413382390a6a112422583691489314e50b8259135131460b28584989f031c0668676989b210c1aa834b107e149c1aa84cd033e0dfa625c837128b06045bd48af915e2622495c26912891c3e438870f10cd234e13d88d312552516282892b094a251247ec1c511f9230e17b88c312ad3126164861c988f24f445546638cc6268a622c8b90565310e43881b70f9d269632e88a1115a1ca44d24a3d947a0a62620c24d049607ea61fc7290ae21b6c23b45d98bb217f261ec8070b0d30ee43c8c39939e1faa61bc7af04da21aa61ac59112d530c62a18c3109761ec25fbc0e317ed30a63d787ad18521eca52eca5d0fc930ce3e687e7139e21c2618c4c9098621ca617c0b302ea256a616c2f7127a233a615c5b506e216da614c3f50f69309e44a88c112de0a4a612c421085229ba611c0bd0e4102a60548a3e9843226c4ab4c1f83761c8260ec7130b11306e245836d064930662898486982f182430d80ec971b23345c6867897ef013408341b588320e7c4b841a7836a069c2ef4bf58a36144c56646e788ce076c255849b0dda1b9c336873717a725e44d5478789861e1a5b5c27b169d292e1f682cd180d09be1378a4a96a3146c5a840ef801a03ba098c00d02610dfe1bf8383094114a620685910b522dac39145218a420d44294438d88660e325cac27117292c7e2578b1e976b136c5fb4a4b8992292a584c43316112e4e1808bf494a70de4529439786f62e4a1bac375072d2dd60198bb4961f0de45874a2d86f228b2077c2c101dd29161bc8a448a8b12942a24b4380122dd2588c59b168527861828b1085af07cc16b47a582f61e923b5c7430ed5168625289e087ef16841fb4935895224d2306c0350c192b162bd8bd28433146410c48178a2e2b12386c7f70e190cbe4238816807b00f4197480580f22012309c9530cda184a60ac3150b6a16dc27b83ff129624d223fc03f08fd304e233839f06520c5424d86ab8d560ec2608c329073e119c254831508f21b5c36f86b10d261ab41e983410762303e06c803f181b028c08e43e1839e0f84242499580a2265410d825103e1302e06681c905452ec608d808500ad2bb616482a28cd3038c4e542b185622ec433483d30c6a2bb247ac8f50e2d30260e882a4980f137c2e7858e9807076c6014c058632070423c4c03896e2c62600c3f50f911c3e1fa885c84af119c2548476826304c4008800706b61c3c12b82e496bf1ac43718b5f07a52ffe2bf887a810f021c02a821697ab10cc5b7492b837a14145ea43f5895e14bc2df43bb89ba24ac0e58b3d17fa122424383bb07e92ff60148488948f12a45234bfb861a122255ec0a312650e4e1c98abc97f30e4c22946dd8952119c36e4bf7843615642434bf586220c644524bef88ce12a418a8ba917de11e2449c43311252fce45389c897e31b6c3548315016a2d5a2bac3d30d3615d25f7c69b0dbd2c8e0c08b228a8b02d42a24b6183462d825f6c8c107fe16b25c0c3c307820c341ff8b8108e92fae1e183c106da0c9a13cc213010e09e25f4c4a908ce0c5435486db138611e459ac0a316692cfe59f83d297cf14240c74be5832a07825f1c5370b812f860e6821a926705f4207893297bf05f45ee4bc38b22140c5e14bd9816a2f625eec2e714f601e24fec1c913f9258e0e5896297b721bc2e4886a97b310644b84bd787820efc065830884af095c1154bd588ce129423b49339266113a5e9c5810866218a5e8c0b7008a04225e7c3db122d2f3647b843914092f2e20988c58b2205f44624a7f94fe0a62043c213010e085a5e4c0c101661e32196c03d06592f062198bbf82fa164420989108b7f0ca421985bf0ad215bc52d4af995f2162258bc3db084a2c5a5dcc8470a2e147c40b4bab908e147428a8816973b06bc3cf4b8384f626725abc3b10ade11d25a6c5710db31b642c54b4b880a10c4227446b88d211aa4f6c9ed12ad2ba62058ae894430a6414880ab017a15b413f896f0bbe169c205841b173916ee27b83ff0b750a561df83c1061a) (ReplayFast.packedGroup 6 0x168c16485770f52137402a854300ea0d541a5852504f223f40f8499f8e3a1fde45488848f531fdc3d4438384d20e0a4acc10b042122f617882b88f8b0ca41e743738f8a0dcc3ef837f917a164402a87f70f52063c39188f7149a20fc0f6837f0aee128c61e884686e7164402a8aa50b220154391872f117223dc45486610e2e170417b89e9115609341388372901301543abc4c50b0d0dce00e88090eae0dcc17c871f0e2e024c0a889458326178248ec5071213106c2d648bd8a120152421cc2305311fde3fb8847156e0152419c26d123a2dba403c50313510a9e06682a684cb14bc258826507051fde02a857b0fbe15dc323883e8fe70e444eb472b92022dc232ac26d035e30ba1c1c509121108264cf854e80db15dc41f40558caa20ec104805510860df41c1806d09be15842ae82590b92230c425406d80da1cac42545d3809a2e8a036c20900aa210c03a806d06fa0e0c3f984d30ba51fce32a883b0f5220fc386c4ab08ce1c32395c20900aa210c03a806d06fa0e0c2e482770ac51c362c88b068cab01b402a884306fa0e0c10484d90ac201d413b88430412015426c870d0caa1f12386c84304120e0c1be805509b2158412c857b090e1f7c0d18ad68cef24f44f446698af220ca32ac1cb090d19460e58b2c8ba709dc2b042098412211c1c1837d00aa210c2b0825915b216222d7c1af0531112e15e82a08413211c104884b08960df402a8383108617342b182590946155656c85868897211c251858508961c72231c26113b5112e41b83fb91522ae21b4c2e70541082642382090b22210c25183690f52136c41d83d18a1a227a1b4c5910946161c38988c10b520da420c882e86d3128c2c385910e2623042d483ff106e09842c3871d11520df41c082ff02d2117c1f482070f15082622285a300aa210c1be83830ba608242b1435383b60aca104c847094601d403682091076136c13b4209984216120cec413141d01ce14182ac80ab0d4c27b8073108e06742518055102e30f44254055833a01cc02a8843107606cc423883b0aaa13dc1aa834b0a4e08e441f857f108e1f7c0d984a3041215f4419858b0e221c7438988f70bf2250c538847d0ad20c54417836912d620da1b4c42506d1082642381b304110da61be838108ba118c1ed83e902d220cc5fb878a85e7109422e419d80e6211c02a819d1076130427b81b304c208e42c3883f0e3a0dfc32489cc833b015427b8353102e08ac425407380aa13dc421835306aa01cc41d8a41033a2fd2115c2611351067626c81f300ea01b413b82610896285a039c05509ee210c039857b0339080e4a18934833f29b4370419d89a620fc13089f50fbd01ce23983550696149c2e481f300ea01b41e840558f520fec02a8847033e067427b835306aa080c4258a410b5e162438888b903a601cc0f6872b041308e441f407386a601d4039835506961f7c17982ad05060b84386420389ee201c101420584ce2482101c589108d067e42183fb00aa211c0ce84f706a60d540cf883b14821fcc5fa419f840a13dc1aa834b08e6149c0cf82030f8908161048205142d080e0de81d3047220fc26a81ed142e1f7c12c89a0833f08ac0e984f709461354101883f033e19543ef81e70546028c1b48677019616044178c1310650da606980cd105e1e2c5f8867d121508ae50b820104b2074c14f82a305ce1fdc11587df050622f2115c1e7040e313c3c5420782ea234202ac3fb033a13dc421835306aa137c02a884b1482172450b8201040a15dc41f819f0fee08ac3e28369053d015626f84f706fa0e0c02a82cd040a1e2c2b285cf189501561aa834b0b46149c2bb80750ca21f140e5857b03e200241518055176a0eea02ac5791066137c036837d0706081c2b285cf106e14a441780d100a919461aa834b0b46149c26f81d309ee1fcc0c785590b9e1c8c3978837117222a4328821b0cd21c5c3ef81e70cee0144466878a8cd301d4008857b0aee07c2328c4f7031e1cbc330872311ee068c4a243fb89ee210c1aa834b0ca2212c29386690346072c3e283fb108e1fcc2e78837031e1c8c39788f70cc225164f487df0b0230d441948af89ee063a334c84b06aa0d2c29384db09ee19a442387f30ab2173c1098837059a25143c547f389b6314a334c84b07f70fec41f84f70585194642183fb107e067427b835306aa29040cf87f70cd21fcc3ef82830ca216dc32a88470af2167441988af166e0b2415080a3077220bc18a87048ca31f7c14184f70b92211c2ce84a70ca11fce33483fb107e13dc3f948af84561f123f9c57b108e08e4395c1a3037a1f1415d829e8cd31fdc1fd883f09ee16bc11587c506d2211c32a87df0576129c233875706e601d403982f10572160406c88330652161438887130d621b8c5af894307a6291c29a898708ea0e941d381931725195625387f705061674328c5870e221c74389866f1152250c16c82f7045e261a1b4c4df0af6285c3ef857904b220cc171878b14962f7c41b42e382ea27aa115c467037a12a44578476833f13dc17182e10456067c42342e389ee0b9c3e281bd05c61f7c4f4865d115a095a171c57b108e08e6253872a8457119c253822b0f8a0b8411c81a30db108e603a8073053e0aec179422b837a1b620cfc07500e615ec179419d90860d4c03a8355043a08e4520822d0456)))) (q (q (ReplayFast.packedGroup 6 0x3194219895b10ae0f7c632857f10f61dd4412884503160aa407d806300022012031c17d08660ca42ce8a6904fa2e4439e873b0e72104420288a90cea1a6c367863505f60b6c1ea83cf02f6049c04c856f052d00060be843306520b044b4815b0e7a1cec39c88a90cc21a4c34d86cf0c6a0f5421783cf02f6113c22982790ae615bc1d383ff070a0bec1fa887f06521ddc3ba8825108a0b040f982a901f6096414b8063029a01dc02983490a5614d40004349865216fc24f84a314550a5e07486170c3618bc30485350492127a0adc1f301f605f41fa887f08660ca441288450552170c4bc85c5112615a42cc859b0a5614dc35d86b70d6222a433086330c6a1b2417d817b089e114c13c825907fe0e14000c3490bb618f42fe815b093600040f080a303520a5a0adc4a30952158428c887480030aa424d81e10002013c4ee412582fa10cc19483d50d761ac43648b4b02f6113c13c86610b8625e42e285990a6e248434c815b024a04ec14b81a90376177a1c0c17d12060ca4449817d07021aea488c4b3122123e619484b31222161438886b111251c2e38583ff11f131ae2e1859d0ff6319e194889298b70ea42c083ee98a317045f1853514892fe61198476977f16742e1418b8af6062a4a5c467062a252c23c418b83161ebc2bf886910da113625a8ab488931064379418b8892319c2bf8449089a062c3d583df01a21eb450d844b0866244453487a105ce2efc3dc491198a21cda0c5c44912221ee4206857f1436062c2c24911889211340be840f0b021eb4219839f089e24cc36480a311ee112c53482e70f4111262bd84488d6b0ca40be840f0d6a2da2224c44d0afe24445fc8449086630844adcbbf11051126488895b0afe11344888bf90b121c4438e88f71152112462cc19d10c911261ef8859141e281422482f897f331645fc885701a205f453d844a98b32fe44adc86307be215a488c57f1222256c62c85291105316621983c9055203ec2c487110d622da4612897f0e2223dc61a8c5b10f9256e45a86ea9223113415e8c2102fa1bac219839f14f62af415046eb8b02218a226cc59089a1baa061c41901851bae2bd886c889b31644ad857b0fa505c62c884330de62444375872d02e2060c3678921070e1132634cbc110c5256e62c895b18cf15ec3db495b98b2256c63383e511aa3192633c85707be235443149e5912a229c4f24c6590c60fac4264c6386060c144088433079d31862dc85b70a32175a62cc8b518b1317e219871111ee1ac40b28c4b12d6224c2e285990b360ddc1c6817d04b93176018803507a9316e1bb8303073e10cc38988a70e2223dc4c5896b0b8a16642cd853718b6097638d86cf0e3a22a417e827904ba0ca42364c5b82e2060c5b1860906ca186c5c3438d84da131c1c64bf99436118a47ec41911f905ee0bd8bf898b31f2c41a88150eca1ebc62bc5890e3a22a43308ae7189e069c62ac2f918a705b40bc85ee834f069c4214c4f850202ac44b4c4d818216ba5b4c43316d1312e47b86b10606224c4084c25806200d450a876098470a0407448b5916a1622421c843052122d645a8ab89843132c2314bf786da2ed24e1c98905b208bc17b43ab862a250c45383ab13852fc610c85170bae16d25efc171089d2ed610c8519064a00ac4ec4b7d954a0a8a53dc2e7100a098453d4b71818e033436a4b5d90da103c0be887f168b09b43f9490f88660e7c294887702fa103c18a890f089d2c562c881b4960f1eb43d58a618866298257fc7ad0a521eaa53cca7915712356219817d04c20bfc33c867b11ee22544bc88d494fb1f4c42b8a61873e29824b8c26114f9030e0608591142215cc4b840978b2210342d4872f0cc21c8c47b82910532025c13f80c30bba181421b8a0492b709840d7895a95af14644ec495b82fa03044ad4aa58386072436a4a77854607245f540278c3a0a84013829e94e30d0403e804e94c303044994a29801600545144027804e1b52012c3c3004a2faa514c0130dd1285e12f82f693af002c00980150d712736211832e934b01ac0c6491389ce2bca47ec8c10de5235e28b848a907710a441d484b898a12fc43948478642122241fc00b00260054361483b8026002c00a870086430c8c190835d002600541844837934a0a420f2c63d03c900ee01c803b057120be427807510cd1f7e0cd81ee8f531094292478b898612a43d942758302244c17c405580aa09d2005c0550015004e02a801281df0154077401580aa0052334c05511ad01de02a80768cb711ec18683c68cb302ec4e54029877e00a41e04643884210a41974525877e0f044ae8b14870322a417c437d84d2196445f43618cb60a42179c64308f109e6227836108a501d618a89bc80db21ec26f887880ab01b4423827900a901b603a884b06fa0e0403688370b96149441783e705e514962bb883f0cd201b441b80550a5e14943c5857b0fbe0ca42578ba90d761adc336863512a615c424b452580ea212c2e587a900aa0df41c082cd07da24342bb845d09ba20fc1ff8425065220ec41789df062a0e7c57f406d8a4a01b2404c4331451149633483f500a9082610482fc86ff0c3c1d64373895e0e445ae435583920a9a1a5c0e3169101d62c8805500ea20ec28185a70e5e22a4442805480eb015403a884704f309a456c880880eb1ea41b981cb06fe) (q (ReplayFast.packedGroup 6 0x3ac30b861b0032177247cc2ad055e03945ba469f8a561a6e0e984a08c672c3415645db95f225e42e2859915ba0dec41144058cf20d7e45c88f717a5057e25a815e8693073c0e3869e831b0c544a7415f8e3a192438888f70dc622e40ed89ab06a62244447849b050e25e4018837b0a6e0c0c21b80eb0c2e186c58680198c1209ac00c415d83b60bf433e864515760a92085cbeb00560f0a07bc26911a100062bd8000818b0b040a2894112550006000869b0582031407b81450afe042a0a2c05101a20a8c0e58bea82171a6c07b805300020b04062810b018e03c4050811b02ba0632085c58100a200fc0858633028a057c431414585820d7c0a288f90d7a187425f8404828b217c426849f094e0a8c2c280a317e61c4a085c5810582072c4e482a30146042c0a2886d10d221ac2ed89310ffa1c4447b8a64828b0d24219897f028a214a319c86d10d2213c42d8867094e0ca418a8585068218cc38c435f86be21c207bc0010d360b040628941125615fc07b49dd81462712495c0d1023a0a8c605803903860c241e1415f88660b04552885705460e7c55e4125886623ea07bc0c50d360b0400089410b0204944368869109e216c09a84b3073e0ca4151829f0b0a028c06687110e021ac458a81e707a621bc06c82e701ee047a092c58102be0d24219897f10f6214c43c84c502490d26431885f109a218449883910e361b3c527415f8b020b041a484331392057c43d887110a612fc495415f86be0b040af803900ce01bc0c6811e82bf10cc194815f029a028c35289c502e2215a4e4c1cb09b6264615180cd0b3d0d262c082c11282127c1a482a310ba033426d859e92ff10cc1fa817110fd0d26431885f094e119c1a44941818e03c408e492b862a161438887130d62229c4bf894101b23032092c12511f5057e160815f023a015406c80f113ba074c10881a3182216fa1a4c2c110c6213418a85850e26229c4a1847903460d244e4435f90ea23e442e4331837a3042000c57b0afe000214bc1bd0531000600087cb10d221b43b28815106a1a6c16081f3018a160442d85890e361a4c38886e3189e0aa4259832902e20a5c21c892b007e0d041a1835f003e0cc424b849b0a6a2f1a495c3290966162438e88a90e221ac449580d907a615cc4dc8b2505f124ae38e88a91322047a000c001116a220c2c08c6882e312cc1948a2a824b05c42c240018afe1a6c2c088b50fa621ec4318ac5000229f2031c52f125500063ba8825108a0aa407d8063024a000440248b7916e161a5afc1c504212c2e01b811c81ef03dc15c4a2b94561612000c0d9000128ae0a687108d3715ec34d49dd8dba0ca45bb410d821a1f3a4d2c2f90cf219ec47b889512f20a4234dc69b12cb1ebc564886c92b72bac437469b8d3622d45ff49038e161cba44ec1af12ca206a445c43310bd200629585c48ecf1c742c3469b8d3621b422687ae8e9f1c74385c8a90cc20b1635b81a7834e0a0416246b795ce315235ac27911162482355c2e7053d1a6e2c088b50702218a30ac0c1081e0be44f2867a8c23184433942f196ca0d020c5c89d0b5103162bd80c482c30e7c18a86ab0b4104563e487c708661ad2086cc010fa103de0b089a505e103160c582c1018a03dc08a80f1021a04d4151411581ee03142bf8115031504d60e181c90e0104564368869058212cc2c0885b07de0ca406882a10546068c0e181c903961c0443380a10b0a1c4438986e312862304523894f12ae074c186886f05720b9c4cd813481ef03142bf886903160b043e5811501b203dc07a810f10b621b43e585890e221b8c358876709660ca41e98b5f0ae615bc297849b10d6074c02a82110346267208ac8690b02185408a885b10da162438e88a90eca205416081f305520fbc2598329019e0324380829703ce2d8417b461590b621b42c4871b0d261c7445487110dc61d9440a8835058207cc15484b30652313c0a68439087a0a5c17c82f702d205e408b803f06860d041af801f0662126c3a785fd83261d8a2edc2c112d21d9c02880530e0201dc1778948852f313c2c4871d0cc21c4447b86e30532267405e856d0ae209fc5f1849b02b7177431b81e0829b23dc0ad40c5829a062c160857f018a00e407b80f1021a0a5c5be45bf83860724383449f83860724361429785820fbc15181c30392072c36182970866161438581718d9e1c6a062c14d031615fc062887b0eea209442282c10b02218c1f784330652034415082a303962a9443a80a10952048c2df85350a6e05c444182e7100a29a42ce873d0e7619d434d8b0b05b505c6209817088970b04173844b0c3a031c06686c2885f21dc49981cb0693028c1514145873e24ca062c14d0b020a340c582c10afe03ec1f783a901a20a8415181a3038607240e58297080a0d241bc843108662044361885d012202840be81230b0a1c7438986311286253c12b830d06220c6427f83c50d3a0ffc30a80c50289101642f88710b0a1c4438988f7118229a44ab880105ce21f21a4c57f031605342c083ef0582034415181cb052e16142c087110d6223dc635814d0b021c440c582c107de034415082e711ee1ac45028c6710c90a5e25984bf10e1056e3588b6d079d05362bf8c5b116a1f4c42288250eea21ec42b83df18ca053406c8125865210cc1ea88e70e6e04920a6c85707be) (ReplayFast.packedGroup 6 0x2df20dcc15f0f5e00040dc44518af21012208c61901d510160af8964837306e43f2438d886630d41af873d0e4619b44b789aa86eb042c1514339865a1282170cb330b85057e0af82e118e1057e170815f00020ce42bc881b0cf22f2c4328bf108660d7a19ccbcb0fdd0cde4148591152d0b8600082e10672057c2bc87ad066e1e741ba8a7900f10cde219879f0e861e8c3d3817d157223d433c867b0d0222e447b88950d9e1c7c4b585c501ca039c2cc859b049a27a44558193003a177c3b5869908220e3c22842e1866e057c19c800105c20e3403c8405086a29e43e04435850626ac45c8c40880b29e43f1438d86ea1f243dd8433157219e41af8b6886eb034458342e183720dd2099c2e102660b921bac337000223543f143378af2057e0008b61066e29f40af8c691105057e59280fb02be0dd45e5886486eb10cc2c48af90e2205942b6859111721ac447b8c4b055a269c424843503ae09741c68a4e866f2d8455e8375066d0976219825c86eb2af45b08aff067202b461088630fa610cc40d840502fa03442198775104a211440d86790d0222e436783c111ee0ffc321896b0b8a25e422884e50b360abc15680e703ae0dd429c846d0dee0e3c2f44abd80022af43cf4b6196c231b4638cbcb0f7131b65b08c6c98df22e447b82af16662812636cc2118d72f2c4414b6196c20ce457f800115921fb43e9817d18d50576255815c98d703442be887b144e0576130870902ba22461738804866f1edc3d687430f461e9c19b415f82be03fc448871098af0ffc5074aff96c200040dc87ed0e961f643ee8c568d97202438f433986720004365879f0f5605f4556879d18d61ee42bc8afe98d731ac2198a9091cb2ae44728a6498d71eac1658933881e05f45c8856b1265319e1cb8b630b81318e2e285c30b360e5a62fc39f074603aa51fc0af147d317613d88b90d121c5c0ef8b628d970ce400086ca98b715e44324c598af22182365c5790d9531562bb8878988319e440d4c0d8af21f8a0b3c59d0fb21d2c17d86790d0223dc36785c1152a14b41ba84548267059c0994c018aee1fa25f9c28701d52fc62bb887c91d7167403988eb0b852ed60fa8b6d8e7a28125b4c5770f9d2d7647485c49683269c3b04b158b922d0219cc17d06722d7255dc8570fa62ab60608a7b988e0be2515cbcb10b123ee13382fc91271674402483b838e073c36a45db849a0ab20afc15f01fd06e613d89e6815b02b41f581b912c90f3e210883a876f076c36e41b9815a0fac1ef800103721e9c3d187430f3e1edc3d68337886605f412ecaf90b1215b4388871d0e3622e435888a90d9e0ab421a82fd02f609e41248b628373000405683df07d62aec0dc825d0bb62f04441425d98b2218a0dcc001015a0fac1ef8abb079e05f447d8433165e28ac12e817d08662114412877514f60edc43a84c3103619e433e868111721ac447b86450d9e10d4449896b12f217140bd845304f223e419b8b63037231021dbcc61076e2fc4321425d88662ab44ba8af90e2215ac2cc859b0d6223dc625825c9457289c43d876d18be16321e7c8fb086605f451587d30f7e2ab44ba8af90e2215ac2cc859b0d6223dc12ec3cf04ba1712515c433165e05f40fa88f50d761b4c39e81d718c62dbc5a58279145625aa47dcc2110c502b600088fb16d20f9442d87af0fca213c3b28815106a2db443784190c2a1bcc58a817902da1c8c39780bf015a22e445488f90d6e0a142ef4b6d8fca213c5b687cb0f5e2ed45e9c57710d12f1e09d83ac833f06cc0cf882a976b0b2c1f2885b03b612dc45d8b7d10ce304c05182a091770b9c3fe881b117601ca5bec64716ef168c4358bdb16812db63d787e5109e03044558657117215dc512886896d323ec4b24b6584d605e417e4b0785960da247dc8fb0f56103c0be8b6107ca2c1c3d6879d08660e7c29482cb17221ee4499c59d126601e4051836896c305f45aec9ef0f6d23ee00088fb06712c963f78bc10fc523ee1f286cb8d9623ec4268433165e2b762bb885291f705f407d8ab90cf219f434088b9189619143678ac511f610cc555857710be12dc00c48c7818222aa365c17d0fb21f843f1840f08660e7c2278b910d921b4c36585990b361ac447b88a9114e2da42e282fd075a0ca4136830f15e50ce619c88b510ae220c462c40f1189185646386f286732af445a8845104a215c207817d0672218c219839f11f62e4436486d30ada22e435888a9126610d417e80bf04d623e219cc8b510ae185455e8b5d079205f442b840f01f62ae433c867b0cfa1a0432286cf11f611541c98437114e215c207826103620ce443a84c303660eaa19cc857104a211428c8add144e0ce419e89d9075a068c1d18b7503ed2b7628c87770eea2094422801910f627645da81a3038e073c1a681f901222dd2319c0bf015a2dd43194ac5806200cc1594615916a215c3e9817d0c292af60008abb98421fb253ec7b70f5a1ee42198a7c8bb710cc2c4871102ca22e435888f71896224462e8435186a25ac44989790b8a21242cc859b055a0e340eb85db030609724d3c0311012269a53ec59115f1293e0c185da945717142cc846c944f286c25b887a92ff0c6c49d836708f9224637188b903b612d41af8353111e289a240c4810b69006637188b903b626ac1af835311220a1414381590a6e))) (q (ReplayFast.packedGroup 6 0x11c41b2801d12fd0fbe163844282cf02ac0b3886c87cb02ac00087e5015a0fbc1f2885b09121f2c35a87c30ff914a616684dd039615dc5a185290e02224606382a28f870a0c2ce884f073e1d9440a88350f86219c18a857710d20ca425484670e0a183c2bac575017e199434680e700fa26123e1c5a3077615dc5ed85bf10d11ad6166891505ce24a449f87008c0f282c19245bf84d22962294c4dd059a2652244c00101561f9413d884f07de0f9442d839f0eca205441a80c1131a2ab44fd829301ca039c0bc84170cae197c45088b90d5a19f438b83b105ee092418b876316c6066434443ef815621b424483c907dd122605580ad0002059c3e582c708221ff4221c2e70c3a24fc605870088231f942c4871d11521c4447b866f11721d9441a80fb0b3a0a0c0398a390b822a6c12682f905b6314c094841082cf02ac42780010fca058e13d80c1112d045626884888157045405680ab02c60344163816708570fac21743f98652134443d40f381a20f7c1e183c106da10ac1fc80f282c702ac0b1857908861f545e087c88887058c055857908862f2c43288490ef220a40bd444382c6000405585791649058e0b380ab822a02b4055816307d60b342bb89390af204341ecc0d1085d09762ce8ab914f219e442f8b0310c1058e1ec811501a202b4163836904ba058c45a886307eb29e4402416381a20f0421083f502c603ce07982c7028a24aa079c00d01e5058e0b18442885f0a8c0e58a7687eb0b1c068814502410f660558ad684bb02ac08a83a9015a00041ef83d907ea05f421782c702fa29e417c8679117223dc6258ac513a209744488a96885f1f4c3a387bf0f8609721facc650f9205f417c867d02ca163425184bf098a21744b1886087b31fb43dd87e311fa10cc3eb817d14d21cec39b89110d9e05943f48b6f0fd60dcc51787e686e713544b140ab822a02b400080ab07d60b342bb89390af20e3c0be8ab911ea19e433d8681006622e447b88950d9e1c7c1b9843312d603942cc859b134a22ac0c980bd11ee2744625827911490dce55c867f0d2224e442f88610a5e0dca1c7c7e90fd60fd43f140ab87b20e3c13d8115015622d45a08845104a05ec43140ab81f60f2445a88250eea05f447a8ab90cf222e438f86810d9e19ec44a89e91156064c00e80a3015617741e0861707fe16fc07543d9871e09ec08a83a907be2d0445a8845104a05ec632438f800222d43f643338c0a17bc1998842861706ec0d485dc822b0c2c08a8a2a86170c2c08a838f118a15e405687d510ca0e7c21982cd121e11cc217438f822a0c2c45d80010fde14a4606430b822a059e45a8c6a824b09ec508411582ce0454056838f059a181c092893910aa15dc429830b07b21f1c17388e500f10f662978ab90cf222e447b871f0b8a262c06c842d07b22132092c82d101a1d741f2884d086604943e382e700f205f42ce828314d22f7439e873b04ce096c33a86cf12f60b6c11181270d690496219882d101a1d74092460782ce04541c780ad059a0a9c3e38607127221542bb88530a5e2ae433c88b911ee1c7c2e2898b01b210b4426830b07b1181e15387c7105a20343ae83e5109a05ee21981258d96039c0be8ab911ea19e434088f70d9e25ac2e2817b0b32093435a41158c0e059c056838f059a05f45568115127215dc2bc812512660b9c219807910c22a2c42f41258f921f4409287ce93fb09a4366c505171d04560be8aad081e0b341f2811512660b9c21980790ec220442ce82830fe621842e487c1077621745f486730d9a1cdc4bd845517c62aea407c4bb0a0a0e444074607871e02b41668607189224fc4948933086615e43614929819a27f2303c167071e02b4166817d155a045449c85770fa21f3c2bc87c9024b262c4948124822b0f9408a8b6887ef014408e438f871e22d442b438f82ce293c05680fb15f60b9c45a8845104a1dd4402817d0b3a0a0c53c8ab90cf219fc45c866f11ee0fdc51c82db12f62944094821f0442088c07586170c3618bc2ee860900be0e3c02082670c0d2bee16388b5152d293e5278ad7916a1f4a527c1670fe2293a55ec52f0b8916fe21b8bde8103060c17e808108a90a9e163861d127e1c1c2df82a69577088c5294a978c3a2dc415047f384d21fca53ec0af15f5293e0be8aba93a30dec1bc85c49177231c450867d1571059e05680010fc222ec16689d10f7623f403c8a4f12721fac134840f02fa0bec33c88f707ee29440b34a4f87ca24cc21987e293a322ec00087e10af229843f141b9839a06e245dc00111761f824d3c165145d25961638c0a81e703cc39348bb80021fb43ec874b015a22ec3dd817d081e23f43eb859d172225943f384bf062a1614388871d0e261c6c47b88a912861b3c2e082fb1302115412d8a5292cb05f40e5896505f619f434081650d9e16144e884b30fd62b5c3f44965839609a459687ea91fb0b1c173861d06d2302c06386d091771fc43f641b9838a1b420afc72103520a42056c00102be1f943d780ad03721f2c45d886d059615dc43481db01a2098440d867d0c8a0a8c0d184b703f1201e136880691772b243d74451894215f419640ad82be1ebc42780ad10de101640d88fd0cf502b60af884f08a2216c20287af00021f9405681b90f9622ec43382cb17a623560d98c10917715dc43481db1176) (q (ReplayFast.packedGroup 6 0x2ac2b282c90efa2f2c3cd85670b4a2d143cb45a5962a16922b2c0ab0aca01e40cc8a790df915965e58567034602ac35585648b631b3c55545a583661e4a2b3c3a902ba2f2c055856583321e6a269c031182d0eae2c885650ace14ac27b85c112ce16921c9c04d099607fa0aec15d07260eac05a81750af61f9417c867d0c4615e426944f394ca2a5416d85c3044204ac0f1843f0d0e18f2269cb1d10b50eae1c9886d154605721c9c19902b90e1e0e588748333103c05a818105f219ec33e8681114e188c367819885431454279415d815602043bf87910b761e5c30a815d0efa0b24499857908661e3a0aec791081e05f439f878502ba028c15082e70536206c03c8577126619e433d859d0f2a23dc31585c117c6052c29a805f00b22912150c40f162a1e4c26183ab0cf62ae20aec5c90f221cfc3c285a302ba0b9c40d807b00f20b5c33c868102fa16742d888f70d9e2e442e084550a560e142ae8393070e134c628879482bb1e443bd817d162a1e4c15087810b06057230ac0ab0f3202ac30a4663838607243744615916a1e422ddc0ab0f22103c2dd45f58c8e1e52267c5b1099d0a8615f82a08b7702ac3c8817d0fe515361188798885714b434c4199876a115419d8108810302ac0cc80810f1a213c2158858840b2b84102442b8b2220b4406875d119a2e3433c867b086223dc44a88c10b82063c37984e706ce1a7434c8b9f035206ec2f38721014e2d3a040c199010210ac437840d82ea0c2e20c8614812f19e433e88b90c460ab408481d3007e0852040c0ab0f221e6c20686f30e5a1b3c39486a90e5e22a439188f70b221cfc3c28789140a170421b82f7147e02041258097061618120ccc663015606643c6884f016615ec5b587e0847b038c36541998cc602ac21585bb0b461e442a68bdb10d60a340ba82e905aa02ec2bd87e504f62d244558657114222e433e82ad05ea096c05d88ab0cba22b432f86ad0bea189406f80db04f61d9440a883511c62f4402489ad0c1206a40ee81990c5221a410c8867105e0c541d0847b025a08f40a14219958e2fdc10c47f1914217f633e88848b7702ac21586630bfa2ddc2d18bdb0f2202ec43381bd05321974456865f0d5a20bc18a856f076a16ec23d47c3917e307c4cb45fd815610ac3c8854d82ea2ab417c87e50cf219ec47b8895117e15b4526857f10d110ae3e180ab030202ec17c8b4f0cf219ec33e856d0ae609ec13f828111ee2254453862312d6170c4de89970bfa10ac4e58437003e260a223c39718ce318c12f84470a99133e26787948f87198c0558a610dfb15e43c746638cc621b442b840f0df91d8e33c88f712f11c562b980748dfb02ac331879910da215c05d89e50cf62332331c0ab0cc61ad655187908cc702ac2c4871d11521fc4466878c8cb3139c34c45fd860a0c0440689bd0f0910ae018875d0cb21cfa079c01d0e3e024c07940af815e2c9c53e43e5929a27a20c1c04b16e9053e33189aa826f06a42ee86050306099c46840f385ee0be438b807f04922512055c0ad015604dc437814f07ca1f2c06882c701e617f4215886c8bfb216c2c88715140a170421e84390b12283c38e87131152230417b82f9031e01fc125836709ce2b7a1f2c14f015604dc437859100021f9413d83e510da0fac2bb857910d2216c294c1670823195c3918ba082cf164445c88f702ce1c7c1e58a0487cb0f9420844498cae19e439189e905ee08ec0c7441184f616442c4871d0e2619844608ba0829f02ac09b886f0b2200043f2884f029e21b42bc885b08921c8c3978729117223dc45486a9140a170421c843d0aee21a45f18535073e1d9440a883505ee0be403f84190c0a24841f7831d863a02fc1d943ef961a2612189ca3512f504962c8812482cf09ec45c88f70d121c5c24885c0829f256c4274137815602b40b384110f960b1c09b886d028b0fac1ec4137800202ac3f280ad08221f2c1f787fd0506059c16380d1026e0514090811d02d2036448d413787de0b1c06887fd07be216c196813710d2053c4358231910a1314341414f8b3a13542c48711117223dc039869f0b8104de141859d0eca205441a84b30b1a1c4438e88b90cde23dc4548073147225ec16d814f17c6170417b82f903ba036407284ed046208bc095813704ce05a408b8763124200fc18980208823059c05580ad08220fac1668577127215e4434886b10b6122625784718652110c33c888486670bdc17c8a1700fe05b419944438a5e1b8c47b86fc882302ac43680010fca02b420884bf098a219c4358b2d034627a444a8c1c882309ec2c38b830e221c7445c88a90cc21c7c38b82f705f20a4c0498193049205b403f80bd0ec50f9613d83df0b12216c388871d117222a4330871f0e2e0394073889705ee0be44f4801d049201fc2fe41678156000405683e502ce0b3449c886b0aee21a425784110f961ad429487fd10ce16744fe4411815600043f2827b109e02b41f28167059a24e4435857710d214bc3b28815106a0304556829302f205b432b865f114223dc356867d0b82285c2b5836516c5059e055884f000202b443681670f961f941f787fd050616743b28815106a07cc2c487110e2622e447b88a7128610440398a3915f217041e4839f01ca074c21c852b049a0cb43078491033213a443481e3094218dc251862f0bba) (ReplayFast.packedGroup 6 0x23543f143e18272057416285cb07521dfc24084d90a3215dc1f0848689031e4c26183150af61e04179877a87e70b9c2da85b71856145420f8a2885e7119c13081b305e6268a09cc139072f030444e426b88120eca0cfc8cf0cae22e438b81d7185a170c2e0826b02b2208a09cc2c50af6067c2bb84e102ba17d40ae83ed0b960e5c3b888210fa221e416584b703b6163c2bc848110c201e4194859d050601cc4758b1b0cca22e429a85370ce2229c33c82db05f22d9409c837e872f05741f685cb04da191c17b876d107a20743e7867905961f0445c866f11ee163c24080790b3a0a0c0398a3905b6170c0ea80e507e606c633c88f70b3a1704296867b09920e5c0d8850b114917d61f685cb0fd61fa43dd8a63059601e42c784818d560b9c24044e18f2e17d43c0419f8af60574162819f0aee138448682cb12571f443dd86470f9d067e3cb819f0f25101602681af17450b162028c5b058a1e6c3dc857b0fde224e6018bf0858b057444984050f7224ac42488290ef215ec3f7857710fa289433288b9112a19e4162492b87da15e443287d50596243c2bd857710ee1fbc43e81db18222cd42b2417f8e461cbc35888f7115216945f185c105f214d40bf8a2c917f0d445a848b1887a17ba1bbc831073e0dda202c0c308090de61bc88be86f716441b085a90ae21ca436d847886ef0ddc1bd837914b51bee3f189cf0f81101644984050f3a05742c886fb1161239e2f788b90c72254c159828503c5112e2c88ba90d761acc47388a911821cdc17b82f9031e1bcc50285c117c601fc273844a8df7243c2bc87b10df61eb2494c39f0b222f6248dc67911721b8c488c88f0935243e1f682cb174d1bee18a86fa920f05bc56948fb95a22b3a478cbfb068123460608298918b0b640ca81e2917f2ed43ee48938aee224a45ec7b50f661fde52687f70e7922ee00f8720916310343be48938af6224c3dc888110fa191c3f748938b2210143da87b3149a1cd44608be6905f054407940198cf219f445c86e306be19141a98a49079a00623fec50913511d9625888f08e5b09b452b402180ba06fc022802114e906d60e582a3014606d437540238046021a11bc31508ce19c44a1823705b1190660a81a305ce0a8c3208078872f167448386790cfe19bc47b869105b6170c2a8812b02ae0e541c483968dfb11d45ab85710ade2f1c16d4237926a08dc23c46fb873e070a35cc2690a0a2e3c17388928c37072c26e861b17fa2bb2320c0a30b3a0a0c382463b92ae143439486db1269080e2f6850504061bea30dc1cb09ba167a2f6c269168d16f62e6838b89b614642dd895d0c0d05362338329073e0aa437188f70d120e2c5238be304fe186c31d81e0812315a437180910299150643d84a3095212bc43a887f0b9a14642dd8a0b064a0d441cd85408b77136c28c848489c710f421c839f0c5e28b430b807d170e17b4346444b882a28b21c5c39f05521ac40a68689142a10f4611430f8af62ffa137c6e10dbe22a435682fb076207ee09f83ac83b310b42dd8a048387106457e411785ce1aac49f823481d317342ce880505ce020e2db85b5083e2eaa034c4b30b0a1c4437186b1055230940418171065201a42b480918b7a125a034c43d08720ca41cf84b30b0a1c4435883d311ee274438d86930e26250c453871d115217045f185350652302c0348117054501a625981a30386063440c86b9012201a40744117873e028c4e2836515b6031e0bc88fa810712cc2c287110d62309447b89d10e26250c38e88a910ca112c42e88110ff6119c18a894f126a167457a81bf035608ec5f185df18a60bea035c875062a12a42338845104a0e7c194806b0546068c23c894b0dae105c20486e315e218ba035c0a316e227142b281910d4a078447b8be280d3185c30d862f0c120c3c03e405782ba076443f83a910c6031c3db8261108a1dd4412868706d20a8c40281a31076073c04880f100ae167402d40578c8219e417d8169022e00fc02b81fb00d601a40e988bc80b70ca41cf82a90d6223dc0a683d30b822f8c21c843d01d214d430b861b0c3218bc3048c5300b60e2c187804b00fa1a3c04140c78a32173406680c71076122c60d89ff064907663db8687091a150c27186eb0a5e09844228775104a0ca41378b11088619e437c82fb0a9605b427b850b09f60b5c4908b7103b20da444946cb939221fa35fc43910c51a1e25984b70f6d18b620c8b6506fd18561f18a308b772b8c39a430386060c1c24b45a5873e1f122b3c59109662b942c2437f873e0dfc51645658952304a267c12f00ed03e62c280f90db90d2655287b6846b072c1a4415d8332133c1d480810f96159443782e70ffa1674055879102ea057440a8835121619e433d867d117219bc47b862b02ca170c11a87e50af616244364235816a16741418aef05b6254c4bd812b087e088c11a86bf0296105c31744cf8332133c3d783a901021f2c05587910aca21bc0ae81a30ace2a8c436456785920a7a2b2c199015610343c844cf833202ac4058790881f05fc30242d7838e121a0ccc0ab0752020416b81990efd02a612d82670c0a22c42ee862d0d5202a216bc19901560b5c45a879885af06642b282bf05922f2c2b381a301560ea43cd877d0f02103c173881b00f219e403d8283117206cc16b89ab099e1e4a207c40f02fa))))) (q (q (q (ReplayFast.packedGroup 6 0x3f62e783ba8043001c008815d01fa00820b0c5cb077502762e584dd0776027207ec5cb0af613742bc83bb0fa21f243dd80fd013b0274486877e81af137416481cb0d2e021a057c4af06522c645c485910fdd01e619484af0886249a010c00700220ea430d87d509021f42008c00702ba035c2e580110aee21c40108873149615ec3c985790fce21740718ba90d7619b438f8a390f9a01e4173847e80430044257857908e22172008c0d7002215ec2bc802102c202ec17a80af0f810c6e0de847a85eb02ec3f189c504df2e64357416182ba001c2bd81610f82065e06080af915623744e2402182ba001c01085790af6292c008846709520c540cb80bb12fa199437286b30d1a3094137827b17522d241f282ad015e20c440881c1035a077c2ef89ad120e0124471426f984a0c5425484670fb21f8c194846f0b4a125c03e833f0a6a14dc1b18a2c832f0c5425484670f0204e60de83e480430044010813882d7217c1a587e8827331543e08577107a1db440e80c1027105863c087e9059a135c4864139938a0ccc3574021802212a418a802112fa19ec33286e50d6615ec0b08ba90af204e20b0c0630fd504e62338861106220443f182f7146e0f9438f827103ba0704298402182ba001c09c83ed059a15e4198802082731e5c39f87850f120c6a010c86110621d84408831a802305740038011004215ec52585770f821e543f480e302ea02d447089c48043008400340fd81c609a4054c175016a26d2010cb690aee15e443c885f073e0c5413482f704de19ec41588a7034627140518aec8023035c00880fd0af215ec01087bb0f922ea435988a7016a2712010c315095205742e5857b08ce04e41cf8c1505ce01e42ce81610fba1d2c3ec8175016a00842378565138a1c1427b86af032e16cc454863107fe0bd40b580a882c30a0c309413982ba001c1648315095215e42e5857b08ce20c440887e3027201e42ce8283046e199431082af055a07740ef8175016a00840848049135904e617386ab0b6a16dc615849f0a2a107c00940fd8af215ec003844b095203f4164813901c62ea45f786bb034619b43558a3900f104e62a287ea81fb0ca41cf83150fa204e42d0816101fa2cfa008c46702ba035c2e580070af615e40088a4b0e7e1e143c4877f0f021e3c1f9839f09520c5419480790b3a0a0c11b85750e090276166809c8023035c008844a813b0b243bf4011873e0574003857b0b9612a418a83290022148c3e8879705920fb404e4523862a12a4233852f08862d9c33c86d705ee152449a401180221faa225c01110c1103e2c88ae10c5e1a643e18657114223dc33e8be3081e0be206bc15d000e035c52585230f2620643b488770aee15ec2bc88710fce112c42e452381ae148c0ae80070b7e316c525879b0af60d2c3f745bf94961e6c62d87d5059215dc2bd887d0fde2ea45f786b30346229c4ee82a28a47035c206815d000e292c2bb863b0f29140e2c88503031e1c8c47b8a990e5e1db440e833289e715ec3f544818b221fda207c16f081d11a609287808637030419986af0e7a29342b6856b0b32166c14988a10cfa0bdc17c827104be05b4490831b082e0eca199c8a90cc20cca162c57710e1035e2bb80d7110221cc31d887881af035c43e887104d2140c080420384d22f0a080c9a910f9035e29784af00220e0c43b40118a5e12bc101400782ba0ea41628007056204040ae82c5000e035c3ce87b50af600443cf43e1988e2212178c66d12a5035e2e580d700f204ce3da85770b7e1eca06bc2e70b6e16d4615841f0a2e2a22003c1010f6204cc003879d0176035c32f86ad138a2a4206bca1d132d001e09980fb02021ec40ae82c50b960ea400380d700f215ec2bb879f0f661e2c2338283016a05d42ce8315004208dc33d866505ea2bbc0398a3904ce096c0ee80db0ed507ee2bd879e800f057416285cb0202001c03c859d0f6a04cc222857b0f3e0a0c4858679117219bc47b8aef00e6254c279897a83a3293447985a0826704040ae82c50efa15ec3cf87b10aee1ecc233878b062a04cc3ce8a1d07c904ce18a85cb0af61e7c1f682cb0af21eb41cf809d8c823042008c27b01821fc4149400785ce16dc2da8c2b083e148c27882e50266001c008809d18110406405810081af0b9c2db85b51856107c28a8013001600540e880d7054904e63e887c90b420ca4178410182ba0b141d4813903f60ac42bd8577020109ae5128733119d040614683e10eda20f440e887118861fa42618315119e0f9432b865f0cba22842b7846911721ab42f988ad0cfa1c7c38b810103ae0c5413087870a1e0bd402581511242030413543e1939e12dc3f381b705e70c5423384790dc2198446842b18b96136428c8487090a00ac192842713fd07ee09c815d058a172c1d483e114020b140ae83ed0aee172c2bd82b10f9e21c43f487c1073e0c54261826103660bcc27b847d0dc21b7c45486ad05ea07ec4e242f3859616cc2da83ff05ce0eb403c86a50d5e0a0c45c88a90c920abc17a8b7f03fd0ac60ae82b10901053e13081b313ea053c27b82830b6a0b9c03c42b182ba0bcc25b83ed0b961f34165857910ba0ca423f82e7056201e223fc5b50b6e30ac28a841f13ad0ac613081db0e120a0c4ea816908fe0ac2179c4b7062a0bca240c57b07da1eec3f382cb0af2) (q (ReplayFast.packedGroup 6 0xc2c20c88d902da05e43918729117223dc35485c10b862f8c29a8c530c32016c03580a90f6d01ae4d58bf306a5016e302839f07de0c745164057800e1f4c0e1880503c605542c0800710f616743cc82bd0552016443f815d0752218c02b81f30ca2150402d85c311d2169202dc00710ea0c54194839f0b3a211441287750f3210f402d86790cf619bc35888f7114e250c37e8a1517c60eb41b384ff09c5016e00388450eea0bdc17c80c704b6314c302863900d5015e00387b7103619ec33c826110c616743cc82bd108a20943ba80570d0e21d402d828b046d055600388830f3205540ec886282ab001c44181c3100a16740aa87d2815318ec0544155800e21ec3cc88250eea016446c81550e461cbc39487b711ee22a435485c10b862f8c29a862c8387001c3e9805910fe05740e1888305ce020a0e1c1c303c7123418741c3800e1f4c003879903b2218c2c88059038507662c8815d007a076430a41c391b205543978a6d0f6d05561cf82bd0752070c18a80a98d9621d204cc1550132134a02cc059015205d407b40a980b202d4054825f000e078c33d889511560f943f6425f800e1f4a0f1c1e300b1081e3e989710f6d078e0ba88fe815309a402c8207044a15f40f18007044a0f2405487ec81bf19e447f40a990f62114412826900b202d40ba852f02ba111405482fd01be19e433d88f7114e29342e2856b0b32166c5538365123d08960f180070fda0894422877510c60d14246805901c60e7c0ba80b501520c94535827104be187c21e88e6868b001c43181e3000e1fb402c80e310f614bc121861f0649090e45c88f71626254a0f1c57b0dd601640f1857b044a1edc13482bb02ea02a417e86790dc623dc5ff852f14ca171440283cd0d56277c1c34225901601620f1c543039906c60a881530ada0aba02cc23100b1051e141859d14722a540a18a9b0c7a179416d809901d5050e141859d118a01ca02cc059072e001c3f688050eea209442282830b3a050c0a386790cf622e433788f70c5601cc51c82d905b62a5453285c1032a0264276812b03c618dc31c85dd0c5e314c02e8417017e052a0a3c0070a86221a0a1c007072e1fb402c88050b3a09b417b8679050619bc16d812b117228e404c807303aa0a0c42288250eea06c202cc8850cfa05942c488850cf622541cb80070fda231c2a188850cf222e400383970fda07343e982e7082a090c323887b04da19ec327862b00b208940b68143028e055e2be8862828f10f4073860a828723dc45c815702aa25e4157405985ce05e402c814301460a940d18263047e13dc10e85b905ca0ffc09181468287052c0a183ff024616e417284f714a9089641287750fda19e447b89d11172181431987ed099219f43228ad50449090e136853303ae24041564225904a1dd433c88f713a219ec32782d500ca192c112867911ee10046314225868a142c02f82250485100633c88f70cf6229c200846e88ff23f43dd44158f6e1e6420a87d288e314bc4f9854a872f150c1cb88850cf219f447b81650eae2014532830e826f06ec09b420584b60812237c9d118cd08de254823687df2b141f7437d86020df2235c5cd08fd0fce2e683f287b30b1c1ec4469860e11aa225c2610e55020e2e68082882b0b1c54b440f857a2502203c1f3144d0f3e21283ce87c314645fa4397872e073400383e1080e08c42074407800e15321f0c00707c213143db826d05ee19ec44a8c4d0fa60b9c20343e18f32131c3be4397839a0f841cb80070706103e1608415152e103a20ac2e7081f1f4c06083e5910a19e433d88f7112a0a4c2b6816a872f07341f2800704d20e5c17b867d02ca161c203c2bd127e1aac3db883b10ea1d945ff43e585ce0e5e003826905ee19f40b285870f6e0e5c3e943e1800e1e641c1c99f0b0d0df642188bb05250d2e58682ae864b05d405a810286071c4438e88b91152198438f82f9115620bc4f441cd839a2204003823111050bd62c8871111ee170438988c10e3a22a40ae844505ea0bdc125875a839b16440e688d885eb1bcc20384150b221624388871d11ee22a450285c105ee10f41258204839b001c010872510fd05ae5268bfe824b2a742008a80804309a43fe40118e9e161a003c021000e004426e815d024a15e41bb857b0ef607342bb816a839b05845b4412580422fc41d48007002200840e681250c362da20e6c57b18010086008800702ba0ea424682f50b9e008459685bb039a0c92010c15d05ea15e4003857b14960084181837d07060d2c43243838042057417a8007149615ec206830286fb001c010815d05ea292c2bd83030fde15ec2bc89290fc50bd60108007002213740ae82f50af215ec1bb838301760df4455834b114217f4430437d82ba004401082f5000e15ec26e837707061fac29780bb04d205d41be82ff0ae22c7a1c1c3a90f2e1e045e483e086ef0b3448643638b22293439888aa82ff27e420a840702fe103a198c4af08e21204432430388d21e6a17ac02105ea0c0c0928880860715e401084af060611c443243038a5e1644526873d0e7222a4330866d0c6a0be445589e90e3e2b141818377105d0bd6279852f095e15ec1c187ee80431234003801109ba11cc0ae83a90042150c2e780fd05ea2b0c2dd8a0b064b22fc19242f582ba001c008802101fa1f54525840d0efd) (ReplayFast.packedGroup 6 0x27600080ad0f3602743bf87930ef6052c3c885790f1e10cc0be81bd1349052e23380070f1a15ec3c085cb084a24641df85b301460c3427b88ab0cba22b418d414584f6164420840ad8efe02742bd878104f61644003878d0aee15e43ca85290f1d02763bf80070f1a1e243c2873f07ce0f743c8878f0af605ec3c0401987fe240c2d44001851a015c00080190f320af4163892d10ae034412f87ed0156027443f80ad110605141ff841d08460cbc27285910eee209440d86790cf622e447b88c1140a17042d6896f0a220ab44d581d708da31bc35f414590ae03441e040ad903e17345d588a2813b02ac06880ad099202ac2a185a30ba209b417b86790cf619fc47b88c10d22281421685090b5a15441ff838508b9006615f82cb0f020b243be85790aee1e3c3ca832903b612dc48d881a80030a3402b809d0032215c06880ab07d20004056c917110501b613084bd02a9000604e828d00ae006442b80d100021edc4b680ab07d203443db83c107fe164443a8149024216a40b4845b08b21c8c39788f71152170417d852b04b2009443f83ab0ac6128c26a806d09ee119c5c040258b220952000c09d051a015c00c885701a2164400087ed01560fa43bb814f10ea0a8c41d88db10360f0c1ff86790cf6120c45c88f7118217044b7852b13560ab4637887b03a60ce200cc09d003202b401280ab07d6034448c83d90f710096055814b004a05143da402581a216441f580250aee2cf43d9896101a20f041ff8b84829301445f5402581a20fac2c8825502d2009409040ad813a006400081f3029202b4068814b12321fbc440864717e1055640d8505036619ec33e867f12861914348847d03fe0cec2a8414983e60274056809d003203441f5814b029205542bb8879054609b40e781c705ee1af4284867b17da236a0aac14b004221cc0a7c2611185052e1f580d1121e0dd20a4c09d003203441f5800104ca1fac0ed826105ee19e433e88b90c8a0a8c1a981a301b2287c0fb4019851a015c04e8001015600643d582a71496186c2bb885510a2214c25282030d72216200cc7e10156006442c85cb0aee214c3238855121e053c428401995ba16443f080ab101a20b43ae864710aa243c42885790956006442683b706521b943738b6511822b9c5c585a9083628b204ec001051a015c3c6879902921df40aa85770f2a070c3cd893902961e5c3c1859d013a1e442bc825c813b02742bc879303a21e3a0e1c15502921df40f18797180e070a0f1c5910efa15dc3ca82030f26072c26e857905461e3c01181d3065212bc5c4415582921df41f383dd0f221e3c0aa879b029629e43c1414b8d560da4065866282931dec0a4879b0f02123427085c90296163c26c814f0f25052e1f3814b0f2105263bd81490f221e042bc878f08260e320a5c3dd0f1e10cc59741498ef60f9c2c887810f121e1439f848d03b613842e78ba70af2163c3c9878f09460ca436e86e700321b9421682f9118205a42d483ff08c100061468057029605242bd88570f6e03141f4800082ab0f9c1ee81550f21052e1468057029605242bd8857110603441518369100a16740f1830e84bf0fa405641e384c2034405583e9084a207c46d883b10ea12ac366887f0b9a2eac2d941d98afe1e520eac0d301961ba20a5c14b061d070e3c8857902ab2f043c7414b8b2207cc1468057029202ac2bd885701a20fa415181a307860f04186802b07fe05540a5887482ab12ac23384790c4e16a20a5c83b01e22ec420741498af61e62096c5810ec1033606681cf054504ae2608ab481d32bac3cd406b80ae01ac22681cd075203a457589c90f7103a657587b90b0201a201ac0350066126a035c0570ace1e6a02fc4a707a10106141897b0442087c33c867d1172050c31b863d0bba019405f805d037e0c7c02085ea80b7317c3444057800e1f4c02b87ed00b6220c035800702ba016443f808305ce201414180e9108a20943ba844500be04a60548679018e0be417b816d04b617a403286c70dee18f4075873d0cda19d40a140eb8b82170c29c834709da13a421f897b073e1842054c283117219bc47b807312f6170412684ed028614e431f86f680bf0a0c02c881b0cf219ec45c866f11ee18ac51c80730ee625ec16d85c10b8605640ea84ed025204ac29c846d0de21bdc20b805f0bbe17a405f8179029501ae003815d00b221fc04182e7100a0a0c07488450eea10d43db865110ea119c11b84a9062a19ec332873505f20bdc51c8be302a6314c30c8c5f0d121b5c546893480b7001c02b87ed108a20943ba87990fa602a4402806b125a016c075406b8152201400380570fda21143ba806b01d70a0c2c88059061623640b681790e461cbc45c866f11ee22a4039897b0b820bdc124882680d7001c02b87ed00d61f4a054c00700ae1fb442288250eea1f4c16a801b000e1e643f680a9125a2114412877500b71644185841911b205b40bc87230e5e1ca445c88f706be22a435489ab06a617045f186b7050e14d430c805b01d502a616a8007108a20943ba80a9091a006e2c8815d088a0164185841911b205b40bc87230e5e1ca447b88a90c621aa42e085c305ee092c30480650c0a1b0431486f50a720d1c274843f073e237c1438b0d025a02fc1d9801b029102a6003887b00d716440038845104a1dd43cc80590752))) (q (ReplayFast.packedGroup 6 0x164400087d30f3202ac1f488450eea20942c088630afe21ec0a585a907fe236c056814d100a262409c8656829b0b0405583e90eee0bbc176866900ee014c08f8121056e028c0678a3d0daa09645af40ad81560fa446d80ad0582028c0678a3d0daa09640f381c512b225220a5c7230e5e23dc454866117c60be44218c528273165c20d827d0b2219bc47b82db05b228142e08be3027613b45168a09127a031a048c0191106164400087d3108a1dd4412887501221fb413d89e906c2195c450840b083622e447b867d0e521c5c38f8a050b820be45c5824d02b202760bc89208123006443a888300021f4c4228775104a1604431830f0b2212a419480910816106c04e8b8b1442195c45088f70cfa28145f182f705f201fc51640c3819e0f1a056c3e90781027625484670e461cbc39486e30cc21b6c24b88430cb2095a048c6f306f60d843918311063216ac39084fd179a1a62046c019110600043e988450eea20943db85910e161cbc39e818f0b522ba42e0836709ce1a6451d81a6805700ac1844057800200643e9885700b221fc02b808d110602440d18b2d035e1eda048c019011a220c02b885700b221fc3cc80ab0b7a006400087d30f3202ac42b805910fe023444188d10cae22e402b85cd0f6e02443f68a25043221ea048c0190f3202ac42b805910fe023444185cd00ae14644af80190dd6006400087d310ae234432f86ad073e03041d7408d803200043e980c310ad01f60dd8ae104761a6417b87210c1e19ea02bc01900ae21ec0ab801900021f4c42b8057061e1fb40cb887480db05a45984057803221d4036888300fa1fb400c80010fa61e6442b848d08ce015c0558541062a04e203ec01900da220c43a807d00321e6402b82c103e6123400088570fa602ac3ba88250a820c542c0886318220ca404681c1035a1a2c3528a7114fa176203ec0190f32015c0f98467091a000442b87d301561dd441283e310c6150418a8329011a1a2c35286d7068201f453e8c0508f2013c0d685d8811b0ca4048814c80db006442b80190c7621d202bc01900021f4c42b87b7036e12ac179401980020274056805700da0064166857709ba02ac525890d011a21e4010887c811b15e4046816709e621840a5888082cf15e4198408d8f9212243e8401980da015c000809d003215ec12a808d015602b40b385430af215dc42f881d0fd2060c43e8155884a05520c1c591176a05140fa8439117223dc39787170b82063c2d481d709ce106c2364167811a15dc41e881d0fd221e413682f70af2132433c867d10be22e432287170e3e0394073818316e504461bc826d0eda20743f48101176a0bdc27c8507087209c433d40198002027402b806d011a02ac05680190b9610942bd857902aa04443d684890f6904460888c3882ab172c56341118a5e09b432384b1173a228c27b851f0a2e152c5378703103e19845cb40198002027402b806d011a00643dc857b139e1fba00cc001013a015c036808d003215ec12e40198002027402b806d011a02b42bd85790df6044400c814b82ce0512088c0ab04ca30e42e78ba706f20f040888461085a2ed43ec874b0e162db2046cb6901561e74246808d0faa172c212857b158e24aa046c48d01561e74056859104ca1f442bd8ba70b9e13642bc87bb0f92076c45f814b083a1b1428984b706520554295855f09ea1574046824f04ed055624e85c08297076c1e08111096e0ca4230842d140a1cf439c866d0c6a2442036c057013a02b4055814b00da067c43b406d8296000404e805702aa02ac056806d0aee067c43e857b0fde02ac52588d3110101b6000809d00ae05540a582030af601b412ac5770f65091633b888480db02b403682448307011c0c14245836e02ac12a85cf0aee21f441e881d0fd215e413d88cf1146217c32b865d09ee22e4329871f04c60984073824500ba23e212ac19f1101080e0a58001013a015c0aa80ab015a119c2bd820304aa1ed43dc879f0b9e109450e88a313d213dc32e88ad176611ea12ac0ab015a12ac0db846704d61fbc21287bc8407000404e805700c605520a5c001013a015c0aa80ab0b22052c2bb8a4b04061da440c883910e221cc2bd87e706c6293439e88a90cc219b417c89e9105e1c7a101c001013a015c0aa80ab0296292c2bb82030a0621e2101c0ab1496080c2bd87eb0af2095443042bf8cde1b8c47b82d90dba2f8c5f2425f819e005a0a5c0010296097c1624271912a069c34c425f8f6212342bd8c328297000404e805702aa097c2bb857b0f661fa43b6883d0295097e000809d00ae05542bd870d04bb1e7c2bc87ad04ab059c22440198e961f641bc85910031055605687cd015605543ea819f8b961ea20aac15514962da410187d082ab053c3ce4057813a015c05580070af61f840aa819f10b215dc429825509ba0dda12ac7ab0562191c42a419f800e02ac0cf87ab1496078e0108854838723044578486833f001c4e78adc82ab001c2bd87e1101a20b43ae80ab10a205543d58a4b0aee15e442a8853109a168419986ec82ab001c46786571172289456e414b8b22233c40381f50cae1cbc39e88b91716067c38f40578002015c3e340ad87da02aa04ec0010efe02b43cd809d0ef615e43c7857b0f021e243c2873f029605ec3c8414b8af21e3c003878d0b96109456384890f2d) (q (ReplayFast.packedGroup 6 0x19ec13d81a716f623d447b88c1169e00740c985c1014e177c2738402838716443dd87c901c610cc5ac416f81f6216c3f280e3177a1f2c06b890b03a6311433c41118a36121207ec85b0fca300c434405d808e017407e800109ba05d40a782f90346070c33d405d81fa0a3402e83e7008e000407d857b059e2e9c2bb811118761ed2088c00101fa15ec2bb816f0f6604443e0416f8af216443968a4d0f4e1d0c3d187ad0e7a1cd445488c116220be417b818f02de1d7a07ec0470002018c07e8b690af61eec2bc81830f91075e493810181c6040207ec4dd0af603ec06b80fd03960b240e982a30aee15e4051848709ee075c3f5886101c605d449282b283af075c3f482690f82038c0edc1751369075e2c88a22815f17ec4a94063808e00042bd80630aee13642bc80af0f661e7c3d6818381c60ca40ba82f90cf2040645c86b1030502be2c88261015e0bdc33c88f7140a170408087c10383038c0268bc48203098417b867911ee274445c8ac50cfa191433d88c113560d4c29a822b050e25bc071836707e2204434c84b7136d02be3f487e3009a12dc194817505fe274c33e81a30d1e23c2031c5770b2222f403188790fd612dc0ed8b1918b1018e136850904ca040202ec0630002103402e4063808e000403180070af6059c3f04063838215ec05780fd00c502be07d80070f8e215406b81d30aee15e442980af109907062bd81c1000e1eaa0e0c5790aee001c3f0884d1806214a0d3c6771199059e0ba80b314f5011e2bc80470002069c42e857b02cd069e02381bd034d06b62c88a99106a1cec0c085b0834f053c0004197831e30fc41b4167977a1f9a0a7c175016629fa023c579008d02e647b88b90b3a0b8451c4047829e21dc3ea80470002219405c87b9059215ec3f780e302ce2c24437416787ce301c2bb888110fa0ca44ef81d10dda15b417840b9829e00042bd81670fdd012e02588090171059e4498864829f052c3e6857910ba011c0a787b102ce2f044334183975a254a0b3c2c907ce15dc4388c07090221ca0a7c001009a21740ba857b176e1f9a0a6c7c90f761f2c0718b08829700044ab8a9f0e5d051e06980cb002d050e40887d90096205206cc4c314bd02760d98b5280af10cc5c640478002011c003885910a2015c429857b0fc22ef42be884c80af06f423384a900ad02360db85d280c7001c3e3405d9796213a025c0e3175d011e00080470096001c26f80fb0f8e216442885770af615e442987e1109a119c2548b1903a601740d1805680bb0b240118aec80af14344f6404b800e078c42c4047800e2164428814f0f55006607188b904861a7c1594001800200643cc80ab00ae011c025887f00c6017421280c280c70064441804b10fe011c0d187990156015c1f487770286023426d8c1900c6052c24384f7031e0f0439188b9013a044c2ac855b00aa0614232409d800200643e981d303ce1c5c3f64063883a2732025c0190002015c3e9808d029a02743db879901560fa4212814b00c603643f688050322150c0238775104a221c0dd82690cf2296445c866f11ee051c51c8a950095018e00c809d0f6e02343cc805700021f4c05583e9029a10940a58543008e068c4228775104a06ec13480630fda26840e982290342089c29f815710f61344228415785ee19e445c871f0cfe1a4447b852f095e110c52685c50a9e124c2b5815907120e5462e4063884a0fa40a581910eee21143ba85810582079c43181a10afe089c43d86690a5e12bc19484430df211c42a7854b05be0e141c484fb00c6252204ec019000202743e940d9800200643e9880504fa011c0d181e70342087406c830e829b00640108882829702b446d86d48287006400087d30f6e02760d78046811b011c00c800100bb1f4c0de88748097050c0728aa8808f012c00c805d011a00043e987990156015c21283e911b602b436a81c5165a011c43f404b80321e6402b80ab011a0fa4025800100321f4c023c047048a1fb202ec0470032000416887b70fda015c3e987990156023421283e9013a017409cc0c310fd017613684c914e619e433d867d11722254322871f0532303c0ff404b812221fa023c04700321e6402b80010fa602ac046842507d2236c02580ad0afe1b5443d81e7038a2cb40d0887f043a0174402827d01b30c4c532405d8032011c04687990156012c02b842507d2236c05686d5038a2cb443f858110c615fc43d8329095e079c0d084430df21934297821d03220b043bb88450eea089c3348269048208fc238854f0a1613ec16f838512920174031c45f01b227842168b5d07ad012e046805700321e64031804b10fd018e05583e90121012e00c887500021f4c031830e808f00643cc805700021f4c055808d084a0fa446d809d015a1b540c887b7108a1dd441285810186218c43f826d099229cc33c867b0cfa23dc44a8645052207e40ff828112f224041268047009610f42f040c38b9a2b1a056c32301850276046801910ea015c3cc80ab07d2024443f80190f6e130c00087d300ae1e64055808d084a0fa44228775104a1c2c53986e10cf6225414a4091884a1734292408d8032220c2c880010fa621143ba8825011a1fb413d89e906c2195c450840b083622e447b867d0e521c5c38f8a050b820be40c7824d02b2139c04e408d80ae024404680191106) (ReplayFast.packedGroup 6 0x274011405d8af2008c025800700f20b2400080fb00ba0eec06b81cb0b92074c35588050af615dc0fc85fb00e5017600080230096001c03c82c900ba2cdc2e4857b0aee01f440280af14f2167441888110ec221743f1885f050612a446686790cfa22e433788f70d1e01cc51c897b17c6170c2e081dd01b6088c218849501fb294c5c9833e815f216c3f2818310d101f61738369077216da02ec0230096001c03c805d015e01f440240af859224540a3836880bb008c0258007000202bc4028079065a04cc07e848d026a29e442e83910302167453c890b106220443b087e304ea19e4340805d086223dc367832b0b822234342842a826b135c42d87e50032249a099c57f01fb167438784bb0a0a09a43668b2310d102be03c82c905ce1aac4828135015e127a045c39104e901e60b0809c80c7038c3aa405d850612ec1c8859d121619e433e8275117219bc47b868f086201cc51c897b0b820cfc06d81950a5a2e4a003c0010af215dc003884d10a60ca40eb8a82809715e401180010096017440280630f5a001c3d5807902aa070203cc13300c7018c03c84d90b9214642bd804d02ea167417c89b10cf219f4340866f11ee188c36785c114ba0424295828301c6157416d885b070a04ec22a407980c601e403ec86114f221aa03cc06309920502031c06302aa0ac2031c80b00c615ec2ce804d011601f2031c0630aee298c429405d80ba1eb400387ab01fa1e7403c87af047a07ea03cc0070f56172c2128577158e1ecc03c87b481fb0b9c58a8b3b0aee30a202ec05d036a03f4026819f0b922b1c1ff81f582ea0be433e86810c461b3c08480b30f9223bc3e5419f83ea03f432a819e83f30e3c3f240fd8b9610944518577158e13dc07e81f5880a1f4207ec4c904da0bdc33e867f0c8a1a44521854b0a5e06bc3e7405d85ce2c5402e857b0aee03f41c781f910c2300c43c405d8b962cec40585b7185616d420f85170bc5012e01180010096017440240af872210cc13a405d80ba02bc3d681c18f5e050e0c08a86815f01340ba857b015e29e44d880e30fc90506026859d02ea07044e982fd136619e433e868111ee188c32286cf13a204242bd81fd003a050c03e8a5d0ede038c1ca860310b6050422a41c184da30dc53c8860815f023442e407d8f6a21843f5804d01c605d44918a3880bb01742bd80af009a01f40ba859d05f210941f385cb0cf219f447b86230b86042421680a308ba266440f839b064e228c28a800a815f1eb4057879e80fb15ec026859d038221843f580e300f90706026808b84da05d421283e70b960bf433c867d11ee188c2e18109085a028c230845d13320dac045839c811b0984459878680c7001c42a405d800e1eac428804d09861eac4768850809707d4025808d0b9205d402e84050f5a018c06fc43301662ae43b18b4e811b07d4025809d01be02320cfc7c90f9610cc0c08832828b1f245ea87ca81bf05d417c86790cfa23dc31189d11562017406f8a1d0f621eb40a287ae813b0f9c0cf408d8f6a1f440468872809707d41738b3b0af6027402585c9185616d42db81750a2a1084544883f009a038c13089b280970b9c0fa8b3b0af6027402587af186e070442d404b84061ed4430804d01c6012a101c1811862080c3d680e3086620245ad85f116dd080e0c0804d04da20cc4e9843314cd07e661480fd0c8e06044458832813b1f9c3cf87e5098601340c0809c83eb15ec00387ab109a1f846018adc836f172c21288a30aee2b1c27b87e90fd605d4257852f04d22ce42a541b5800e1eac3e380810562195442a41a784d206f46174177837a051621980b313c60a64022865f0cba189436788ad020609e45a5845301ba11a419e833b08f1037e618826d009a05d417f89d30cfa06dc3118867016605da031c7af07ce1ea202ec79d0f9a011e261804d0139008e06f804700461fb400088830eee21143ba8825036a215c02e87d304f6018c1ed886d03022e342188b4f034e2dec05380b70352179c0b7406384f631bc0a2405d808e220c02e8063038619ec46081cb0042063c43f84f703c7136c24341c3921600020dac883081a00020d2c18f0de60d9c1f8891281bf011c01187ed11060174431832d034a037a0d6c10107f205fa0d2c001004221fc26d892702ff040400c832910f5037e00087ed01c61edc026807d82ea26c2011c581008e218c0008883108a1dd441280230fa616440ba80b3029e0be433c867b0cfa23dc44a88c1184e188c5028293031e2ba420d8103079615c403e402380ba011c03188630afe21ec0bf88570652000407d81cb05760a8c06980cb0daa079c0ba80230946136c43f844301bd05fe00088830b2221143ba8825034a05fc3e941a591060aec0da4063808e1edc0008175008e220c40d867d0c8a188c33d88c10c9e098402688450eea209402189b10212024c031416f8a22140434e414b834a2b440fb84a30d36101a031c18f0de62b84574851102821a742f381a503ee065411f4027920a009a02ec0471106052c43a40578bee1a841cc40478af2011c00088650aee21f4194857b03ae1fba023c0470002017402b8062815f0a0c05740578af215ec26e81ad02de060402b81c30776072c16485d50546028c24384f70ab2086c01f81090c42230420985ac80af06042c88057119a1f8c40887610cf2)))) (q (q (ReplayFast.packedGroup 6 0x1c01f87b70046009c3e9808110ae016443f85cd108a20940008041071621d2020c175017601640de831517460a644be80490cbe197431087350d5a22b403a83b50e2a271c2b5856f0742105c254847b09fe0a3c12d8af3024a171a01fc007004e1f4c2028000804f001c01180410086011c031802710ea072c63082a50c860ef446b4027804e20142ce8007008e010c031809d0fda07cc020886d108a1dd44128001038619e433e867f11ee1a3c34885c3101e10c40254027800e011c0218063004e008c000804110da060400c87770eea209407d8ab900f619f433f86810c461a44367880f10fe00fc1ff84290c86113c22a84e5085a0e145298247008a0a940e48aa5041e082c10680610542023c26782e4808b028c1dc8ba5020500fe33e86230cf223dc0118007008e010c031809d0fda07cc000804110da060442288250b6e16e45bc8bab0ab204c41a482a50146034c0848103012e1b5401f8045009215b41428215135a07a45f1887a808f001c0218001003203ec03180470b020b4c482883b053d011e00380010f6e0134020886d0302023443a40438002001c020886d004600641e488450eea20941738805008e010c3db857d10f62394328887e80872ae433c866f11ee020c33e862311721a042ce8181009a09844e080430f4a26cc052875100f1020e2ce8127086e25e416d407989a603b410f861705b20a242ee4063800e01040ae8856808f001c01182e7100a0004020886d030200644228775104a21d455c80470cf219f433f86810d1e1a443678b4b101e16043f6804b8b3a23dc2e085c3117202a40398a3909522f8c24a853503ba036c07e4041804600640038777000203ec020808310fe016442b842507b60efc0258a85064216042208899013e1c9a025c0070032008c020808310fe016442b83db084a0efc58b836f0b710106003802305ce201400c87770002242c33c804110ae0f6c2c0804a80830104003802300020164405887f0ca21eda020c00700460b9c4028019000203ec485867911ee010421283db162e0efc1b5836f00c621fc2e680b103121174044842d1002158a031c00700460b9c4028001121619e447b80190eee299443d857f009702e43f640418002242c33e86230cf6229c33c88f70cde001c43a81750b3a00641e488450eea209442b8315016a202c1928109076201242b983a305b20b6c11b8a9b0082087c04c4019800e008c0008863009620140a1886d00c6020c00c887e80c7018c02582e8803301e40258805000e00641968863000222141348a590cf221ec0d6857f0fd901e60258805000e018c3e9827d0b3a0cb44318775104a00043db804d103609840d7889d089619e433e80a7016e14ac45c866f0c8a052c4a982d903fe07dc001821f0d0e0792031c04b100a001c431806314f221b2031c001000e008c0ba804b100a167400c832d10c60be433c88f700c61edc0d686510fda05ac43f4063809620142ce8007000205d417c867911ee1704295867d0c8a188c011801910c60cb43ba8825009a09844098043029626c44f5885701ba1094001863d027216745268a95099223ea025c019000e00044318023009621b40c0843300c631841ff844f07f61b4a031c007009621b443188450eea209401182e70fa605ec3f6857f070221ea025c04b000e1f4c00080b302ea006419688630046081c17c814f0cf2068c0d68b2d0fda0f9443f404b800e008c00c800105ce020c43f822510ae10942dc8bb904d204c441d86ab054a028c0ba82ff009619f43ed87b680bb022c4364019800e21d4000886300321f4c02e886d030221143ba817680bb001c43a886300321f4c02e88570046000400381bd02ea02cc14c865f0cba1894456810301c61fb40d3887f0b9a228c27b8257061d0176000839f04de01d200cc019000e218c011805d10da066442b806305ce0fd2031c433000202745aa87ec80bb008c00c80070002218c4228775104a03ec02e88050b3a018c03c8175010e1fb414180e313d6254c12d82670cce19ac339862512f60b6c08381030442049c04a8b20810f173421282bb010e0a8c1e281c913fe0c9a043c2bb0b9a020c06980cb053a1b540f381a1010e228c2788557045a2eec108407980ba2014003807910fd027615d802680f3001c2ce887510c60744000826905c60c3c3f64063800e21d4000886310ae02d44e28a9f0d5d01760118019000e0004173808310fe089442b802704d205d4025c00710c6000415d87ed01c60cb417e89b50cf2028c0bf820f0549006600380010f6e036443a40078af20174003804b0046000403c80630af600642e48577158e0ffc2148421029a05d417c81f50cf21a0401786cf013a23bc43487e50652040204ec81110b61f8c42f883f089e115447a84e503be294a00cc57b09ba006405780d7013a21aa06bc57701be02be2bb80d680330cb43e487d10f961eec057818100321b240a240df910a19e434086cf01be06045ea40df90d20ca4257844281af216c430885f04d206041c884af0a5e0822057c10d0f95018e03c805d000e008c0008919014615ec2bb8155015e035c031883110221d84430885f04d2055c4d040d78af606da057c7c90fa21eec071826903b501e602e800100f215ec0a680af177a059c3e440af8f761f8c06f87e4813b08f43f54079800e) (q (ReplayFast.packedGroup 6 0x5a44f7409f801e0014006803b80061c1a008c74d0af600445518776802300ec2bd87770afe01843a98759005a1d0415e82c10e921d1425a8010813312b444f40618002018443e881d012f023c2c4406180c221a400080b1013200040308869084a027c1f488a309ee02d404b8878816b01844348425013e0fa40618524812f018443480f7098a05a457b8096816317341188878813f023404f887a815f07144a840a780a22f8202dc1e700b502961ef83c0813f2a8c3ca4061811a21ec04f80610f29027e22280aa813b1a0c55c409b9542161a04cc85300070104001409784d216345018550812b0d7400a800b00260c241df409185320a4405185710cb5023e2c887110e3a1c4c47b88a9118228142e082f7031e151c0d2402380461e32046c5830001022e57482f705f205b45ca40898cfa05940414087857625b2041c5890001020645a800080f70d3c1ad852680f3104c0c540759432162a039c0391615001e130800680d7061c0554069865212cc24d406384b60bda030cacb0b110176190811080b707141094059837a095a024c87f0fd609ec44b4047902e290428a8872808b2d344ce4043837e11da020caa30001000e00085891566000a01ec977090d000e00d80430046000402c803d10421dc442087b50b121c4438e871311ee22a445380030fa2072c16380611006167417b85c30b82031c12c825b11220104268887900b614d43f5858110c20a8c1cf8a2d01460d92020cb430436014400b40038002162438988a70e3a198438888f70dc601643da88410ee2208406089f7189e231c4688049008a225c20b840903461a6418683170ada15c413f8115000621e431e84b317c614d40f08498807b010c01180010036010428c85cd008e017403187a70e861e8c3d0859d0b121c4438e871311ee22a445385c30b820bdc17c842d0a56092c12c807f0ac6157c1cd84cd151200f43d984e500b6030c3cf83ff0c2a0dfc3d640638b9a146432882e90b6901762e68519018616d41ff842705ce01744fb879c80bb146402e4061858e045a02ec5bb09b6181a021c05d008600fc3dc405d80861de4414884900020734011801b00ba1fbc2c483030faa0b1c4e4405d80861de442480010046162438e87131152198445382f705f2096c629804900ba1f52024c0c106fa0112011c00100462b243be4047883e030a011c023003601643cb85bd008100a60af85de8037006c3c6803f10a20004406875d105a00a43e381bd008e1c7451740479152198417b82f91086096c629402990a200a43d582a705ce1fe402387e1050616740258001097e161c388871d0e2619bc05488a9128625ec17b822f0466095a023c7f90b3a00043ae882d05521604426857f10a6129c2c387110e3a011c47b88a9009205c2025c00109720e0a024cbe3018e18e4458404791ee1b8c5f182bf0dba0a240f0402990a200a4000401b8036011c3f380010092058c3e640498036010400080470fce00fc021887700b221cc41c8769088a01243ff804b1376016e141859d0e221c7445c88f711520bdc17c825b02da314c30c8a3900e61704248805a80930b9c235401b8036018402084450091012e02c859d050604a2024c00100b212fc2c38ad90e221c74389871b117223dc45488a712861a4c56289d100d60be200dc04700c2006c020879f0002010c3f7804b08fe1f5c2ce80490b82269c39b4049800212fc02187ef009611fc3eb859d00b21f643a587dd000211142c387110e3a1c4c47b88a91286031c17b82f9049605b430480650c0a1b0437a80630a7203ac4c0828b05122a4a00dc78100c201040008a2f0e3a006c024877e8037000402c8797003628bc38989430e3a22a4388866f07e61e0c2ce8283015225ec23384a705ee08bc5fc401b8f121e1439f879b0b22000402c88d905ea1c8c2c384a70152006a030c12b0001011e00080750b121c7433088a90e2223dc41c88190ed2011c3e680c111a20a4c17b82f90ada17041258c1f18a5011e000804700c201d401f87b10582168c2c0857f00d221c203ac00100821624559871b0d261c74454871111ee01e4389406b80d601d203cc2f705f200044e88943114e0164222806b025a01d60b68179062a12fc031825b18a61834300833f14e2015c05f8aae80d70c544e2813f12750186030879280932f240244061800201842c3871d0e2622a44a182f70afe1e54031c93504760632030c4a703b1011e0118001008e2bac43b40478002011c000805d15d61f5202ec001057a01ac575857f10f9013600680050dd1012e00080478182011a024c661052d011e25f83150b0e1c4c4538045876215cc44b404395d60002020c0ab02ba1e3201fcac9000100a642c80278b22143425f889e804703a400040198a5e17b2003c2690f6900060118001000e009c3e980410086053c0d18019165a21fa00cc0070002008c0ba80270fa602cc00c886d119a19f4311810900921a043678b4b0cf223dc4228775104a150c02e87f3111a175c21b83ff151e111a00cc0430002001c0118175003200fc013877701f610941ed8bcf018600a406a809b10fe1c9c134842d05fe15f433c887b11ee2af2021c007004e1f4c0008023016600fc00c8875037a069c14c887f114219f402188cd10d9010e1ed80908083001c01387d3000202cc0ba8206807f) (ReplayFast.packedGroup 6 0x217402684b300a2161c08480b113b61fec12c805b01e2043c13480af001a1b0c26d80a680d702cc000806b116a0422035c001097e0144026405b858225a402d809112920bbc03b805300d6047c040810880b70b044b480810212047408d8053024d01462c380b10ff602cc160805101e20324077811d010a016a028c5870e3a198445480b30582029407a80cd0d860244028812102d201ac4aa807704b207ac1088005078503362c380b10ff61c7433088a90e2223dc05988110ec20be40c88169019a028c14982990ada0a040dd8be3029503361608121019a014c03b40cd83ce089c0d081c50291029616080cd12920be40b4811f0236014c05188c9014a1fea066c6c301220fda059c003109902964b482ef00ed016e050812f12d201da02ac2c103ce07140d0805b049e015407a82b905de306411640918192033c361404990b2033c37f400d801a21540598881116a041c410877101220124066827b01ca059c4f3800f10c21e5c3da84a3109602944c7816e819b1fac066858110c103360598881116a003442a8091020e033405183c0819b024402488210ee2162462788970e221c742b6857104fe1b8c47b866102f2053414b829910e6068c0dd806117c604a40344091916a003442a810915461e5a024c0b31102003442a85830122011c40f80a3009220843b882a9009a160425988610b0e26e4388871d0ada15c413f82810dc623dc330814d17c601a414c81bb0251024627b80b31102003442a88b5020e11cc0de80cd0e3a024438940cd9096161a059c19d019a1e5c05981750b121c7438988a90cc2230417f8299052615b411d85a6819b003442a80cd0212315c05688db02fe005c051819110421dc42c48a07189e1c74389841b0816055633088c105322b840dd815482ff003442a817b82120f02055c0ab024f049c03b40cd90e6212c06641799152206c3da41778082006a0b7c0c904bd03962c4871d04f620843b888a90cc219b438f80e505260a4417b82f9017a06a412d814b8bbe052a096c109020e236a085c0671326025406c410180ce00443da40cd8a1a06f40cb4079914e250c5824039897e042c03c81088013072c163800900a2029c066821704e600e2065c2c70259030e0dd80288183041c2d940a98152215400084c502021552054c0c101521eac2268000815302a406181cb03c5030e00080c1015213dc28c82c310b1030600080c10f1a02a4008880d0186121c242803d03960db43d5816f011e05da061c01109ee146442c8c3d09961eac0e582c71321030605480cb018621640608857039601840b9c4f70e4a063a065c7ab04c2000406584cb158102a604680a910ae058601388508153006c42c81790a8605cc0bf816102f205ec42c808d10ae150c42882e70ff202a402687e082ff060404689ef10ad05ce428808d10ae13040b9417b811a215c42884a70136006a0bcc00110aa0404428801b09722afa0bbc975000105be0008859158e2a8c00d4163829a1d9a0b0c85512e616d42db8c2b0a2a0582065c4cb02c603ec00d816f019621620b1c4cb0046058c0b9c8510b0e1c7432481b304c20e4a0b8c125021a00ea0b7c80d02d7023c2c34163901a032c4ba808f10b1032e08280ca82c304942f1415f829a1c720aecc19108d056e2ef81328207000c3e3400f8206003a075c10301d5022e081808a82af040c0b741558206229202bc10300ad04de0818136829f040c102414d82061c2a0a5c10318a5051e08189e0828b040c4904143820618ba0a0c1030d3904ee08185e88273040c30240658206019209ac1030d3104ce08185ee8077004c00a800b007504c62b882ab00d104b60e588908257041c2db41298066056a02ec34f00b903e625480f88157061c0554127830a02aa092c41f0155046620e80aa822f0f6c055411588ae02aa088c4230155043621380aa82130fa40554107884a02aa082c5cd0155040e04688450b121c4447b89d0820309a442a400f84f6161c5c189b90e221c7445c88a9001e0aba02fc59100bd03f62b486d881ef09443ef40f38b2228142e08ae10de6063c1f8836708d9033615e80cc81db01b401b40a98b3a242c33c867d0152059449b40eb821204140b989ac8157023443680ab0d6902463308943012103a607a8076801f003c07940e381a20292015c1bd04710016002802a81bf00145eb4055800a015206dc00506110366002835680ef001403b40d784a207ba04ac09f006d00ee00280410dd20d341ab83590156025401d40d585ce16da04ac44507d20f3c04a40d3865212cc2214061937e0182065c21900c1030e1b98060818315dc03040bf93b2018205dc48d143502e64d78060813f07a403040738a760182038c1ed00c101be2be806080db1354030406789a20182026c57f00c100e624681f0806f1284030402d891a2222008c4cd00c100160008011000a1d242c487530eb200b4181400f82a20be2002c06700e201bc007892f000a2a8c3a083e901a200dc01c811900e61d142c4871d115201b2007c3a9013d00361d48002800b02ac4f7800f009a001400681810e0102de11c801f08e902d613d89b880e70344163807281631674388871d0cc222a4337827d138500463a6857b00220ad43bb800f016202ac05a40b18eee003c04f80b1016b2a8c02640b18eee00dc01c83e9023e))) (q (ReplayFast.packedGroup 6 0x22e447b88a9128600b40e9803d0fde013402c898700aa1f540d58018807b010c17b82f9018e096c0d88138803312fc2c3871312861c742fc87110dc620a423380f9148e126423a8865066a14dc18681170786160405180d10fde03ac00c402d804612fc2c38713128600f4233898708ea068c186807100b2219401687d480e312fc2c3871d115200bc17b402d822e0f0c0d0802c807b00f4076404b8046000402e80150f722acc0118543005628bc43b4015800213dc1ff86ee802721dc42c84bf062a01e4389858a8017046408480d100160054009804a80bb0464001405588ce02da017c267005d00e61608038806f136c02a402b88e600aa019c20101ed00c61a8805c801300c401989f10e95000e0018071000205840008009013601c4000880d0966008604b80008013006403d80710042021c01f87ab0eba20342518009003e1f8400084b30099007e00e872f0e7a007c2c885c104f61c5c2ed848f01e5007645486610cda0bdc17c88ab13d21c7c38b807f012600740a882490326056a004c7c7006e0b1c0e5807d0012029c2ac80be80fb1f1c0e5859e80f70004038880d0eba015a010c02100e101de256838280e3000442c8081004608c40434043855a223c0218b0c80d72cac2d3405780ae161a034c10900cb04641e040478a1228cc0c7402b808e0f844404023820a008c0928ac702ee00ac084806380820062015c10500460494563807b020a008c0928ac702ed008e0828023018200ac0bb404f812a00f6037832c805700ac0828ac70a3200440868107007900ae000810500c62b1c083817100ca000c081875d101a013c01587aa80cb018c0828ac7020e000c0544063820a019401d851d00c50196082851500c703040bb402b8a2a0d440154035806a1f5202fc2350545007e33288b9118219e400f4053923a022a01cc0ab0242046c02980e8805b034402081d4802f1ed4006c065001a1f440168881058e023443f801710aa0344151896d034621cc4258039142603f200bc00d0fa200b444082c7002e023443f81f30752106402f88730202072c4c8405f897e0c54038402d805a01a200bc06b0f2e01a400b8881001a1f44016c2e700c5005e046887f011e01ac3cb82c70b46017c03b8017005a14844b680d1010d01de03589650f2d017e0358797011a21fc065805f10e500b6046887f005a023443f8077187900b625182d7005901de0358797011a21fc27b800d0fa20b1c50980cb039625b44b280d1002e215416b848b0832128c18680718d4e161a006c08d001a21fa014c51100520242035c17500d501b613f815480d7023443f84b3116d01a6040808d10fe00343e8806900ca018e163835500c501a6043806900cb01943cb4069811a21fc00687d1021203441e0810705d50196485867d02ca02342c4887e80c7187449f8016809f057c07f404b81b60f0a022c0a3016900de05487c68057136c01e4019800222d400c40238a2a147401d4019800200643cd873f0f0a162438e87131152230400fc06305f205b402740198046041c00c8793003e1e5c00084c50b0a1c744548023020e00643c9801f110a1e5a00fc105158d00660118107000211cc00c804b0f2e041406084f70a2a147401d801f0efe03543c1859d15921df4036807b097e045c2c2832d0e2219bc47b80af0b821e042958071006d007e00081bd097e011200cc001094e161438c8691003e00643cb401f8002129c2c2871312861c74454871111ee1b8c358866f08ce11cc011810707521e1408280c1025613dc28a851d130e11d401d801f03560c3401581b300d601dc3bf829b016201f43c18069015e031c032408f801a1f42043c00310a901d628488ca80b701cc037832d006d013e17b826715c204ec57481571212050201ac747011a1f4c3df804f096600d402bc71311821c74454871111ee164461e8a0505ee1bcc17c81530a220fc40a7404f806a1efc0474035811a16243e9402f810e119c25f826104d2096c02d81bf035608ec2c38713128611d423384bf0b0e1c4437180350dba1c6c34986b111720ca4180831100ca00bc1a1805700ea0e640ac834b0d4500be25f84670b0e1c4435886e306021b740328329092e22e4017804f00ea0274052813107a502762b983cb055d01d619487c507aa0e9c2ef80e70265013e017831106020ca425f8147009e2c3c3e286b10e2228ba027c02f0c02177c02780dd00ea0f4a02dc05b01660c64188830104b609841948467097e28bc38887130e361ac437189430d2600d44c3834309fe02740278a2d06521f141ea83a501c2051204ec4ff06220c042ff8601013a2c3c1d287c48167021c134831107321a8c180825b08ce12fc51787110e261b8c47b8943006a261c02b809d0876166c2e140b18f1a045c3c7409d89fe143c0a14087897e0272032c329092e093401a8087025218f41d3806507a605643e240af8506167416d83fd177d02962758b008143154c08940918b26165409a4087892e126c12681e0810b2f04084407b8842149203bc421077d01ae4cd807a80b7253c4a18713145d014608383c08037160400082c101f601443e4806b0036217406880c5054604240d1849f02fa03c405084bf00b6013409185850ff61c4438e87130b3a19bc454894305ba0bec119898680d7021c06880b280a3000416080b300d6) (q (ReplayFast.packedGroup 5 0x1bc196800500ea001c2aa400580c6041c084807d004604b4033801100260184042800500850046033806302120d6c03280d90122027c02c80108027015402e803a802314fc12981128017013400588250fb2004456487a2802320a42c88307060a018c02087bf04f60cdc035865709ee27a40d18060801b0084006400b80160a34000806300221fbc3bc800f094613140478031003a132c3dc80710026068c01389e90dfe195c06488b900d21c5c0178acc802704241d4803d0116004c03488db0092027c050804e803b1de4005827b0106225c388871d117222a433087170e3e2ca417b89e90492024c09b401180c6002c0008bcb003a007c0d18011019201ec3cf84cb007d00460d180010b220a340348011011e14240128269008e04f44a34011821200440188a6f010e016c039804b033600cc368801511b5007e000828d0462023c0b9807e803b09ec00e81a313d200ac32b88b90012007a00ec095007a13dc0c787230e5e22e4004801c812b0004251816a80eb132c26280168057164403a400b811a013400540278056009a018c031004d017e02f8026806f00dc01340918216009a045c15d004d02260658026810f1a54013406780ce009a030c061004d021605c802680230044013407f817e009a03ec0ad004d01ee0dc802680f30c8401340719326009a02ec517004d01660e2802680ab147c013404b8646009a021c485004d00f624380268043136c013400b807a00843ea88830f36002c44188810f36010455b87b8801701043dc84cb08c6009c068806902120104008815d039e071c06f800b00b601cc06b80148083009c06882c712d900f60108aa3110500be0e9805a805b161c44d8b9a804f00040168027005d002e088800a805f00f443b802f0f9a20643b480010106283c627871d0e26106c205866111822b8409a80c3108500fe130858712aa1c743898661118216bc09f87f4803f000400f800e805f00040bb802d005e2a8c3c980d101c6217404283c0805f00bc0838c5710ed00be0ce802d805a00fc43b87d500821e6c00087791052010c00787ef00961ee400d85870e3a22a417b804d005e0002025c1630001010e25f8000807f00b404080010046023c000802310960e0a016c02d007b00fc0448ab905ee008c1348016805b0004016803d156a1ee201ec02d02ee00f402182c701a210bc0be8108808700b401e81750f3500f645b8000805b000425f8876803320a43bc8018805720a43bc81c50f7200662658162802b004c2af81150ac1004e011837100ba005456684f109de150c0158877000213dc1ff80130096008c25f88290ef2161c388871d0e26) (ReplayFast.packedGroup 4 0xc000800500ee0014226800500c6001c0688081003a004c3a187a30176015a003c005089a005c03180050012002c25689310e221c7438988a9118200340228007002a1ee2003c0050012028c00589310e3a22a438988c1000e00363df874700a61f52005c0050012028c01a800d0e861e8c05d87b90b0e1c4c4608c2715d2106c005400d80c60014047800901920ea400687791052012401b84b3001e1fba006c005001a002405184b30b0e26e438e856d0cc2227c14c84f7034600f2004c063010204240288009156e002401080110032001400484b5005900460028081001212d401680108013002400bc0050102008c03b808e802b1fbc069801a801308c400280090f3a1ee43a187a30176161c38e87130cc2230401083ff002d002600280630102023c0348109001a007c0d1803507820f0c1ff8079001212cc01287ef007209cc29e8014804b161c38e87130cc223043fa4009800a0aa413d89e90cae22e40048361105212cc007402180c602040bd401f811e0034031808100d2022a00ec06301120b1c02f4017989e283450385ad017a00a2003c005095a142400389b88027005c01187b880231f5401187d08017162462788970e3a01b438940078ada0262002c003011a000400588b50046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478469 : (runProg 6 (evenMask 217) (s2478469,get4 s2478469 0) p2478469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h22 h28 h31 h32 h36 h44 h58 h63 h64 h100 h122 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478469 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4060,(R u1 Z6 1),(R u1 Z6 1)⟩,Z997,Z2330,Z3353⟩,⟨⟨(R u7 Z344 7),Z4163,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1245 57),Z2580,Z3618⟩,⟨Z557,(R u37 (R u1 Z1666 1) 37),(R u22 Z2762 22),Z3830⟩,⟨(R u32 Z777 32),(R u101 (R u71 Z1999 71) 101),(R u123 (R u121 Z3041 121) 123),Z3943⟩⟩,⟨⟨⟨Z61,Z4095,Z61,Z61⟩,(R u22 Z1028 22),Z2361,Z3433⟩,⟨(R (R Z436 u89 89) u105 105),(R (R Z1337 u89 89) u122 122),(R Z2643 u113 113),Z3689⟩,⟨Z598,Z1755,(R Z2801 u86 86),Z3868⟩,⟨(R (R Z859 u89 89) u113 113),(R u57 Z2070 57),(R u57 Z3124 57),Z3983⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4124,(R u36 Z154 36),(R u36 Z154 36)⟩,(R (R u22 Z1098 22) u30 30),Z2409,Z3508⟩,⟨(R u14 Z459 14),Z1428,Z2662,Z3754⟩,⟨(R u14 Z670 14),(R (R u36 Z1842 36) u44 44),(R Z2858 u127 127),Z3896⟩,⟨Z884,(R (R Z2166 u105 105) u122 122),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),Z4021⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),Z4143,(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,(R u32 (R u22 Z1193 22) 32),Z2484,Z3570⟩,⟨Z500,(R (R Z1495 u89 89) u125 125),(R Z2696 u100 100),Z3783⟩,⟨(R u71 Z739 71),(R u37 Z1907 37),Z2908,Z3923⟩,⟨Z938,Z2255,Z3322,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4082,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1005,(R u14 Z2336 14),Z3386⟩,⟨(R u71 Z368 71),(R u57 Z1253 57),(R (R Z2591 u113 113) u122 122),Z3651⟩,⟨(R (R Z572 u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),(R u22 Z2768 22),Z3837⟩,⟨(R (R Z805 u78 78) u96 96),(R u36 Z2023 36),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3949⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4099,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1067,Z2372,Z3446⟩,⟨Z444,Z1341,(R u36 Z2650 36),Z3710⟩,⟨(R u14 Z605 14),(R u36 Z1773 36),(R Z2805 u86 86),Z3876⟩,⟨(R u22 Z869 22),Z2117,(R (R (R Z3181 u30 30) u58 58) u64 64),Z3989⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4128,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u7 Z1135 7),Z2439,Z3515⟩,⟨Z470,Z1435,(R u36 Z2666 36),Z3758⟩,⟨(R (R u14 Z677 14) u30 30),(R u37 (R Z1888 u5 5) 37),Z2875,Z3904⟩,⟨Z904,Z2170,Z3301,Z4026⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4148,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u32 (R u22 Z1197 22) 32),(R u57 Z2493 57),Z3577⟩,⟨Z514,(R (R (R Z1547 u78 78) u86 86) u96 96),(R u37 Z2712 37),Z3789⟩,⟨Z758,Z1931,(R u57 Z2923 57),Z3927⟩,⟨Z947,Z2262,Z3328,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4087,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1017,(R u14 Z2344 14),Z3395⟩,⟨Z387,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2607,Z3656⟩,⟨Z584,(R u36 Z1724 36),(R u22 Z2773 22),Z3858⟩,⟨Z811,(R u36 Z2028 36),(R u63 (R u57 Z3106 57) 63),Z3953⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4116,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u22 Z1079 22),(R u63 Z2385 63),Z3458⟩,⟨(R u14 Z451 14),(R (R Z1365 u28 28) u59 59),Z2654,Z3716⟩,⟨Z644,Z1817,Z2813,Z3880⟩,⟨(R u22 Z876 22),(R (R Z2141 u44 44) u58 58),Z3204,Z3993⟩⟩,⟨⟨⟨Z181,Z4134,Z181,Z181⟩,(R u71 Z1161 71),(R Z2459 u64 64),Z3530⟩,⟨Z482,(R Z1442 u96 96),Z2677,Z3763⟩,⟨(R u7 Z710 7),(R u101 Z1892 101),(R Z2885 u64 64),Z3908⟩,⟨(R Z913 u86 86),(R (R Z2193 u44 44) u59 59),(R (R Z3312 u96 96) u127 127),Z4030⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4153,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u32 Z1202 32),Z2511,Z3591⟩,⟨Z522,(R (R Z1603 u96 96) u127 127),(R u101 Z2736 101),Z3821⟩,⟨(R u32 Z768 32),(R u101 Z1939 101),(R u57 Z2927 57),Z3931⟩,⟨Z969,(R u37 Z2278 37),Z3333,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4091,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1021,(R u14 Z2348 14),Z3425⟩,⟨(R u1 Z398 1),(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2616 u59 59),Z3665⟩,⟨Z594,(R u36 Z1728 36),Z2790,Z3862⟩,⟨(R u1 Z827 1),Z2035,(R u63 (R u57 Z3116 57) 63),Z3957⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4120,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u22 Z1088 22),(R u63 Z2394 63),Z3501⟩,⟨Z455,(R Z1388 u89 89),Z2658,Z3722⟩,⟨(R u14 Z656 14),(R u36 Z1830 36),Z2829,Z3884⟩,⟨Z880,Z2156,(R (R Z3209 u122 122) u125 125),Z3997⟩⟩,⟨⟨⟨(R u22 (R u14 Z261 14) 22),Z4138,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,Z1182,Z2476,Z3564⟩,⟨Z493,(R (R Z1469 u30 30) u31 31),Z2684,Z3776⟩,⟨(R u7 Z723 7),(R u101 Z1899 101),Z2900,Z3919⟩,⟨Z924,(R Z2218 u105 105),Z3317,Z4036⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4158,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1232 u86 86) u96 96),(R Z2565 u58 58),Z3614⟩,⟨Z540,(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),Z2755,Z3826⟩,⟨(R u32 (R u14 Z772 14) 32),(R u37 (R u7 Z1973 7) 37),(R u123 (R u121 Z3028 121) 123),Z3935⟩,⟨(R Z992 u28 28),(R u101 Z2304 101),Z3339,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4061,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1000,Z2332,Z3382⟩,⟨⟨Z360,Z4165,Z360,Z360⟩,(R u57 Z1248 57),Z2583,Z3619⟩,⟨(R (R Z569 u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),Z2764,Z3832⟩,⟨(R u32 Z778 32),(R u101 (R u71 Z2000 71) 101),Z3052,Z3944⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4096,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u22 Z1032 22),Z2366,Z3434⟩,⟨Z440,(R (R Z1338 u89 89) u122 122),Z2647,Z3690⟩,⟨Z599,Z1758,(R Z2802 u86 86),Z3873⟩,⟨Z864,(R u57 Z2074 57),Z3158,Z3985⟩⟩,⟨⟨⟨Z155,Z4125,Z155,Z155⟩,(R (R u22 Z1100 22) u30 30),(R Z2432 u127 127),Z3509⟩,⟨Z460,Z1429,(R u36 Z2663 36),Z3755⟩,⟨(R (R u14 Z673 14) u30 30),(R (R u36 Z1843 36) u44 44),Z2859,Z3899⟩,⟨Z892,(R (R Z2167 u105 105) u122 122),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),Z4023⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4144,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u22 Z1194 22),Z2485,Z3572⟩,⟨Z503,(R (R Z1496 u89 89) u125 125),(R Z2698 u100 100),Z3784⟩,⟨(R u71 Z740 71),(R u37 Z1908 37),Z2909,Z3924⟩,⟨Z940,Z2256,Z3325,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4084,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1007,(R u14 Z2339 14),Z3388⟩,⟨(R u71 Z369 71),(R u57 Z1254 57),(R (R Z2592 u113 113) u122 122),Z3652⟩,⟨Z574,(R u101 (R u65 Z1698 65) 101),(R u22 Z2769 22),Z3840⟩,⟨(R (R Z807 u78 78) u96 96),(R u36 Z2024 36),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3950⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4100,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1072 u69 69) u86 86),(R Z2379 u78 78),Z3452⟩,⟨(R u14 Z446 14),Z1355,Z2651,Z3712⟩,⟨(R u14 Z609 14),Z1791,Z2806,Z3877⟩,⟨(R u22 Z871 22),Z2126,(R (R Z3183 u30 30) u58 58),Z3990⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4129,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u7 Z1139 7),Z2444,Z3524⟩,⟨Z476,Z1436,(R u36 Z2667 36),Z3759⟩,⟨(R (R u14 Z678 14) u30 30),(R u101 Z1889 101),(R Z2881 u64 64),Z3905⟩,⟨Z905,Z2183,Z3302,Z4027⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4149,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u32 Z1199 32),(R u57 Z2497 57),Z3578⟩,⟨Z515,(R (R (R Z1550 u78 78) u86 86) u96 96),(R u37 Z2714 37),Z3791⟩,⟨(R u14 Z759 14),(R u101 Z1932 101),(R u57 Z2924 57),Z3928⟩,⟨Z948,Z2265,Z3330,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4088,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1018,(R u14 Z2345 14),Z3397⟩,⟨(R u1 Z389 1),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2610,Z3658⟩,⟨Z586,(R u36 Z1725 36),Z2780,Z3859⟩,⟨(R u1 Z814 1),(R u36 Z2029 36),(R u57 Z3110 57),Z3954⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4117,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u22 Z1080 22),(R u63 Z2388 63),Z3460⟩,⟨(R u14 Z452 14),(R (R (R Z1366 u28 28) u31 31) u59 59),(R u36 Z2655 36),Z3718⟩,⟨(R (R Z647 u69 69) u78 78),(R u36 Z1819 36),(R u63 Z2815 63),Z3881⟩,⟨(R u22 Z877 22),(R Z2142 u58 58),(R (R Z3205 u122 122) u125 125),Z3994⟩⟩,⟨⟨⟨Z184,Z4135,Z184,Z184⟩,(R u71 Z1165 71),(R (R Z2460 u44 44) u64 64),Z3531⟩,⟨Z486,(R Z1445 u96 96),Z2678,Z3764⟩,⟨(R u7 Z714 7),(R u101 Z1895 101),Z2889,Z3913⟩,⟨Z917,(R (R Z2194 u44 44) u59 59),(R (R Z3313 u96 96) u127 127),Z4031⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4154,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1215,Z2541,Z3593⟩,⟨Z523,(R (R Z1604 u96 96) u127 127),(R u101 Z2742 101),Z3823⟩,⟨(R u14 Z769 14),Z1958,(R u57 Z2928 57),Z3932⟩,⟨Z970,(R u37 Z2291 37),Z3335,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4092,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1022,(R u14 Z2349 14),Z3427⟩,⟨(R u65 Z415 65),Z1326,(R Z2618 u59 59),Z3668⟩,⟨Z595,Z1729,Z2791,Z3863⟩,⟨(R u65 Z840 65),Z2051,(R u63 (R u57 Z3117 57) 63),Z3958⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4121,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u22 Z1089 22),Z2395,Z3503⟩,⟨Z456,Z1422,(R u36 Z2659 36),Z3724⟩,⟨(R u14 Z659 14),(R u36 Z1831 36),Z2833,Z3885⟩,⟨(R u22 Z881 22),Z2158,(R Z3210 u122 122),Z4017⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4140,(R u14 Z262 14),(R u14 Z262 14)⟩,(R u32 (R u22 Z1184 22) 32),Z2477,Z3566⟩,⟨Z496,(R (R Z1470 u30 30) u31 31),Z2686,Z3778⟩,⟨(R Z728 u31 31),(R u101 Z1901 101),Z2901,Z3920⟩,⟨Z926,Z2250,Z3318,Z4037⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4159,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1239 57),(R Z2566 u58 58),Z3615⟩,⟨Z546,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R u22 Z2757 22),Z3827⟩,⟨(R u14 Z773 14),(R u37 (R u7 Z1974 7) 37),(R u123 (R u121 Z3029 121) 123),Z3936⟩,⟨Z993,(R u101 Z2311 101),Z3341,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4062,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1001,(R u14 Z2333 14),Z3384⟩,⟨(R u71 Z365 71),(R u57 Z1250 57),(R (R Z2588 u113 113) u122 122),Z3620⟩,⟨(R (R Z570 u28 28) u44 44),(R u37 (R u1 Z1677 1) 37),(R u22 Z2766 22),Z3833⟩,⟨Z791,Z2011,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3946⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4097,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1049 u5 5),Z2367,Z3437⟩,⟨(R u14 Z441 14),(R (R Z1339 u89 89) u122 122),Z2648,Z3707⟩,⟨(R u14 Z600 14),(R Z1760 u100 100),(R Z2803 u86 86),Z3874⟩,⟨(R u22 Z865 22),(R u57 Z2076 57),(R (R Z3179 u58 58) u64 64),Z3986⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4126,(R u36 Z156 36),(R u36 Z156 36)⟩,(R (R u22 Z1102 22) u30 30),Z2435,Z3510⟩,⟨Z464,Z1430,(R u36 Z2664 36),Z3756⟩,⟨(R (R u14 Z675 14) u30 30),(R u37 Z1876 37),Z2862,Z3900⟩,⟨Z894,(R (R Z2168 u105 105) u122 122),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),Z4024⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4145,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u22 Z1195 22),Z2487,Z3574⟩,⟨Z509,(R (R Z1498 u89 89) u125 125),Z2700,Z3786⟩,⟨(R u71 Z742 71),(R u37 Z1910 37),Z2910,Z3925⟩,⟨Z943,Z2259,Z3326,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4085,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1010,Z2341,Z3390⟩,⟨(R u71 Z370 71),Z1288,Z2594,Z3653⟩,⟨Z576,Z1712,(R u22 Z2771 22),Z3841⟩,⟨(R (R Z808 u78 78) u96 96),Z2025,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z3951⟩⟩,⟨⟨⟨Z88,Z4114,Z88,Z88⟩,(R (R Z1073 u69 69) u86 86),Z2382,Z3454⟩,⟨(R u14 Z447 14),(R (R (R Z1363 u28 28) u31 31) u59 59),Z2652,Z3713⟩,⟨(R Z625 u5 5),(R Z1813 u100 100),(R u63 Z2808 63),Z3878⟩,⟨Z873,(R (R Z2138 u44 44) u58 58),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3991⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4132,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u7 Z1148 7),(R (R Z2456 u44 44) u64 64),Z3527⟩,⟨Z480,Z1440,Z2674,Z3760⟩,⟨Z705,(R u101 Z1890 101),(R Z2883 u64 64),Z3906⟩,⟨Z906,Z2188,Z3304,Z4028⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4150,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u32 Z1200 32),(R u57 Z2499 57),Z3579⟩,⟨Z519,Z1590,(R u37 Z2716 37),Z3792⟩,⟨(R u32 (R u14 Z761 14) 32),(R u101 Z1936 101),(R u57 Z2925 57),Z3929⟩,⟨Z952,Z2268,Z3331,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4089,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1019,Z2346,Z3420⟩,⟨(R u1 Z392 1),(R (R Z1312 u28 28) u58 58),Z2613,Z3661⟩,⟨Z587,(R u36 Z1726 36),Z2781,Z3860⟩,⟨(R u1 Z823 1),(R u36 Z2030 36),(R u57 Z3111 57),Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4118,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u22 Z1082 22),Z2389,Z3467⟩,⟨(R u14 Z453 14),(R u123 Z1374 123),Z2656,Z3719⟩,⟨(R (R Z649 u69 69) u78 78),(R u36 Z1822 36),(R u63 Z2817 63),Z3882⟩,⟨Z878,(R (R Z2143 u44 44) u58 58),(R (R Z3206 u122 122) u125 125),Z3995⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4136,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u71 Z1167 71),(R (R Z2461 u44 44) u64 64),Z3534⟩,⟨(R Z487 u78 78),Z1447,Z2680,Z3767⟩,⟨(R u7 Z716 7),(R u101 Z1896 101),Z2896,Z3914⟩,⟨Z919,(R (R Z2195 u44 44) u59 59),(R (R Z3314 u96 96) u127 127),Z4032⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4155,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1227,(R Z2562 u58 58),Z3596⟩,⟨Z525,(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),(R (R Z2748 u113 113) u125 125),Z3824⟩,⟨(R u32 (R u14 Z770 14) 32),(R u37 (R u7 Z1962 7) 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3933⟩,⟨Z971,(R u37 Z2296 37),Z3337,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4093,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1023,Z2356,Z3428⟩,⟨(R u65 Z418 65),Z1331,(R Z2619 u59 59),Z3670⟩,⟨Z596,Z1730,Z2793,Z3864⟩,⟨(R u65 Z843 65),(R Z2060 u100 100),(R u63 (R u57 Z3118 57) 63),Z3981⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4122,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u22 Z1092 22),(R u63 Z2401 63),Z3505⟩,⟨(R u14 Z457 14),Z1423,Z2660,Z3733⟩,⟨(R u14 Z663 14),(R u36 Z1837 36),Z2836,Z3886⟩,⟨(R u22 Z882 22),Z2161,(R u63 Z3225 63),Z4018⟩⟩,⟨⟨⟨(R u22 (R u14 Z264 14) 22),Z4141,(R u22 (R u14 Z264 14) 22),(R u22 (R u14 Z264 14) 22)⟩,(R u32 Z1187 32),Z2482,Z3568⟩,⟨Z497,(R (R Z1471 u30 30) u31 31),Z2688,Z3780⟩,⟨(R u71 Z733 71),(R u101 (R Z1904 u69 69) 101),Z2906,Z3921⟩,⟨Z932,Z2252,Z3319,Z4039⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4160,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1242 57),(R Z2567 u58 58),Z3616⟩,⟨Z548,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2758,Z3828⟩,⟨(R u32 (R u14 Z774 14) 32),(R u101 (R u71 Z1988 71) 101),(R u123 (R u121 Z3039 121) 123),Z3940⟩,⟨(R Z995 u28 28),(R (R Z2325 u105 105) u125 125),Z3351,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4063,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1002,Z2335,Z3385⟩,⟨(R u71 Z366 71),(R u57 Z1251 57),(R (R Z2589 u113 113) u122 122),Z3645⟩,⟨(R (R Z571 u28 28) u44 44),(R u37 (R u1 Z1678 1) 37),Z2767,Z3835⟩,⟨Z802,(R u36 Z2022 36),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z3947⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4098,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1060,Z2369,Z3439⟩,⟨Z443,(R Z1340 u122 122),Z2649,Z3708⟩,⟨(R u14 Z602 14),(R Z1761 u100 100),(R Z2804 u86 86),Z3875⟩,⟨Z866,(R u57 Z2080 57),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3988⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4127,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1129,Z2437,Z3512⟩,⟨Z469,Z1434,Z2665,Z3757⟩,⟨(R (R u14 Z676 14) u30 30),(R u37 Z1885 37),Z2863,Z3903⟩,⟨Z899,(R Z2169 u122 122),(R u63 (R (R Z3237 u31 31) u59 59) 63),Z4025⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4147,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u32 (R u22 Z1196 22) 32),(R u57 Z2490 57),Z3575⟩,⟨Z512,Z1533,(R u37 Z2703 37),Z3787⟩,⟨(R u71 Z745 71),(R u37 Z1913 37),Z2911,Z3926⟩,⟨Z945,Z2261,Z3327,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4086,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1011,(R u14 Z2342 14),Z3394⟩,⟨Z386,(R (R Z1309 u28 28) u30 30),Z2601,Z3654⟩,⟨Z581,(R u36 Z1723 36),(R u22 Z2772 22),Z3854⟩,⟨(R (R Z810 u78 78) u96 96),Z2026,(R Z3104 u122 122),Z3952⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4115,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u22 Z1077 22),Z2383,Z3456⟩,⟨Z450,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u36 Z2653 36),Z3715⟩,⟨Z637,(R Z1814 u100 100),(R u63 Z2811 63),Z3879⟩,⟨(R u22 Z875 22),(R (R Z2140 u44 44) u58 58),Z3199,Z3992⟩⟩,⟨⟨⟨Z162,Z4133,Z162,Z162⟩,(R u71 Z1158 71),(R (R Z2458 u44 44) u64 64),Z3528⟩,⟨Z481,(R Z1441 u96 96),Z2675,Z3762⟩,⟨(R u7 Z707 7),(R u101 Z1891 101),(R Z2884 u64 64),Z3907⟩,⟨Z910,(R (R Z2191 u44 44) u59 59),Z3307,Z4029⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4151,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1201,(R u57 Z2503 57),Z3589⟩,⟨Z520,Z1591,(R u101 Z2729 101),Z3820⟩,⟨(R u32 Z764 32),(R u101 Z1937 101),(R u57 Z2926 57),Z3930⟩,⟨Z964,(R Z2270 u100 100),Z3332,Z4048⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4090,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1020,(R u14 Z2347 14),Z3424⟩,⟨(R u1 Z395 1),(R (R Z1313 u30 30) u58 58),(R Z2615 u59 59),Z3663⟩,⟨Z593,(R u36 Z1727 36),Z2784,Z3861⟩,⟨(R u1 Z825 1),Z2031,(R u57 Z3112 57),Z3956⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4119,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u22 Z1083 22),(R u63 Z2392 63),Z3500⟩,⟨Z454,Z1384,(R u36 Z2657 36),Z3721⟩,⟨(R u14 Z653 14),(R u36 Z1825 36),(R u63 Z2824 63),Z3883⟩,⟨Z879,Z2154,(R (R Z3207 u122 122) u125 125),Z3996⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4137,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u71 Z1169 71),Z2475,Z3563⟩,⟨(R Z488 u78 78),(R (R Z1468 u30 30) u31 31),Z2682,Z3775⟩,⟨(R u7 Z720 7),(R u101 Z1898 101),Z2898,Z3918⟩,⟨Z922,(R Z2196 u59 59),(R (R Z3315 u96 96) u127 127),Z4034⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4156,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1229 u86 86) u96 96),(R Z2563 u58 58),Z3613⟩,⟨Z529,(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),Z2753,Z3825⟩,⟨(R u14 Z771 14),(R u37 (R u7 Z1971 7) 37),(R u123 (R u121 Z3027 121) 123),Z3934⟩,⟨(R Z991 u28 28),Z2299,Z3338,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4094,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u22 Z1025 22),Z2358,Z3432⟩,⟨(R u65 Z424 65),(R (R Z1336 u89 89) u122 122),(R Z2620 u59 59),Z3675⟩,⟨Z597,Z1732,Z2796,Z3866⟩,⟨(R u65 Z849 65),(R u57 Z2067 57),(R u57 Z3123 57),Z3982⟩⟩,⟨⟨⟨Z141,Z4123,Z141,Z141⟩,(R (R u22 Z1097 22) u30 30),Z2404,Z3506⟩,⟨(R u14 Z458 14),Z1424,(R u36 Z2661 36),Z3752⟩,⟨(R u14 Z665 14),(R (R u36 Z1839 36) u44 44),(R Z2856 u127 127),Z3895⟩,⟨(R u22 Z883 22),(R (R Z2164 u105 105) u122 122),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4020⟩⟩,⟨⟨⟨(R u22 (R u14 Z267 14) 22),Z4142,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,(R u32 Z1191 32),Z2483,Z3569⟩,⟨Z499,Z1475,Z2691,Z3782⟩,⟨(R u71 Z736 71),(R u37 Z1906 37),Z2907,Z3922⟩,⟨Z935,Z2253,Z3321,Z4040⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4162,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1244 57),Z2579,Z3617⟩,⟨Z551,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R u22 Z2760 22),Z3829⟩,⟨(R u32 Z775 32),(R u101 (R u71 Z1997 71) 101),(R u123 (R u121 Z3040 121) 123),Z3942⟩,⟨(R Z996 u28 28),Z2329,Z3352,Z4059⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478469 ok2478469)
