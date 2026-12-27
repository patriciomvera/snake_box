import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2482594 : Store4 := (node (node (node (node (node (lf 1204357) (lf 11879702699) (lf 64877494984786) (lf 974947)) (node (lf 99516339626131) (lf 135801968320663) (lf 121510330736797) (lf 140204243140798)) (node (lf 981886983952621714) (lf 140200551866551) (lf 125909316706469) (lf 117658213859356)) (node (lf 125905424130211) (lf 1925339) (lf 16040943843) (lf 123158724870216))) (node (node (lf 92918464454789) (lf 106114751783081) (lf 119311441764505) (lf 135255098540210)) (node (lf 87421443301523) (lf 106115288604825) (lf 140202833862871) (lf 3244363)) (node (lf 14966595743) (lf 869299194036617376) (lf 135805726941383) (lf 126455112319016)) (node (lf 100617059360931) (lf 62128917192781) (lf 139104396091627) (lf 131955757547606))) (node (node (lf 1302673) (lf 12148170899) (lf 14832853203) (lf 16577781943)) (node (lf 204820) (lf 4094124085) (lf 53332488618016) (lf 1572928)) (node (lf 106113677910173) (lf 125907571875973) (lf 7047274569) (lf 102266795671606)) (node (lf 101716168335525) (lf 5839167571) (lf 140203907735787) (lf 139654083887216))) (node (node (lf 10403094675) (lf 828761849185206420) (lf 68725718491165) (lf 563017030879117372)) (node (lf 7969822190145161576596) (lf 1564735) (lf 6913040483) (lf 109961363914776)) (node (lf 11208532131) (lf 128106595147973) (lf 132506789404873) (lf 125356808634426)) (node (lf 1400875) (lf 50583239688212) (lf 508967238012370992) (lf 1400875)))) (node (node (node (lf 9463472261) (lf 11745452199) (lf 119311441748167) (lf 1007699)) (node (lf 99516339658901) (lf 9076626847213796245654) (lf 8265136760400524181660) (lf 3187075)) (node (lf 121506840682651) (lf 140200551833759) (lf 1062977070778040484) (lf 131951865233436)) (node (lf 125905424130181) (lf 6241755205) (lf 1941613) (lf 138551887888456))) (node (node (lf 92919001391241) (lf 132504104607913) (lf 123709622493385) (lf 974935)) (node (lf 118208171548823) (lf 4501284810151336230954) (lf 140202699579551) (lf 3195229)) (node (lf 12819095703) (lf 869299194036617376) (lf 9076870068535266394278) (lf 100067638165556)) (node (lf 819750800968704162) (lf 132505178579145) (lf 139104396091597) (lf 126458870415456))) (node (node (lf 9731940489) (lf 12550824099) (lf 14698569883) (lf 8389615723)) (node (lf 101715094462613) (lf 8389107771) (lf 123710025179297) (lf 1835104)) (node (lf 123708011454623) (lf 1026932878649892996) (lf 62129454227529) (lf 117659958689846)) (node (lf 128105521160359) (lf 14698586323) (lf 140203907735727) (lf 128105521160359))) (node (node (lf 12013756563) (lf 64875347238962) (lf 139103322218715) (lf 2072796)) (node (lf 1269787) (lf 69823216705591) (lf 15369789603) (lf 125354526933016)) (node (lf 11476983971) (lf 128107132035269) (lf 132506789388457) (lf 139650460008506)) (node (lf 129205167055019) (lf 121510330785941) (lf 132507192107185) (lf 129205167055019)))) (node (node (node (lf 10000375941) (lf 16040452263) (lf 9076798002144061571270) (lf 679987)) (node (lf 117110136316053) (lf 101717107974313) (lf 9298167940976408625308) (lf 3211553)) (node (lf 720662262378037388) (lf 35738356162593) (lf 1892455) (lf 100066832859176)) (node (lf 1026913085091496068) (lf 15906513101) (lf 68727060930661) (lf 125358553464916))) (node (node (lf 756688309946753156) (lf 1080961229026295952) (lf 1008925627905638600) (lf 8523800631)) (node (lf 118209782145171) (lf 104466155454618) (lf 1144036915530088606) (lf 3252619)) (node (lf 1318945) (lf 1459212463857270853) (lf 9076870067985174806694) (lf 116560312827956)) (node (lf 1035927981531652258) (lf 132506252353737) (lf 1135039063399416012) (lf 126459138850916))) (node (node (lf 10805715081) (lf 32988906012708) (lf 68725718605909) (lf 8523833435)) (node (lf 119307280507017) (lf 68723839311925) (lf 123709622460577) (lf 2064508)) (node (lf 106113677893777) (lf 15436677319) (lf 57731139051561) (lf 131953610063926)) (node (lf 128105521160357) (lf 14698569875) (lf 1144046262788374758) (lf 128105521160357))) (node (node (lf 29139004497941) (lf 105015777091751) (lf 139103053766813) (lf 69826438225983)) (node (lf 120407060603027) (lf 140200686117051) (lf 1053968771944571042) (lf 139648178307096)) (node (lf 15235113123) (lf 7969930299079227113608) (lf 1049465172316979368) (lf 123158187999296)) (node (lf 128655344124075) (lf 119311307415701) (lf 132507057660081) (lf 128655344124075)))) (node (node (node (lf 13221666949) (lf 4362477609) (lf 9076798002144061472918) (lf 2023603)) (node (lf 117110136283269) (lf 101717107875993) (lf 1576329145255452762) (lf 3178821)) (node (lf 990879889489035404) (lf 35738154827808) (lf 64878568865895) (lf 116559507521576)) (node (lf 127004935774371) (lf 13758931085) (lf 7584194637) (lf 139652204838996))) (node (node (lf 86321394720901) (lf 3959873587) (lf 1008925627771322520) (lf 17114783975)) (node (lf 963870386419859607) (lf 35738222026805) (lf 53332555735073) (lf 1376296)) (node (lf 53330676293657) (lf 125907840344261) (lf 57731273498697) (lf 126455917625396)) (node (lf 6979657764) (lf 1008921229187940496) (lf 69826572574823) (lf 131956831289446))) (node (node (lf 14027071633) (lf 32988905898004) (lf 68725987057741) (lf 68726792364093)) (node (lf 119309428072601) (lf 4094074909) (lf 1013431976714698912) (lf 98966247473176)) (node (lf 123705863905425) (lf 6979919940) (lf 7047028777) (lf 109963645616186)) (node (lf 8560081976655523119240) (lf 51132995510293) (lf 1974385) (lf 8560081976655523119240))) (node (node (lf 1243039678521868309) (lf 100617327796375) (lf 139103322218701) (lf 140204310388927)) (node (lf 120409073868947) (lf 140200686117039) (lf 486445941139456036) (lf 102265050841116)) (node (lf 6778331173) (lf 8560262142083443753096) (lf 7315742763) (lf 138551351017536)) (node (lf 7315365937) (lf 972894631594852500) (lf 1085498367919390896) (lf 7315365937))))) (node (node (node (node (lf 1335429) (lf 11879702695) (lf 64877494984786) (lf 974931)) (node (lf 117108525670547) (lf 7010591510958326464662) (lf 139103053717661) (lf 140203706269886)) (node (lf 1286173) (lf 140200551866543) (lf 130307766132901) (lf 123155772080156)) (node (lf 125906229436579) (lf 15705260236) (lf 16040943787) (lf 125357748158536))) (node (node (lf 92919001325701) (lf 132503030849705) (lf 123709622509769) (lf 2023543)) (node (lf 100615582834835) (lf 833265998702641304) (lf 123710025162911) (lf 3260747)) (node (lf 10671579287) (lf 106115624272048) (lf 131407143297191) (lf 131952670539816)) (node (lf 127005338427555) (lf 62128917192777) (lf 139104127639781) (lf 138552827412566))) (node (node (lf 1433745) (lf 12550856883) (lf 14832853147) (lf 16577650871)) (node (lf 262169) (lf 33539064504349) (lf 123710025212121) (lf 1638472)) (node (lf 123705863954589) (lf 125908377247941) (lf 7047274537) (lf 105565330604086)) (node (lf 92919941079177) (lf 6107603027) (lf 132507192090799) (lf 139654889193596))) (node (node (lf 14161191059) (lf 99517749035156) (lf 105180088500219139439820828) (lf 68726725247036)) (node (lf 7969822186296669536392) (lf 35738356244535) (lf 7181475939) (lf 116558433779736)) (node (lf 11476967587) (lf 110514274869385) (lf 132506789404841) (lf 126456320278586)) (node (lf 163834346553387) (lf 121510599237843) (lf 508966138500743216) (lf 163834346553387)))) (node (node (node (lf 10000343173) (lf 12819226795) (lf 122610110881943) (lf 1007667)) (node (lf 117108525703317) (lf 9076653869361651826838) (lf 9298167940976811344028) (lf 3285391)) (node (lf 86322065875085) (lf 9371810785588751483038) (lf 1044961022799544484) (lf 138548935098396)) (node (lf 125906229436549) (lf 7315628109) (lf 68727060930667) (lf 139651399532616))) (node (node (lf 110511187435657) (lf 132503030800529) (lf 123709622493337) (lf 974903)) (node (lf 118209782161559) (lf 4501284810151336230938) (lf 1144037465621479638) (lf 3277149)) (node (lf 14966579351) (lf 106115221553312) (lf 8781695141208057757862) (lf 102266661453876)) (node (lf 1035923583082487970) (lf 132506252353741) (lf 139104127590605) (lf 131956428636256))) (node (node (lf 10805715085) (lf 12550824083) (lf 999920078253867162) (lf 8389615707)) (node (lf 119307280507029) (lf 68723570860061) (lf 123709890961617) (lf 1867876)) (node (lf 88521223381137) (lf 1026937276964839556) (lf 62129454227497) (lf 123157516910646)) (node (lf 101716705222821) (lf 14295916691) (lf 140203773485287) (lf 101716705222821))) (node (node (lf 14161240211) (lf 64875347238962) (lf 123709890977949) (lf 16980476124)) (node (lf 87421711769747) (lf 106115691405495) (lf 15772475619) (lf 126454038577176)) (node (lf 12013854883) (lf 119310502109321) (lf 128108474212521) (lf 109964048269376)) (node (lf 129205167022243) (lf 117112149942421) (lf 132507191877809) (lf 129205167022243)))) (node (node (node (lf 11074117765) (lf 16040583343) (lf 8191327264458147414166) (lf 549504032302579762)) (node (lf 99516339626117) (lf 101717107974297) (lf 1826911) (lf 3326241)) (node (lf 990879889489084564) (lf 35738289143856) (lf 531485236149411938) (lf 102265856147496)) (node (lf 1026919682362613892) (lf 14027432077) (lf 7584194661) (lf 126458065109076))) (node (node (lf 900803498022609028) (lf 1466419) (lf 1008925627905638552) (lf 7986798679)) (node (lf 118209782210711) (lf 104466155389082) (lf 1843297) (lf 3219847)) (node (lf 35736342732825) (lf 1459221259950293061) (lf 1908841) (lf 117659824472116)) (node (lf 1384489) (lf 123709085524113) (lf 1135037413930598604) (lf 131956697071716))) (node (node (lf 11879456905) (lf 32988906012692) (lf 68725718605853) (lf 8523833403)) (node (lf 88520954912905) (lf 4362575901) (lf 1013431976714764496) (lf 2080894)) (node (lf 123705863938193) (lf 15436792007) (lf 7584161865) (lf 138550679928886)) (node (lf 128104447385737) (lf 981902380739747986) (lf 1080995317913796782) (lf 128104447385737))) (node (node (lf 46731190542357) (lf 105015777091735) (lf 123709890928845) (lf 572024230805094494)) (node (lf 120409073885339) (lf 106115691372719) (lf 1876069) (lf 92369446043676)) (node (lf 8338730055520019054755) (lf 8560226109437932765320) (lf 1080992019110232232) (lf 125357211287616)) (node (lf 128655344099490) (lf 121510330671253) (lf 1085498367919587536) (lf 128655344099490)))) (node (node (node (lf 13221798021) (lf 7583703081) (lf 9076798001593970114710) (lf 1859795)) (node (lf 6641530511650192507012) (lf 106115288703145) (lf 123710025195735) (lf 3227973)) (node (lf 10805829787) (lf 106115691389105) (lf 128108608413863) (lf 117659019165736)) (node (lf 100617059377319) (lf 15906611405) (lf 8389501029) (lf 123159664394326))) (node (node (lf 112710479126669) (lf 12282405043) (lf 1794139) (lf 17114783959)) (node (lf 963870386419851410) (lf 4362575931) (lf 53332622934096) (lf 1474612)) (node (lf 1297089471455658008) (lf 112713432342661) (lf 57731273498665) (lf 131953475846196)) (node (lf 6979715113) (lf 1080978823225868432) (lf 1648379043718709350) (lf 138553901154406))) (node (node (lf 14027202705) (lf 101716973625493) (lf 68725987057693) (lf 68727664902236)) (node (lf 119309428007049) (lf 8389107765) (lf 1013431976446263456) (lf 100065759117336)) (node (lf 123708011454617) (lf 6979977289) (lf 132506789404901) (lf 116560715481146)) (node (lf 8560118005452542083208) (lf 50583239802948) (lf 62129856946225) (lf 8560118005452542083208))) (node (node (lf 86321931657363) (lf 105015642742935) (lf 123709890863261) (lf 140203773386943)) (node (lf 837756402579759250) (lf 140200686117023) (lf 468429893160960036) (lf 105563585773596)) (node (lf 55528894308389) (lf 181426532859980) (lf 16040960235) (lf 139650862661696)) (node (lf 7315365925) (lf 990909030104334484) (lf 1085498367650955440) (lf 7315365925))))) (node (node (node (node (lf 1335443) (lf 12819243183) (lf 7919558738) (lf 974899)) (node (lf 117110136283283) (lf 9076653869361651925158) (lf 139103053652125) (lf 1148553160883421374)) (node (lf 33537319477269) (lf 140200551866527) (lf 130307497435301) (lf 125354795368476)) (node (lf 99517145063557) (lf 5436448837) (lf 15772442795) (lf 126457259802696))) (node (node (lf 110511187370117) (lf 132504104607919) (lf 123709622509721) (lf 1040503)) (node (lf 118207768879251) (lf 864792845495894168) (lf 140202833862815) (lf 3342667)) (node (lf 12819095707) (lf 106115624272032) (lf 135805189808295) (lf 138549740404776)) (node (lf 127005875298467) (lf 1513271052884082760) (lf 139104396091621) (lf 139652339056726))) (node (node (lf 1433759) (lf 12282388643) (lf 14967070931) (lf 1144050110474928310)) (node (lf 2147688468) (lf 68723570860085) (lf 123710025212113) (lf 1736788)) (node (lf 106113677910169) (lf 125908377182341) (lf 57731273269289) (lf 109963377180726)) (node (lf 128104447402149) (lf 6107619411) (lf 140203907735783) (lf 128104447402149))) (node (node (lf 10403111059) (lf 101167217803412) (lf 105181121531399715726917660) (lf 16980476124)) (node (lf 7969822190145161576584) (lf 69823350956091) (lf 15504023779) (lf 117657945423896)) (node (lf 12013838499) (lf 114912455614601) (lf 128108608430249) (lf 131953878499386)) (node (lf 102816082649251) (lf 119311307530389) (lf 132507192107241) (lf 102816082649251)))) (node (node (node (lf 11074084997) (lf 16040452267) (lf 119311441649815) (lf 811091)) (node (lf 99516071190661) (lf 9076653868811560468630) (lf 9298167940976811278492) (lf 3350935)) (node (lf 121506572230805) (lf 9371806279240076607646) (lf 1062975421309026468) (lf 139648446742556)) (node (lf 810740302977712260) (lf 14027432133) (lf 7315742821) (lf 117661971955796))) (node (node (lf 110512261177481) (lf 132504104607889) (lf 119311307448473) (lf 8523800679)) (node (lf 100615985488019) (lf 105015911211163) (lf 1008928926708973726) (lf 3211615)) (node (lf 14966841503) (lf 1613893) (lf 9076843046387410583718) (lf 105565196386356)) (node (lf 1035927981128999074) (lf 123709085556881) (lf 1135039063399416036) (lf 138553498501216))) (node (node (lf 11879456909) (lf 1482805) (lf 1810525) (lf 8389615675)) (node (lf 88520954929289) (lf 4362575925) (lf 123709890961569) (lf 1884262)) (node (lf 106113677893785) (lf 127008023060679) (lf 7047258185) (lf 125356540198966)) (node (lf 97318121808009) (lf 14698602707) (lf 140203773485231) (lf 97318121808009))) (node (node (lf 7748434236364146507923) (lf 7919296562) (lf 139103053766869) (lf 16980476124)) (node (lf 102815008792731) (lf 106115691405487) (lf 15504007331) (lf 131951596797976)) (node (lf 15235080355) (lf 128107668906121) (lf 132506789159081) (lf 116561118134336)) (node (lf 102266259726498) (lf 121510599237829) (lf 132507057856721) (lf 102266259726498)))) (node (node (node (lf 13221601413) (lf 8781505959783715651750) (lf 9076798002144061571222) (lf 2023651)) (node (lf 117108525670533) (lf 106115288719529) (lf 69825498701911) (lf 3244331)) (node (lf 990879889489084556) (lf 35738289143840) (lf 531485236149411938) (lf 105564391079976)) (node (lf 96218610196643) (lf 14832738501) (lf 68727060930637) (lf 131955623329876))) (node (node (lf 900812294115631236) (lf 3691421747) (lf 977398781112287384) (lf 7986798647)) (node (lf 819742003801809042) (lf 102816283967642) (lf 53332690051105) (lf 1245208)) (node (lf 53328528777241) (lf 1459221260487196741) (lf 62129454243941) (lf 123157382692916)) (node (lf 3221561380) (lf 132505178546321) (lf 1135039063399366860) (lf 138553766936676))) (node (node (lf 14026940553) (lf 29140413874196) (lf 68725987057749) (lf 8255266875)) (node (lf 119307280490633) (lf 8389140541) (lf 8302034753247350751392) (lf 85772107743256)) (node (lf 123708011454621) (lf 1646665) (lf 7584161833) (lf 139650191573046)) (node (lf 6789194545579406164104) (lf 1744981) (lf 1144046262788374702) (lf 6789194545579406164104))) (node (node (lf 46732801155093) (lf 101717107859607) (lf 139103322218709) (lf 572024230805094462)) (node (lf 102815008776339) (lf 106115691372703) (lf 59930162274341) (lf 98966515908636)) (node (lf 1351717) (lf 8560262138234951729288) (lf 1080992018976014504) (lf 126456722931776)) (node (lf 4094042149) (lf 990910679573217476) (lf 1085498367919587504) (lf 4094042149)))) (node (node (node (lf 7231862348606289805445) (lf 7583834161) (lf 123709622509781) (lf 1859763)) (node (lf 7822122132367603810436) (lf 106115288703129) (lf 140202833862875) (lf 3162443)) (node (lf 10805829783) (lf 106115691389089) (lf 131407143526599) (lf 123156577386536)) (node (lf 127005338443943) (lf 14832738445) (lf 8389501005) (lf 125358687682646))) (node (node (lf 112159850864772) (lf 12550840499) (lf 6376104027) (lf 17114783927)) (node (lf 1253401) (lf 35738222026781) (lf 53332622934048) (lf 1490998)) (node (lf 1297089473536073756) (lf 125908377215173) (lf 7584161895) (lf 138550545711156)) (node (lf 57177826205732) (lf 1080987069898653840) (lf 1648386740367253610) (lf 139653412798566))) (node (node (lf 7674638256168252833928) (lf 101167217918116) (lf 68725718556749) (lf 68727664902204)) (node (lf 6789122479188201341064) (lf 68723570810909) (lf 1013430876934635680) (lf 102264782405656)) (node (lf 123708011454609) (lf 114912455614661) (lf 128108608659657) (lf 117660227125306)) (node (lf 8560118009301034123400) (lf 50583239802900) (lf 508967238281003088) (lf 8560118009301034123400))) (node (node (lf 99516071190675) (lf 135802505322663) (lf 139103322218653) (lf 140204243271902)) (node (lf 981871590655615122) (lf 105015911309487) (lf 486445941139210276) (lf 109961632350236)) (node (lf 6778429477) (lf 1794253) (lf 15906726115) (lf 116561655005256)) (node (lf 270242368740163596) (lf 990910679573102740) (lf 1085497268139327664) (lf 270242368740163596))))) (node (node (node (node (lf 10872832132) (lf 16040468655) (lf 7919616087) (lf 1007715)) (node (lf 86321931657349) (lf 9076653869361651925142) (lf 9298167940976811344076) (lf 1148553160883421374)) (node (lf 51129505521685) (lf 140200551833775) (lf 1062977070778040516) (lf 126454307012636)) (node (lf 125906229469349) (lf 6241787981) (lf 1071986469458690218) (lf 131954818023496))) (node (node (lf 110512261111941) (lf 106114751733905) (lf 119311441666201) (lf 974951)) (node (lf 100615985504407) (lf 1531963) (lf 140202699612375) (lf 3178833)) (node (lf 14966579355) (lf 106115624206496) (lf 9076870068535266394310) (lf 139649252048936)) (node (lf 127005875364007) (lf 123709085556937) (lf 132507057823949) (lf 125359358771296))) (node (node (lf 11678236816) (lf 12282388627) (lf 14967070875) (lf 8523849851)) (node (lf 88520954929301) (lf 4094124061) (lf 123710025212065) (lf 1753174)) (node (lf 123705863954585) (lf 954875284611965060) (lf 7584161893) (lf 116560447045686)) (node (lf 101716168335497) (lf 14430150867) (lf 132507192058031) (lf 101716168335497))) (node (node (lf 12013723795) (lf 1499191) (lf 123709890978005) (lf 2072812)) (node (lf 7969822190145161560200) (lf 69823350956087) (lf 15772459235) (lf 123155503644696)) (node (lf 15235063971) (lf 119310502125705) (lf 132506789388489) (lf 138550948364346)) (node (lf 129204361715875) (lf 121510330785989) (lf 132507192107217) (lf 129204361715875)))) (node (node (node (lf 13221568645) (lf 12819226791) (lf 122609976631495) (lf 811059)) (node (lf 117108257235077) (lf 106115288719541) (lf 9298154428528259072156) (lf 3227925)) (node (lf 121506572230797) (lf 1581121) (lf 1062977070777794724) (lf 98967321215016)) (node (lf 1026919682362613922) (lf 14832771277) (lf 8389501035) (lf 123159530176596))) (node (node (lf 110512261243017) (lf 864788446912512144) (lf 123709622395033) (lf 8523800663)) (node (lf 118208171532435) (lf 104466155454634) (lf 1144037465621479582) (lf 3211631)) (node (lf 8191210140627843104918) (lf 55531042054213) (lf 9076870068535266164902) (lf 109963242962996)) (node (lf 1035927981531660455) (lf 132505178579089) (lf 1080994218402152652) (lf 139653010145376))) (node (node (lf 14026940557) (lf 33538661720085) (lf 68725987057755) (lf 8523833451)) (node (lf 119307817394327) (lf 35738221977629) (lf 123709890896033) (lf 1966192)) (node (lf 123705863938201) (lf 14362935495) (lf 7047258153) (lf 126456051843126)) (node (lf 128104984289445) (lf 14430134419) (lf 140203773452463) (lf 128104984289445))) (node (node (lf 1220629) (lf 7919353911) (lf 121510733455517) (lf 2089087)) (node (lf 102814874558611) (lf 106115691405471) (lf 15772442787) (lf 138548666662936)) (node (lf 12013887651) (lf 8560262142083443769540) (lf 1080992019110461640) (lf 117660629778496)) (node (lf 128654538793122) (lf 121510599237781) (lf 132507057856689) (lf 128654538793122)))) (node (node (node (lf 11074183301) (lf 1450033) (lf 9076770979996205891734) (lf 2023635)) (node (lf 117110136348821) (lf 106115288719513) (lf 1576312652513886294) (lf 3350935)) (node (lf 990878240020267148) (lf 35738289045536) (lf 64878166204514) (lf 109962437656616)) (node (lf 100616656707747) (lf 15906480325) (lf 8389533805) (lf 138552693194836))) (node (node (lf 1155085) (lf 3959857203) (lf 1008925627905540248) (lf 7986667575)) (node (lf 963857191877664914) (lf 855786745484361882) (lf 53332689952801) (lf 1277980)) (node (lf 53330676293661) (lf 117111747322053) (lf 7047274597) (lf 125356405981236)) (node (lf 57177826205732) (lf 132506252353681) (lf 1957999) (lf 139653278580836))) (node (node (lf 11879587985) (lf 270245118056103956) (lf 53332555767837) (lf 2072701)) (node (lf 119309428007061) (lf 68723839311901) (lf 1013431976714764448) (lf 92369177608216)) (node (lf 106113677861009) (lf 57179973951556) (lf 62129453998121) (lf 105565599039546)) (node (lf 8560118009301034123428) (lf 46734814781461) (lf 1144045712696983726) (lf 8560118009301034123428))) (node (node (lf 46732801187861) (lf 105015642841255) (lf 123709890928797) (lf 572024230804963390)) (node (lf 120409073901723) (lf 140200686117047) (lf 486445941139456068) (lf 100066027552796)) (node (lf 3557105701) (lf 8560262142083443769480) (lf 7449976939) (lf 131954281152576)) (node (lf 7315267621) (lf 990910679573217428) (lf 8892402629997261095088) (lf 7315267621)))) (node (node (node (lf 84122371432581) (lf 62126769446953) (lf 119311441764553) (lf 1728691)) (node (lf 7822230220957683957892) (lf 101716973658265) (lf 123710025195679) (lf 3195211)) (node (lf 12819112095) (lf 106115288670369) (lf 127008828350631) (lf 125355600674856)) (node (lf 127005875314855) (lf 1712209) (lf 132507057873125) (lf 126458199326806))) (node (node (lf 112160656171140) (lf 12148170915) (lf 14967087323) (lf 16577781975)) (node (lf 2147688468) (lf 68723839311931) (lf 53332622835744) (lf 1523770)) (node (lf 88521357631641) (lf 117111478853765) (lf 62129454243913) (lf 139650057355316)) (node (lf 97318121824421) (lf 1728595) (lf 132507192090855) (lf 138554572243056))) (node (node (lf 10134659219) (lf 101167217918100) (lf 68725718556701) (lf 68727664771132)) (node (lf 7969714099905612644488) (lf 8389107741) (lf 1859683) (lf 105563317338136)) (node (lf 8265006124671624773776) (lf 119310502125765) (lf 128108608659625) (lf 123157785346106)) (node (lf 8560118009301034107016) (lf 46734747664404) (lf 508967238281003056) (lf 8560118009301034107016))) (node (node (lf 117108257235091) (lf 135802505322647) (lf 139103053717709) (lf 140204243271870)) (node (lf 981886983952629915) (lf 105015911309471) (lf 130307497681061) (lf 116558702215196)) (node (lf 99517145063587) (lf 1925325) (lf 15906726059) (lf 117661166649416)) (node (lf 486421748326367244) (lf 1761367) (lf 1007735) (lf 486421748326367244))))))
set_option maxRecDepth 524288 in
private def p2482594 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27d622a83dc93e718241ee49f1846a25ba4f7c2c50fe526ee19789ba93db09544f5c61107b927a60cb885a93cf18dc13549e580de03124f1c21d0631278610e89ce93bf01bc12949dd84320c624edc09104bd276604b825e93af0cb41ac49d5825a12c24e9c127020127460cf8284939f04dc18c49cd8c1a13e24e5c3c107b927260c3829b04b9271e2ad8508938b01cc4d549c3874613024e0c0b1051126f615e89bc937f18ac3aa46a18d420dea4dec133062926ee27084f6937302ac20b49b7865e152427e49b5827202fa4cac065132926ce03b89b188ae26be19783e0935b02ac14349ab826a03124d4c32d07c11ef631387bc934f02ac14c8286934b05d412a49a38abe14224d0c07507bd267e06681d4933b15b42fe499b8146001a4ccc1970509265e15d83128d471aac345c37b0d161a8a4cac1230201264e1a0850a932319844c7c60709f12636160898b846e200a4c4c9550312261e0ed85090a160e5c0078346930b062444749838aae26061d1835a92ff02ac144497d89ca18fc1a6855d0a5925ee31a82688fbf165c3ef43eb87d60d1a4bcc4f90c0e19724bbc53b036d25d62a281b892e7129449a495b88da256a4b8c07504b1064e12182eb0561063e0c78003032525be16d825092db0e6c2bf838292d7018422180fc92d3055c11382a10651259e14e8965847a09724b1c5910cb925860c481da92bf04844aec057008d256e1e483fa92b3139419e855d0a15255e1a1838292ab06241a2850a92a7171431c85270cfa12841a746858b8a18e42fd893505f61294342495186720e0a4a7c4e50b96168c294867f0b0e06640ce82f103d925362d085f2929716fc27585269293126c1e68410928f029c023494582620c524a1c17504a125061e483f4927f088c023493d8b3e24ee27385069273023c1fc4937804a0cfc1ba4935845a089402349338b421a72498c3b5008d1a762d48382840f015c10380468d131a2434e837a925f02ac1a68416925b08dc15c82509257138427c492986a615941a749278c8e1972492c57b0baa084c10682ae92470d3445b861b0a5924860938447095d247e1e08402923b04fc023491b84a618441ef49198c0a182c33b49178b92088c2fd49158c62244e174826a922308d4388490f8c16197a486c4a9008d242e4718046921308a40ef4907841e0772482c33d0a0d240e2dc85dc9203190c14348ff869a106a47ec0ef10d923ee274850891f31a7c1bd48f7830e098a47ac2ff008d23ce15d876691e318f414348ef85821d02476c303060a011a475c4a10c761a02415c245105523a60458483078e0fda473c0f30705239612188e381da0bfc158468d8d1a1a92450c2ed1141238624a867691bf046c464c2b1056a047c464457986020a1a0ffc19b05fa0a0a0f1c1fd03fe15e40f148dd8c360fda46dc25f04ba02043ea48d988fa053c1d8842f09b9235e17c82fb008d23560ee816103bd234e175828691a3065c14448cf8336011a466c22303b9232e1258249000d23261058046918f06040ed48c589ca141a461c6270c521c841a6871a9183169428448bf872e0e5433248bd833e076a45dc5c9008d22e62e2867e916f0d3431f8416916b191c2cd865c91670f2c1fc48b1832e001a457c64d0cbd22b6195811f064522ae19e850a9153065c1228288914f08d412a48a589c214dc27d48a385ee18f433f48a185de011a44fc19b112b2254179889d8c320a2a44dc197048a0a0a44cc205112f047c023489585e60a0a449c22103360772448c221008d223e0c08006911b05fc12e488b85be22261638766910f08fc12e488587920fda441c37706ea0e341a5486f8c3613a443783f891030f041ef487f8c76105243ec34d0a5921ee120887980fa097a43bc42d00fe038a43ac29f05421cb2439c3b106ed21c61d884dc90df01fc003486d879601b2435c7370ace1cea434c71502b61c72433c29d053e1c52432c56b053e061c0ed4863845217ea430c5a3104d217e048861904bd2176359869e90b70a141448129016d216623b83f690af120c334485588ea0fda429c3c7082d2146120808504bd213e0428006909b0904003484b88ae212609b84bc908f20cc130484585ce09aa421c83307961882420c4e50abe14a241fc345107b090441dc23f000d20e60918065016920de2dc85de906b04cc18c48338306062c0034831810a20be04c8006905b124c339482b848e001a414c3c70829209e2d58382904b0494225482388f611ac1c14821878e104240fc5890cb9207603f83cb07ed206e00c8006902f142c40b85089033117c32f4817872e0d1a40ac5430f09204e11481450651204611c82e304d5203e04b8262901b18d428a880b8c1e09b2404c23904d9201e0a28157008d201622d84bc900705dc128480185b61ffe0be82508143028403647fd8c0e14523fdc14902ba011a3fcc4e10a291fde11a82688feb05ec12847f3846e094a3f8c47307051fbe09c83148fd7061c3f547ed876e13623f5c5690456077c02a85fc8fd3000400281908fcf08d412947e588da1f8e23f83828fc311d433247df8c9a19723eec3b7045617ea3edc23904d51f6623483828faf054c0a180468fab05fc3e9c185000d1f462b1819f03b91f3e0b180068f9b11c424283828f971d3c29e87508f930cf41fa47c7843a0c4a3e2c17f000d) (q (ReplayFast.packedGroup 6 0x1a361bd868d0d252aa634385b70bb92a9e023814106491066272863f0a61104e209861708312a9616e8a46954718fc1a68418954301d41ee46998d121a6254fca050d7d2a76151832a937f18944df4a0b8c56282a54dc44305612a66314862b0e912a5e3af8769092a1d7254ac8cb0c4129062b085c50bf5250e0988326891f040c24748698c9a1d92245c3c107b50f5e30683d709f507260e48a4110d21b04226894309152a362db85fa92870b6c5234755889a291a245c943089a1bc43c58a8d0eaa294414b87270cae0f54245844d045228143b482eb06412a4e0148a9185520c82547c287050a029c4674a8d85b608d452e832d065e1edc331880312de162439381750ad2143a4a1c2db089a243c32f86630c8e166c37887b70ace200c39382a1005e08a44a181de95170aa41424a898782254a543c19b05092a162fd85fd15070e6c53bc57b0705122e0a6815b091529a600b809e90d3072416d844d10d2291c3e04a4b8a7a154c3c24a4390560a224f8c2e112e716dc33a4969888210fc20847bd8c4a1ef24a9c495080524461ca838f06dd20b62db882c90d3113416d8a6485530bd4179804683930b6c22681c912d20aa44348a4f14ca1c8a434c2db14ca1d42154ca4b14d225a40e48a4105520ec4434896f046a08dc36d874102b610bc17884db094a22c2434c3b1096605dc40086d710d2159c217897309b617ec2fe843f14ed0aa616d844d055215c440089f10e9a166c46bc9fb04a1208e11a8250900305f40bb871e8ae3156c2728952855324445218077100215c415482350db6056c46b42a985b6200c411859f09ce161c0f08a830d060b8417887130c9a0aa2541c4c5094a24d42fc48d785b61c4437b898d10061d0411982f105620c9c076893490030b6c22688010c1608d411b86610e82162417885f3098a1a0a400c2db10062004411871f0b3e235c2f94a81846a200a488c5c105b62a0403b825904a605dc4884a8185b6208c0bb898d100627c43a082330dee0bc415880f308f60e0a411c8230de5205640a85590a821c82375c5330dae15642a186e10dd60ec43424a7b87360e0a40ac8150e2d235e1db84c511ae1a0a4b9c15b085e25cc26d4a6992d2072438a8a4f0e8525a60e48a4b12d229ec38a8a6906022a02534ca4b12d229ec31e82db089a1a0433f84a1087e1dbc534844d0b820e0c23d8a750df52a064c6875694f7056c14b82f7064925a631e8a4b14821b7c17b868105b6113426384a514ca1bb4458c935064d07265258a4105b6072431e88b10dbe0bdc14a8681098e12941948891844e2242458c2991162056c17b89690652088453c84c5098629ea53cc63d0d0122c62268a691162131c0ac8a80916322c414c863d089a29e426584c3150208ac36a839d0d0219f42e0838308d600fc008801301ba09ec0ea4a818c7a29fc34048b1853218f40148023105629fc1438285014622c253fc3070612011a53cc0e701ca01bc05589cb0edd29b605580e494cf089c19541c98392290416d844d14ce0724525844d14da056c1508a79044e235c1924a7d8b960e0a53dc4db094a011a536c2db14d107265258a4114da08a40e48a7982b625b6150832a8dab00a402e41c98daa08a416d844d0db608d40e482f10dba19344b685fd0b1219820e4c229039205741934a77873629ce2e0838292db15a4128817d0dd107261148a73098e10fc2528329008e172448b85f9039225b410a4a738d0608a42e487fb064d1b56114844d076e133c1d584c514e6235c34186810b8218ec1c186e508d61b5453ac077139529ce15088d7065129b616d8743046a29b437d8a6f80ee094a536ca4b08f611ac1c1823513e220040ba877314d715a4531c59f09ce1422525ca4105b611345288a6314d6292c38a856914a629740ba832d1422143a525c65707aa11345288a4b14da29bc538ca510d7129be1508229065529b636b8229064e0bc450286dc9497122c0a88141029a1b5c114804714960be42e485a7090e10fc3414a6b94c6113452082db14da29bc53586e894df1134528865707aa122c16d814d140a198c2cd871f0ec20a8411482f1065129b616d877314d705f45294a6994ca1dda533c6ed14cb165c3314a63889a0b6c530c66314bf165c3674a5d8cbe296e30483da94b30f042024a578746178a52ac189000d294e487825094a30b6c4878802949f05dc4f84a4d8c5609b2525c0470b9217d42fc8567071e0ee2248c5670a0d122e248837d091525860138960949318141294a478c8e197a522c4e5145d290e16d844d13d5290622682db00ea27aa51fc90f04a528f62c181ee947703bc0894a39845628de01681dc946b191c33b469b8d621a6a519c02f03b928c6331865b049e263a517c6390b8a149a516c63909da1882515c113022211041ce8486945316a4332489f852a227a513c41708320f3425740d380a2002c0698032944b01dc4f5c9eb04a5288e2418a2187f60ff41e38436943f193450ec45b0cbd286e14d8264943301c412946a58d4a0dea50bc07504a528562bd85fa942705ec2a581bc942316243314a0f8b1219aa506c2370572094a505c23504d9282630b83f4940f11b4225489785120a1c1078896940b0b144574a0387f2187c1314a0184c227fe30f83f893fb021c03d800693f7182c33049f98c3209724fbc02f06e9) (ReplayFast.packedGroup 6 0x2fa6233849d09ad2f9e0388be58586094a5f1c29705520a1414381a7128d2f162c68bc497c308ec149828897bf190c055885297bb07ac0b9497782f2086c4bb4bdb867a2f5c2854bd9894220825ebc61b07f12f5631784950ce52f1e3178402977318d41364bad8b362d0a5d5c21103512de6197855116e313dc30683da9663114432f4b138b2e1972567c70701262cc24a9cb630ded254605883cf116d1ebe1e087358c5e254a378c06f07bd1a4611c82e912f504f609e86be8d0b169c2b8c59f07050f461e882410c4104f63488b89027a1b1435a85550d9e19342aa85430ab2153c29987af12a21b2c164857116e2197439787390e6a16241d885f309b21a142db84930ce61cfa2b8c5330c4a18a42b886f10a662f1c17b8ace92a319345d58bca8f5f2ea45d646f18f5e188c31286290f7a1e2c3d284e50762108c1a6852712920dbc2df89508dd7117c523413d8d8a2e2432686910aaa1564589813d0dc21bb41648b8d0db618ac5e586e70dd62de45dc86f117a7124c51a4bd188aa291a5e1c64d17852f3e32684551785244e11c8912827b0c3c32682c917960b243268bc10cba04f432f4b1397121a44164864d0cbe15543678455177a162432685590a662c4c5e7876b0ef61dc41d88b79105b189441685f2979f265c3694b138b12150c2ac854f0a662c4c36486cd0c7213942e285290be617d41db8203045d2f363268bcb88aa197a5e4cb610d812f1e3cd87810f520d345224b3196621c1a589c5330f061ec458983b10b8a17ca348c6910d7d2f162718b428d231a4435a4bb985c20ba456786f08d231b145c4864d17722ef43488bc38592197a348cbc1061e115409ec45108ba163c3598691027a030a5e0c64d059620625d0c7870f4225f43dc45718c56189c5d089bf0e9a1d443a5874f06aa15c25dfc60d0a2d2ef632682c90cb92eee2e0867c97731b045dbc21903752ed622a8aba976715845d8c64109da06942944baf84ba0994120823f16c52eb65b886ba97570b1435d4ba9857e0b143964ba780de03025d2c4ef0b0d2e8e17286748d47085c2ef44638d46118a478c2f711e12e863158a99137e1d2c5bf8744973f18045cec26d0d792e6e48a874c8cb3162432c89a90a192e66272855d0a112e5e17b88ea972b2a2438d4b93879a188247fc63f11fd2e461e08b8f8c5210125c6c28f16930cac5a48324959f0c9c5678934971713a42864b898cd21b425c3c2e5043e0ae41894b85843605e42aa81b697071694332469d904e1a725c0c3ab09b11a7634e87b296ff108c5774b7d8e76169439b4b7b8c52247a5bcc3b109b12dde10c8b1696eb1c242d2870496e7085c1934b71846e285a5b7c62b0e512db60bd825496d708ec147825c96d30af45b3c13706291a2e355868a96cb02045b1c093000d265e172899696c304e40614b5f800e09041314b5d84760a3c12f4b5b82ea06da5acc26304ca08ec1524385870e0e141f04b578d360cca355c3dd07120f7a345c68b0d56119259bc63f0aba2cda5aac6ad092d0f0e1e1843d07b92d4e35d8b5180ea03025a7c32d00392d36172867696970b9459c4b4985ea24d25a3c4e9000d124619c84908d4f0ce42ae85068d13168c335438d871a0e0a1d2c3a50d121a9a5a2c65305ca23825a1c17909f12d0602f8006967f115c1ee4b3d841e06aa59dc18b13252ce63298ae6966f0d34272897d0a4e08442ea81a90af605842844b35865e13ea599c32d06ad238631788e095cf18b45734b318102001a597c4e10a2d2cb62ab81bc9657164c4db4b298482020412f4b27823204540408100964b186c2084b238b12178a4cbc219132d2c860bc8976963f086c2f14b1d843a178a58dc2d305761be258cc04104612c5e0bc81bc962b18e42e5852696271e9c2a7871c9623048c03280ba961f172c2758586961b104c20a863f06a12c2e2738620961300ac1da805c960f03cc0c94b0581ee064a47cc8f905612c0e1218301055d2c06271861295ff18641584afd84920ad257dc61f07f5253e379817b0e0914ae29586150a5d23e607c80068d63157c4a746978c6e247a1f5c01907d51a4e34b86928d1f1ac434746b38d6623e2354c6b30d512a3e14c8a8e929f18e44a74af985aa1f7a491c63f12452bde12182b090270a844094a398ada28e2503c3c9140d24de2168936925714dc49541ff848607fa48ac2391229224e14a889290cb00bc4324a3d841a28f24b5c10d12d52bd617b83288ff316e43fc4af38ec615043ac4af193e6197a577c4a109ad2aae16e845f15552bb631f834d0a4d27de1a689f695d701d44f74ae980ea292242eca0b0d790dee24b837b10ba1ab2573c5b90ce92b962a785550f652b8e22a865a95c301bc08980e905552b7e19784fc9133015c44c4add89d205ca56dc60f09f12b66058828695af12743404ad5892619da569c60f04a92b4607782b0959f129426c85eb0d052b3619683da8d3f0ecc26a45bb86f616ec34f86b30d5d2b2e21783b109a9004601486d501ce0e74008803e954f089c1108aa6959305040234ac78c8602cc1434ac585ba197a561c2dd147d2b060558412957f00bc0734929925214a255ec44d14092aee323865a957306940034ab78b9219fa55ac38f073617e2559c075147d2ac603a89ec955f05ac3104aad85ba0b1437c4aab80ee28fa1ebc3d707b5))) (q (q (ReplayFast.packedGroup 6 0x2f761248bdc8d4f139435344918b4e124246fc04111bd270632189c09a63190c6984c898ac23222646c5a519192c562758b1497e710bc5f94d5b82d206aa6acc21f036d355e27085391669355630a88169aa702346a8c18504c1353e02880349a9b01540184d4b867a0fe26a4c3a306ad33ce45082ae91f304b422284ae8a7f0bb415a816303dd03e607c824b000a00041c088f919e60ad2289c53f0a261012683c56b0682344c683850e9a8f067c3208c069a8b089c6754d43865e0f7a69fc2eb04860a1267bc64300c921f62b28641033e0d3443e852d044e088469f487d833e159467b887c92c315ac4b04cf78c3a18540cf856519ed24ee19e856b127530460418006954f2a9c60882a8980f157c6034d418b46199a13cc61f04f2106a69fc61d158d34f6449819b044234f400681d69a7b010c0198892958f0aa4563804699a3334401981da9a77090c0cd82fd05092d061fa83f700322d0269cc4850cd934de113802103bd2a9e55383229a6b000c0058c450032077c285820309ca06c2699c4ed033214a2698c3cf0162106a60fc495183d34be00c83469a5b0f4c3104d2b8b2605f429a4d29848e02da693c3cb0faa187c1304d1992aa0d1468c84e71a4b120423783829a470fe419684f69a430fe41fb83950691347e09a845b098134760cd83070509346e0eb800d03b9266612289989a33255404a8d178c360fea68ac3cb00be0fea5dfcbbf0809344e013834106e534460cf82889a1f0b24160873c99d3165c493406580ca33a2686c227055133de14281dd005a0aa2091c24305d60a1c142819b19ee089c02381230325342e0138d098312077a683c391077934163238ae69a07001c446c23f111934062c8892699ff11343344cfd85aa22d267dc397069533e610e876e99ef2b241904cf5869a0dd2427c84f07ed33ce10581ee99e30e7c25d4cef85d60c8a55bc2f9156d14d6270853509f133b601781de99d700b40ef4ce9824602da42ac41d10a9339e27585bf0a613396613800699c709140d2828899c300d40724cdf81c2002c0724cdd800606aa66dcadb04ad3366007834a99af117c4e54cd5848a001a569c55115a5334e15c831499a3075c02981da999f01dc03886e2999b0b7416787789997191c50e49c1848e2702664c7b70f161e644d9873e86cf0d9c1a74cc7847a0ac244ec21f06250a0e44e8282998b046c4ae452f8c7e15941a6852e8cb311544fa8cbf0c1219645e54b938c762e4a443c183110d330e120829d10f133060bb871090e310a44384cbf93e6196a65ec59b02fa2b6c4b74cbb8b360b6c65cc17d0a8e314a65bc3df0c1a13da65ac23505b21ffa145c2a1044e08841548047014e0a2a659c0a310ed32c605586430842214a657c45b05ba32b60388a3e9947055c1544c618c72328a229c45318c132ae0be859b195325bc653c60b0cb93296226866c97c719045f148b998fa18e445c893505f224c2651c5cf05f219fa650c2cf144b115c51248bd853222f25ecc34d17b1327e0478006993b0a6405380e49937039c08e80e2993301bc12c4c978046001a64ac19f0c820a641424c938512187c43f4c918c7222e2647c2510c1e13ea646c55b1189322e2428a28959305445644c898b7e13ac5764c8784520a6c0eb4c858b7e13ac2944b658faa05fc1208b64990718242014c8189ca25f45d58aec975f0b6c16f872b0df20a6c0c38bae9263290463e893098a30bdc31e8325064631441034a458ab6291262ccc590cb92f7e1a68bde98ff128433e4c7d8b8a18e433e812d0cfd31ee5df840098f301cc4e54c778c92163c32e4c7582720c6224cc6ad093131ce2268c4c98ab094c62a865e98e305d428546358c6a1014308826c98df183c28b4c6b827231aa636c4df09ed31ae22a84bc945f171445c8a2f0a5e13b410781a898d3129c1c14c6789ca13a40d84c658c2e0fe2631c44f18c3192c32f4c5f8cbe19741c5844f0d41317609580ba98b704c406e4c598c0e13da62bc07104b13156037844d07ed314e56d825098a304843404ad3865e2b4a627c17504b1313619683fa8b17162c324865c98970ff41fb8c49867e311e1e58006988b002c00b81da900b04d44024c43878e1f22620c4150512083c096830a8ff314d431687f8987f113432f4c3d8c0e196a61dc2d5062530e61228641034a0a3225fc3a3097d30de20b84110256017c05a4c3586c6037a3fec7fd15cd30ce0bb81bc986302340034c2f8826105c513861f025a2b1a5b2cb6504bd307660e8506985b02441fb4c2b878e0fd2289c60d0a2530a62758620984f023c1fc800f01c5309623683f698470cfc49c4c2180e226aa60fc4030c12238260ec01b068d306e1d185570bc130662c985de982f11b43344c158cce1684609c7e50cd130460a88a66981f11c41c14b2d84362cb2606c5a107052c8610c8b2095a701d456949e9847e0a444f44c0b8b4a199a604c21f165920fe130883f1401301e272852c980b187c1fb4c03830e286a460c5691181300621683f897ff1d04326875297fb0b4415f872a97f70394071814b013d2fe61048bf895a3092c5684bf982d207ba49fc22b127d2fde00b809c91a7090c4694ad382f62b4c0bd84fa97eb047405a4bf387620de25f8c01906912fbe23983ab09b92fb603380ba97d7186430e85270a6215940b5c16b0351) (ReplayFast.packedGroup 6 0x21c430286231c0a393c3a987bb0f461c2c27283c700e238d45f287669c9f18ac314862710e2188c7278e530f521e6c3a582f711461a04634c5cb18d1393e72788709ca711fc728c5ab0cc9393e31586270cd211fc2368e4918420e0c37b8e4d8b96228a725c33d09ca157464689050f4221841e3846d1be9392661087069c8f256c1c14e058c5618a431380bd0c46040c42b87ad0ea61eec3d182f709ca35341e386210f1205ac12382450f7e001c1d18345012a0fec2268de30b961a1c24984ba9bff11345104c438c0238125ecc4e90c4105ae55b84e50b8a156c3108529114605aa5e4c22d076a2a12438c87118861c6403a8bc91c4e18a438d862b0e221c54475830117b21c4a621c871179218a438d841d0e2a38ec39282d1078e384a438cbc91c4e21c46218b510ed915e61218578988718a43b784a10c4e1dd4311841d10420d343b58559018201bc03886fb08ee37fc1ac4bd985722922438cb511792389c05e8e4510e20b445ec8e4718860b443138ded1c921e4a621c6290c4e18146cb8c429c8f18a43d087951bdb0f1c20e8e1297b30b4431486270bfe188c5ec83b11bda12842118c3f09a537b6314824d0c0a391c621c7f50f392f663d0879517b21ee2438ce450c5618a43138bc91c4e02f41268623188621c46f687bb0f461efc724c5c518fd37b631386231c9218a471d8dec90e318a4313862310e21e5c3dd87a317b310a45ec48718c4e188c72486290c4e1e3454c879f0f4210a423a8c91076221c41838a4112be134a621cc431b2e128472487970ea61eec3df83c7083a13942ad85c510fe1a0c13d85289c93128433e8e3b0f2617143ca4e3b88ea19a26cbc34f0f3e29143d04c439c8e108c71d8d9718861efa71dce3b0f25310e21184751885391e3c687a10852365a722c21f1c8715540dd4d97867a0ec42b3837906de365c1a983c70942382c1fc887f0016017c04d4d9792b229040068d969c83069442d4e3f85a2094a71ec9f50ef138ee3c68795069a29126c2c33f07f92f265e486c89a9b0f1c19e855d083e0d341ba836f1b0a353271cc7450dfa09141238007068a02541fd4e378ece38d612186209c6737d4718c3f9089a01bc51f4e2f8bfe1574272881f120938b62ac85550f0d38ae16689dc9c530cdc1c14e278c4a1b4a712ca7f0d0219fc25488ba9c4717fc4b14c5198a2228a710c78f08fa1bfa70fc065056138760b081a89c37085c1cf85fc9c3305dc10c81b69c2f17142944e158c0a28624a7c17b129e215c3da4e138bfe181462a4e118c360f9c2864e0f942e1e5a706c25102f61b2a705c4771c130f1c6fa4e0787920e0a67ac027067633d26c8cd910ea50406088811908860402702c17b0b2213e26f8c7110e9a37c43a34e03859a0b6c3bc4e01999a1c2c16886fa9bff0cb41fe49b580ea26d2668c55f19a10fd61fa801907ed2fc61fa83f7117e2fc2668c4e5130a25846684dfd80aa016c0ee4dfb941e13da6fcc33f06dd37de30283f700de09526fac41f0f9137ce3028b6c9abb11ac1e68d5c9be305ec3028def80ea09526f6c77f0f1a2b4c3ce4deb80a200c26f4c3f7003220aa6f3c33d07f9379624186c49bc71e5c692870a84e70f3c1394cd385ca334a638c24305112686301860500ea268412a832d18e1378619789a09bbf08ec4e44ddd843a0aec17183129bb704e44f14dd9826e270a4d3c6430486269a6ebc2cd0f8d37560c28dc2956711545594dd38b2a198a6e8c32d09f914fe29f82b09b9f0a744ed40098222002401a4dcd846e2f9267bc28519ee0a0a6e5c297029a0c826e4c0891b75371e1df84029b8b060c0c58c469b870234132416982d206a26e0c187118136fe22d82df148d36f60bb82589b7708ec6dcc29304bd26b632189ac9b6f11f43364db585c62da2139c0ef15a209cc0364c75843231d26d9c2dd199536c604b8b5c97ef2dac5fb8b5c9b5f0bac192483f812220fa6d6c569030e321a06ac0d5001600c26d5c29b111936a616a8da788aa198a6d2c2e704dd368e3938721106e1c8a6d0c79100ea1ba26cfc06f197d36760e4876c819319040d28c3901920a126cdc71903921c3a6ccc7190a9e1e426cbc05300613656307860104d11fde31587f684df18ac1374d9389b21b226c8c2d10e85363e16889269b1b191c4704d8b89020e0a6c4c3f5021a0fe26c3c59109f9361619f809507f1360e3338d81873619a26bfc5ff0cb935f611e825e904f1a24413866a9af711f4334495384ca097411f89529af30d1457d4d778bf60e442fa4d7585c228d257ec1eb15f935ce2a68cb7865e32da6b8c18304c535be2d0866c83d30bb40f482ae9adb166c3304d6b81e60ac26b4c57f055d359e2268aba947701f40a78a3a9acb025c1fd4d6388b2198a6b0c297050d357e0188882856f15fc15b4d5d81e6112a69ec61b0a0d341e482833d085a2f5a5eec46d0cc924be321892e90ab0f1c42a45b589de2f722d6c5ad06fe16d260fc62f183d18de31b826e96830624683487d852a21f2553c61b1681048e14a8122945f0a5455349e98c7228ba4c4c00513d125864b08988925f109c4974c81852a34f250fc2cb143d2ebe1648bae97cf15746404b318c962cc24ddc23717cd09e630c82788a7314e44dd4d138ad6344a685c56b1a15347631e8d1c98ff18ec63f49b98c8626e24e3c4e5138d)) (q (ReplayFast.packedGroup 6 0x389c03380bd0c462a640cf82f7052a0a141418247016e04ac340440d8d82189c20686cc8f030f1c20f833d1c65103631586bd1c4e1eac2e280670ac61e6c49882d10bfe1814311819f137614a4295861d09ca10343c087a70a9a094432e84f589ea0d62206c3c705a2188c09c8e13081a0a345cbc2e106291eae31586bd0c46019c3cd83c712620b442ff8b610f56258c51087a69377067c1e3841f12a20d342b284110a5a2c5425384ed000e33d41c1479b92620b443148e2700ce17fc3118a990f36067c657870114461e744b187a11376158c2e2806f190a14ac294834f0c3634941afc3f706be0fea511c6231c5e0d3c603493192621b02510c55f09ca255463449318c4e181451082cd12621eec5118b830ffe1ec2511c6270906385438349319c4e0b3431589310e96324417087ee9263019c71389310ac61714311819f190a389433e822b094e35dc1c149318ac6171454c819f192214ac63e8307069e24fc49848718c52189c3118a990f3e067c4384a218c4e28841668a2316c21ea2511c3c70c56389c03380bd0c0218143118b610e961eb43d5819f172e1e042a9825300de01c4381848314460cb468c8dfb0f4d34662af84e51a3231a64158620972f0f1c20f834d0aca22dc208852d162a129c27687e3154d2e265c487b30a9a1e1a5c9c38906ad2e262a985470f0529f6714836e944318a43138e2700ce02f43118a990f361e7c3d0819f1bb621c615c875d0602090c43882b093770b4452448a392ae142a438c065051903ee1e7862080cf189443880670e4e18a4315871b0e220bdc475862500ce1c9c438862b0e22189c39080fb13761c64451871f1976393c39149bb80ce1c745c480fa9147019c43886250e4e189c39086290e3618ac3888e4f0e46139438e80fb195e1bcc05e8623078e353471a871301f60b1403387170e3a02f430283a30aa6094c0378a0510ff11345998a2082d726ec35f40fb80ce21c431287270c561c4431387210e4a3934314871b0c460bdc34084a71541019e438830f0c4605ac07d8e2700ce189c31581c910fe0bdc54c874f0e8e128423387f18fe2172c33e406790e205ac713806711460bdc17c862b153212843fd84d7083a37c2451c16b1c4e21fe47584c98c521b1a1f2c9df07f5019e315887102d6389c07d830f017a188c1f281c9099223ac17b8066899318a445184730f190f9607d887102d6389c634862b017a188c1f282f71532019e3a383c700cd0f9631486270c4623ac340867f0f3e228c3c684a50b9e0d0c43f84c9018201bc03883fb07ca1c0243fc7fb14f9019e20e84a110fe23ac17b82fb05f202d43fd806715de2fa458587f087cb0f940238ad38076046253ec47309ba0eb4023444b8c4a18a43d287bd09ca26fc31183c7083a18841218247048a1da400382c5068a38c41fa40fb82d621c407d844b0c5218ac5cb862b14fa128471d88eb05ee0bec17c874d0e8e2b4c3fd80470e8a0ecc21184da94fb228c23c8668889721c40b580fb0c4a18143e187b70c5205ec3d2844b1bde1e62225c475078e10746fb40fb9a7218ac3148b970c56189c3118d7b1b12228c25088eb0cfa0bdc17d82f10e9e13942e5838308d20f345c9844b00d301a407d48a38c52189c3118a990f3e0bdc4518ad714f9362623c8e50972f1d4c5cb87a29a7318a43128623137e1ef43d287c309ca34e43cc80751af61c3416c8a489a7311d41e3841d0c4237a46154aa19b060e0a0b5c16b154231a603a860505b6094a5c4c0750c0627d2550c16b0c062a842268b889887199c3348d830b46303a12ac2550f752f962ac854f0f052af6162825082d7389c302816b0f1e2af437f8b6d80e20b641294abd90e2189c3c9862b0e8e393c3ca85550c022af43c8817b188613e43cb85890cda34e4451847114f92af643886270f2618ac3a38e4f0f2a18a43c680bd0c46253c3cb8abd13061df255ec4e50aba25f457681a7034a2b2455e8a3d16052af63ad8abd02792ab61a6855d09ca0f341e7800707060d0435383910a1600341b9494f85ee228c3408d8318d109563d48caf0e0d05ae0b5894f0c4e09543d8854f19790956713862b04aa1af44388e4f0d9d1d7e3148a991c9e1e8212ac94f02d6155462186ca82d7253c713862b0c52189c438862302d609543d4879b0e961c0c27283c700e238d46e6875e84ab18ac31486270c4632bc38087070dee0f1c2728e4f1c6a1c245568e2f17c905ae4a7862b0c52189c05e862302d61ea43cd874b09ca0f1c6a686211c6a091c122875f000e0d1404a8abd144105ae4a78e270c5618a43138871017a188c6c4816b0e9e1e7c3dc82f711461a042e084a716da095403789571b16288212ac60502ee09525b6c2f70d02129c1e38df50ace2f24712416b8c5618a43138871017a17fc31184e516da365c1e3816b0c421d441218247048a1d9400382c5068a02546ff865e9b13253c31586290c4e21c471c874f0f3e0f1c4c18785067a107c7098d89058a064c3b14e39929e040c31584e516da2f944c1874497cb18ac314862317ca0f1c4c186211c6a38e455e875897cb260c3bf4b6d85b638ba4a7ce2717ca1b443028857129e1c0c3d3807116d9253e42b862b0c4e253c724887118421c2437b8e4f85ee32424a7c555184218044a7870509f238162c4866697cb389c31586290c4e) (ReplayFast.packedGroup 6 0x225614b8807034e225249cc299033e14bc52149318532067c1414929868a24e2145c19f05152436194868100a62432491c22d0bf9245e0cf828b03b9234e1fc88c7801e348243fc0ab11a521c619c850a90b3052c0234855927e1f423fdc5cf09e91f8e2f987e180b617d23eec087000d1a36346813a8f87069429647bd94fe2a3a3ddc197118d1ee60c480390039057e021815e8f572c2c4ab47a9803e039a3c7c02b0f1d1e9601580468f1f052c073478b843e306a2a8c2cf139d14be0118299033e0a0c14486b1188a226406e444b8abe258212ac02319be038c44c801703a901a62bb85ba80cf1804197855109f50086311802100d2189c315852f00ce093c3a784a104a9019e03480210a5e18ac03380bd0c0a188c3c784a104aa1e943c5862b0c46019c034852f004202f43c784a104aa1e94302844b14321bda3d2c4a104aa1e9416d87528f4b128412a88eb05e21d046bd82c30ded1e3e311878f153114be31480690042019c31280bd0bfe188c4df87bd0f4a067c14a887d1a7e1da43d487b70f561ee43cc841d078e14bc3e189630f82158c6428c810ff61eec5f7849b07051eee43e856319021fec14a819f161a02cc44887d11a3600cc02a84da8a5f18943dc879900ce01a44df82950c461ef40cf8d3f0ed21eac29747b98c4a019c03489bf052a188c3de819f1a7e1da457487ab858628bc38647a9852a067c4e0887d19a11e3e0cf82f7052a09541418285094a34a2225c41d02aa11dc577425585ee1a02034c60500d20954313878f04aa189c315874f00421ef412784a100ce188c20e83c7104210541a880b3089615b41d8893f09a6119c542444b84aa00843138e3b0f76112c3d880691c461ee2225c2550c4e18ac3a780210f7a093c250806900ce02f412686050c46112c3c7ca170f25112e20e83c7104210541a880b1067a382c2b58df507f211cc233809b0706139c4aa425580d2181412a844b0c561e2e50b87468897095403480210c5638ec3a98ded15310956034878f04aa112c033819f00421814311878b09421f8c3d585c51c1e1ea430287dd142e1e523eec0670abe18143ee855304a235fc0ba858913ae143a3eec605142e1df23d5c02118fe1e2a3d4c7a90bfe1814129896300ea1e523d4c0bd1b42094a3c5c6290f5513d64948530889709543c7806900ce067c010844b083a0f1c70980210c0a094c1e3841d00de01c442c870a889718a42ff87a314461e74225834f12c61e842b185c50a55112e3148a230f3a112c2e28e230f41112e2b2862914461e7471187a1076231f43ee8917008d09563c780690c4a18143e182550c4a18a43d28067033e008431187a90f16112c30287b70a9a094427a8d7e8f5310742b2834d124614b44a484eb09da0e0c2398aa68f1f01a43c787a905c20c2418083070fc22ba40348021096617fc30280470eb6094c03780711c421bfc155815301d2044a3f1c4230aca0d34592852c8f5718143d547e19c7600823d4c629004201a43028623192223ac33f8ad70f4216dc2e583831b121e742a387a90fc21eae50b878c8f53162467c85de8f4f172c27585308f1f1894034860504aa14be31286290f4a008442a806f1491095650b879880d301a412a862b1b21095603480210c561d0c1678d7b0ded01a60348e02824709340918ba905a21d5a091c1230ef101a601080670c4a02f4034825511d60c046bd8100881b0b3c15c86f880d30b343bd40218c56019c71380210d7a0a5462840578f2e0b143ad402180d21814010878f00ea094c1668770804300843028a1700d21b12010c62700420b343ba40218042015a091c2b90ecd015e034805700ea180c4da8e3c80af1db41688796804318ac09180691c4e0084180840d00ce02f412a80571c4e019c0cf8565069a25f42978b150b8a1e066c185af0ccd10363b682b90eb50086315802102470b343a140219c4e02f4033825500d2048c02b862300ce067c2b2834d0a5a13b4713852f0b9e2c5401081ef16060406166875705861bea02bc0670c0626d43b58de10ee6157c27289a08043019c0cf8e270c4615941a6852f162a14b42e7861d09da0a3405880b3000e011c0108039081a015c02d81ef06e62c0c00c8100881b01d40338605134a076212ac62910e21dba091c2cd0ed901a671380670bfe188c20680690c4e18ac3a782f7052a1e043d887a70f7609540918763058a258c3dc822906451e9e31387a68f0301a43138067081a18ac3a78295049e389c05e86230f4e1eec12a81230ec60b143c087a90f7208a457a856919022b223d4c0690c4e1034315874f0f521e9c3dd824f0c46019c12a81230ec60b143c08785017a17fc3028a4b0746094c037887f0cbd1e9e302885716da1c1a3cdc5a30a19093e31386290f3d01a6315879b081a389c03486bd00ce02f42ff86050c46067c17b89bb052a0a0c4e08d3f050a02cc66888911c9e2e24127825304a2197c0378175089a075457d800f1055093e30082c506421d943b081310b2202fc12784f880d318ac30280690ea6215c5b686f680d3188c0338e27081a1e6c31580690da20a540cf82f7050626ec1e38e4d0d02129c20587e317e11ac60cf8d1b105501a61e3855f09ca25543d3875310ae1ac472986210706129c50388cb00d11e9e0cf82f7052a20ac14240698d020494034479b881a)))) (q (q (q (ReplayFast.packedGroup 6 0x2414c80d10e7e249439989b5892a2432492c299033e19040558421084e270414483d70e621cbc003844b0a5e1cdc2998563065e352439d490d990613d2068c009059a1b4c48680d111c31b1c5a286be89eb12540cf864111c219cc17085b7050a187427a40d18c82067c14c824318e20a1406882e10626085c0ea817504a2182c47086c6921b0a640cf864101562704498828907ae0b84119831504a604c4037890b992e0372004c6c10d92002421686c50feb109c15cca590d8d002600482b90fea1cfc468c73d0dea230e22d82d7148d1fd636986b70e4f36cc36846e799421a565e8870a8573002415c86950e7e1cac25b86f48d2b00dc36986c508421a3e2bb813719a61afa2bbc701168a1be225bc2e516d10ae6004864104860ae435d444f872a26d215cc0370d8a19a4139c46d08fe1b9a01bcca10d6d002600482b9006e048c13984b70e7d09ce36986c50842078e03c8a470d7e0b9466984b5146901e63d18b450ecd00de35d82b90012144401b87270e321c9413984210c8e291c6c7871b17aa113c22c84950aee165c2dd403784860a9c0818641017a00e4362808b0fea08640bb831904b204c408c803703c61a5434780788feb120423786e787c6249225bc72b0e62108420ccb450e650ae600481fd90ae1b120f0c2cd043205dc18c831304b204c4170806f055e07840fe80371bca0462004c0090da5035e15c86be80130f5421880ab0012035c03d80870813001c1ebc64119c5063e3208ab918e10026004818e80730b3401c418f831e007a139c70f05a21c920c7ce0300730b5439e400980120f542188641134a1ae401c8233100603664cb872a807300e45f280d90e6e1cbc395832f0ca60b9433b8315096e0d5a06ccbe51c1a183c11b87590ec205ec59a403989ca18841e688610ccd002600480d907aa10c40558641048609cc01c84ed034a230c310818f081210643af855b0dcd00e601c800685fb0cbc1eb89ae8073090c17e8039023211342388485070613ac4688d41031d09ce121827280131fd40048243003e048e5fe81230e79007e5e886d080130f5421880ab0c822154144828701ba069c0d2800906160f5417f890d008e007c00347f587aa10c4055890b0466090c3fa89a5934a0ae435d49a5859a1caa3fac6b90d860f542ac89a5191626d43fa865305ca19dc18a84b706b51fd639587f50ec126d664685a5068e006c4e349a58cd2199c22684710b122de443087370f662e1c3b0490b8c822154144828701ba069c0d2890b0616002602081250011242e17f8047003e012448580069343010408f80dd001a00d24b0cbd10e3116ee2dd867290ab033c42a492598520e0a486c243014603bc03688951455242e077811091fb090c05188fc91d305dc49648d18c82188417e83bf003e00e45a783da918706940b98c390b6a0ab446142fd921619040d382fd0519230e3e68112912b036442ac14b112d1fc61e780b100da248469847c384c20614690475f89da1f0a38ec00d00360dca373c9250ccd18060028e408043008431386cc899321dc071808f1056019e468800680431d7c0338e270c4600840cf84c9094225840558299084a324a033c62b00ce1af2184c0ef00d9019e71389611492258471386010c46132405580670612008414c819f13820a2430e861f048a24bc22586050dce1c743b680070ed61dcc011832f10aa1ddc2c984f68e3b0a64713830905c2375c003802310aa1b3a373c5331c2e2e22302c0ab08423392225c61d033e112c415402180421ae2033c961099202ac0108e271262324438a87230e3a019c38f85470c0a1c5c1d18357065a0cbc38c8421145918160558c391262008471386231186109c4978cb112a22a8c30f8719000e124c254828d004a069c02389b510961bca033c0211c4e324405589310e46181431184e5121a0b3438c89a50e2e154c1d1825304a20d5c0ba832d07b2143425d858909262aa2010c89500ce26ec71386e7061e18ac010862315321b6c3a984a1084a056c57781c90e8e2fa43f848959376389c17b80210c521b9c44a829702b60c9244ac2f711d61b92373c6e70ebf18ac35e46e78dce26ec713862305ee0a5c3af80ab1ac2225430f8e4f125e38b44d0475f8c52019c3d185ff11d226ec7138b130ebd23a64dd8e271c9e1b9c314806705ee0a5c47486230156358430f892f1c5a22544d0c321129f085c0dd490d88422682474c2db0f451b9e0108e27137618ac36d80670dde0b6c37385ff1c9e1bb44b186e911d22f2c37148e989ca008431586db0c521b942ff86050c460f1c3108247048a094c003806f068a30fc1fd47a78032142a033ca4b00ce253c50c8e2713763184302862305ee02ac14b8807121a277c06e40679496389c4dd8c61036618ac3008623129e2924553874d0a9e05ec47487471be601dc37b806709f21d142c4834d0cda1f3458781690f4d23a621088e9151d2a9e33386690b461f34547c2d90ded253e5258e27137618ac0108623129e1b6a525ce27137618a40108a990dca292614b8c50937726ec3604a438ab21b0a516c3c707f2023c03f8007105628b24dac0871369288e1668250943306cc3158605140f330412849d7889a2b324ddc2cd0c0a200a4dac14b01bd26961a6892f0aba25f458a81a5155926861e3892909ca31a24b0c0210d69) (ReplayFast.packedGroup 6 0x20ac47e828705121cac387820f02da05845a585430616145c09f84e101ca21ac39b83630a151fd655482430fea1c6448587311b922c5459289ce9217242c38c48558e022c2c4e747f58012144455482b900f3090c32180ab185e2bbc638828706a2001400181a102c20bfc02387a504ba2fea01acaa900122c3c3fa8855001200d411d8af300f12db63c68b450eb521560048aa9161e21543fac24315e61fd46dd86ba8feb1b1412687f4961f2aa40048b0f16da00d45bcc23b04bd00d628880090e562d1401b80350e652db6121825f0e62090c5798a890e652c3e5548b0f10ab1b1412685110012215401a8b4f95121b1a01ac0ab006a2bcc0718b4d804a20aa587cb0f168332843624b0f848609345878719165f078437f4b0f80122aa41218af312162e52579c6430156038c0708051112d2aa655486c095d3159c6834ad581562b52347c6c510ae1a3a56ac64310a60f1c1a8841507ee0fe421f8363095e048406f4aa985261aec48586b89457150c513cc6f04a5248649082b49373332c368491d946a0c5409b870a9217150c70c48fd80de23e650686be91eb26946de489b8e7a00e45e8489580de00e46de486d877e182456a841490ab0f5401b47c1859a0c523dcc21902ee06d237dc537165d00d6055864306a226e451384130c3e0114020813f11f2037c1468cdd0069002600486d2896b34ac3e0415f823e057c185400980121b22218c3410f722d0449f8d0a80cf1f541324009801228ac14c8dbb111a1bea004c0090d810076011808710b2247406e4009803a2ba4554886d003a28ac004835100ce10c4556849515e61e8c399808b05a2291c25a8cd3062a1d7417088fd10a907fe14c808b10b207fc47e88f510ab0a6442c889b119e04fc4854067912a2154249806690db2aa400e886d15d310b4362486d803a28ac4368ae915e7125444a86c695d321b424a849300120d4451586c710ab0a64321841b1152187c4fe885490db0074515886d112a2ab620386c6912b108439886ff026e0b3c66983150eb60b844d3486d80120d4400e8a2b0532019c218808b0906216444a8419155a091c43680eb119e0b8433b8653183e1d7220cc4190e552ab614c808b10b22ab406e8131027e334c467875d05c2307a556c2990046001c44d88a905c2185c33b83fb0ca60cb43ac8af306b122560ff8b4e90b300a40a580dc80cf0a643218421115227f442a8243169a1d6a00ec01d00ce109c3faca890fe31ccc55687a28d2b04fc42c4067803a0f54515829900120d442188643015622a40338493083634c430f8287000e0b843f886950dea1cf416b8457148d1a5670086948fe3021c42a406794560a641ea84310c8602ac454801d00120d443fa812300ce1fc45b6845508ae2de438547f1848e1fc23fac0ab0c86090c4d38bef05c204c444a8a35161e12f2033c0ab0532019c3fa82e50ece1be4574872a97df02ac321829903fe269c63882ff008e0b840cb8029146a037439e89fd1c021b9a3faca3510961c2a00ec7f50039233e467828296d3115c35b401d87aa10c40558643001228ac5b4801d00de2ff41218bef05ca1cac65086f897fb0f540048a2b0532007403784310156190c14382e117df0d445d48be999fe0f725d4c3bf0c122b5420d401d801228ac5b483d5086202ac32183510532007430f8247048a090c20d849316da115c37a80070df2103401182e51713316c18a401d94560a641ea84310156190c144819700120d443f88b69000e008c06e8131112e012c00e872f19421bf25c3c73919421c1a00eccff097a124c20d83bf07b60cb4197801d03121b2a5b4c3d5086202ac14c8b6900cf01ec0438cd50c86019a5b4c3d5086202ac1a88b6910aa091c1228b79800e0a6401180dd0262052c09f804703362e5c1414b4d8ca62d325b6c4bd0262242a5b4c8550486269242ac0ab0c860a6414488550fe2065c4854b4f91ca011a59ecb3d17c12cd625a8314962b372458a86fe964b097c04882d30dfd2c560488dba961f115c3854b0b85a61c02577c24318e22cf41434ae985a2332a566c243055e0a14564c2091ab52ae637f8db30f2d2ab61688bd0945728ac3604aa981562a5a525c4f5149528ae3648a2b0da52a9e38d8b450e2528ae5158a9789ea1b1a547c2d3139f08644e74a7585721b12525c7330e0232843c647cd855e07ac3e6866883c307843984a498b4a159c2844a2d88e219a2515c6b90012109c40a8bb681970b9435f403781962864172872b006e1d6a50cc13716d20c54080c1010e55032e37a80370dfd002600480cb14320022065c0cb1b75286614983d71249277e16b86ea8d2b0c5409b86950dfd26ee10c8312924b36ec37dc07d186101e603c86fb05ca2a5c3ae877196f61d6a37dc647146a363454b878d057e2f2a27ac495080d034615f8bcc8013002414c80d10e5a1dec3b884f50df624944d749b588ae29d24d7c9b50edd249614c819f0c8202ac210842705121db43b5844b08ae01dc4d7877289eb03443b8877b00120a644dd876f124a1d5c32984f4924b03443b8877b001226ec3b784950532067c3208243050a0b84492842d16f61db24ddc299033e19040558421084e2704498828907ae1db43b580070896021c011852f0ee603742b188990eee07540ba8b2a924b1dbc3b8843110ae36343bc40d18d92)) (q (ReplayFast.packedGroup 6 0xcf40f189588f3f0cf40f18a0280130024369479b811e21ba3c9c61d04c11e3e2dc87fc8ee321ec0334763848201f413046e789ce1e6a347c3c9184919de2af850a8b6b09840c387c28aef01bc13245498a92164c1d18b1c85fb153417e451f853e223443d8dd5000d12f637b8b650979140609b82d3062912f637b8b2912a512de06c82648863006c003440988da255a1b1c3410a1d0c2604687ce857b0d3431f855d09ca2cdc0ff8a488203022411e810900f60402004c6c11b4a002435e4281802a0d22080c24b014a040213fc219187507fe296852702c22eaa0afc23d0c41052e17386bc82470b9c1728740821320cc1314101879e0c2206ccd2100360fe204fcd570f6d00de0be825880130024369401f84760a6400f809f01b1007e0178023012209840bf8187188e3482004c01f001200dc11d829910f2008c14c8d0281b302441308d530f890026004801f053200dc04f823b1aa6340a04fc07d0146038a01bc6c90d82007c0048363013e00dc06c84f50f461c046d9873281b3027c01b801f0012040430b80d901160fdc1fc844d08de0424011802f1a42255c09180a30502238400381810b69048e0ff8aad0246125452387a28213185c04583f70532038c073827f02122bfc47040d9813e00dc06c4101813e00dc00f82990012036408080a7029600a40af414b8202029c045829901ce052c0afc0471a762382080c08b0532038c0708859004620ac44b40d989ea1fc43c64037803e0a6400486430156040401b815f11520d44017840911a238043738ab8813f007c14c800901b2027c15e89ae813f007c04f84f50edd102643b8c9e813f1dd414c80090c86040401b815f06a2190c004809f0df61dca06cc40901b110662af898511791026004801f06c70af436384950012007c14c890d057b067c32082990156270449888a904aa001a0f0c7910e6e3284382415f8532040403d836281b313d40af80d8831f00bc0b6c33d0ad60dd20afc6430d8d036606c815f02d901e62b6807882db1b3429b816d0d8d057e00f829903c202ac0c7802f01b222a40af86fb0579078600f818f005e036414c800903c20d8c42b84090e662a24398440986a61b1c24a8b450ee20a6401784f3048634ec47180470f1e021c441856d16f61e54695879282db125463d40d9803e002406c818f02da0d4c365802f053215ac3dd837706ea0d04003882b0146039402c889682db00bc14c800901560404454809f0e0a057c39b8ca10f21057e05583c710ee181204fc299005e02ac072840902be226404f8d0b10ee05b2204c299005e02ac07282870506187c415819b082a257c685409f8ad60a6401780ab01ca090c4d388971132016468581df06f2027c28080630c41063e00f829900120d4401b8a9681b3007c00480d9031e1b2a1b1c2990156040445487dc831f0a6401781e10ad61eec003818f010e0d4c64d843083c3028c03d80e2831f27f408040d9803e0a640048351006e310c3ce87b10f0612542a08c7a8193139c2c34079876a0dda01bc0ab185d007e364801f0d8100d622483d2803f1ae406c80350012007c03e8089011a024401b829300f2032442a8495168a247c3ad40c98156102203cc707096e1d8a01bc293047600dc320818f124a02ac27688550c4212546e340378e0e1e4c03c884b092a1e7a00fc0d9006a00dc06481230aee007c35b808b0d890326121857703c2022c047807f0e161b3437a800705a2291c06482e1166a24720f0c89511361cc201bc1e1006e036403788f90831078601b80d9006a00240f0808b06c61bd43998137092a33fc25e4363811613d41b1870083c300dc0f08a4a857b2e1c3c941e184860ae40f0403781b200d400483ff0c8600dc045808f00fe0f1c4158007057a147c50c86b68a3f0b8417280c90ec50af631084ed0e720d8c38340378156190c06c806f006a002415e86c5006e021c03d80070d9a30e417088f50e56194c33b8493082a0efc5f442bd84860ffc01a8009057a1cc41b18b2e857b02ac321803500120af45c3868f0a3e1bd2347c3ff00120d8c35b42bd848602ac32180d900de0024043807b000e1f34170886d17d1036606c86b883c7062c0c181e281b336ec15e87b901b10af615e82431b7115de2bb88c30e7915de16789b88a3f04dc42584570926105455183bf0e5e0f6c4e1832d065e1cec646873686c704dc65082cf062a0b8436686c50d8e190412180ab051a214c1e3851f0c410af63dc86ba806b00d4364428988ae272a0f1c8b3000d040632180ab185e2bcc0718b4d06a100d63608363006a2aa400481e300de0244045808f0d1e15dc08082bd154e28ac14442bd8eba28343994101857a0402347c64301560f1c4158c41050d078e1b1803515521444004868f15aa2de409181e30d751a3e1b1803507aa2aa4288800915aa2de4347841886c700d4554851100122a5c121864301560f1c6388aef082a06846ad892082db090c32180ab078e31c4003816d0c410c2e270853b175904fe19e856706dd00d63fa8035155204fc5a78b6c85132d14395413f827e1c64144823b1b922c944e786fe851323f4398413f801202ac3218c2f00de04fc11d8dc900fa02345f08287000e0684170830b025a10541df8289167e1bca144cb1b062a04dc4cb86f8827f14441a880ab0c8600dc043807b000e) (ReplayFast.packedGroup 6 0x1ad428c813b0d72086401c84b305ce06f43498ae10d4a13c437b81010e5113c6278872f0ab206ea0decae102ee0864323862501ae291c228845d18ee06f42a18aee8d4b1d2427887328d270b9409184f10e5504ee28c813b04fe1ae209dc2e50d7e0b9c35a8ad50072220c41c85670a32277c523844d124e162409d86930dee1ca451d8857000d1a4e3128c770c8e291c22e8451089a277c44180d7096613c4387869304322bbc2a181ba8d27189437a814f123e2b2a09dc927148e11444ef851915aa12cc35286b90d2604ec71545198da2146456a84b31237277c523845108ba0c5463b868c8a33220c56a86b505ca0b9c17086250d7a1afc1218299134e2c2c43686c70d86146436647d385aa1bba3c2c339152d00e601c86c480cf0a7c43d888d0f0a022403347858df21f4c4b247398e720d3439940398f0a00e413742cf859e1cf23c2c7850d7923662a78b768f0b1e1456a87d9163521ce2b685fa8f0b1b2c3c286d105a222d23c2c4f10d7500e636282e70d7a0b9435f86cb04862b5417082e500721ad458a80d70f0a246c5878b1b10e6200446c86f30a9e0b341288adb0b1236dc35b4b1b81ae1b3a48dc24301ae0b8448d8077059e1b3c439880104b1246e17082e5162a1aea3c2c24301ae0b8456a891b161e0b343c28ad502fa09446478adb065e16246db86fc961f1cec58786f492370b4c35d807712361b0a58ac3090d7d247e249891e92370cbc48d4b0f9b6e35ac2d4838308fa35ba56ac6250f8500e63658ad5007222d43684b0b848621ca577c6b316aa16ea3c2c2430a6e153c2a68785192a1c5a56acad505aa0b9c3cb84f10ea52b861ff87f095ab0b9c56a84f1116a1d4a56ac8b50f2d2b3e11d829313592ae619e837506de0154018800d00162f6a556c61b09da28aa554c21d0e452a9e2bf82b4954708e44f34a978b4e143a034c927148e0e2c21e80689513249c5238c770716118a352c59d0b1e1a92525c5a70a0d29260998316943328641fb4a2b87ea213a50cc3f51821276611e89d8878b10f41e2840094070cf42b5879b91561e6c5ed4901811e3612470c345011e0ff23afc4e50ab6271c283875f086121ce2178299005e269c43688729073159c012834117e51ea604787a8906f00bc0118d20904f02340c5826089e313c435a48198a8214dc3c147f18c4a0ae2278c4f10f97372435b47218c0e145a278c4f10c8e1b42278c8190da1035e06b8b510d7613c450188f50f961c8403787cd11c11f2e17281230df21d3e11d829111b513c627888f50e4201bc6be829111c11c8606080d689e3280c278823d01ae391417082e70d72194437b8ad10faa2e9c1314651852221b22c2c2910c823442278c7f1047a189406b87c30966391405e83d5140613c42c28651052209bc2ec87cb0e9e1bdc10e85b908fa283c2ef465184be22340378acf0c9e2b9a2c2c5d90cde1c84379853d143113c611e866f05c20b9c663865109e2161437b883908fa087441b866a8b0b0a44480825d04be2234058867089e308f41578cc7006a288437b864508fa35ac0af88270b0a05c42784a21847a331c148825d04be223400b8061000d194611e85d90de6194450cc47d0cd6162410e8da29407035c4fbc133018524061488900906f08f415785d90b1235a44fb87cb106e1d3a4fbc29117f20a0a01ac06b0069274613189cf8f4e205a3f8c5d91105035e31280d68ee31e941b8414b853e1dc206bc14b04de035c35e46898c16094a06bc9d10d12035c2ec814b0f861fc44e88689062a04c444186b708fa1afc329823715c22832344c9d10d6a1a244e786ba93a3052c6eb86b511ea1fc435d8299036637244b2887b111a1f4a4e7cdc91635245e32089169373153456f49af85b632aa297c6410a5d24e632089388f7b18f43de46018c821802492c565124921fe321887e93430e3c1c8866c8c9f191c32746038c062ea248bc295122d265e16e86ea92ff04a44d0495f8c822882302c3c70c0924e62af89388a2718cc2894953831234d209ec1b302790a2e320828a8c0309143004925884e27da461c24711852486149887a8cef139433b491d885a308a03cc02d00f1243614f8d529217107c5ef487f852e21fa473c63d1c6915e631e85788ebf19043af428187320a020b4c20902d11fc6169868982961f1a328c5550a8e1bcc38f847d05621fc434488e68297052c17282e10ca223d2184c243052636ec157887b061225923eec1330fb9220e36888830d9d23ee3568a59092d1a2e52c87328ca31ad415c89a70d7d193e32786510c121a2a47cc6cf11eb391435c48e38c8625fa3ecc6670cd2360c2d087d890ab1c2c040885491c309bc35e48d194b21e8a45fc8bf0695230e05680eb00d922f62b6893f19d6011a439c35310e5226e01480e6912b259443d883290e715b4439488385aa33a240cc2d7103115de0ba857690f3057c4b28d7d00c619c600b80068a33101c2a086710a3103d607a80468fa71f4c379453b89c214ec5a148779332001a436c64113a1215e0c188fa8f871f0c364485596c61c2a429c75305221c923fec61107b51f0e337830f0f851fd62ac81bc8fe3121472847dd80e602fa345c68b13e51f3e2c28bf88f9b08ec148825e8f8b08f415747c396c2002435a444f9706113c64647bb87120e2c27e47b1800e02340c5826483c7))) (q (q (ReplayFast.packedGroup 6 0x108414c864301561322188cc7706222cc4350400980420f342088949094e00221b1c56b06c5274e22389d2873300541cc834a964b062469b4b1b8ac61ac443640a5879e029420b4b1585ee2b3a587c45b15952c2e195832302ae2282581ccdf19c12bf60ab832a95e3031c02f8bf4911f280c2b58955111d2bbe19e8c4f0a191dd638a87750a761dca56cc3bf08092b5e10585868c2719343094ad39ace0fea568c54503752b2e2cb8aa985be198a54bc45f15e1176e1da85fa80d3191c3128a350cea0c4c49385db00d129fe62483fc94e708fc3104a4b846e05f41608250948322846b44a3b826e0b4c18c49e59a2e14324efc1eb055d26ee31c8e16933b0f2469e84910ae123b61be83810b5d23ae1be83810b6520e61fd843104c51fee1198b9c8fb31dcc0bc87148faf06743fd474f90b2011a383c54f02f2166c4bc470384322aa234fc4f10ef20b243ab469784760a446a845819066256226cc8a50ec10f7e0c3856903bd0f4e0b0816505090eb60ac880700110e4631485410a2d0d1e11d828f05090ab61238ad8841b255c52541d78302075a0fcc6a10c96317a0b8c38708c504ee0be882280cb04ec03286d2822f1ca4551873280cb045c03281330d6d04e616982cd0de901961068171022e019401d8139062e085c16981f503f21c2438186690cce11345ba84c112560bf41cf870714821bf20b8c065022e00ec09c817105a61f62106c13902e3087418b411780ca35ec565406580ca1b4401d810d85ae1ada032c0650da220e401d406596a21aec0328aca8097045c025811280cb0ab401d834707aa02f4032817108f611ac0864065847a0c3c12f82a506022c0c4728d6b13be28f434384a100c905c611e83d5061e02f40498081000e08340b88301054a09740b18167133a0ad20b8c2af1ad605c4696420d847a0c3c05e84a1041a1f5c475830111da0a9434f825d02ea1d3c01d82d50f121efc6048724855b0e44156410d81260204086800715fa0e0a1c8c03b068f18ec1c8862314b1083618182af041a1a1a156c03b055a0d1c235823d08f60e0c22683d507a60e4418089cb00de098c0c2817f000e03bc15a85830cfa124c1d6434788d608f423d8383094219f42c085830c420ad41e7810d0faa098a156c03b068e08f401d83d5017a0f4c18183010fae23b41568435076613642498391075b1a5c16a875287230b543d142ad91da0c0c3eb823d09ae137424e867b075a013c1c18119022a26ec0498081055a2e94003434791d60c0c250867d1aba08f41ea87d711da0e4426c8b7f075a013c1c181190b0201bc04980810c420d1c1df87d50a1a0f7c16a8789065e1ed24ddc57d154e267601a86208e9f23b418184a114761d3a01dc13b00761b4a4c4c3010d7d25ee31482b8923f189c37d48db8c162e7245dc07319ad227611c897a8e970ed44ce403b807604cc3a5469f88461a7a3eec235046e1d023a5c139062900ee01d874a8d3b218434e85a10f6500ee3ee803a90a700b41b9403b80762d4a3a7c4a11aba29cc63f474b8e961b2237bc5a70ace17ca01dc6f700761c2c09c8267047626ec42988db0e4900ee37b8b910e9600ec364474b82721fba01dc6b70c7a04e41ea80bd00761d2c475874f113a0c0418387d7027a113445787648e9f1f1c3a787228fdb0a4435c474b8e961e8444e871a807718f41ea80bd00760c1c45d8a7f0fae1fb42358ad291770c04183863d09421d743eb864d0e961c6c61f813c8e970a443e6898916522d8a01dc63d15ae00ec3418a9714e500ee31e8ad707aa1284252874b0cfe22ec2e0815300760e0a3a5c23b0c7a0f4a01dc47b00762c9a37bcb910dee1af411c81390c5609aa37bc6f70d7d0e4631d87d7094219f46ae857b07060e441cd84d88def247c181813913ca23b437b87ef0e951bde3a4863b0dee128433e8ad10f8e1d4256ac21d0d9d2b4e33e85c1070611ec5c04ad18fae1fb42358a3b14e5247e4f287530e9218ec4758681123e1d2a4f2c13904dd239e29e8514851301cc14447cf93ca098a032c23b0c7a0abc1588065006a0a343e788e68ba7160c10685d28f5b1c2c23d87ac95972d843644a97875611ec34184d90b921f5a51dc7d708f61fb2328c23b0ca21b324fcc13d0e2522ee340867f094a22ea479c93f11e5277e0f281eb07061f5c023847b15a5247e2498c6a82732e4409d81390da523de0c582628273030c09c86c705c223ac364431188ba0c421e9cd6b15a219fc15783d3147a05c431047c38c7a2662352c58317f10c462ce8662836b11746e9413b923e1a943128311062a04c418981b50f86220c1ea80bd0c8e291c4938675089a16242db813d19fa1b2c35c821702750c4606581b596a61f0c36886a5036a0c4c060806f0622215610c86b8862308f467e88f70d9506d65a982e705c21f0c0da89f703660c443a988530f9a21540bf89f913310c4611e81b519fa0304365806f11ed06d60618311047a0304037826302ea06d435c491f8f861b4248dc54f0d951f0e31287c313ee1f766bd86b68d4b1f7435248f3805a017241cc2bf0d7d1a9631287c301ae1a9441c87d98fb21c2241cc6a50c4a35ec3e146a585aa1b42349c4930b750b3e16b82ce8a330b4435d44f185aa23ca0decc1d0a11040606b86cf0202302c01c413b8ad217d2080c6d113be2b54259891b15aa) (ReplayFast.packedGroup 6 0x1374364415982b21b220aec15d0d91050e0a186c8828f051c364414982921b2224dc49b0d9111ae23586c888d311a4364446788ce1b22266c4cd0d91056e0ad86c8883b10743644425884a1b22211c4230d9110be21786c8899f133c36444cb89961b22268c4d10d910ede1db86c887670ecc36443b187621b22263c4c70d91131626286c88947128c36444a5894a1b2224fc49f0d91127624e86c88943128436443ab87561b22239c4730d9111ee23d86c888f311e436443a7874e1b2223bc4770d91053e0a786c882a7054c364447d88fa1b22261c4c30d9110ae21586c888eb11d4364415582aa1b22214c4290d9125362df894c992f168c48245ab8b561a9a64ac22916c9324e1148326992318fc1a6852c86b715641ad4af7845228ca437c33d085a21ba4cfc8070336267c44f411b82362bda61bc63f069a30da025c04b1192044a647c0a30af132362b68cec991708ec14882609913190469f49f385be117c4f94c8784760a3c1304c8582fe06642b18c86990708fc0bf829b04c1277610d855505aa01944ee4c7f8ad6264a309c2390c25226e0ab889a98fb080c70e49178aca00bc48b4b1b85b6166c0be853718a5280e0cf8295045228e41548b1a831f0cf4501818f030206241a98007078e01fc1fc440f881e0d3a09dc2db027528ce1508a3298f713943104c7388be35b20f1c581010a078a61ecc3d17ef051449a419196d62d7400b828f18161fa40c88bf7018e0f5a636c34d014923de04688f698d716944e34827852608ec4134c698b8a19f2630c2d313c5317e20f88b698b70a5467782eb03260c941108cc498b3158c11485a10b7e17d2447c42d111d314640380e4989f13b432082450c413126037895a899313241a88cb0988b08dc161825086bf0d7c1968c6d0a59310e05a8c41825204741934c3f91420ac261ecb4919460c8a01bc2d9006d2d2614b8b4883f7086c61941f583f607d42ef4c3b814e0a0a12bc2c304ad30e61cf8b1e93e327c41424c3181222d524aec325040604744ae4c2f844e1b52614c1b903ea06ea612c3c70c7e1882611c2030351303e1cd8c0e937305e44dc4c1f905602ac14b8cde983b0b646de4411883e104255cc41f1571214e2b683b510a52cf62dc851294430a6c19549f393e61982288c51114411f5e2888b3c8ba714442e946cd8fae1b324a4c9490d991dd6288877496372c6c36645818b021b324ddc9bb0d992ab655686cc9297252c366475f8ebe1b32608cd330d9916162c286cc90db21b43664c099a8e1b320f1c1e30d9919de33b86cc889f113c3664acd8a222b32139c2730d99106620c86cc83ff07fc36642bd857a1b32485c90b0d990f5e1eb86cc980f30a4366428b85161b32300c6010d99093e288824e90832104366444b88961b325fece4b0d991ac635886cc926324c4366495f92be1b32492c9250d9914be29786cc922f245c366493992721b32564c51115912fee66886cc90fb21f436648ff91fe1b32497c92f0d992fd660386cc97e7339c3664aed95da1b324f4c9e90d99231646286cc97df30e43664be797ce1b325f5cc890d992fa664286cc938f271c3664be399221b325efcc8d0d992f6e63e86cc917322e43664a45948a1b325d9cbeb0d992ec65f186cc92a3254436646a78d4e1b325cccb990d992eae5d986cc97532ec436648158a2220524acc9590d9925f64be86cc916f22dc36641a383461b320d3c1a70d9906760ce86cc8a47148c366451b8a361b320ccc1990d9906960d286cc869b0d3436645c78b8e1b322e7c5cf0d99172e2e586cc8b7f16fc366451d8a3a1b32276c4ed0d99067e0cf86cc8a4b149436646398c721b3231fc63f0d99158e2b186cc8abf157c36645658aca1b32320c6410d9915762ae86cc8ac3158436641af8a2206ba0d5c511035506c628881b08a6314c4366452b8a561b32294c5290d9914b629686cc8a4f149c36645d18a2217422e2c5c50d99148629086cc89d713ac36644e589ca1b321a9c51106a5175e28885d6835b14440d6456f8a2215ba1a8c51106a11f463e886cc8ab7156c36645738a2215ca322c5110c892e962cf85f2877708a42b485fc820f041c061439387260eea5cac06113a52e461508b0b064a2e1e11388a097030a5c6d749fb8b3627ec4014b138c9a2c4a5bfc2db19d127364e6840296f300bc0558a6d113e201a3ffc7ff02fa164c56d43ed87da0fcc0734b7785d6090c1574a3188aa164451884550b2232fa067c807019e227a0c7c42d031d154610f855094db109c536410184920bac0808192957b08dc55e4b75864a0cac5b6c22d11412d961508b0a95eb15346294ab7852a08a457a863d156e201a5b1c2eb1b95075e0118d08832f065c0eb4b55878e10841fb479b867a10b43cd40db86e6036c1b749dd82e227725a9c56712092c7e2cb8b1e85570b241554b1385922c4a5a7c21b036d273e132825d0c3a273a29fc23d1afa2594177896b154e14fa417c82f04c92d3611e89c8944308ec1848cc7055e28845648cf696970cac6868324968b227c40380dc967f0b542cd8c58967b0a4c11d800501462cf41434b37803a001a59ac2990146091c42c87bc82030a540cb8cf6807700ec08041718b2e162c32e86630bc6192c25c8170965f13f46398aba964f0b6c0bb85971951268e61e84f8929313944d144c9805e)) (q (ReplayFast.packedGroup 6 0x1b5417b87c28dab24040e9899f02ea1b540ab8807055208542db82af114a1edc3ce87610f33194c5ea46d58532362c045803f16962a4226cc8a509b21cdc12b870487db0a640ad83ed09b91346008856d0ad61e543c8899f02ea074c2c9892a873b0d4c0c2801b002e0e7421684b31b72226c1b8838f07790e763ca87911a561cc2008c99f038a073c0e982990022371c1ce8189002e004c2b7878f156e02ac3cc878d18ea056c6c480e70552134436a439d933e07140e781d30532001c0b2818111c615bc3c68ab70f3231d40ad8d89055228bc1db839d1695371e0e98299048e028c4e0828311e21e3417082eb0f321d6c63a865319122b9c3ca401198a2371c0088dc9000d29e617b829914f20ca4256815a9b93074c4cf81810ade2adc36940119b8e074c1a88cb10d8e314414c8dc9085636e4045800702b6267c0e781d3053206042b78d8905520edc00884dc9b9331d40e94dc783a6267c0c48dbd8c5e15ba6dcc15b0856039a628c0a300fe1e3a5a2c89f18a11e3e14c8b4484af08dc12b41c3933e0a640e1802905520a0a1d5c53d0f1d0e7601f839d07551b3630a86cc9aab00bc21780e4933f1bdc6cb899e993b0a641948c9d112133262a089a98c4e2efa3d3c8070532226c4a380e08d9b1e9c6aa46b188ae26a2145c43f0959074e14c819f0516074c0ea8023005220ac5d841d385160a64366802903a61ac45d846cd8d9a055c37b49b38cea164c4c7491785320c82366c28b0c820a645d882a90c3a187c11d8247048a24c421880a70156011c36683210156106448b815b029a031c06783f91366332438649b38d8a1ebc39987010efe26cc3ce4c499892096250ccc471431051e0ac8147008d36de1ea82cd007536ce27681991921275621483b109b90eae1be83ab13aa364a6d7c42b08ea207255fc42f157d01a617380689b4703dc15949d9854227626d0c1350185276611483208de71c4c37989d90e31365e11088068dbf219c36f829b0dad364624a8d8f8c56101a63fc18918fd363627285088e47157c2ad87229b1700bc21680e69b13056c1944d5d852a1bdc6ae814911220c8a644c29504523574191424b852a067c64440fb848203ea07ac24b01ea30fa6c2c2dd14a53376210892895670b6c5594ac78ad622aa1a4c001000a021451583fb08520d22543c64305522a1c56349a38b36198a417c851111a1f5441748cd94da02ac1d68896918733744d14859833a23320edc23f04c1075e0c3829f0006008c0eb882703b6088c0d8407b814601ec42c88c3008d334e14f8cd29aff11d433244199272028c20c45158a8214526bdc153008d1ec614e888710f61ec2677c47b0705046e1478b8d19de046c49a4c69893a31a25edcc6917b612b26b7c1490946136a542c56d04522a12424c493109212826b6c5a908f2199263ac49518e9237e14d823d06460c9446f88909abb0aa40ae86f69ab70a6c1918325029222425a7c179169d355e1a785269aa70d342ba4d4d8c7e0d344b44d4981a60caa4c3c14902ba011a432c4e5030e157c43289869a8f166c4954d3987620dda268c3b709a22a4269bc15508d6364a654c56d195134a601681d899a324fc2fd48418c822102025c0f30095104e27285bf14c624f42cf858719f2058c2184339867210bc055897d069a104c0d38cd099ab139466a4ce380560aa44d648c781220a7406c80e7118e280266ac33d1a510ce62b0842f07622fac31f834d19aa25f45f383770672068c1c187a512d2051c6714d35888e12ba699c3b10ac2108c1a68ca119aa13741bb891119b132860ae8149194134b653188a29a53124449e83831a4b0f2423387c894fb0cf4704893d1a2110461e3863f069a10442b08a7c9a371104221850b0306001c120806c9a3308ec3208620974b16fc5d24d1782ba08b41934c698c7231a2155c23905d20aaa655c9150e252eee31f83c719550cc634c8330937f12f439446238c4626fc54c84a1177534462398d0d88ce0e0a685c5971575342601d86c49a0f00845ce4d0382c206aa67cc001000a063267acc09033e27041a74841833e2102676c73b0aa63522675c5530e2d33a61548d6099cf061c35c4b4982ba0aa258cc0451631026e081809a8c5f18bc5a44ce587660dc2671c49f09a911162228620889311243104ce180ca1ad266ec17504c9335e1d9815d09b533561a6842306dd334e0c3876299a3109c25180470f4a0ecc1bb4ccb867e185c1e583c9000e38a42df8c1094fb0ec4214849b069a2fac53e4cc58762024414e815b01c213740958467198324d454241e38852078a65cc55d09ca2412655c34d082132a61d885fc871b1a3c1fb84af08e90dd61bb838d06e9328e23a86689943011c49a85c70bf5327e217815b09b931d6316840698db0b546ed44018c66100261ec593197108361be820c933f0a844cf418f885a063a317c297187913d631784f4985f0b5463a40678366019a479c04111e52bde2b68af68237047c08d489b8542226a5bcc42718d92d2e0ab8c2e92030a5c5bc46f7852a2d2a364c3a90ded0eb602183ac896710b44804439896610e2219c4b308651236259848c891312cc24444878966121a21bc4b3086d0ee625983b8877b12cc1de44af896612ba256c4b3095912ae25984aa89b7136c36444d589aa1b2226bc4d70d91134e26986c889bb) (ReplayFast.packedGroup 6 0x5f427e46ab85821fca350c3c7086d1a5612489de8ce313ac3c046039b2e2e422e8c19d1465136626c86668b0b0cfc04c83f8888f111c09384ac8b07051c26a4579878e10741fb456f88523492297cbf90fee0b8415944d990c211a6234866889a316dc35144c987961f5225fc09107f912d6048829f1b15074e14f802f03a500e603280388947160c29842f38c9a207c179449989d20924310440d89ca142c286855b0b610fb62498d751ad50f0e0ab822d00b90d662ac8358877b192432586a0875b05d41ce43ab892613521cec55903710da64038368871f0e641bc43698f4a29b217ac32505ea0c8a17bc95d06450bd60a489348273067c2b28138840b0f1c20f820485e72af44f78a0502ea01bc22689e485771074615427988ea10a453f8a2a84ef069427685611921095e2b28db284ab13a45634205869a22dc410812b095d07ce23683c917e10786236894083ab02ac2108cb10c860f1c1a88c27082a20ac4d688e3119a083c09687a483a715ac0ef41c3930e0ca20b2c3b511e5056667b8afe82730a5417a82a9112228da03ec56d00f903961a78530819f14cc2a189bb15c903362158daf08ea10c41fe40c782ea374204fc6ab07861acc24c407d805e10bc69c407b90a6006c45e401d853202f436380ab0c8622a406680cf01fe0b840728427084201ec1a8819f127227044718be10072001c119802300fa1cfc36380ab0c860394213807b06a2067c5f0829911522704003852f0ac6033406780ff05c204e421088e30466008c03e873b0e5e1cc4183801d0dea04dc22b89c280fb094c0378b8880f71b1c072842102b203fc12382991382066c03d807d00de02ac32181650836124c17080cf019a031c0e1809f1232094a0e1c73100761cfa063c1590d8e03fc12382991382066c03d807d018e039421080cf0cde027c36281c30de9056636380ab0c860a6445480070d8e02ac07284210272033c06682990046074c00e8159026204dc06e86ff00de023401d86f50e1a15e412982370df1074e363802301ca108407f80cf053202f40cd8307040a07540c480390da5056606786c702b203fa0e6c23b0b09070e09c8457019e1b1c06680e5084200ec055864302ca106c42486d282cb1b1c07284210c3e0f3c3218299015622a4003890d11c6066c00e8023027203fc17080cf019a0c54098813701ba1bfc37a806f00761b4c50685790df1039607f80e50d8e04c40678159819a2e5a072c0ff0d8e02ac14c80e519be00bc014882b11c6066c0cf8165008d04e607f86c70c8602ac14c8425027220ac471819b033e056444b80471aaa0596096835115810566014815901c904e6363842501fe190c055829919be09540ac8277112d03fe363864301560a644d6861f01fe1094415841519be128c0ac88ce81ff1b1c0558931123e03fc36380ab1262132414c8283033626b430e8acf019e00bc5368695105631fc0f040ff819e1b1c0558931159e132414c8283033626b4119861d134e190c15680cd11521b0c1a88279092603fc0038731003a2d0437f40ff966e212c37a86f9000e1c145e680230312094c385806f118203743678131097d033e00886c080f70a64579842501560f3c03d806d1a6204942238d350af203fa066c51f019a190c055801105321cb401082c10eae090c4d385791a7631c417f82e10ef6067c02384c900520eb43b688cd01ba03941a8876b00de10940e787770c06350c4fa83dd0ee61de42268b82819b0aec14c8643015622a41698067134a04e469d88e513fa1d3a04fc247013e1ef436940c7848e0a6447183cf033601ea04fc29900521b4c64788fd0146091c14c863d050e0b846478b3501ba10344a24011853200440e1899f039a03345494011933e0a6412b80110156190c4e0878f115219c2008c99f019e0fb405180c70ce2031c06783ed0146267c52a80cf0532039c0a680c700220e3c1f680a304ae074c4cf817502ca2bdc55b8007030a027c39987010f3a1dfc03b832f192a13620b2c0cf11360a64073814d0f4e267c1f680a3018e10c41c781d306a6095c0e2889103ba15bc1b883bd06fa0dfc07e8a7905e6174410a81f3048630fa063c38f019e074c1a982570532071444881dd00220f544cf800302c605940c0839d0ada031c3d3889b05e6347410a85d106fe0d2c1de8370818f095c14c81c5112207741ce856d133e05fc0c08011071e033c1f680a30a660f540e98175018e29a41908b6305c20bdc3db8369122e1ebc3d0439d84ae0a640e2889103ba267c0c08dbd03a5027e1ce8c75013d0e7639789b50df90e3e0ad86f6819f033c37b4369896a1cfa12bc19b100e1bda0e7c6270755007e17b86d28023004436281cf1126201c4cf8299003e005c3c780a71122077413d8320839f267c14c816111aa22440e2c2f51875007e62880068023074c4cf82990a66073c00889010ada15ac1a9839d09a210b465981c506e20e7c36a8369071e226c045806f003e267c0ba81d30f860b8417589030f6e164c4cf81750e761d9412b8708922f189c2dc89b28f6f1edc3d98b390ec1240e49587b712061eca3e1c157122d0e3e15483bd000e0e3c50489988dab074c4808353085a0dc40ad83b3055232721f6c29916890da614c82f70c7a21da0e2c299196610b42b5899f038a073c196843110560da419b816307da))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15d62aa86ce82af190400887a9100e055c0d38bb10c3a187c298852d1252171c2ba47a9811e0a5c3d480e71762003c4ff4a87852a2a1a59bc3a707052cd60378071145615e2598c99f0ef12c5600280b717dd2c062e385f495e72af405f4af18e621d1c4af87e695af030455ec07300e21cc23c8c731157a1e42567cadb1bdd209624f882493d311a44f44acd85d22a8a560cb9b0ec12af66cc8a92807300e4362411d823a2bc42bc80b886eb0dd43624ab78ee600e43c84a078a6e150c38f49e9952227a24c5c98b0eb51f7639487dd140d05ae0b5873292db170c56b458d82b625b2271c4e30b1a13e2549c17d18a62b6c6f7895e952316843334201840207ba546c2a104420c8253ec753101a1c922f0c5e10fc229f253fc46b19dd1eb608187ac94fb0e8c3c44a798e7a30cc3924a6f847a1aec12182331a0d102e150802301ce03742058c5c94d3086410d877694ab1cb46ce8778945b00843188728901f171c40748fd80422dba407c6190c3a06742b185288f371d0c3a380d70ea1025e04b86b689ef203c35b446199221c6a229c0911a9637143cd40e388a631dc2cd83c50cba1184303833109ed028e05180e2919b0f1c20f8d4a86770dbc1bb833b19b122e611d8b150c8623321b3c0e106ce03720c8c06f01122da44e5405f8e2e23f451686b708d2064402f82d30da622e438a494d98d21b4a47ec8fd076225344f4cd6d070523f638888fd0da62f6c1a689e891fb364438d8beb15410646081871700be1b4c45c8be30e2a0b845b3405f87aa1c5c01c87150cd223f4333843f088206443888d910e3618fc1a6896911fe109c52a8c4304821fa402f826294ab0d3411285e915da14ac27681a8832306445c6437580721b02004c427005e15b45f5863f069a00241ba485390a6011a4d7c9af0da1233667188cc829f053c35b4a4985be1ada51bcb11056a0acc0948bec9467113422d83fd0117022c35b4a1994321ada2cac5951ac528be1a08924911f0cf4447807f079630020ecc21103b1095e31f825692bf0b640fec1fd0d6d01ae604855f09ca257c4aa806a945711dc35b4947828e039c0708029128d28a65ca8d92941b01c435b45578436165c2ab4a0187462c7a0aac1550d6d155e2ab8a5693fb1e8c551876682f71afc0bd8c4493eb0c3c15088670e1d27c616588ae93df15b42ed49b393660bd24d1c5591289240e11f8bd88b7b16f440648b3867a10b404888b312050f1616a89a287130e242314387878a118c1c38b928d1b0f1c62f41b58b2e0b5410e8b31036a162c18c8da70d190f6603783d904ca26de0ba8d868aef151c4db8577196d095e12b8b79000d27961e78c7a8cab1954580406389ca2dac5ae8d1900c620ca351c2e10d460c824efc213028d27062a181b8932305e42cd82df132126fe02e82a88d4f08a42b482951902070a09fc4290762159c19e813f0ade29f449e838306a6169c35349bb846a1af24d9c8a102ba2dd24d6c17705b2315a4d3c9a716da2c2a4d3c32517ee2c2a4d2c01d0e91267e37780650f2d0e3e1c7805c8fe71b84032877c83bb1fcc0ee474b876a2a3203dc0410e96214c03d8cfa93331af4360899380221ae207fc6b50d7a03fc35c49858e861d1c03286da90931e44424877292fb1fa43b148c39b3e230a383c2d50e0d0f761ee860d168525761758acc928b0e740dd8c2903ee197249bc29b1af913be14f8b0b170e237a161c33d148e249c22685891a7a09520f3c23905850656277819503ce05ca301c60316c923c61a6863f0aca095c5bc8937000d075600e87190e361c5c1e380ab1216309c0ea882b11e125063a1801d0e2924e62dc880c92632c4405d8041187d246611c8a4c922f282c35d490d8762159c2fe486f8c3624744374903853a02444198a00917f162410d85de86770cec45f480d8a862032480c23f1ae123f63348d83091123ce10d8c18889704e422548e5876215846504871830e21c2471c56115d923560c5855d1325095621487c880d70f1c1e58c47069e261412a406180d601841fd47c387621f0a467c2ef1b452306275863f0b4215ec2988d530a5122f62bd8666916f024404b86e914921ada3d6c46b0f5922a61d8842f1942226c21f84da914f18fc4be8be90f1210265ef8b830812113a425cba11816212a380c22d0bed0fb632385890b3e196c571838308be0ec438083ed1a6d226e1d88c9e912f32842fe8d93093e24d2449cd4b1bce0f2453d484b8f1225f43d1484980ca1ba2420c4ed000d208611b82c3858629ba3fbc5fb1aee0ee46fe804300aa1fce46a81b08f5b0e0c23c87ac8fc3165c2ef444b889621b20cfc8410c82067c22589f08f87051c26d47bd99ea067c5fd47b790c235fa3d3c0650db11e6623f8a288d331e844e1877e866b1a6419a478f883a20823bdc01d19621c6a3b6c6db0eda0a7c394451789c2153431385168edb26fc3884143828635ea3b4c14709b915ce3f083b881c703846a780e2894708ec30d8617078e0f2c1e488330a1214344ab833d068a001c1a78573034a128c56e474f89da06943208bab01c91cfe3a280110e2d1c36320882b1c0e31ea385c18104a91c263f381f5114d1c16170826e8bbb16e43cc44d189a20c9a2ccc5990bb91bfe3c68d910e8d1bf60ba8b2c8d430fec35083fc8df31d743b48d910e811bd640186b88dab) (ReplayFast.packedGroup 6 0xa1a106c37f041916fe2ad84e70b7e14a23e7c3970b6103fe3d786bb01fe1b1403286b50042101c00e85198f721ae201dc03b0da103fe35d80ff09261b1428c87af0c7a262434047af90ba1aea28ccdb70da503fe3628021046e01944c686b5173a1ae4068ca59003900ee01d80210d7500ee28c86c500761b4c22a806501a2197c305826d0d761afc5ce8a5904a20c040bb80fe8f5b169c4e347a98a8e0b343ff458b82ea1f3a168c6cf027e2cd41a7807105a201943d48a450da62a24523843d0b151ea659a80210f5215045df86c68f5304fc3614595880a1b1a2c5c0210d8a101c59a86c68943128436941f988aa29742c5859516ae07e22c6c2290b1907f6038807503f91a7634e86668f07061450d474b879210ac23383f68e7335ac35b40db8bce179406d470d9622037a08cc1190d6d1be614e89a68bd708942ba83228b0f0a74403832b0bd214ac5d98c7d04b915d62e3820f0a5515ce17088a106361d2c33a44918846126c26d4449851e2e345a482f488130ed449143f189d2060c45543ed88da2e0a161c29d12f90af66d886b6815b23141a284e50b8e16fc4c389570792119c44b83b70bd6011c24f84d7085610741f8834f057a1904415875f015a112403642bd854620940e1404b82d2161a00dc5330ab2150c2a785551236006c02582bd1c5a1e243c18bdf0b4a10241a185bf0ae62e9215ec4e5120a0af4161833d17be1b42161c56f07020df44ac833d0da61efc5fe895b1b221c3215ec69d0d0a1efa025c5330da6150c2aa891b0036012c52181e30852335439d82db0585012e0258a428413271c16d881e809706cc29986d30a86246c00d84e5067a256448285890aea012c46a8183188e2aec6df844d1aca1ada025c4e5120a1624380895909ca012c1338d91079a1ccc31f81fe80971394248833d127a0e0c1e489050b121ca43208bbd1c6a1caa00dc01b0d82082435d85550d9e14cc36985590a86155448d820900960af400d83ed0d8623941d884dd08461be2380c2db124d1be63f886d287db150c29981c907da1e0a24cc9cb0f450fb61d88ba50f5a126435b42bd8e621df43ca83b1174a0af435b8a7f0e6227a43cb83b111ca13746c9842309261e340bb82db07da094215ec9e90f2e0ec447282dd057a137444d8d930846333c249878d04a60fb63088bc6857b27a43aa87968097082448d855507da0af4025879718161e5215ec73d18161cea025c3ed0da6246c2aa85430ab214cc0258c0b09320af2297c7a31b221d4a24cc07718390af621d8559057a1e2221dc98d0ecd0af62a184e5057a10ec5f587af0f4510ee2488382857b156435b85550a860e0458380f30ea63644297884a80971e1c3df8cff03660af443085a302ee26344f6876500de01dc35b8c0f14de012a15ec8c51b1a0cb40ba848b07b62ac43d083bf0dda24bc15e43ed84121b1435d845514a10f363948d910e7108262a1891b0aaa156436985330d9e0fb43618209079a1c0442b86c50a86246c27288d5000e155436981b3176a16742c7843b04ce24545f380f90df110ee27288d5000e191c21d8625036612645f38749092a16ea24cc28f165236fc35b43cd870215543678c0b0a66150c0d987970f5208fc0c183cd0ea60a3c5d481a512ca171c0f88adc879b150c6c889150f461d9c31f83cd09311ea627288d5000e1ea43a98be71b221e8a3d4c2410c8211143d787a3069a34c2380c5890ae32ed4362420989ca12442b884e50922235442b88c5000e0e0c2df835d0b0e082407a81ec86bb0ed43804209844a08242fb835d0a550fb652185550d9e246c60585430a661b440d984e511aa0ce43d483b1174a239424886c50da618943fe8383103604f444b823d07d9206e226846b1492291a19cc3b111ca0d34211833906ee13740188d4d17911ff63628ae10da51ea61d88ba509ca1244454838288e311c435b401b8a9e006c36546e98792346200dc5550d9e1b4c00d86e90ffa206c2a184e5108a09343d4895911aa060c6238d188f53150c2ac87890f062f7c3d48c6a908b1b4c00d86e90ffa206c2a1864107fe15642998845069e1e244a58408908b13943208cb912b2169434281750e7a0f244968e3690372b8436247fd8da627fc36986470a861394374864100360ffc31285590a661ff4716834f0a4e252c2db820d07060f2471a8ba30eb11ff665c85890fa70b5449346e98dd21af23c1c5591c5a27a43c446e99b4a1b4a237c44d08ee0434523401b8da6006c6d28b38871b1ff4422401b80361b1a13bc46f0d6d081619e899c8037150c32085550a9e156418785330dd2195c10282771c5a229c5ef8c6b02c2006c218882b13c909de2a1855517fa1b1403286b516821b3a102c6410da62adc3c187b3078e328c20f8c5f177609dc102895101660e3440d81e08dd31b4c2a185550a9e156418787d3156e1e0c3d983c7125e10445b086e88fa71b4c2a1853303661f4c1e38883069a24bc55c48838da61f4c1e3854309ca15644418d190e5d220e27288e90eb2090c61247d38a861564362803b00ca220c3e98b4105aa1e225a0c641069a2de449783cd0d0a1d7a59cc6d30a9e150c2ac853303661d143a4874d0c7e0d3427282bd03fe1d4c45589ff8d8a0b5401d47a98036139419e872f0306311c0038d1904821d146128d910efd1c363a880170e19)) (q (ReplayFast.packedGroup 6 0x357a059c7d1000219a423886410c7e186460a80d313d20a7406a8a9b11420c6c05985da81ab03546c887470e82208439440d58f1a1d243ae81e70e6502ce150829d0fa20004334844308e2199c320863f0c32034c6058c150ac227a42db85c70bce036c06a833b06d60e6417083c3187e19d4329875b0eba26d439540a186de33641bb40018fa2305406985610cd211342388441087e0284000807900f605ec47f80b304f609d449a832282f727a431786b5026a19a42268c0b086605ea03dc0d30ac227a40d48c230aea171c19385fb026202ba03cc4ed155d000605087d10cd210fc2208c1501a6302c2b089e914060674000841b038e011c03d8079054210ca0e3c2290cd211c422689e906e6047c19582a1038e10cc1bb839f098204d435a4373845219a42268c0b13d2204c1938433026205ee19d80af873e1302000c229000202bc6208046815f010403d82a101710006114837d12d2109c00040a18fa219a421f84410cce0df460a80d3181615844f4852b0b8e17a42f3833b0142280c57b843311fe00066218001015e0d2c42940a18fa2034c6058c150ac2199c29585e7067614b42768669087e11c44f480a10c5e1ad421981351a62001c38e8b6b15e502863e880d3181630542b086670a56179c19d8669088614b430e838109da171c0f782b50bd216dc21f844108e20df44f480a102f6161c621841b086505ee06a82e10cea194c389876102f61caa06ac323064e201c15140a180020d2c1b980a100820144186832681430004023803101aa0282400c3cd05b220041284675945a19d23e8ca9115411cde48a875c8d1b1ad455e89aa889f1a344a88bba81a730544fd80d30d8a27a450a82fd85b22892069c93713d21b0c36289fb089e034c39b89b10fa216246b940d393d224dc36282fd0d8627ec22786690cce11c44d8871f0452034a49bc2fd00de1aec49b86b885fb1b0c4fd844f13d21b1450a84570d8a1b2c0bc82fc942b11c433447d188e219b2069c29b144224dc19180d3023e14fc3e8884f06192836150814d065524de1148b5d053624dc510825f0646203c08f830c93f71b0c362844f0d9627ec2d08ca518b20bf40bc86b893f70e0c2d486668bb715842ed49ef82e21aea230c53300361182414c3c7083a18ec250882916191a9635281ef02c634a24f6cb510d892796215808b14560fda4f1c08b16a926761818301035122162338884932309dc4424989860219fa4bec08b14560ff24adc44d132228aa257c3c70d1a2eec61b812b0d1e12ba4a8c12b095d251e0778006806b188401a82b0804b009404380e6925b13ac2e5867d0a6212841a7492381260204003491b88e20e0a482c34d14b21dba45bc4a5008d0bfe17f812f81da04ba439c47b07051b4e0a9846b1b251ade49f88728cdf172433f45158b6e1714270851489130ec44ea856d09a6048424e893f142a38a2081c10309111236081848c813b040c04e403f820600fa07ec10301f9044608886b6822b045435b411382261ada0a9c1530d6d11f623e86b688f711ec35b446b88d61ada0a0c1410d6d021e04386b6812b025435b409381261ada0a8c1510d6d05360a686b68907120c35b408381061ada040c0810d6d022604486b68903120435b4485890a1ada079c0f30d6d042e08586b6821f043c35b40ed81da1ada075c0eb0d6d03c607886b681df03bc35b430d8cde0c32322c66f0c8912be33784ae895719bc25545d78cde175a2eac66f0ba912c633784b08d0f1a1c369467d8cfa1b4a340c6810da519fe33f86d28d071a0c36944a5894a1b4a2e5c5cb0da517362e686d286070c0c3694305860a1b4a17dc2fb0da50be617c86d2860f0c1c36944a7894e1b4a254c4a90da5173e2e786d285e30bc436945c98b921b4a2e0c5c10da517162e286d28cf319e4369467b8cf61b4a180c3010da518e631c86d28c7718ec369463d8c7a1b4a414c41f105118ce17388b6845718cc202407b845601ea479c42d1989075614b81d48ce7189433948e985be31ca136c63104d9028e00080a2840b186c10246a780221a9a460c5a311811ef616887bc8a2b18cc28a44138ab6104a473c13318c1235616d89fa8b6b349c2da48b98c4e239a455c4111a650a6614c894691530a4c45c48a78a9e1ae22a5c54b11e51f0e21787c286d30a5c1b4476d8eda1c4244bc61f0211075e2b481d686930f2c1a44865853e2192447c56519950406008810088a710b42294883845627ba225c295089521c627288d483a7061c0e940cf845232a200dc0cf003521662ad8ba4909f158c42c484b89ce325a422cc47109d1e160088c808d2f159c3c241c5852e07121c9c0990d2d0d8e0c48362855b190c15641bf837e31f2027c04f072520963f8877888ef15ac438410d889a11dc086866281cb13940f180e48ffb1ca43d487428193168c06444bf885612fa3f8c9e90d9d1f2630b8c2c87ff21bc44742d1803a30241ff834e814701fc051414382861ada0b8c1710da201943f886c482e32d8403286c50ffa0b443e487ff0aa60194166821d02e2278a168c2d101811ffe03880c08f931f24361449d893a1b4a3e4c2cd00ca1b143ff87fd08521f246f3861b00de2bbc71f881b8b12329a3ffc44d08ee283451f47fd80ca1b1405e86cb135e1ad43f8cb6119450dfe67086c485ef0a3c11d834705ee) (ReplayFast.packedGroup 6 0x284208dc11b04260bd208dc1db0af627a41cd85b3036e0de41c1846b023602740c586c50b1211342eb840d15760cb4377807307c1076e2f485c9130e0caa08dc9b313d20e6c2bd85e9036e0de41c1846b08821b142d9844d03b6061c27f83d10236172433c81c2823715ec2db85891576046c3778073093202c453e863e83b7090412e411b9576076c27281bf07a218fc08d41db8b6e175c10982111b5a0a0c53e409d813a001c0c181da86f315ec1b9c39b1a1906de2bd839b036e343436241b78bd206dc0ad832a836f0e6c2bd828d07aa0e6c2bd89e90b660dcc2c4844d091e0de41c781b715521d4a1c7c3d5071d0de61ea8589089a27a41bc838f95761de41bec2d31a110de613389e90b6e162422685c5155229f21b9c5e90af617944f4830d00450db6326866086d72aec2e2436788561094362836595320ae219dc50b06d6205a011c1df191a1d8c0118365067500a610985d703ba00a41764365885620fa19dcb47102d0c360c385b285df055419542ed85f60be402342b38ada0ec443142a98ac618e433e867f098a04b4668428d88d60e0a13dc383069e11045864275929a0e0a12dc5fb03be0edc0194249803e0ca40e184c703cf172434141c78c7a19f20dfc4e51a3106de31e89e9088223ac4a6882712061f5c003416b82b60bd4195822502d624d20cec63d003e1a020bdc3b10ac20de208fc88705ea047c1958229008a1f0c66189cf000e005c4bf412581ee11244d9812482d704b43e1808912fe099207bc16b047a02e41c081e91ad229044c382ef076e12c407b84da82d70a3c09241298b12046a092c589089a27a408dc6bd15761d9c56687a2821f010c020830d1a2d03de14e8435099613341cd89e9047a02e41c0857b1ad22904553848f0636043c2fd836d00b902e61cd844d0df208f408d89e90706110c220846708d62a6c15a86c505da0bbc05c812501ee000c0f741258b1201b40378abb093103de003809d120216ca06dc39b19e60ad402083b702ba110c258896b09b6098c21a8a2b01fa0e0c2cf87e881ab2aec3a940d38b120a7430b861901aa10dc06d80d30736098c06c88eb090d036e1cd86170c32185406d890104c606a40c58505008a0fe405c8d1b090d036e30a825b0d9a0fcc28540d58b120a7406d85fb037e035206dc589053a17c42678327041e387406ac26301a701bc49380c10ddd02be2fd807b015e10fc22080d30762133c1db84cb064e2284107830d035204a427684151aad034e05784410bf6034c1dc804300f206a2069c6bd088210fc2fa807b089a176c0698589004e2284107830d025223fc6c88abb0f45034e2fd839f089a0c9c09884c0815f02bc0d4820f0bf60e7c22683270262130426740b3899e0c9a057c5fb0bea01ec013800309da068c11f81610706149c2cf80af01660ec426783b709960d3c023803d184a1b1424786bd064e29040948125161a04441df806f01a6350c48a875881a724543b040b3891a13dc24340af847e13b42628487184a12aa03dc0270c72171403d808d156a17ec33f867d05f210fc2628e1d0352017c243408d8b8a18e449a82fb0cfd01ee2e285330ab601ec55a82170d7206dc0bc86ca80f7171431c80270cfe19f417082f105f210fc70e81a90706017c24386bd0c4609a411c86be80bf08fc03c805187d2098a013c0010c72171433f867d05f60be449a8047004e19a4333843f1819009e2d483af0bf10006013805f01a600041a689e90d7a364439b402780a2034c000834d0fa20e0460a8c0b0ac227a405980d500f608a4150843301b6187440788cb049219a4013808d015e110c02382b3076a0c741c740db8702158406d84430cd1036e1148c3f056a010c352888281ab02cc2b08669047a110c2208a9b187e188418d83b50a3a17ea059c6190a4219a42218a9b187e0c6c2ed407b80be034c00087d1181627a403d82330cd2200423840af97f228f4294408d870201140f788ce80f71f4403d804101ee30fa03dc0d3000224d43e8807b1142176c28e86690882188203dca9b0cd1017e333858900a2034c000834d0fa20e0460a8c0b0c8218bc14a86b5051e017c5bb8b0501f22fe405b824305d60a3202fc669089a11c455e8791139605aa028c66700021f4406986690882017c1958323023e01ec028853f011a171c28e8d1906190236069805f065604c4334844d0ac227a405785fa80f70cac191811f0ac201ec2fd8365109e02ca03dc5c70a4628e4023405193d2034c60a87d1000219a4238805f06560c8c2c4834d1816158403d862f0d6a0aa42198abd076a01441bc86b10f2101ee19182e101a600041a68c1513d203544508b0b0bb616dc1e6867505b2333c344405f8fa219a423880d3182a302c2b089e9045208942f4805f0d1a01ec30e8619047608fc0d4852880f7097412f87e9002e027202fc935044a08a43e88669088211c4226858901a600041a68c0b182a15841aa89e90c5e269c403832502520d9c03780d50d8a0234661805f000e210411f86210a4a272c3ce846107b900063e88c1501a6302c2b089e9000218fc32086670cd211c403d85eb01660cec21989a7100e0cac114858701a902ce1da85f1115a011a03dc7d1000219a42218471089a199c320863f0c3230540698c0b0ac227a4059843306760ed42f38c3f0a56035414d807b0006))) (q (q (ReplayFast.packedGroup 6 0xfc5154051930e0be402840db81b6007c54e40db865219fc31e82a281b302bc0068051064d02be057859f07360e0c2c4844d13d211ac55486d0815f1b2c05788190a9a2f942e282a90e2d02be05786c28167056c06c40af815e02ca06cc4db0bce0edc1768682816702cc19786c4816716242268b710d8902be4f480af17ca02cc3da817903710356250863b0cf902ce22681db145502be51589e90b1211340578aa90f6902be4f4839b0b6615ec5158589089a02cc00782df01aa02bc1a880b90ede0364399805f06da1d7206cc17d11ad0356515800f05be11342c486610c122e3a059c9e901661b4205cc4a10c761e3a059c589021902be15486390e36128433e409d8c7a262203cc3b1047a158431c85fb0cfa19fc294820309862674117800300a605ec1a583e7180d017e11e82f11ad1014626381e7130d00c62cf8a7a801b00c41d8811b001a159c2fd822d126a2264176812d09b6108c092400d8892014417089b300190146170805105e20a3c006c00d0d7a227435f405182360acc0068589089a27a4028403182360acc006839b0b1211344f48467145604fc02f85ef013a0a3c0188079094201460288abb0b12006a03cc42905660ec44f484db130e0c741c185890d0615fc10a81ad0d2a222c493807880a32aec39240318236003402f809d051e17bc23382b3073602bc2638987063a1a0c1c1857d0afe08540d68031047e058402840af8236003402f809d051e17bc214813f08ce0acc1d884db015e12c419382e105e202cc388871b15461c4a059c58913d202cc00d40af825a0c9a02fc42905660ec42fd8225126a261c6b783531bf2017a04ec9b3085204fc08d82b3076200344f485ef013a136c19486b905c2004c12484a1015e02ce059830b0e9902ce44e86370eb902be3a986370f45027609f8a2b02360acc00684c702ba26cc2c489e9111602bc04e82ec815f27a4341809d8d72249c00d40798ece1a443a940318c8a29cc0d6401b8a761ed2009c589089a2aec007c9e90da100362c4844d13d200343628013001e156c2b18031073609d431c8013001e158c2f7800d02360e6c4f48381125a123c33f807b04e20bba009c00d02360ec42b085fb002622ac092808c8027158408d839b089a27a42cf84e504ea2bb405c8383088206fc094400f801e003408d839b00260a3c00d859f09ca09d407b863f0a520e0c2208079015d006e007811b0b1211344f4801b0bf60e7c26783b7064e0bb455d872506b61e2200dc01302360c6c00d80238c7219fa00dc9e90b120034362800f1ace008a009c00f001a1b1408d8589089a27a400985fb045a006c17a82ed00632aec011c7250f6a26e43c4401b8236004c2fd800f001a0e6c4f4859f09ca006c20688170032000c643826118461864294401b8736046c00985fb126a3284007800d13d2062c00d816b091e10fc08f401b8b3e0e6c4f4828d09ca123c04e843f07a2136c31f8434802717c4267832a801f003408d839b13d20a6c11482b305de123c1c0830d0b66008c0ef840d001e096a006c11b00260904042800d00360a6c11482b30b6a132c2fd401b86e6004c12080850b3e1fa4131400d86e6004c120857d0796188431c8c25001a15fc2cf85330ac2158c16180b2802700341b9857f0b3e004c30c86170c7e18e4018801b0a661584059815b0856231a059ca2b0b1211344f480db01aa222c05989270e4902ce4f48a2b1116162449387b50ece1e8c0bc8adb05d2279a018c29b190a001c04c8d508037004c31c863f0c2e186400683730afe15f42cf8467023602cc295834f0762239421485fb09b62f242c2893511e6001c0968127006205cc15b817b02ea0cb400d8cab0e21006e4f48a2b11161624493801a81a71624493401b8f6a006c27e40b3801a046c29280d3184606a42fd85750165034e29286390c7e186400683730afe167c00181610346261c02f80d307de098a069c6170c3228ac08d89e9118e036c44580d304b9017e23383b108522f2426d826d06ed004e00683730afa167c233811b0736004c02f852901b20ec447282b30852136c0578bc9000601e41f3817b04db23cc01840d9869e10741e38079000e026446980d9015e0a6c48440af984602ba02fc01306e615f42cf8a2b0b1227a429985610ac6146c1a7892d083a0f1c612823f000e02641fc832d00be083e16f892680bf1c943da817909f9004e00683730afe15f44a58bf30ac601ec00981a91c3a017a009c20f0b1211344f480d5002618840e1c23304d9004e5158589089a27a430f82af00262aec44440138c62249c4898766801b0dcc2be811b051e08ec3208d19184a0fa41f383cb07c61d3c1308007001a004c0bd8db9069e216c4a581a70bde17b44c389bf0385046e2bd8d110af60e6c1c186c508d60de408d8367053a0a3c18785b70b120dac1be807313e50df636f880d0db50de608d8367053a15ec1cd89e90dde0e0c233846b0d8a01cc0604367823615ec2db839b13d20de4149829f1a1a0d9c3bc838314fa11ac1be85c486cf15ec1cd828d06f2046c149839b0b1211344f4848f087e110c1b3866286d71624226836a86cf179c16582d70eae0d9c66389df09b50de62bd839b13d20e0c233846b16621b04109c589089a06de16b8662823727a40db837902362cc4226839b0af60e0c23581db85be) (ReplayFast.packedGroup 6 0x1aec3d48b1b075e1b3c00486c28837117c56543cd829e022455f407d8da21b2c36083e7079a1b3c03e86c3075f15341d743f38b8a1b0c1d883f2879b1ea435d829f079a053c0448abf0d86151c1d7407d8762011403e86b706a61712206c37f0d810e061d8838119510fce02286b687df0224433826487d306cc0a7808910ce2afa1f3c6b90d82236436543e3885222141c18e2908e60ff21f0c9e90b82172428a81470f1234444ea43cd85ae117c2c8866286fb0b2c3ab4045808a0df21e1c4a101aa135c4ef86808167173405943b58126001a1d7c32f167d0e6631582b8871f23e43604285860619ba0cdc5db042902de00f8295002218f40a489870336227c1428247033a128405b4381801a134a1bec4a50f850de631e8155003e0a541948891094a1a021bbc2290ac60afa1b9c15505e2324a1b5c06f02250d9e60b869c86c311f4334435b8afa15ec576434b85e219fa19fc2ed0d010cde1788680862f12740ce43158f060c36426825e861724d457e4309853a0534192832b05f624d2183cd93001a17e2182c5b7101a171217fc0ed02aa22c217bc683055e1a042e9863885d31a0c33f863b088d0b9e29e85b90fc104e609c865085cb054419042e3987e03b402342c3812e35f215fc5c50bf60edc10a42b7803e0aa631e82f6851b0544023428182ba299a13cc22705d909c6476810284db0a7c0c2826484b70b8417682f1003e0edc39587291b2608e425089e70e65092605382fe8463056c26d422f803e18f433f421f87ce0d1441587aa842b18e417681588427187459d883c8407022413241f3894a22420f3c00d0b5904c62508680803727bc00d823b00ca1b1411e813109061afc35e82e3137904c64f7823b047a04c40f3862b0ea60afc3a041e793de08ec3fd4131803627bc226823b04662e742ff862b0cbe1d4a00dc66913de090411f80650d8a20c457d80071af20cfc140832d047608f4098801b03cd04c6187869f0ece1d4c17189bd062a04c408c41e7967e1b2a0efc095067e2bea0edc9fd0ece0b8c3bc404b8c72172c0258530838f139431c8d8d0b62172c0d6c52701aa0d3a0d1c22d065105ee0ac867f0652173c11841598b8a19fa099c01f065104b60088c210ddd04a65178256824f174440341258486066c0ac8d3a821b1d9c125875280931b44024810d0d761b2c09287a90d9e00e40be81710d6a0b3427a86670b1224cc0f9842118a615343bf412593d20494367410d809204344f486cf0d7604963d486ca821b0124086811f93de1ad2086c03900921b2c35d80db026e1894066810d0d7a0f1c37d892e821b0b9c3e040cd89ea1b1a024c6d100920432065c4830cd9012602486d1015f0b4c280831313d22b52024c6d100720c3c17082e7009204340658711024608f415780af1afa098c1528163151e0332065c10d05c2032c18489f70d6902be04880af0d69043606d803880930b9c02486bd05ca0b84148823b10da14443ac85170ec10286148882e80931b4402480a1021a00e208dc41f11e212ba086cb610d6a036614f882e818f08fc06340a18072043406c806f0122028435a40d988ea10a406c410d88ea10a404b80d984f23014063c17f04c5012636880d9009103162a386ce809300e46bf858908ea27a421480c500921ad406380f791ce1b3a063c30f012e2d641fe88a7018d0366368804916c21ad2062c0490d6a2d8438f80490d6a00e421489e908ea35fc57287b30b12087c2ef85b9155a031411d86410dd20364473809681b311d42148aad07fa036471440c580720c3c152874d158218cc6be4049818a012401c80911b761c4410c8a3b01b7120c33440c5809200e421680910d1e11d425f87c9180a23741968e291b76098c06c874d02ea2292024c039085a024413382e7018a27a423a8703097e30c425983370091036613c8d7f04c615ec0b0853106c214a2024c317062604c41698119022600f4024870c818b0b9c01c8d910d8e30c42808482815f01bc04b80a18266031203cc0ef022501461f98d2e806300342fa401b8d86153436540158b122aea009c02f053e12d44278146801b004c4f480af001a172400a843f08ce11ac3e1801b0426267a00dc00d0b9202bc00a843f0f8611ac23389e902360ec452a805109221b1436881c90e6622ec36c40159506003606a800d08ce25343138a74801b162422689e9002a1e8c00680e30edd003600a80310f3a27a43d180af089a0acc38d88d50e66003406c8683094a24d200ac031015e0ec453d80150bf6006c116893505da1294341401b93d2006c03c80a10f6a2c843bc40a18b121134185866305aa1dca03cc0af076217ec10b89e90c7219fc17080790a9e1ed413f877280f327a403c8b170f6901e60d9857d13d202bc1cd8589089a198c16d82d50d3e01e4396401b8b1211344f480a10552006a050c0af076217ec1aa839b0b1211344f4835301ee10bc03e80a1140e0f5406d8a2a81ef18a44f483b100361adc2528683038e226418284db08521b144248b31130a0f0427086130d7d006e39280e30e2900564f48031015e162422685610ada00543ba801b01c61c9200dc01b01c70b5433140db8e4a1c7c38a82df01c502ce31e83070cfd0056057856106a615b42f780310736036402880db085e02cc2528327085e01441d882ed05f22c243b88399002a)) (q (ReplayFast.packedGroup 6 0xb542cd86c304b6153428b834f12f218e42b185c50a4e05d43c940bb935e1aea01dc6cb009a00242c9854700761b043d486bb02ba1bbc4cf801b012e098c0638175030a311c29a80ba82bb31b435a403b80121b2c026815d0f521aec14f882f007509ae48e883d13b500ee36885470b2600ea0aec6cb0ef205743628cbb01b21cb212dc089084209b4690424586be0fea11cc235144506de22d81b680771b1401d8455053e230a0f9c0c716bd057622a85470b2228c43968875118505264e18716809b1ae400486c1043228ec026413b9b06199c1388668809b01343658b850d9e04ce3348d830cce11c460641178b8a238a05dc63907aa301c05d8de3189a13ea05dc4df09c218e4310409f8b3636a2029c90f1739013636586c10d721c1c368403791ea1b02004c009027600dc029804c80b706740f9813280a70a04176805a8047173c011404d806e04ec4f480090d96328c02d801f05f60bb4026815d0cce19a4362832b0b12113423e80fd01aa031402986b500e6272c160405380a621ec05d80dd0d7201bc1ee405b864a052434184c70cd10136004813b05e20bb40ae80370656016c026809f003e1b2c17a826a813f11f408c8a29022900de09d8009048a0a8435a8295053627a436786cb1946045c098803706c21afc55e82c711fa30f439487330d8a08e41e08b7b0caa027a01bc0090276045c09882450536328c15086b5052a1b2c0ac8abd006e2bc43998cff18f105661b981f307cd045e0048245053604ec15086b5052a27a436582e105e20c7418d83070cda045c25080d51b2615ec12d411793d21b3c2c981591526045c395430780120bc4122829b027627a436786cb08fa1afc1638c3d0d750916122813b00120c1c1174245827627a436582450c721b3c4bb86b8848b04ec122867f060f27a433484790cce15ec2d742f5996a1aea07ec8bd0f01001607e80051479091609d89e90d96328c06282450d6a199c33486c51b063814226847d00e6272c2d7857b01aa0b061ee871a848b002414e82f1048a09ae3ee874105821ca2122c009053a0bc4170824484b726842d740c5818a1b2a122c6bf047223f4135413b82761b420acc54702b104c631d813082b3107c367413b8276002412286cf05ea1b2c0048159048a1b3c2cd829b06ee24ac0be86ba848b04ec0ac80090d96096c12288df0a8e079a12dc15504b60c9209dc6cb00120bc4176815d02760c1c2cd82df08661b3c1db8d93089a0db435f443380120bb40ac86cb04b60a02122c6bf0c9a0912183c13b00120bb40ae815905f6224436584330d9e0edc1838d930da61704439443391220bbc12dc5470536079e65e86ba82770024176815905021b2c00481590536007c33d82ed02ba0bec44882f108661b3c35e83b70bf204ec0f3825a8867166c2a38bbd197a1caa0a4c32506460524103437386e61a0430c82f68567172415941598da2056435c441f8a6614dc15f41598d96166c004843302b21a0c233844682b3110c31e86cb001210cc20f859b0926128421a853b02b110d62a787a10c5210d2221c6cb001210cc2cd84430d061184233c53b0b89118600486cb088f107c36744438d96002420f81790b36124c25284a1088624d4223853b0b8a066c1ce8744888f05e42a7859b15b62932221ca990a9e1e8421ac4030c1a2eb2219c41f0b360bec176815d086614ec36783b70b8a24d4183443385f6007c17882e1083e128421989350eca1d4455187a08867007c250867b05c2107c0bc854f0b3614ec56d8bad0866066c1ce8d950e8910ce3a889e70f41107e0bc859b125618e42a585b707e719fc2cd8bbd05e21afa122c2cb12c506ae05381c5035609146b043e782aa0c9a1f1c63902b10f862268c39193d0f0e31c85cb0cfd0e261d98c9e869308f434086210562129424e83cb01f9076e0ad82970397007c192417b8c720bb40bd41478b3605e44ad84fd065a12fa08ec41d0239041e08380c0823b1284414811d09ad01f6178823d05fe0ac2004c009194601f20a1c7a90d7501f600486c107ce051c0b881cb00fa1cf4050875280fb01f40a389f70d8101f60e5800907aa1b041f386cb03b60d243678389012e28ac21489d507c60e041fe88dd0286170430b807d12da19fa1c4c59b177a0e2429b854d0b8a1d1404e875886931b2c2a3838883b71b044f7814683971b040a389f700121b040a3817107861cf400d83e70d9628ac04b83e10d9e072c3c4842907c615b41d883fd0b8212242f941cb87ce1b2c3608009028e006c1e181710e7a28ac04b857907c21b3c3d1851503b60b0c13187d5039607446bb834887c3025c2c98547018e098c0ba818509fa311c62643c38d821b2c1ccc2d50b3618ac13388db0cb90e2616a859b0cba192c1e28c7707122cfa1c0ca2b012e0fda0a3c6b500121b041f386cb028e245c35d87a90d9e0e043a9801d07c2027452586be87031ea4367817d197a351c2a683f2828f002421583e7053e0244693883707ee039c6888147098e173442f867c80fb10a4006848880131b043628065001227a435a86cf00fa18ec25084250d020f0c170847d05a61f1a03ec3e70d821b1403286b5073225ec4d240098d820dfc36286d107ce01f421284a10d821b2c1d780090d9e1b0c1c082230f85002636586c1075e0f9c03e8009053e1b0c20d83cc8013) (ReplayFast.packedGroup 6 0x1cbc3c487170e8a05f462d801102561d6437082371bdd031e48b826b0d76000400486cb0b2605f449580c701fa046c095872510fa1e8a095c95f1879046e38887530e8e046c3a440fd8d9600042c9800902fa17640628625092a2732063c6cb0002164c004817d0092176406284f90c1e26640f2401990ea24942138257003206a2057caed06b6324410885d48027053405740018d9e1b2c136859b0012083c136800104e2004c01c86cb0b36112435c81790a9e03f204fc15505c20bfc1b580c080730a6c11482ee80271b2c1368009002600e40a5876b04f21b2c136859b001218942a68abb029609c43628657000228ac04b85790ede22d434f823d04c605d42718b2f0f76118c1df843d0805004e13680090d9609e404f8561000200e4362842904e2004c05e8a2b012e0e04625888507fa185c4478e2917d205845ac409f84da002436582790d96000401c86c5085209c4136859b1456025c62580c702961dd201cc01300ca1b02009c6b50d9609b4004800104e200e4009829d04f205aa01cc6cb04da0024009800104e20a6c114827905dd004e365826d0b36000413886b50026229c0a587d90e2a00e43b58adf028e1b1201cc00904da1b2c000828d04e200e4362827901221d2c2088561076210bc0a78a2b12fa1f2426a809f0962252c0958c34807300041d8842f00260a3400483d500721c54365854f04da002431286470b36000455d844d08be114422e814f178a1a4c26a401384e206cc009829101b21b12148c26d0012191c365859b04e20f5401c876b0a9a23a419784fd02ea0fba009c271053e0a34004826d0c8e1b2c2cd8001079a004c16f86c508be1982146c26d0d96166c146814b0fb224aa146c6cb04da166c0008271053e0a3414886c50856024469384b685231b2c00483d5007214e43b5428d84e20a7c365826d000200241e6827985be22d20a5c00919fa1b2a000c6cf029609e4000428592321d9a140c9150ead09e66df80088297002431286cb04e20004140828505220a3413c8b5d0d7a24540a582c1844a1bca0a5c59b0a9e052a146c28d04e10a46138828505220ade50d829b0faa090412f429184e20a04146c0970d890a1600086cb001233f436042818012000432386cb0b362b8a000c00904d60704000427982ea05e4112826484e31aec13680090d960b6c45a426d83821b3c004826b00030004368426b80120124360425b85d6085c1f340838106001a076c327056203b449a42458c56202435f42278c76129c340422585361ae20a0c141040d05760ae822e844317242fa41df8c320d2a0a0c83d1b9d03f656d8b9f09f1028631c84eb0b9614a201dc91b0cd1002601d86cb170a002201dc6cf01421b2c0e08639007617141f940a18d9e070401d80270da1002635c80fd01421b3c0a081df00110286050803b053607042e28563045217ec10a80590655077e58786d0835300bc2b281df01cd049e2b28d8b100e0884093414180760774050413b8d8a0b0c35f40fd8142070431c803b0012199c3348027073619c415b80fd0b5e19fc1a5867d05c20bec17c828b01f6050409d8c25047e001c04c8783035223020a0c1d10e221c4c31587da810f0534008808680470bc431c834b004616dc3f08217064e03d60a0828c810f2c4c39582f1151a0c8410b82270bbe03d417185b711961a1c043840a81431aec05089af0d9505460a88214814302840e0803b004e0b643658c3d0d9d081e38c80110e8d028605086cb02fa070401d8027018a1b3c2c984f90c1e30f44af81e59bde1ad2050c03b0382009c06286cb0c72053405081e5170a1b2c01d81c10c72009c06281e5131a1d9407e834a83cb1b3c2c98a4b0e260bc4268834a83bf326c448812683bb0a6c0ee822711220bb40a0832483bb0c8c195815105d9074614d8dab12460c520e6c2f10c7a0a5469d8193048603b4171889105c9068e17881a3064e186457f8151055e0ba417181e51479070648f86ca83570bc41a58681064a0c8c090820683470bc414283270d020484146417f82fe0c8c5fb8324830b0894194417f85f60c2c176415d8b92050e14b801f0c7a201c0d181ab008d02be0458d8a81430534150832504f2283201dc6c100760024050800900761b2c0578143036e1b42057c6cb123e1b3c01d83e305c202ba0a1c59b0da104ce254868081c7241c0ee40a185a62782026cafb07f61324131403b8d82038c365803b009a06cc0048143049a04cc36780c50b260dfc24180970142031c0ae876d097a006c1318b1d02ea06140e881c1074624ac62387450c7209120aec5930a921b0c04b815d02ea098c0ef883c82bb18ac0a5cadb1739050e01d80db01fd038e360804d01c602240a540e38d96038c0a186ce81c700ec07f848301161b2c33285890b521684723832d013e1b0c35d854d0da9027e045842d132238a201dc04d00121b2c360803b013e1b4205dc0ef0fa9027e08f8399013e0d541bf83d5017614dc16a859b0cba038c325864908b20cc459f40bb8d6a0b543f782e10ca21af204fc09f012e02ec370874500360a441c98c8b0b6a05d40bf84371a8e001c05881cc8177027c2a683c5167e113419686a0813f1b141d787f280771b4402686cb00121b0405d8089053e027c3628d2704d60134365800900761b3c36080bb01120a7c04f86c51a4e)))) (q (q (q (ReplayFast.packedGroup 6 0xb7c02181b3054a013410c8834809b000431c805103c61dac1d6800109ca02ec026855b041a298c13a40bb847a2e9c130405180020b7c2728b6108b6287c3ab823d0c422c3c33183cb0eee162441989c680870b7c07486b90002078c05e84e50abe061c05d850b069e0d0c0218051023903a60008b6108b61c540c38a111291013602687770fbe1d5a034c001017a025c03481b3054a35f40618a2b03c615e41a780e9020e277436741078eae2c4c3bb40e9800218e4272855b041a252c13a40bb800218e4272855f030e25242858527068617142e585b080d31ae404b8042809300e435d80bd00d206cc15280bb012e35f4024812304fd030e61786c080d3000432380690186061c4a480970b120b7c32e40c3808601a638a871100c30b540344043800213942af8955030e07ca01cc0390d76010c03080c301d200042728639032203ce58986be81d305e4061c1b30176041a030c1b3161e36fc0834043818604ac021404f8926363a021c0011456025c0aa8113023215e40f181b309ca1af407486390086051c02787a11b261d94551849d13a60b8403083c312ad03a6515809702aa044c074864705560004515809702aa044c07981670ec903ce000809703c6191c51581550226268c3ac870505fd030e000809709ca03cc2aa80c30c72086c5898557028e05043ac4147800208f44218262828300045ad89588187155458f8d0b0972030a079c1b30d7a03cc083c0430d9d03ce04b86471b2203cc48a810713461dfa083c9a3000213940a3875881e7000419e8cb90aba05042c487a1040a2b4a05dc1070175010e00084e50ab618e42e282150a52149c33e8043045a176c70e834f094e34b201cc0010072176427280f302f218e458786bb0b2e0b7c0be81910cba1934389419185e20d220bec00103c613942af81870a160d0c0e341798b2e083a0a3c23d184903ce01c86bd028e03ca0acc2f102b103ce000863909ca0f54589814b0abe25540b0872b05e2232c1588621055e03cc62381eb0302228a0b3c23d01de04220a3c3d5122a052c0b086ba813f154c1d18b328073000436787230072027c2e28215045a0afc2fd839f1a3d027e00086cf05be249c2c489c719ce1aea01cc0010d9e1394391820d0d7a00e431c85c5042a149c11687e30bb619f41a7859f094e0e0a01cc6cf028e28ac0b386bb00721c6c566826f013e1c4a0b3c41d078e0e0435d41478002139439183d51b2224540a581610e661cac1e3863f028d058600080971805052e160870e828f00044aa8a948283000422782771c1104ee27980008273004414b8421121602ac05183d70c09049e4c086c2821b1c6c62d875c820b0b844508a3507660eaa063c7f10e7903164a388c88183211404c8c4a8177291c06081050185013616b837c80930a043a14013855a34c41708bd280132d4435a40018002176436580c5169e1ae40a0804d0536004c00480490c8e000436585931626258c16f85770275004e35c81410026013400480490c8e0004365829b12c60b7c428888d012e0432009c1410026013435c800900021b2c2c980490ae2191c14d80c70dc6197416f82c9157605543ad844d018201bc08980bb04c9031e14d8009009200042ec80c50d96164c55d83d90033030435a4013809a004c00c86b90d9600042c985d9018a012414e80911a4e031c2778b130eb1031e216812709c2348a00cc6b9009a002400086cb0b2601240098571061e1b0c02483e905be1b2c00480491a020002009c04d009200042ec80c50d96031c00c80130271006636580010bb203140248019027332f438740c7997a1cba009c0090092191c00086cb00260b7c4b140138542004a00cc0490002176406286cb018e01343658001001218940248647061e258c16d872f0382006434540c7997a1cc2026c0090092191c00085d9018a1b2c2c980c702721f4c5898abb12c61d5c22682db05be1cb404b823d009a098c19689b68283012400085d9018a079c365413986ea0022063c04902961c52024c0010d962e14368826b02721ae402480c70d9600042c9829b0aee328c3624139818e00042ec80c51301031e00086cb170a1ae41358139018e357435e41398d7209ac06380490e0a356a063c0c7000204ae10d8e42818f031c02480010012176406286250d96164c135812b0e2e1c441478b6b16ba05d43f48017000e059c0b081391256263c320860107a60d3417089730a6104e63888b5d16d6005c454814103221c6a095c00100121b2c35e86c30ff204e2063c0c70d7104363c18006818f0124135829b018e002435a89150d7e030407ec06f1af9031e35c851f0093031c35d80010d962e143658001001205f459580490b2624ac07e8af51496257c3bc810d0e4903f600085d9018a1b2c0be85930012189440584f8818f1aec00086cb170a282c06386cb02fa00042c980fd04d624ac61e8a4b12be1c94125876682372c6419440fd82561d4a063c0c714161b2c0be8009009200042ec80c50b262b3c35a80fd0e7e1daa07ec6cb0002164c00485d9018a05f456786b5009203f44c986cb02fa00042ec80c50b26046c004862514b2250207ec6cb02fa00042ec80c50b261ff438880fd02372b3c35a40fd82fa056c1508603157e23bc0378cda818f031c35d86cb0002086c50940c784d600043658917018e) (ReplayFast.packedGroup 6 0x1b44010c0210d7205dc528896f073a113430886c3058e1652056c2c505e501a61f880ad0d6a0c040b8806b0d82032c11f8d81004e19041cd844f009a01a40dcc177037101a61c181fd00d21aac38940cb8ffe032a180c3f1015a190435a839b060235fc6c0823f06b20ebe1c183c90dd210d400d872c86b30ebc031812b04dd0c061f880ad07360c046c0823f06b21aea1d7c23f1b0201ac1cd870f06b31ba41c1430187e201ac21980d3041306fc387872d151e032a0dfc06b037e0f2c20c8315075d034e1cd8063004e1c3c39783010e760cb45968175030d02b635a835900720fc436881710d82034c3238b7f0d9e10cc030824d07360db4056820903522ea467c843086b31ad401c81710d8200e4257824d07e219041ea839b00c20cd4392878901d226343df876706da083403483e907050cd638082db0d721b0c2c7859d18c60cd41ac40958382025435044af8866162438086d087e30fc405f444f87aa257c08c837d06ee0f041ef817518920e0a072c3a30aa603921f8c41f18250e9638786fd074903961d6839b01c90e9602683010e5e1cec387832d04360e8c5918186860333b439742bb82821b3a143c6cf03e32c9c35c41e385b603de52f8926809b013436740e982ee2cb2072cb330459034e2c48700818726ec40140bf90ba00e2026ce2d19d501260698186807300e435d804d0da208ec074804901861ad41cd823b034a190405f80f70b96309407240f7847606941cd818302e603dc3208383059211cc15d80e50b9e07c41808e1f17dd03de1cd86e8818720c4061818b03c5030e11d8262817f02fc061404984760124074c29313b5012635a804901d206cc14380f702f21dda143c39b012e34645ac83cb062903a603586b8817f0df41f884ae809302fc1b6823b0c820e6c0c181a5175205cc02484030b8e01a40f840bf87360db405f81e28187030c3f6844f0d71013602686d0817f07040c5822c809b00e435d823b051e1904074801f068e0a1c0d284af009a0f4c4cd404d8c82007c1a381a5051e08ec143804d06821ae415e80bf062e0f0c16488310706321c2398d15062902fe71680bf0dc2280437640bf88b60b7c09a80bf0cbe01bc3258649190e198c2608175073a2c3c2ce83a4895f111c0f1cc47037d03a601c86bb01d20af46df81e306821ae47168647057a0b7c4938597128a1e1a000cc670001087e10f800086cf2d1c000433b86760002109c213000104a60948000837f06fc000413b82760d9a0e3c1c70001129e34b800084130824000420d841a0002251c7b700010fb61f68000827f04fc00040ad815a000219cc339000103260648000893335e400044958b7e0002248c7ad00010396072800083f304ec0fc42d185a200021f8c3f100010eee1dd8000891b29ac0004489969a0002243c901000111f6423800080d701ac00043ff87fe0002031c063000111e626c800088ef2334000447591660002233c6a70001118e48180008897112c000446190de000222ec90d0001116623b800088a7224c000425584aa0002227c7bd0001111e4388000833f067c0004443912e000221bc70b0001074e0e98000886b31ec00044339972000219ac13b0669107e6a080008833128c00042f385e600020ebc1d70001104e5c18000882315bc000440b958e0002201cd2d00010fce42c800087df334c00043e9882600021f3c41900010f8e432800087bf212c00043dd98fe00020c7c18f00010f6649e800083c7078c00043d791ee00021e9c82700010f365a98000878b302c00043c18b5600021d7cc6b00010eb62af800087572524000439b89ca00021ccc8c500010e4e4e78000871f2e64000438197ea00021bec55d00010dde4ac800086eb2f9c00043739bce00020cbc19700010db62ad800086d719dc0004363938e00021afc75f00010d261b18000868b0f7c0004343964a00021a0cddf00010cf6364800086672e2c00043318fd600020dec1bd00010cbe470800086572254000432793a20002191c85700010c763cf800082db05b400041098212000218ac83300010c2e5748000860f205c00042f58dce0002177c92900010b9670880008593255c00042c79c120002161cdad00010b0649d8000857f1a1400042af9a7a0002156c65900010aae44380008523344c000428d92a6000213fcdc1000109e65d7800084ef2f7c000427190c20002137c13b16f909b64e4800084d725540004257827621aa11fc5a3000108b62858000842b140c0004181830200020c4c1890001062e0c580008307060c000420f8ace0002102c341000107ce09d833283d7169c00041e7868600020f2c505000107061a280008353141c00041918a1200020c3c50d000105f6287800082cf13a4000414789ce00020a0c5690001048e2d28000823b061c0004119867a0002083c56b000103a615e8dbf089102ee000855b067a32e4216893d112501a61e48e3480c3000422582950f7900e636880390d7601a435a806101d202ec1c740e9800218e4272855b0b8a013422985270c3e090411f834f19ba001a030c0690d7a018436040bb80020244272855f12aa0a7c0c38cd310760982034c6bb00721ad4028c7b1000100e601c86d0809b000431c84e50ab617142938c250c420d3c1e58580809300042ad8a628087260c3c44039807202f435d804900d2)) (q (ReplayFast.packedGroup 6 0x8f44d98327088e15cc17f8d17007a045209cc29d040502be36887af075a02fc0518589015e249a05ac5c506da02d41d8833d07e609d209acaab00d1000e1be8002825305dc411875082430bb41e14117964e1b3a072c719164e1e52065c6bd05b608d437a40c985b61d1c540871880070dd40018338816b18e41cd85c5035902863d3872c80f7285c35a4065865a06a2021c6390736188400a8089014100de1be839b06ea2bb401b81830b961f3c116403980f61ebc021803900ca18e405a86c1026e0b4c42a8318816b00543628457073609fc08e86cf06d60cb424580b5130a1d0c3a481370252270c3a240b5823a0dac1968015073609fc36786c508ae03941ed83bf08c610d40af8241000e111c3b58db50eb1019635e8015008600e403d87af078a1b3c31c80b50d8a0e6c08b80650e0637740908089090e04d402680cb02721d643c583a314ae16dc507844d090a11c425d838309260324343820b03d904e62438639073608f41eb800707a209c433340cb8112121c1e287030c720e6c3898717047a295c1eb8007141e03ec1e88485069e032a09ac39b06fa111c41e8435077e110c1e882710cd2275c1cc4121854a1b741558878822f010c36040b5849a00540d980b5130a02f43b640b5802a0e6c13f86cf023a0eb4116832d014608fc6c086c50c56039405a80651bba019c36e823d02be098c1df86f0816b0e6c1c1876b07a200543628447120a001c0cc838080f7045c05a801500861b1403d8725151e1de208bc0b50f5e005402186c500721b0408b87530e220b5410c831305c20484367813502d21f1409c41218b2e369a08bc0b500861b043d78015007218e41cd811706fe022409081350d9e1c0c0268ddd0bc21afc2db823d0a6219f42078620826b18e41cd85c506da14a2090c62b02d2204435f87c5090e267208bc11711f102862438443079e03bc01a82b50606267405081ee822f0054362862b0736045c15c40b58f5e010c1d6811d016a0eb408e801502070a7c1f183ef0332001c2238392816b0054362839b02e22cc2021c0390c7200541cd87af0086009c3628669083e360c226891b02060f44220843f08c61a0400382fb088e052405a86b5087209ec20b813505121a62021c121008504e65ff8bca824301a4368807b88ae0e6c16f8da714ba16242cb832d0d9e0db40d4404382421ebc01c86bd02de01a403d813900861c9203dc639002a0e6c36785c506da0c240a88529069601ec09e86b882e308b40c8832d0b1204ba0b7c62b011a1b3c034813902de060c1ba88d082df0df4109839b032208b4131832d072e01bc2d8888106b61e8a09cc62b08aa165c46d865a825f115452d8ae2824304843d740dd9b0600ee20f803a811b1714046819a815300bc0bf86cf0b2e1ccc22a8cbf0916198c037832d04f203741788b11146e0c840d482b10afe05bc100409f8d3607ca035c14d05420bc41908891015212a40974039802a01ac09c86c50f5e00e40b8879b04ee048c196866b013e1134245874882e3189400a81390d8a364403587af007205c413b8413013e0cb4226838d0edd05c636286cf01ae1b0204fc015073609dc091836d08260e5401b81bc80730054362839b075a09fc08e80a3045a1e6c3678d9101ae1dbc01c809f0ed503fe07f86c082af0aac0034149853a062c6e1413980d61ebc31280690572009c36781210cce00e4026812682430eb405fc29b04da36ac15b8241051a001a05dc26f074a1cba057c2d50d8101ae312801500d60ae437f406b8da201ac2c480150ae101ae03586d0814704741d5406b8c8e18fc3d7839b00d22b8c2cb86cf06da0d8c19181a901f610c2034c0150d89010616d8bd080730e6c1be80ae806f18fc1cd837d069a07fc1c74015802a0fc405f8039006e128a01cc015017e09c40df403787e200e405d8037002a02fc0358069052e04e40ce84ad024201040bd4039807200541f880bf0c8205c42268483043e09dc05186cf02921cb46ec872e829300541f880bf0c8205c410f827701461b3c241844d007201ac3608551026e0522051c3f1002a02fc3208171043e11fc1ea80a304660e0c17a81750d76257c12840a3807201a41f88139069e0a5c0358015017e19040b8848304e610d413880a302ae0efc172800702ea069469f86bb0e6a31143ae41718cd2005205fc64100d20f242368c4f086a091c05f800681970e0c1cd823f009502fe0478498807300540348119085a0df41e083df03c20e0a00ac015017e032c01c806b0d82093405d88f8827710ec39240bb80d618e4034839b0b8a0db45d4852702e20d3c1bb813b017505c60348421041100de367806b006d04ee00b818c802b02fc368803900d6093400a828700d210ac035864107360db409f8209069e14b4293813b034e179c0068768802b00e40f1806b049a00540fe817104130db41cd820d00d6190403480ab078e1054177882b088a100c1c1818d034a12520fec06b049a01a421081718e020d3c2c4813a802b01a408c842d086628cc00a413b86c633e41af40698d6a04ec0b886c100d207f41f8801f0786304a09dc1fd19460fc403481fd0d6a19041cd813b0412360411f83ae84130fc403481fd027601ac104413b80d6018c09d870f045e086c2aa85b7183622fc219872e83fb1ad401c81710d82032e1f880610072) (ReplayFast.packedGroup 6 0x684545408981121b3c04e83ff0d8902762cb87190e1e046421682db1466198a044c14d041e00bc38c804b823210b4045830b07b2114a017c003041e0a8401789d90452038a01ac03500960222049c9350442011a046c1a305e2020618f80ec80971b445e786bf08aa0d5411e80810d9e165c0258cbf044a03f2040c003041e02040ba8315004e2704112408184c605c4040809306cd022604480350da2115454f86ba811300d43d780830da200e41aa804d0e1e012c3678257011202341c181eb07522ddc0b18a3d040217da046c2eb04861a540f48d6916ee0b8c51e835c811300e41758243094e0e0c0c986951ad203bc003820502f9020e1758295024a03d437b4057820e02fa01ac6c5006a025c23b82bd00ae1d4c2978285090e08f417882630562062c4a340578232025c03b83fb089a015c5e186be80ef0f2c2214057812e058412682a7047a052c13181751382000a01ac03500ae1b42031c5890b2e0f3439d405780421aea021c72912321caa01dc147070500d63d786d102321aec0568035039a1afa01ac2db086e041c08c8701148e16242268349055e020c1fd40278482020412f401585d603b2001c003004e08ec00a8293011100560018027002a018c2064027802a03fc001802700ae0054133803b006a1aec16c804300ee08dc37a407780ee3074389406185b22894021c98b040d00ee06e8042806b190400a839b048621fc1758034804f00542068027002a2b5c35a40278086000c01d8061004e00541b086b5011a2d440138061073602ec069408d8e621df438c80e90f2900ee02183c1007501e62aa81fa8087000c021807907a60a4c4908156811321ec18a825c80f31b4403c82df002a1b1435a8073152d01e600180430f96010c001801506fe1b0401bc23b051e00da021c015008603fa02bc2d1005e0f9a021c043000601e402b86d1026a004439e870f01121cbc2ac81db0c5e280439d4089802a1cc422f808d00f72b2c39d40798006010c14b814d00ae072a034c2db01ca115453040578086000c35d86d105b618bc07b404d88aa29c2021c043002a1b1405086b5002a27b2021c6d100861aec034845f002a333c56140438006010c00a80610d76015c05a804d01c9015e35d80150d8a2acc35a404d85b60c3c0e48155002a01ec119823713f2007c04e82f716ee04c42528b151479012e2aa84550b2e2c7c32d83a1077a027c097404380861b4435d899700d1010e00a837f0d82010c00a800302aa013404486bb009600260048796809701e43238625002a015c523844d027a012c38c4089802a092c04480090d75022617581550e621df438c817716e61fd2026c04302aa0054001844b009a022435d86d106fe072409e86d715d61c4a044c0150f2e1cc402b87190eaa04f2026c04d0da21aec03ccb7f05b6191c3128701148e0e2c2c784510d6623ec2dd404d85d6090c2258155002a1e5c39880ed01c9012e14a819e808701a4021873d16a21bba021c64717960b6c35d403984860bac39c4023893a11ac26b4003807211e436880150072000c05a86cf0d8a106c01c87af000601e4011804d008600543d78039000602d4367802300a2165c36280bd177a028a021c089090e053c31c839b047a0f5c1318043000e085407d83d100ba0d3c23d804b070501363d78039000601e40268022814706d43ab404d816a0144223837d011202f43678487000e090443d8263008605d42cb804d0aaa2ef46ac8756809b1b7c57c87128047005401c8003016a1b3c362841b00721ebc001807900460a94155892316b2097c0c5883c806f0aac491825e8047005405a86cf0d8a106c05a86cf006e013458980230d7d00de00a86c5016a00dc1b240798f5e00541d6811d0206005401c87af000601e436283ad07360474116832d130a028c22f82df14b9028e31580a3075a0e6c08e822d072e02d431c85b10b9630442938923015e0d3c250868705c209a41198262815f04742238b5e80f3028c1d6839b023a08b41cb80b50536071c6a281210b61000e00186d080cb0b7c32f4003802a000c00cc2df0dd61b12001c6bd015e1ebc01c801500d2000c00c8183031601e40a789ff122a1d5c00a89ff000e0174032844d1a161b3a032c36d000e09041cd806500ba03e431f83cf08f6301c1c14065800e1dbc02e844d001a01942454079854a248c186401980721ebc05780030032022400a8263047a1a7c684828080330a945ac82ab1245000e0aa80030a660db436786b904362d6c685844d002a041411e896704c601bc00c405d810201e2001c0030d9e165c075855504362aec2268b1f073e2d6c0aa8625002a0e6c0c8822d072e16c402e8105827204f202ec39b0322055400a823d12ca29046b48aa7064e017413140eb8d9e165c0aa80eb062a020448a8abb0e26113403c40eb802a1b3c2cb81550c4a0e6c0c8822d072e16c448a8abb0e26113411e8965148235a4553832704c60ecc02ec1050636042c223833b00b9000e0aa80150d72052400181830316001c040811301de03ac09e810f126a011c0068b008227055400a839b0226044423d800d007a10240de40038292055403480150736064408a800d000604f20a4c29d02d5000e1cd822d065a005411e8967064e098c001806f11021b9208ac39b0322003424881550c8e189400a80bd027a))) (q (q (ReplayFast.packedGroup 6 0x343c11b86ab04a201bc0ba848d005611345028de280570f1c04a83e503ce20ac00380b1070603c4036401380060aec14a86cf0452065c316800d06a21cf463a87330026001c1a1826b0c3a2a1a006c00d08f200bc028802f001a1ebc0088297007a1764015801f045e067401f8045051619a2022c29701560da41088282807f051408d402b807a00bc3d7801104ce00fc35d802b00f2018438c82a710fe26d4086402b800600fc313814d005629d201fc35507aa046421686bb007e01e400180110c4e07542ee8712807f000c14b8011032625745bb8a0918ca2b240e2896a807b00bc02387ae805f0034017847880770e142cc402f8d6a368406e800c805b000c03a853d156207d44f54023800614f4384401982461e640d48bdd0075003600686d0802f02dc14a805a801b003400b8019005a008c20d86c4805b000c022802c8033000c01e813f0d9e14f400c803d00460f8456540198006063c35c4017801a005c0bc8022802f000c01e8017003200b61a986cf007a10bc011889b0762083c4888231087e123a00cc03d085e1b3c44d83b10059005e09f86ce801b005c01780190d8a003420d8022801b000c367804506a60034107803d0762008c362845f007e1b9436b89cb091601bc19683d900ae1b6c00f863d062e321c1a383831a06084419e40578006150c182894f0bf500fe02280230d8a117c03989cb0d8d003601e80cf001a00fa00cc0170032008a016cd6f001a00b2029c2110bad00be01e802f002e008c362804988be2aac4f886d90e5622ec17881310e6500fe01e83b100460acc0678291130e07ac01f8d9302ca22da022c03d08460112017c02f00ae008a017c0170046117c362402d926a117200bc003007a008c208813f0852014c1a98017005e00b4226847300920b7c2268a64809304641c1814705be0c740428315030e162402f88690cc100b601684290822046412a8a0906e6030430d861f07960c5404c833300922cdc1b88deb09b90126001857f0af605cc117867f05f206ba017c0230c8e00bc2268064805f00f42148017004609541b9861b00d500b614d802e802f000c0298353007a04fc011802d0092005c226807b164e26b43764017807a10a420881190046095450483730c360f2c04d800b002e33941b8818705da0e9c53b867e809300f401180630852046412a83730c360f2c04d8017009100b6001805306a600f40118069010e113435d82dd005a32b436b402d807a11cc21484110232041c0b6836f005a13141768683070615ec16040878852046412a83730c360f2c037809b07ba005c387818705ba206c1294069807a008c3238069089a2b1435d40698c8e10a408c825506e6186c1e5809b07ba005c387818705ba207a029c03d0852008c1e3847700a601a42c2808506ce01ae0428119062a012616f804880d30b1c031c44d00af2a9435d405388520116250863b19ae0cfa01ec6d1004600f41aa804508ea0b7c22d86630b3a1b1452e809f0621011601e802306aa011402982df00ae289436240578e6207e4023405388c20b7c08c845b0cc616240c381751b0a018a023c62f0d9d01160018023008a093c22d82df00a50116368802308b60b7c5238045161e1b3a022c20f0c76198c2c4840905da04cc049403d8d6a3684011402f823a10dc017861d10620982002c63b047a0bc419b834b0f8a0ac411384a9000900be08e840a804b1aec16e845b147d008e01780510da20094017842f02aa0c3c01e805700d2008c02286bb05b62c9c0e48c9f0712135c1d384a50706011c0598128808b226c1d8820f008a3302034c03d00d2045c001873b04360b9a034c647085e226c1d8820f046200344164057807a06cc0348057014501a6217808b14560dca02bc03d0366055409f80a10e622e04064403d807a1b3c02b80f302b21ae202bc03d02aa000c36785b90b2e14f40f18d0513ea1a8a01ec30f027e226c1d8846b150a366a017c025005e1b4401b8003007a150c01a80570d9e165c10d8b130bbe16dc2dc86c50d7e000c313834b0c760ae202bc00302aa0ec410786bd101a16dc2f985fb001a24d46c9849f057d00f601b80570d7100d62148a2b012e0dca017c6d1004a00bc0d986bb164e0b6c0bb80350dda25c40728429145632641b9403582ee0b6c01a89710d6900d609f803d02aa00d4050403d85b6030a01ac243002900be01286bb10ba0b6c35c8379191203da012c03500a200d401286d107aa053422a802f007a004438782db12c201a4001801f052e00440c2814280570a5c32180ab14da109c0158c1f19d100be22a802f007b294435d403982fe077c046402f800611540a686b9020e0a8401786cf0a7a165c3318abb04f20b6c03580870c2a02a2017c14d005e1ae2012c003004a1e5c39e818f00961c943df854303f50096001809d052e02240d9814d0072028c08c842d011631941b98991004a0384073895d09022654015803d022100e601c804b01431cc44c6875a8097083c0254039852e05fc0a6887f05d600e42558321049224d204ec0890366027405180a10d9e2c9c02140a381ca1cc2050c14d023210b4045847718020dcc4c8861f079612041c1893103d2037c01582e2813b083c35e8a4f00961cc2044c14d0112099c14b8207023210b40458c0118ca009407080e70c3e311c053802b0f4a) (ReplayFast.packedGroup 6 0x3638b83870e35002e00d84f70052060c0c581530189002608f80058d820006002800f001a1b3c23c800102561c92000c0270016000400f82a90011003e002800908920002005c00f0d9e000c01f85410016005435c400f801200040bc8036800b009c0078004801b00041a0800880170024000828f001a047424682c3045205041a287cd005a002c2fd80550065003e004800116ba01bc4d586b4800b002401b8001804e001400086db0ea619a420f8d830fca0e0c3a38469138a11c2000c00108f200143684001800600140078009001a00042a1803b123200443338669083e360c10d85890bc60e8c3ac8383047a0bc454d4011800600343c4821b15a10006001802f000600140078009001a1b3c1e28725044a047415d82c304521fdc31a85c90f4600040d8863b032208b464181eb07d6118a002c6bd0006003c00285d90022203448c85b7004200e400b8045000616dc4ba8ad1008e03543ae4039801200343ac823d05e20bdc06a80428043001400780110aae00fa008cb130022000c2ec8627001200341a880390e26077413c8acb0b2e197422f86090d8a08ac0104039801208f424482f105ee04c424984070e3500460048225161e0042002c0030c4e003c01c8041000a005c4048003001e20342db8045000625d456886bf008f085c004823d05e2250c2c540058006003440685b70f0e001448c8758800b0024006807d05e200143418043809e1dfa020c003007220342db800f1232010c02040458dba1b9431d834a8087000c2a189450c162ee2020c009001a1d6411e82f105d20ac201cc6cf0d7208a4004829b068a002414d800d1a920ada007c003007216e4007853d00821d4c02188bf0ccd010e0018009001a1d1401c853d0e2212243a0865315ce26041708d5a8083000c01c89390012070c13686b880731b3c007803880771b3c01cc3c50da1009e0288008801f003c0138002805308f4515809700ba121c03b8838801f003c004851f0d71003e0078179005100b60298002801f1b3c0148647001200340168711023a122414d82bb04521d04165865d178216243a383310bea003c0be402d8d9e00a416f802d19560aec114800905360474323800d0cba197c2c4845f066217d40be800f0d8900b600484890d7100a600481d10d71009e01f8545002b191c4a240118012009c1558315076a0992004c011001200540ed87ae802f332400140158012004400680150f5e00a400b8479005a1c92014c7af002a002400880290d9e27a401c8724802b000c00a853d001a0044004803b06a2012436280b9007b008c363403b8d761ebc00a800900220de40f8402181721d7200ac6bb002a1ffc35a40158d7600ec00880210d9e055416d898d100608cc00a86be80770044004802110ba000c39d87290c6a0c1406a87328073003400f846680330064001402d8e7a03a43c4402980221ad401489ad018d00a600180110366150c1b0873d0f7e26343b389b314f2096c15140239352000a004c003001200662a181b90d75002600480110042006423c8003001a2cf43c44019804200245bf801880431b3c35c801119121eba00cc0030b720034289872e801f000c0e0848d006607642eb40098022002400786b90542056c00181cf05c20c92007c6c7000600242dc86bb0022003c16c86b500e2094c30788b8801f0d8400c800f16fe1c9200cc0030a7a16e45bf86ef0f2e01d4327803b005a19cc21e849708ca1aa4356400f80060d842dc841d078e28ac1fb83f500de28645bf86ab0ece008c080875280131aec00886cf13d2002401c80030d9e27a40068351084a003c16c858d0e4a006437587188033191c65883c700321c42007c42502b61b3c4f4800d061e003c39280210e32072406584dd052e02ac1db8b02801f0aec1148029001d002600886cf13d21aec00480398f461c6c15d82290051002636786bb00121ae400882bb0452322416c801113d200e4377875300e21f9a01cc0110051006611a8c548013004436786bb0d72055415d801904520aec4f480090053191c16d865f124e31dc1c585890bea16dc339843d06f5008651589e2803310741e38a2b07ea135c50c849b02ce004e0c08402802300f4023801300320084367800300220572010c0130032217400180290e7a1cec394845b05be318c63b86630b3a1acc35780210b7a1c3a010c003001a0a8415d822900421fdc2e48806805321740a6873b0e5200843878043060a00e2010c003001a0a8415d822906521fdc2e080288033004c3d7863d00421b3c02080450dde26b40968018808b0b6422d8a510cc600642c4819d0776124c678402180261ebc00f86bb00421efc02b8045027500863678013003e0114010804d0d89015e31e801f0346090c04081aa808b003414a82bb04520ca43c280f480831cf436c8a1f100a1cac249833680331c9465786d68027004c00c86bb05fa037200cc0130d76010436840138d8a000c00987af001a006440a8045008f0f143674019800600bc00c4045930200fa00cc295001a1b3c15d81230cd208a41f68799003217f410f83b900b237f413e8320807f003436140138d76000c009800d102a0cd40dc8724802700f400986c4807b000c017c00d005714f409340138f5e004c39380030f5e00340088013052a1b3c15d822918ea065c04186c70d7e)) (q (ReplayFast.packedGroup 5 0x1c52008c0050f5e004428c86ba8023000c00680090c4e0342006c6c5000f0014003801111ea0032008c0d900110036006800300260042006c001001a20943bb80030002003409f876b06a2006405c80170edd0066004800d000e024400c82df00ee279200cc009001a001c048842b148e113440e8c05021100460048011000f000c3138005000e01bc00c85430d760b3451340198006001435d82cd000e01bc006801913d2006c36740198012000c0028019000e022c16786bb00de006e29e82530c4e31ba00cc6bb0d721b4400482bb000e022c00282cf00fe023c1b3806f04a6182c32e82590b1205d40c84007801200343a584a3001a001400d8a2b059e1b44001844d000e150c31380188037001c00287b900060024006842b07ee0efc2bc8627080a1cca003c00d19461ae40048003003614f4313800d0e9610ac0c789170d86001c00f8753003a2cf456c863d043e0fe200fc0090006003422680050d760b340c786c306a211bc32f80b90c0e0e444d24007800600240c786c3001a1d2c215881d065e15e41fe83f7180a001c4d2832d05920efc0c08357080206541cf84930b05006e35c800100120034367874b08560aec00d81750302062435d8e03188e0fdc1fc844d0592007c52987530532088c2e18030803f08e4002401b8d9e0aec004800d0e9610ac246840305922f5a006c00d000a2a3c00d400d8d7200340048003031e00aa006c01b0d9e0014169800d024619a422686b9026e0aec18c8e1b0981006e06d800d8da2003400086c105aa000c10e85970a7a198c18c84b916390036006801500090066390865e802b000c009c543176d0036004800d0023024435c800f8006002436783ef03ae0a7c41d847c801b0024006806f004a022a006c00d0256003435d80030a7a008c0018009001e0d443bd885c801f002423b83ff0e3500360048001001a022c22d806f0cae003c3968ccd147d003e22d82d7147e1aea006c019000a003435d82d5143a28ec305896f03ee06da006c00d0d72002400186cf00960aec00786c30a8200f2007c0030012012c1a8863b078e108417780a513220d9c0098006801b002400682d51b7e291c22689e30199003600080030012191c39682db148e287422689e318ea1dba005c0bd001300141bf86b5000a27dc002801b0012003c3688003000a006c004800f002228ac00584f1006a025c2bc83d518ee0054006821915a21b0a006c003102a189c00688af0e250056002801b0012003c0088a2b001613c401a8c77012e15e41ea87cd0d86091400185410c4e2ffc3a483870cbd004635a8b610009003e04b848304c619ac03b81e507f5) (ReplayFast.packedGroup 3 0x18005043a005c0dd8003000a087400082d306260b8400680110d72009400c802300221ae400c801f048a1af2000c0030bb2001c0008e42800f00440048003049a002c0038ddd004223d2003c01d0025000e00280150d721b3c0088025023a0aec2468003001e0d9c037827f000e1b4401384590036088c49f8383093e00a2011c0230c7a21da004c7cb001100060008a6880531f0c004400b80161db2013c1d30011000e00481d7000500961f7800880470f4c004402180ce002200fc32b0011003606b800c803b147c0044007800e0c1a00dc2ad0019006614f8008802f14f400140138002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482594 : (runProg 6 (evenMask 217) (s2482594,get4 s2482594 0) p2482594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h22 h28 h44 h58 h64 h94 h122 h124 h125 h128 h188
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u86 := (R u22 Z1076 22)
  have u37 := Z1871
  have u101 := Z1872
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
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u60 := (R (R u3 Z3933 3) u124 124)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2482594 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1158 71),(R (R (R Z2191 u35 35) u44 44) u171 171),(R u57 Z2920 57)⟩,⟨Z472,Z1387,Z2373,(R (R Z3260 u125 125) u128 128)⟩,⟨(R Z651 u69 69),Z1592,Z2577,Z3972⟩,⟨Z894,(R u101 Z1901 101),(R u101 Z2738 101),Z4107⟩⟩,⟨⟨Z179,Z1213,Z2253,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨Z520,Z1437,Z2414,Z3665⟩,⟨(R u71 Z740 71),(R Z1653 u94 94),Z2637,Z3994⟩,⟨Z954,Z2025,Z2781,Z4143⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z1271 121),(R u101 Z2307 101),(R u121 Z3040 121)⟩,⟨(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140),(R u22 Z1505 22),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u3 Z3909 3)⟩,⟨Z787,Z1754,(R u60 Z2655 60),Z4034⟩,⟨Z998,(R u57 Z2067 57),Z2834,Z4164⟩⟩,⟨⟨(R u65 Z418 65),(R Z1338 u122 122),Z2349,(R (R Z3183 u58 58) u190 190)⟩,⟨Z595,Z1553,(R u57 Z2490 57),Z3948⟩,⟨(R u65 Z840 65),Z1847,Z2679,Z4059⟩,⟨Z1023,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z2884 u64 64) u184 184),Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u71 Z1167 71),Z2198,(R u57 Z2924 57)⟩,⟨Z478,Z1391,Z2377,Z3318⟩,⟨Z682,Z1598,(R Z2589 u122 122),Z3976⟩,⟨Z906,(R u37 Z1910 37),Z2753,Z4112⟩⟩,⟨⟨Z184,Z1226,Z2260,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z526,(R Z1469 u157 157),Z2427,Z3743⟩,⟨(R u71 Z748 71),(R Z1657 u128 128),Z2642,Z4017⟩,⟨(R Z964 u67 67),Z2049,Z2793,Z4148⟩⟩,⟨⟨(R u71 Z361 71),(R u121 Z1279 121),(R u101 Z2320 101),(R u57 Z3110 57)⟩,⟨Z575,(R u22 Z1509 22),Z2468,(R u3 Z3925 3)⟩,⟨Z794,(R Z1761 u97 97),Z2659,Z4042⟩,⟨Z1005,(R u121 Z2096 121),Z2841,Z1005⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z1363 u19 19) u28 28) u155 155),Z2358,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨Z599,Z1566,(R u121 Z2523 121),Z3954⟩,⟨(R u65 Z849 65),Z1856,Z2686,Z4064⟩,⟨Z1064,Z2150,Z2889,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u71 Z1174 71),Z2217,(R u57 Z2928 57)⟩,⟨Z482,Z1422,Z2381,Z3470⟩,⟨(R Z699 u94 94),Z1614,Z2594,Z3982⟩,⟨(R Z913 u86 86),(R u101 Z1934 101),Z2764,Z4134⟩⟩,⟨⟨(R Z188 u67 67),(R Z1231 u86 86),(R Z2270 u124 124),(R u57 Z3012 57)⟩,⟨Z535,(R (R Z1496 u94 94) u125 125),(R Z2434 u103 103),Z3854⟩,⟨Z758,(R (R Z1734 u2 2) u33 33),Z2646,Z4025⟩,⟨(R Z969 u67 67),Z2054,(R Z2803 u86 86),Z4153⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2335,(R u57 Z3117 57)⟩,⟨Z581,Z1513,Z2479,(R u3 Z3935 3)⟩,⟨Z798,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2663,Z4046⟩,⟨Z1011,(R u121 Z2109 121),(R Z2853 u103 103),Z1011⟩⟩,⟨⟨Z452,Z1372,Z2365,Z3231⟩,⟨Z632,Z1583,(R Z2537 u97 97),Z3959⟩,⟨(R u65 Z856 65),Z1866,(R Z2697 u124 124),Z4072⟩,⟨(R (R Z1073 u69 69) u86 86),Z2158,Z2901,(R (R Z1073 u69 69) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u22 Z1193 22),Z2221,(R u121 Z2938 121)⟩,⟨Z486,Z1428,(R (R Z2406 u15 15) u39 39),Z3632⟩,⟨(R Z704 u94 94),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2619 u19 19) u35 35) u179 179),Z3990⟩,⟨Z947,(R u101 Z1938 101),(R u22 Z2769 22),Z4139⟩⟩,⟨⟨Z284,(R u57 Z1248 57),(R Z2275 u124 124),(R u121 Z3036 121)⟩,⟨(R Z544 u67 67),Z1501,Z2450,(R u3 Z3899 3)⟩,⟨Z777,Z1750,Z2650,Z4029⟩,⟨(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148),(R Z2059 u103 103),Z2811,Z4158⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2343,Z3178⟩,⟨Z591,(R u22 Z1517 22),(R Z2485 u128 128),Z3942⟩,⟨Z802,(R (R (R (R Z1842 u4 4) u35 35) u44 44) u164 164),(R u60 Z2667 60),Z4053⟩,⟨Z1019,Z2135,Z2859,Z1019⟩⟩,⟨⟨(R (R Z462 u2 2) u9 9),Z1381,Z2369,Z3255⟩,⟨Z644,Z1588,(R (R Z2563 u58 58) u178 178),Z3964⟩,⟨(R u22 Z877 22),Z1870,(R u37 Z2710 37),Z4077⟩,⟨(R u22 Z1091 22),(R Z2167 u122 122),(R Z2909 u128 128),(R u22 Z1091 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1161 71),(R (R (R Z2193 u11 11) u44 44) u171 171),(R u57 Z2921 57)⟩,⟨Z473,Z1388,Z2374,(R (R Z3261 u125 125) u128 128)⟩,⟨Z652,Z1594,Z2580,Z3973⟩,⟨Z899,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u101 Z2742 101),Z4108⟩⟩,⟨⟨Z181,Z1215,Z2254,Z2999⟩,⟨Z522,(R Z1444 u124 124),Z2415,Z3666⟩,⟨(R u71 Z742 71),(R (R Z1654 u94 94) u128 128),Z2639,Z3995⟩,⟨Z956,Z2028,Z2784,Z4145⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1274 121),(R u101 Z2311 101),(R u121 Z3041 121)⟩,⟨(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140),Z1506,Z2462,(R u3 Z3915 3)⟩,⟨Z788,Z1755,(R u60 Z2656 60),Z4035⟩,⟨Z999,(R u57 Z2070 57),Z2836,Z4167⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z1339 u94 94) u122 122),Z2351,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z596,Z1554,(R u57 Z2493 57),Z3951⟩,⟨(R u65 Z843 65),Z1848,Z2680,Z4060⟩,⟨(R (R (R Z1049 u5 5) u17 17) u23 23),Z2144,(R (R Z2885 u64 64) u184 184),(R (R (R Z1049 u5 5) u17 17) u23 23)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u71 Z1169 71),Z2203,(R u57 Z2925 57)⟩,⟨Z479,Z1392,Z2378,Z3324⟩,⟨Z683,Z1603,(R Z2591 u122 122),Z3978⟩,⟨Z910,(R u37 Z1913 37),Z2755,Z4113⟩⟩,⟨⟨Z185,Z1227,Z2262,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z529,(R Z1470 u157 157),(R Z2429 u103 103),Z3746⟩,⟨(R u71 Z749 71),(R (R Z1658 u94 94) u128 128),Z2643,Z4018⟩,⟨(R Z966 u67 67),Z2051,Z2796,Z4149⟩⟩,⟨⟨(R u71 Z362 71),(R u121 Z1280 121),(R Z2325 u125 125),(R u57 Z3111 57)⟩,⟨Z576,Z1510,Z2472,(R u3 Z3927 3)⟩,⟨Z795,(R Z1763 u97 97),Z2660,Z4043⟩,⟨Z1007,(R u121 Z2100 121),Z2843,Z1007⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z1364 u11 11) u28 28) u155 155),Z2359,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨Z626,Z1580,(R u121 Z2525 121),Z3955⟩,⟨(R u65 Z851 65),Z1859,Z2689,Z4067⟩,⟨Z1067,Z2152,Z2895,Z1067⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u71 Z1175 71),Z2218,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z483,Z1423,Z2382,Z3475⟩,⟨(R Z701 u94 94),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2615 u35 35) u179 179),Z3983⟩,⟨(R Z916 u86 86),(R u101 Z1935 101),(R u22 Z2766 22),Z4135⟩⟩,⟨⟨(R Z189 u67 67),Z1235,(R Z2272 u124 124),(R u57 Z3013 57)⟩,⟨Z538,(R (R Z1497 u94 94) u125 125),Z2435,Z3868⟩,⟨Z770,(R (R Z1735 u2 2) u33 33),Z2647,Z4026⟩,⟨Z970,Z2055,(R Z2804 u86 86),Z4154⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2339,(R u57 Z3118 57)⟩,⟨Z583,(R u22 Z1514 22),(R Z2482 u128 128),(R u3 Z3937 3)⟩,⟨Z799,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u60 Z2664 60),Z4048⟩,⟨Z1012,(R Z2112 u97 97),(R Z2855 u103 103),Z1012⟩⟩,⟨⟨Z453,Z1373,Z2366,(R (R Z3232 u64 64) u191 191)⟩,⟨Z635,Z1584,Z2541,Z3960⟩,⟨Z859,Z1867,(R Z2698 u124 124),Z4073⟩,⟨(R (R Z1074 u69 69) u86 86),Z2161,(R Z2906 u128 128),(R (R Z1074 u69 69) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u22 Z1195 22),Z2222,(R u121 Z2942 121)⟩,⟨Z487,Z1431,Z2409,Z3635⟩,⟨(R u71 Z733 71),Z1637,Z2630,Z3991⟩,⟨Z948,(R u101 Z1939 101),(R u22 Z2771 22),Z4140⟩⟩,⟨⟨Z288,(R u121 Z1265 121),Z2276,(R u121 Z3037 121)⟩,⟨(R Z545 u67 67),(R u22 Z1502 22),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u3 Z3903 3)⟩,⟨(R (R Z780 u8 8) u15 15),Z1751,Z2651,Z4030⟩,⟨(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148),(R Z2060 u103 103),(R (R Z2829 u23 23) u39 39),Z4160⟩⟩,⟨⟨(R u71 Z370 71),Z1328,Z2345,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z592,(R u22 Z1518 22),(R Z2486 u128 128),Z3943⟩,⟨Z803,(R (R (R (R Z1843 u4 4) u35 35) u44 44) u164 164),Z2674,Z4056⟩,⟨Z1020,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2863,Z1020⟩⟩,⟨⟨Z467,Z1384,Z2370,Z3257⟩,⟨(R Z646 u69 69),Z1589,(R (R Z2565 u58 58) u178 178),Z3965⟩,⟨Z879,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u101 Z2729 101),Z4078⟩,⟨(R u22 Z1094 22),(R Z2168 u122 122),(R Z2910 u128 128),(R u22 Z1094 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u71 Z1163 71),(R (R (R (R Z2194 u11 11) u35 35) u44 44) u171 171),(R u57 Z2922 57)⟩,⟨Z476,Z1389,Z2375,(R Z3262 u128 128)⟩,⟨Z664,Z1595,Z2586,Z3974⟩,⟨Z904,(R u37 Z1906 37),(R u101 Z2745 101),Z4109⟩⟩,⟨⟨Z182,Z1217,Z2256,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z523,(R Z1445 u124 124),Z2418,Z3670⟩,⟨(R u71 Z745 71),(R (R Z1655 u94 94) u128 128),Z2640,Z3997⟩,⟨Z958,(R (R Z2034 u8 8) u39 39),Z2790,Z4146⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z1276 121),(R u101 Z2313 101),(R Z3050 u124 124)⟩,⟨(R (R (R (R Z572 u4 4) u28 28) u44 44) u140 140),Z1507,Z2463,(R u3 Z3921 3)⟩,⟨Z790,Z1758,Z2657,Z4038⟩,⟨Z1000,(R u57 Z2076 57),Z2837,Z1000⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z1340 u94 94) u122 122),Z2353,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z597,Z1557,(R u121 Z2516 121),Z3952⟩,⟨(R u65 Z845 65),Z1851,Z2683,Z4061⟩,⟨Z1060,Z2147,Z2886,Z1060⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u71 Z1171 71),Z2205,(R u57 Z2926 57)⟩,⟨Z480,Z1393,Z2379,Z3328⟩,⟨Z685,Z1605,(R Z2592 u122 122),Z3979⟩,⟨(R Z911 u86 86),(R u101 Z1932 101),(R u22 Z2760 22),Z4132⟩⟩,⟨⟨Z186,Z1228,Z2264,(R u57 Z3010 57)⟩,⟨Z531,Z1487,(R Z2430 u103 103),Z3752⟩,⟨(R u71 Z751 71),Z1712,Z2644,Z4019⟩,⟨(R Z967 u67 67),Z2052,(R Z2801 u86 86),Z4151⟩⟩,⟨⟨(R u71 Z363 71),Z1288,Z2329,(R u57 Z3112 57)⟩,⟨Z577,(R u22 Z1511 22),Z2474,(R u3 Z3929 3)⟩,⟨Z796,Z1799,(R u60 Z2661 60),Z4044⟩,⟨Z1008,(R u121 Z2102 121),Z2847,Z1008⟩⟩,⟨⟨Z436,(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155),Z2361,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨Z628,Z1581,(R u121 Z2529 121),Z3956⟩,⟨(R u65 Z853 65),Z1864,Z2692,Z4070⟩,⟨(R (R Z1070 u69 69) u86 86),Z2154,Z2897,(R (R Z1070 u69 69) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1177,Z2219,(R u121 Z2936 121)⟩,⟨Z484,Z1425,Z2388,Z3521⟩,⟨(R Z702 u94 94),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2616 u19 19) u179 179),Z3984⟩,⟨Z944,(R u101 Z1936 101),Z2767,Z4136⟩⟩,⟨⟨(R Z190 u67 67),(R u57 Z1239 57),(R Z2273 u124 124),(R u57 Z3014 57)⟩,⟨(R Z540 u67 67),(R (R Z1498 u94 94) u125 125),Z2439,(R u3 Z3895 3)⟩,⟨Z771,(R (R Z1737 u2 2) u33 33),Z2648,Z4027⟩,⟨(R (R (R (R Z991 u4 4) u19 19) u28 28) u148 148),Z2056,(R Z2805 u86 86),Z4156⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2341,(R u57 Z3123 57)⟩,⟨Z587,(R u22 Z1515 22),Z2483,Z3939⟩,⟨Z800,Z1818,(R u60 Z2665 60),Z4049⟩,⟨Z1017,Z2117,(R Z2856 u103 103),Z1017⟩⟩,⟨⟨Z456,Z1375,Z2367,(R (R Z3233 u64 64) u191 191)⟩,⟨Z637,Z1585,Z2560,Z3962⟩,⟨Z864,Z1868,(R Z2699 u124 124),Z4074⟩,⟨(R u22 Z1087 22),(R Z2164 u122 122),(R Z2907 u128 128),(R u22 Z1087 22)⟩⟩⟩,⟨⟨⟨Z87,(R u22 Z1197 22),Z2250,(R u121 Z2943 121)⟩,⟨Z488,Z1432,Z2411,Z3661⟩,⟨(R u71 Z736 71),Z1638,Z2632,Z3992⟩,⟨Z950,(R u101 Z1940 101),(R u22 Z2773 22),Z4141⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R u121 Z1268 121),(R u37 Z2278 37),(R u121 Z3038 121)⟩,⟨Z546,Z1503,(R (R (R Z2458 u44 44) u64 64) u176 176),(R u3 Z3905 3)⟩,⟨(R (R Z782 u8 8) u15 15),Z1752,(R u60 Z2652 60),Z4032⟩,⟨(R (R (R Z996 u4 4) u28 28) u148 148),(R Z2061 u103 103),(R (R Z2830 u23 23) u39 39),Z4161⟩⟩,⟨⟨Z386,(R (R Z1336 u94 94) u122 122),Z2346,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z593,Z1519,(R Z2487 u128 128),Z3944⟩,⟨Z804,Z1845,Z2676,Z4057⟩,⟨Z1021,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z2880 u64 64) u184 184),Z1021⟩⟩,⟨⟨Z469,Z1385,Z2371,(R (R Z3258 u125 125) u128 128)⟩,⟨(R Z647 u69 69),Z1590,(R (R Z2567 u58 58) u178 178),Z3968⟩,⟨(R u22 Z882 22),(R u101 Z1891 101),(R u101 Z2732 101),Z4105⟩,⟨(R (R u22 Z1097 22) u150 150),(R Z2169 u122 122),(R Z2911 u128 128),(R (R u22 Z1097 22) u150 150)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u71 Z1165 71),(R (R (R (R Z2195 u11 11) u35 35) u44 44) u171 171),(R u57 Z2923 57)⟩,⟨Z477,Z1390,Z2376,(R Z3263 u125 125)⟩,⟨Z665,Z1597,(R Z2588 u122 122),Z3975⟩,⟨Z905,(R u37 Z1907 37),(R Z2748 u125 125),Z4110⟩⟩,⟨⟨Z183,Z1225,Z2258,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z525,Z1447,Z2420,Z3689⟩,⟨(R u71 Z746 71),(R (R Z1656 u94 94) u128 128),Z2641,Z3998⟩,⟨Z961,Z2048,Z2791,Z4147⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u121 Z1277 121),(R u101 Z2317 101),(R u57 Z3106 57)⟩,⟨Z573,(R u22 Z1508 22),Z2465,(R u3 Z3923 3)⟩,⟨Z791,(R Z1760 u97 97),(R u60 Z2658 60),Z4041⟩,⟨Z1004,(R u121 Z2093 121),Z2839,Z1004⟩⟩,⟨⟨(R u65 Z427 65),Z1341,Z2356,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨Z598,Z1560,(R u121 Z2519 121),Z3953⟩,⟨(R u65 Z847 65),Z1853,Z2685,Z4063⟩,⟨Z1062,Z2148,Z2888,Z1062⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u71 Z1172 71),Z2207,(R u57 Z2927 57)⟩,⟨Z481,Z1421,Z2380,Z3415⟩,⟨Z687,Z1606,(R Z2593 u122 122),Z3981⟩,⟨(R Z912 u86 86),(R u101 Z1933 101),(R u22 Z2762 22),Z4133⟩⟩,⟨⟨Z187,(R Z1229 u86 86),Z2267,(R u57 Z3011 57)⟩,⟨Z532,(R (R Z1495 u94 94) u125 125),(R Z2432 u103 103),Z3820⟩,⟨Z754,Z1726,Z2645,Z4022⟩,⟨(R Z968 u67 67),Z2053,(R Z2802 u86 86),Z4152⟩⟩,⟨⟨(R u71 Z364 71),Z1305,Z2332,(R u57 Z3116 57)⟩,⟨Z579,Z1512,Z2476,(R u3 Z3931 3)⟩,⟨Z797,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u60 Z2662 60),Z4045⟩,⟨Z1009,(R u121 Z2106 121),Z2850,Z1009⟩⟩,⟨⟨Z440,(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155),Z2362,Z3211⟩,⟨Z631,Z1582,(R u121 Z2532 121),Z3958⟩,⟨(R u65 Z854 65),Z1865,(R Z2694 u124 124),Z4071⟩,⟨(R (R Z1072 u69 69) u86 86),Z2156,Z2898,(R (R Z1072 u69 69) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1182,Z2220,(R u121 Z2937 121)⟩,⟨Z485,Z1426,(R (R Z2404 u15 15) u39 39),Z3613⟩,⟨(R Z703 u94 94),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2618 u19 19) u35 35) u179 179),Z3987⟩,⟨Z945,(R u101 Z1937 101),(R u22 Z2768 22),Z4138⟩⟩,⟨⟨Z247,(R u57 Z1242 57),(R Z2274 u124 124),(R u57 Z3015 57)⟩,⟨(R Z541 u67 67),(R Z1499 u125 125),Z2444,(R u3 Z3897 3)⟩,⟨Z774,Z1749,(R u60 Z2649 60),Z4028⟩,⟨(R (R (R Z992 u19 19) u28 28) u148 148),Z2057,Z2806,Z4157⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1313 u58 58) u154 154),Z2342,Z3158⟩,⟨Z588,Z1516,(R Z2484 u128 128),Z3940⟩,⟨Z801,(R (R (R Z1839 u35 35) u44 44) u164 164),Z2666,Z4050⟩,⟨Z1018,Z2126,(R Z2858 u103 103),Z1018⟩⟩,⟨⟨Z459,Z1378,Z2368,(R (R Z3234 u64 64) u191 191)⟩,⟨Z641,Z1586,(R (R Z2562 u58 58) u178 178),Z3963⟩,⟨(R u22 Z875 22),Z1869,(R u37 Z2703 37),Z4075⟩,⟨(R u22 Z1089 22),(R Z2166 u122 122),Z2908,(R u22 Z1089 22)⟩⟩⟩,⟨⟨⟨Z178,Z1200,Z2251,(R u121 Z2944 121)⟩,⟨Z491,Z1434,Z2412,Z3663⟩,⟨(R u71 Z739 71),Z1649,Z2636,Z3993⟩,⟨Z952,Z2011,Z2780,Z4142⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),(R u121 Z1270 121),(R u101 Z2304 101),(R u121 Z3039 121)⟩,⟨(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),Z1504,(R (R (R Z2460 u44 44) u64 64) u176 176),(R u3 Z3907 3)⟩,⟨Z785,Z1753,Z2653,Z4033⟩,⟨Z997,Z2064,Z2833,Z4163⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z1337 u94 94) u122 122),Z2348,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z594,(R u22 Z1520 22),Z2488,Z3945⟩,⟨Z808,Z1846,Z2677,Z4058⟩,⟨Z1022,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z2881 u64 64) u184 184),Z1022⟩⟩,⟨⟨Z470,Z1386,Z2372,(R (R Z3259 u125 125) u128 128)⟩,⟨(R Z649 u69 69),Z1591,Z2574,Z3971⟩,⟨Z892,(R u101 Z1892 101),(R u101 Z2736 101),Z4106⟩,⟨(R (R u22 Z1102 22) u150 150),Z2170,(R u57 Z2919 57),(R (R u22 Z1102 22) u150 150)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482594 ok2482594)
