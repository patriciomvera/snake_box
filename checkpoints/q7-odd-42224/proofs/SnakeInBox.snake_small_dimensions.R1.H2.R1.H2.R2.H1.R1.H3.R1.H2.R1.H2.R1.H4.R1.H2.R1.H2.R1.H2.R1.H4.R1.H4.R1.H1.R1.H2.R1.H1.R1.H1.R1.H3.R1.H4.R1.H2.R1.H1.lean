import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326235) (lf 155653) (lf 155653)) (node (lf 10625756950164884652048) (lf 16644882534) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 31339772813337) (lf 6241869853)) (node (node (lf 112711552966797) (lf 3260747) (lf 112711552966797) (lf 112711552966797)) (lf 125906229502117) (lf 140200551866551) (lf 1603336999258325028)) (node (node (lf 99516071190661) (lf 3219847) (lf 99516071190661) (lf 99516071190661)) (lf 129204227498147) (lf 6241755205) (lf 130307833233612)) (node (node (lf 10404368998033204142098) (lf 17047060524) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106114751783081) (lf 990910679573102740) (lf 1007707))) (node (node (node (lf 4630683653) (lf 3457321) (lf 4630683653) (lf 4630683653)) (lf 8265006124671624741008) (lf 7010609527555859234970) (lf 123709890863261)) (node (node (lf 3288604689) (lf 3473751) (lf 3288604689) (lf 3288604689)) (lf 88859811084653856798556166) (lf 680003) (lf 65427854647335)) (node (node (lf 47832447000599) (lf 1695879) (lf 47832447000599) (lf 47832447000599)) (lf 130304007577771) (lf 909391) (lf 1657385142991847472)) (node (node (lf 85837127663780156267462668) (lf 17047142454) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 3959840803) (lf 9076798002144061571222) (lf 17114816703))) (node (node (node (lf 1122439) (lf 3506485) (lf 1122439) (lf 1122439)) (lf 1351717) (lf 4094009373) (lf 140202699579551)) (node (node (lf 12013707411) (lf 3309923) (lf 12013707411) (lf 12013707411)) (lf 22542605918217) (lf 117111747289221) (lf 1908841)) (node (node (lf 7896026205551422750854) (lf 16644243480) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8707709976289488437388) (lf 6107603027) (lf 2023651)) (node (node (lf 8117414157133615939732) (lf 2080960) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33538661720085) (lf 136903762043093) (lf 3252619))) (node (node (node (lf 92919001391241) (lf 3350935) (lf 92919001391241) (lf 92919001391241)) (lf 55528894275589) (lf 1564735) (lf 7181475939)) (node (node (lf 29138736029701) (lf 3342703) (lf 29138736029701) (lf 29138736029701)) (lf 128104447402121) (lf 12101532530699875680264) (lf 128108541542568)) (node (node (lf 88520954929301) (lf 98967321215016) (lf 88520954929301) (lf 88520954929301)) (lf 16040452267) (lf 12544182333624451366932) (lf 16712130791)) (node (node (lf 12819112095) (lf 117661971955796) (lf 12819112095) (lf 12819112095)) (lf 31339772698647) (lf 6241869851) (lf 3244303)))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 1335429) (lf 1335429)) (lf 106113677910169) (lf 94902964506261946789871642) (lf 6510321741)) (node (node (lf 9961593105864873607174) (lf 3227987) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8412490009117514285188) (lf 140200551833759) (lf 130307766132933)) (node (node (lf 117108525670533) (lf 3441021) (lf 117108525670533) (lf 117108525670533)) (lf 837765199746654370) (lf 14027432133) (lf 1957999)) (node (node (lf 120407194837147) (lf 117659824472116) (lf 120407194837147) (lf 120407194837147)) (lf 106114751733905) (lf 65427317907527) (lf 17114816699))) (node (node (node (lf 11074084997) (lf 3326251) (lf 11074084997) (lf 11074084997)) (lf 6644080675) (lf 9224218816401005428890) (lf 1008927827197264028)) (node (node (lf 10805715085) (lf 3211615) (lf 10805715085) (lf 10805715085)) (lf 100617059377319) (lf 1728707) (lf 108203214782563847118569510)) (node (node (lf 84023517546408279781031942) (lf 15301927012) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 130304812884139) (lf 1958095) (lf 1007735)) (node (node (lf 103914654638235) (lf 16644522042) (lf 103914654638235) (lf 103914654638235)) (lf 12148170899) (lf 1777753) (lf 140204578824383))) (node (node (node (lf 1122313) (lf 3424567) (lf 1122313) (lf 1122313)) (lf 29140078338083) (lf 106115557187741) (lf 53332690051105)) (node (node (lf 14161207443) (lf 3424613) (lf 14161207443) (lf 14161207443)) (lf 31338833158153) (lf 1026932878448541828) (lf 860263)) (node (node (lf 18143619768329) (lf 102265050841116) (lf 18143619768329) (lf 18143619768329)) (lf 7449485359) (lf 102157552558725185994768402) (lf 2056403)) (node (node (lf 1302559) (lf 15302418532) (lf 1302559) (lf 1302559)) (lf 11363464594523139899412) (lf 136903762043033) (lf 3326211))) (node (node (node (lf 756688309946753158) (lf 3211591) (lf 756688309946753158) (lf 756688309946753158)) (lf 99517145063587) (lf 1432179319744348190) (lf 106993846205060452603936802)) (node (node (lf 46732801187861) (lf 3457393) (lf 46732801187861) (lf 46732801187861)) (lf 1044931881915957412) (lf 745549) (lf 7449960491)) (node (node (lf 119307817394327) (lf 116559507521576) (lf 119307817394327) (lf 119307817394327)) (lf 8781505959783715651750) (lf 119311307530437) (lf 17114783959)) (node (node (lf 14966579355) (lf 16644735060) (lf 14966579355) (lf 14966579355)) (lf 93696104703966975552176150) (lf 14832853203) (lf 3178773)))) (node (node (node (node (lf 1335443) (lf 3391779) (lf 1335443) (lf 1335443)) (lf 123705863938201) (lf 94905178115550791936065562) (lf 6241820701)) (node (node (lf 927837191354318982) (lf 3391829) (lf 927837191354318982) (lf 927837191354318982)) (lf 1368103) (lf 12953575601) (lf 1062977070778040484)) (node (node (lf 7822122132367603810436) (lf 3383707) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1417261) (lf 15906480325) (lf 13503516619794991923246)) (node (node (lf 102815008776339) (lf 17047126068) (lf 102815008776339) (lf 102815008776339)) (lf 1466419) (lf 103367511432038939215151126) (lf 25502367836))) (node (node (node (lf 11074183301) (lf 3359023) (lf 11074183301) (lf 11074183301)) (lf 12013838499) (lf 33539064504349) (lf 53332690001951)) (node (node (lf 14027071633) (lf 3342687) (lf 14027071633) (lf 14027071633)) (lf 127005875298467) (lf 6778626117) (lf 128108608413863)) (node (node (lf 100615985504407) (lf 2080775) (lf 100615985504407) (lf 100615985504407)) (lf 103915460010125) (lf 6510223437) (lf 1007715)) (node (node (lf 121506572230797) (lf 1572943) (lf 121506572230797) (lf 121506572230797)) (lf 12550824099) (lf 6510288983) (lf 17114603713))) (node (node (node (lf 22541666230281) (lf 3359035) (lf 22541666230281) (lf 22541666230281)) (lf 24741763391493) (lf 106115557138605) (lf 12986944728738332016672)) (node (node (lf 1220629) (lf 3359079) (lf 1220629) (lf 1220629)) (lf 89464347826474012186542088) (lf 98531217821735768159698950) (lf 7047258153)) (node (node (lf 31338296188949) (lf 116558702215196) (lf 31338296188949) (lf 31338296188949)) (lf 7449468967) (lf 14698602707) (lf 1728691)) (node (node (lf 6375612447) (lf 2080835) (lf 6375612447) (lf 6375612447)) (lf 103915996881045) (lf 136904298930329) (lf 3514795))) (node (node (node (lf 42334217805837) (lf 3375433) (lf 42334217805837) (lf 42334217805837)) (lf 125906229436579) (lf 140200686117051) (lf 15772475619)) (node (node (lf 99516071190675) (lf 3359091) (lf 99516071190675) (lf 99516071190675)) (lf 1044931881915941000) (lf 1794253) (lf 16040943843)) (node (node (lf 972865490711134356) (lf 16644374568) (lf 972865490711134356) (lf 972865490711134356)) (lf 3288719401) (lf 121510599237829) (lf 16577650871)) (node (node (lf 8191210140627843104918) (lf 17047404630) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 100617327796375) (lf 16846151899) (lf 3375385)))) (node (node (node (node (lf 1089541) (lf 3309863) (lf 1089541) (lf 1089541)) (lf 106113677861009) (lf 138001528610987) (lf 123709890977949)) (node (node (lf 3288473613) (lf 3539285) (lf 3288473613) (lf 3288473613)) (lf 56628003282983) (lf 12953460897) (lf 1062977070777794724)) (node (node (lf 30238247673875) (lf 12214919222) (lf 30238247673875) (lf 30238247673875)) (lf 11068316686594672508940) (lf 8707854109071898083468) (lf 1076488969238724782)) (node (node (lf 981886983952621714) (lf 116560447045686) (lf 981886983952621714) (lf 981886983952621714)) (lf 3557187603) (lf 122610110881943) (lf 208915397312572))) (node (node (node (lf 73735) (lf 3375413) (lf 73735) (lf 73735)) (lf 15235080355) (lf 4094124061) (lf 140202833862871)) (node (node (lf 1812111379) (lf 3473761) (lf 1812111379) (lf 1812111379)) (lf 8486322024707362447494) (lf 55531042086981) (lf 8781695141208057757862)) (node (node (lf 118209782145171) (lf 116558433779736) (lf 118209782145171) (lf 118209782145171)) (lf 8707709976289488486564) (lf 123709085556881) (lf 811059)) (node (node (lf 121506572181645) (lf 15033958496) (lf 121506572181645) (lf 121506572181645)) (lf 33538661834773) (lf 53332287332377) (lf 16644833472))) (node (node (node (lf 79790579942186610048679940) (lf 3244351) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 55528088969221) (lf 864795044787683484) (lf 15101305049)) (node (node (lf 29139004465171) (lf 3211631) (lf 29139004465171) (lf 29139004465171)) (lf 92919941079177) (lf 5973270597) (lf 128108608659625)) (node (node (lf 84628054252200188107210772) (lf 126454307012636) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12819243183) (lf 1744981) (lf 7986798647)) (node (node (lf 6375596055) (lf 2031695) (lf 6375596055) (lf 6375596055)) (lf 846776247694688404) (lf 1117015867454554264) (lf 3178765))) (node (node (node (lf 112709673787525) (lf 3490121) (lf 112709673787525) (lf 112709673787525)) (lf 99517145063557) (lf 140200686117039) (lf 1876069)) (node (node (lf 117110136283283) (lf 3252619) (lf 117110136283283) (lf 117110136283283)) (lf 10994736881380318609451) (lf 1925339) (lf 16846250155)) (node (node (lf 1269787) (lf 13087637548) (lf 1269787) (lf 1269787)) (lf 3288670225) (lf 990910679573217476) (lf 16712016089)) (node (node (lf 53328528777241) (lf 17047486560) (lf 53328528777241) (lf 53328528777241)) (lf 1107986125593821334) (lf 1810525) (lf 3490073))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3440925) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88521357631641) (lf 17047535718) (lf 88521357631641) (lf 88521357631641)) (lf 31339772715033) (lf 53332555767885)) (node (node (lf 918820095555379332) (lf 3293515) (lf 918820095555379332) (lf 918820095555379332)) (lf 125905692565637) (lf 140200551866543) (lf 1603338648727093284)) (node (node (lf 117108257235077) (lf 3375485) (lf 117108257235077) (lf 117108257235077)) (lf 129205167038635) (lf 5167947789) (lf 130307833233580)) (node (node (lf 10404369013426501148690) (lf 100067638165556) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106114751766697) (lf 1761367) (lf 1007675))) (node (node (node (lf 4630814725) (lf 3506473) (lf 4630814725) (lf 4630814725)) (lf 1335331) (lf 9224227824150620029098) (lf 121510330736797)) (node (node (lf 5436088337) (lf 3490135) (lf 5436088337) (lf 5436088337)) (lf 96218610196643) (lf 811075) (lf 108203214782563847118798918)) (node (node (lf 47832446984211) (lf 14228185172) (lf 47832446984211) (lf 47832446984211)) (lf 103915460059301) (lf 1712335) (lf 202317522141232)) (node (node (lf 85837127663781805736230924) (lf 12886425658) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12282405043) (lf 9076770979996205891734) (lf 17114718431))) (node (node (node (lf 1237127) (lf 3522869) (lf 1237127) (lf 1237127)) (lf 24741763391523) (lf 11658617006051033448476) (lf 8265145767599913156766)) (node (node (lf 14161191059) (lf 3342691) (lf 14161191059) (lf 14161191059)) (lf 31338833174537) (lf 125907840311429) (lf 7047274597)) (node (node (lf 1253401) (lf 17046896664) (lf 1253401) (lf 1253401)) (lf 1433647) (lf 5704933395) (lf 2023635)) (node (node (lf 8117414157133615939724) (lf 14228676692) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 11363464596172608782372) (lf 119311441764505) (lf 3260675))) (node (node (node (lf 684626317392527492) (lf 3547567) (lf 684626317392527492) (lf 684626317392527492)) (lf 88255274378863047984037892) (lf 34638576148527) (lf 6778806307)) (node (node (lf 46730922074117) (lf 3375473) (lf 46730922074117) (lf 46730922074117)) (lf 97318121808009) (lf 12101532535097922191368) (lf 136355080093864)) (node (node (lf 84122774184073) (lf 100066832859176) (lf 84122774184073) (lf 84122774184073)) (lf 12819226791) (lf 12544200348022960848916) (lf 16712130775)) (node (node (lf 14966595743) (lf 123159530176596) (lf 14966595743) (lf 14966595743)) (lf 93694038668630720082395158) (lf 6376087635) (lf 3260687)))) (node (node (node (node (lf 1597573) (lf 3178785) (lf 1597573) (lf 1597573)) (lf 123708011454623) (lf 94905178124558541550665770) (lf 53332555702301)) (node (node (lf 1302673) (lf 3277139) (lf 1302673) (lf 1302673)) (lf 8412526037914533249156) (lf 9371810785588751483038) (lf 130307766132901)) (node (node (lf 117110136348821) (lf 3473789) (lf 117110136348821) (lf 117110136348821)) (lf 1053937981860438178) (lf 14832771277) (lf 7449960551)) (node (node (lf 102814874558611) (lf 123157382692916) (lf 102814874558611) (lf 102814874558611)) (lf 797232803100295312) (lf 52232641372183) (lf 16846250171))) (node (node (node (lf 13221568645) (lf 3440941) (lf 13221568645) (lf 13221568645)) (lf 87650737709102135901454371) (lf 9224227823600260169882) (lf 1008927826794610844)) (node (node (lf 10805715081) (lf 3244383) (lf 10805715081) (lf 10805715081)) (lf 127005338443943) (lf 1859779) (lf 128108608643239)) (node (node (lf 87421443301523) (lf 15436144742) (lf 87421443301523) (lf 87421443301523)) (lf 130303739125901) (lf 1712209) (lf 974947)) (node (node (lf 121506840682651) (lf 17047175226) (lf 121506840682651) (lf 121506840682651)) (lf 12550856883) (lf 53332287348821) (lf 9408965512754617893054))) (node (node (node (lf 22541666164741) (lf 3473719) (lf 22541666164741) (lf 22541666164741)) (lf 55528357404707) (lf 103916399665325) (lf 12986944728738600517712)) (node (node (lf 12013756563) (lf 3457381) (lf 12013756563) (lf 12013756563)) (lf 31339370061833) (lf 1026937276495052932) (lf 7047274537)) (node (node (lf 31338296188951) (lf 12886179868) (lf 31338296188951) (lf 31338296188951)) (lf 4228243499) (lf 14430150867) (lf 2056371)) (node (node (lf 2214846491) (lf 15436636262) (lf 2214846491) (lf 2214846491)) (lf 11363464596172608667668) (lf 136904298930389) (lf 3350935))) (node (node (node (lf 1155085) (lf 3227975) (lf 1155085) (lf 1155085)) (lf 125905424130211) (lf 106115691405495) (lf 15504023779)) (node (node (lf 46732801122309) (lf 3482023) (lf 46732801122309) (lf 46732801122309)) (lf 8560081976655523119240) (lf 876621) (lf 16040960235)) (node (node (lf 119307280507017) (lf 123156577386536) (lf 119307280507017) (lf 119307280507017)) (lf 1450033) (lf 119311307530389) (lf 17114783927)) (node (node (lf 12819095703) (lf 17047388244) (lf 12819095703) (lf 12819095703)) (lf 93696104730989123407757334) (lf 16846135515) (lf 3211543)))) (node (node (node (node (lf 1597587) (lf 3178789) (lf 1597587) (lf 1597587)) (lf 106113677893777) (lf 94905178124557991190806554) (lf 6241755165)) (node (node (lf 1187857) (lf 3424597) (lf 1187857) (lf 1187857)) (lf 30239321546787) (lf 12953575585) (lf 8707908163813707907236)) (node (node (lf 7822230218758660702340) (lf 10470088732) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 26941055131685) (lf 13758931085) (lf 140203773485287)) (node (node (lf 120407194820755) (lf 102266795671606) (lf 120407194820755) (lf 120407194820755)) (lf 3691421747) (lf 103367511405016791359471638) (lf 25502367804))) (node (node (node (lf 13221666949) (lf 3178801) (lf 13221666949) (lf 13221666949)) (lf 15235063971) (lf 4094124085) (lf 12913153249393756454942)) (node (node (lf 7674638256168252833928) (lf 3375457) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 127005875364007) (lf 6778691653) (lf 131407143297191)) (node (node (lf 118208171548823) (lf 2080903) (lf 118208171548823) (lf 118208171548823)) (lf 130303739076749) (lf 794705) (lf 1007699)) (node (node (lf 121508719730843) (lf 1695936) (lf 121508719730843) (lf 121508719730843)) (lf 12550824083) (lf 53332287348761) (lf 16711950529))) (node (node (node (lf 1677860873) (lf 3391803) (lf 1677860873) (lf 1677860873)) (lf 55528357437477) (lf 106115557138589) (lf 12986944727638820388896)) (node (node (lf 15944596496403) (lf 3408231) (lf 15944596496403) (lf 15944596496403)) (lf 89464347826477860678582280) (lf 963883583311200390) (lf 7047258153)) (node (node (lf 31337759285257) (lf 117658213859356) (lf 31337759285257) (lf 31337759285257)) (lf 7449600047) (lf 14430134419) (lf 1126035161941164210)) (node (node (lf 2080595991) (lf 2080963) (lf 2080595991) (lf 2080595991)) (lf 103366241173668) (lf 1117015867454570708) (lf 3547567))) (node (node (node (lf 9887797112474236461060) (lf 3408201) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 99517413531813) (lf 106115691372719) (lf 15504007331)) (node (node (lf 117108257235091) (lf 3391859) (lf 117108257235091) (lf 117108257235091)) (lf 1400875) (lf 1925325) (lf 16846282987)) (node (node (lf 972861642219094152) (lf 17047027752) (lf 972861642219094152) (lf 972861642219094152)) (lf 26941055115281) (lf 121510599237781) (lf 16712130793)) (node (node (lf 1318945) (lf 125359358771296) (lf 1318945) (lf 1318945)) (lf 855784546461073558) (lf 14967070875) (lf 3408153)))) (node (node (node (node (lf 1409359877) (lf 3375401) (lf 1409359877) (lf 1409359877)) (lf 123705863905425) (lf 138001528610971) (lf 121510733455517)) (node (node (lf 2214731785) (lf 3359063) (lf 2214731785) (lf 2214731785)) (lf 56628540153895) (lf 869299194305052832) (lf 1892455)) (node (node (lf 47830433718291) (lf 1572871) (lf 47830433718291) (lf 47830433718291)) (lf 11068316686594672459788) (lf 663631) (lf 1144045712696787118)) (node (node (lf 1286173) (lf 123157516910646) (lf 1286173) (lf 1286173)) (lf 3959873587) (lf 119311441649815) (lf 25502122044))) (node (node (node (lf 188423) (lf 3391797) (lf 188423) (lf 188423)) (lf 12013887651) (lf 33538661785629) (lf 140202833862815)) (node (node (lf 5570207763) (lf 3490145) (lf 5570207763) (lf 5570207763)) (lf 8486322024707295297670) (lf 55531042021381) (lf 9076843046387410583718)) (node (node (lf 118209782210711) (lf 123155503644696) (lf 118209782210711) (lf 118209782210711)) (lf 8707655931444491223180) (lf 123159329751244) (lf 679987)) (node (node (lf 121508719730837) (lf 15302393956) (lf 121508719730837) (lf 121508719730837)) (lf 33538930286629) (lf 5973385241) (lf 3162371))) (node (node (node (lf 84122371432581) (lf 3277119) (lf 84122371432581) (lf 84122371432581)) (lf 29140078338053) (lf 864795044787617948) (lf 15101272273)) (node (node (lf 46732801122323) (lf 3244399) (lf 46732801122323) (lf 46732801122323)) (lf 128104447402149) (lf 4765294601) (lf 136904835915945)) (node (node (lf 84628054252196339615170568) (lf 16644276252) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 16040468655) (lf 46734814781461) (lf 7986667575)) (node (node (lf 6375858207) (lf 2031823) (lf 6375858207) (lf 6375858207)) (lf 103366241058964) (lf 6376104027) (lf 3326221))) (node (node (node (lf 95118293082253) (lf 3539273) (lf 95118293082253) (lf 95118293082253)) (lf 125906229469349) (lf 140200686117023) (lf 1603338648727339076)) (node (node (lf 86321931657349) (lf 3277175) (lf 86321931657349) (lf 86321931657349)) (lf 102816082665643) (lf 1053962173398220994) (lf 9224444023324234498218)) (node (node (lf 32437673631771) (lf 116559775957036) (lf 32437673631771) (lf 32437673631771)) (lf 11215841098488869093392) (lf 990910679573217428) (lf 136905708339416)) (node (node (lf 53328528777233) (lf 126459138850916) (lf 53328528777233) (lf 53328528777233)) (lf 1107989974220062870) (lf 53332555817045) (lf 3522841))))) (node (node (node (node (node (lf 1106053) (lf 3490077) (lf 1106053) (lf 1106053)) (node (lf 106113677910173) (lf 2081016) (lf 106113677910173) (lf 106113677910173)) (lf 31339638497305) (lf 6510321749)) (node (node (lf 918828892453707908) (lf 3342667) (lf 918828892453707908) (lf 918828892453707908)) (lf 125906229436549) (lf 140200551866527) (lf 128108474425541)) (node (node (lf 117110136316053) (lf 3391869) (lf 117110136316053) (lf 117110136316053)) (lf 129204361715875) (lf 6241755149) (lf 130307833036972)) (node (node (lf 87421711769747) (lf 12886376500) (lf 87421711769747) (lf 87421711769747)) (lf 97318390276241) (lf 52232641470535) (lf 17114816747))) (node (node (node (lf 9463472261) (lf 3522857) (lf 9463472261) (lf 9463472261)) (lf 2617548835) (lf 9224227824150620029082) (lf 1008927827197329612)) (node (node (lf 5436219409) (lf 3539287) (lf 5436219409) (lf 5436219409)) (lf 100616656707747) (lf 1614019) (lf 108203214782563847118798886)) (node (node (lf 47832447049751) (lf 14362402902) (lf 47832447049751) (lf 47832447049751)) (lf 95119232770189) (lf 1695943) (lf 1657385142991847472)) (node (node (lf 88521223397525) (lf 117660227125306) (lf 88521223397525) (lf 88521223397525)) (lf 12550840499) (lf 9076798002144061472918) (lf 17114718399))) (node (node (node (lf 1368199) (lf 3359031) (lf 1368199) (lf 1368199)) (lf 29139809902627) (lf 106115557187765) (lf 9371954918371161129118)) (node (node (lf 10403111059) (lf 3375461) (lf 10403111059) (lf 10403111059)) (lf 31339370061861) (lf 125908377182341) (lf 7047274597)) (node (node (lf 18143619768341) (lf 98966515908636) (lf 18143619768341) (lf 18143619768341)) (lf 3288719399) (lf 6107619411) (lf 2023603)) (node (node (lf 8117414155484147122316) (lf 14362894422) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 11363464596172608782356) (lf 136904298930391) (lf 3285391))) (node (node (node (lf 756683911430455428) (lf 3227973) (lf 756683911430455428) (lf 756683911430455428)) (lf 88255274414894044026257412) (lf 34638576148511) (lf 7181492323)) (node (node (lf 46732801155093) (lf 3408241) (lf 46732801155093) (lf 46732801155093)) (lf 128104447385737) (lf 12101532535098593296392) (lf 136355080077480)) (node (node (lf 119307280507029) (lf 12886278184) (lf 119307280507029) (lf 119307280507029)) (lf 16040452263) (lf 12544200349672429617172) (lf 16712130743)) (node (node (lf 10671579287) (lf 125358553464916) (lf 10671579287) (lf 10671579287)) (lf 93696104730989123407855654) (lf 6376087579) (lf 3293455)))) (node (node (node (node (lf 1204359) (lf 3211553) (lf 1204359) (lf 1204359)) (lf 88521223381137) (lf 94905178124558541550665754) (lf 6510321693)) (node (node (lf 1433745) (lf 3342675) (lf 1433745) (lf 1433745)) (lf 8412526040113556504708) (lf 9371810785588483047582) (lf 128108474179749)) (node (node (lf 117110136283269) (lf 3506557) (lf 117110136283269) (lf 117110136283269)) (lf 1053944579064430763) (lf 15906513101) (lf 7449960495)) (node (node (lf 120407060603027) (lf 125356405981236) (lf 120407060603027) (lf 120407060603027)) (lf 864788446912544912) (lf 65426780905495) (lf 16846119099))) (node (node (node (lf 11074117765) (lf 3457325) (lf 11074117765) (lf 11074117765)) (lf 11208532131) (lf 1548349) (lf 1826911)) (node (node (lf 11879456905) (lf 3277151) (lf 11879456905) (lf 11879456905)) (lf 127005875314855) (lf 1613893) (lf 135805726957799)) (node (node (lf 100615582834835) (lf 2031623) (lf 100615582834835) (lf 100615582834835)) (lf 130304007577765) (lf 6510223437) (lf 974931)) (node (node (lf 103914386186389) (lf 1572931) (lf 103914386186389) (lf 103914386186389)) (lf 12282388643) (lf 5973401685) (lf 17114800353))) (node (node (node (lf 1677795333) (lf 3506487) (lf 1677795333) (lf 1677795333)) (lf 55528894275619) (lf 103916399665309) (lf 12986944728738600517664)) (node (node (lf 14161240211) (lf 3506533) (lf 14161240211) (lf 14161240211)) (lf 89464347826477860678582308) (lf 1630279) (lf 7047274537)) (node (node (lf 31337759301641) (lf 13087506460) (lf 31337759301641) (lf 31337759301641)) (lf 7449468971) (lf 14698586323) (lf 1859795)) (node (node (lf 2214846487) (lf 2031683) (lf 2214846487) (lf 2214846487)) (lf 103915996995749) (lf 123709622493337) (lf 3449251))) (node (node (node (lf 24740957921293) (lf 3260743) (lf 24740957921293) (lf 24740957921293)) (lf 99517413499043) (lf 106115691405487) (lf 15772459235)) (node (node (lf 83418980732527781374738436) (lf 3506545) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1044928033423917192) (lf 12175328519692063703106) (lf 15906726115)) (node (node (lf 720660063086346376) (lf 125355600674856) (lf 720660063086346376) (lf 720660063086346376)) (lf 26941189365801) (lf 121510330785989) (lf 16577781975)) (node (node (lf 14966579351) (lf 125358687682646) (lf 14966579351) (lf 14966579351)) (lf 105015642841255) (lf 14832853147) (lf 3227927)))) (node (node (node (node (lf 1597603) (lf 3195173) (lf 1597603) (lf 1597603)) (lf 123705863938193) (lf 105015911276715) (lf 105180088500219139439820828)) (node (node (lf 1140957193) (lf 3473749) (lf 1140957193) (lf 1140957193)) (lf 56627600613411) (lf 12953559217) (lf 1044961022799544484)) (node (node (lf 7822230220957683957892) (lf 11275395112) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11068316686594672508964) (lf 15906611405) (lf 140203773452463)) (node (node (lf 120409073868947) (lf 12886392886) (lf 120409073868947) (lf 120409073868947)) (lf 3959857203) (lf 103367511432038939215052822) (lf 208915397312572))) (node (node (node (lf 13221798021) (lf 3211569) (lf 13221798021) (lf 13221798021)) (lf 11476983971) (lf 33539064438813) (lf 12913148743045081579550)) (node (node (lf 1204243) (lf 3408225) (lf 1204243) (lf 1204243)) (lf 6715398561535624495238) (lf 5704818693) (lf 9076870068535266394310)) (node (node (lf 118209782161559) (lf 100065759117336) (lf 118209782161559) (lf 118209782161559)) (lf 130304812884109) (lf 6510223377) (lf 1007667)) (node (node (lf 103914654638221) (lf 14228652116) (lf 103914654638221) (lf 103914654638221)) (lf 6863008549520194945170) (lf 5973401625) (lf 17047683296))) (node (node (node (lf 2751602697) (lf 3506491) (lf 2751602697) (lf 2751602697)) (lf 29139809902597) (lf 106115557073053) (lf 123710025212065)) (node (node (lf 29138736029715) (lf 3457383) (lf 29138736029715) (lf 29138736029715)) (lf 89464347826477860678565896) (lf 1035941177349128326) (lf 860201)) (node (node (lf 31338296188937) (lf 123155772080156) (lf 31338296188937) (lf 31338296188937)) (lf 91277957943850287122169894) (lf 14698569875) (lf 2023543)) (node (node (lf 4228112411) (lf 14228774996) (lf 4228112411) (lf 4228112411)) (lf 103366241173652) (lf 1008925627905638552) (lf 3178761))) (node (node (node (lf 86321394720901) (lf 3424585) (lf 86321394720901) (lf 86321394720901)) (lf 95119098552453) (lf 106115691372703) (lf 15772442787)) (node (node (lf 99516339626131) (lf 3424627) (lf 99516339626131) (lf 99516339626131)) (lf 32438747504683) (lf 1794243) (lf 16040943787)) (node (node (lf 972865490711134344) (lf 100067101294636) (lf 972865490711134344) (lf 972865490711134344)) (lf 3288703017) (lf 119311307415701) (lf 16712130777)) (node (node (lf 53328528793629) (lf 126458870415456) (lf 53328528793629) (lf 53328528793629)) (lf 1107989974220161190) (lf 14698569883) (lf 3424537)))) (node (node (node (node (lf 4630585349) (lf 3408169) (lf 4630585349) (lf 4630585349)) (lf 123708011454617) (lf 102816351084699) (lf 123709890928845)) (node (node (lf 3288473609) (lf 3408215) (lf 3288473609) (lf 3288473609)) (lf 56628540137507) (lf 565315) (lf 61029808365639)) (node (node (lf 30238650343447) (lf 1572999) (lf 30238650343447) (lf 30238650343447)) (lf 97318390292645) (lf 647239) (lf 202317522337872)) (node (node (lf 18143888236565) (lf 125356540198966) (lf 18143888236565) (lf 18143888236565)) (lf 3691405347) (lf 9076798002144061571270) (lf 17114816751))) (node (node (node (lf 319495) (lf 3424565) (lf 319495) (lf 319495)) (lf 15235113123) (lf 4094074925) (lf 140202699612375)) (node (node (lf 5570224147) (lf 3514795) (lf 5570224147) (lf 5570224147)) (lf 1384489) (lf 97926681115943859833552900) (lf 9076870068535266164902)) (node (node (lf 6715326495144419672198) (lf 125354526933016) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8707709976289488486540) (lf 1728595) (lf 13651140118577370775602)) (node (node (lf 6936696433977169445004) (lf 15436611686) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 33538930286613) (lf 6510288921) (lf 3195139))) (node (node (node (lf 92918464454789) (lf 3309887) (lf 92918464454789) (lf 92918464454789)) (lf 55528894341157) (lf 851282596235411612) (lf 1859683)) (node (node (lf 29139004497941) (lf 3285391) (lf 29139004497941) (lf 29139004497941)) (lf 97318121824393) (lf 12101532535098593296452) (lf 136904835899561)) (node (node (lf 84628054252200188107210760) (lf 17046929436) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 11745452199) (lf 12544200349672429731908) (lf 1684411688424226870)) (node (node (lf 86441664369572614550798358) (lf 2080847) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1499191) (lf 6241869907) (lf 3162383))) (node (node (node (lf 112711552868493) (lf 3195211) (lf 112711552868493) (lf 112711552868493)) (lf 125905424130181) (lf 105015911309487) (lf 1603338648727339044)) (node (node (lf 99516339658901) (lf 3449251) (lf 99516339658901) (lf 99516339658901)) (lf 129204361732267) (lf 1679437) (lf 130307900350637)) (node (node (lf 32437539397651) (lf 126455380754476) (lf 32437539397651) (lf 32437539397651)) (lf 97318524526761) (lf 972894631594852500) (lf 2056315)) (node (node (lf 53328528744465) (lf 16644866148) (lf 53328528744465) (lf 53328528744465)) (lf 9076653868811560468630) (lf 6510321755) (lf 3244315))))) (node (node (node (node (node (lf 1204357) (lf 3522845) (lf 1204357) (lf 1204357)) (lf 123705863954589) (lf 1531963) (lf 53332555767837)) (node (node (lf 385041) (lf 3457357) (lf 385041) (lf 385041)) (lf 8412526040113757855906) (lf 140200551833775) (lf 125909316706469)) (node (node (lf 99516339626117) (lf 3416479) (lf 99516339626117) (lf 99516339626117)) (lf 129205167022243) (lf 12249052440094493409292) (lf 130307430383788)) (node (node (lf 102815008792731) (lf 116560312827956) (lf 102815008792731) (lf 102815008792731)) (lf 106114751766673) (lf 47834326425623) (lf 17114816731))) (node (node (node (lf 10000343173) (lf 3309867) (lf 10000343173) (lf 10000343173)) (lf 2885984291) (lf 9224227824150619963546) (lf 1008927827197329564)) (node (node (lf 9731940489) (lf 3277149) (lf 9731940489) (lf 9731940489)) (lf 127004935774371) (lf 1630403) (lf 108203214755541699262988326)) (node (node (lf 84023517438318590189256710) (lf 15033491552) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 130303739125925) (lf 1827023) (lf 202317119488048)) (node (node (lf 88521223397517) (lf 125356808634426) (lf 88521223397517) (lf 88521223397517)) (lf 12148170915) (lf 9076798001593970114710) (lf 17114587327))) (node (node (node (lf 1630343) (lf 3408183) (lf 1630343) (lf 1630343)) (lf 55528088969251) (lf 106115557187757) (lf 1843297)) (node (node (lf 12013723795) (lf 3391845) (lf 12013723795) (lf 12013723795)) (lf 26940786647049) (lf 954875284410613892) (lf 57731273498665)) (node (node (lf 13745439023113) (lf 100066027552796) (lf 13745439023113) (lf 13745439023113)) (lf 4228259887) (lf 5839151123) (lf 2056419)) (node (node (lf 8117414157133615890572) (lf 15033983072) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 11363446580124630417428) (lf 123709622509721) (lf 3293443))) (node (node (node (lf 756688309476966532) (lf 3342661) (lf 756688309476966532) (lf 756688309476966532)) (lf 95119098552483) (lf 1432179320012783646) (lf 6913024035)) (node (node (lf 29139004465157) (lf 3441009) (lf 29139004465157) (lf 29139004465157)) (lf 792726454291169416) (lf 12101532535098593280008) (lf 1925227)) (node (node (lf 88520954929289) (lf 13087604776) (lf 88520954929289) (lf 88520954929289)) (lf 16040583343) (lf 121510599237843) (lf 17114783975)) (node (node (lf 12819095707) (lf 126458065109076) (lf 12819095707) (lf 12819095707)) (lf 93696104730989123407855638) (lf 14967087323) (lf 3326223)))) (node (node (node (node (lf 1335431) (lf 3244321) (lf 1335431) (lf 1335431)) (lf 106113677893785) (lf 94905178124558541550600218) (lf 6241820749)) (node (node (lf 1433759) (lf 3375445) (lf 1433759) (lf 1433759)) (lf 8412526040113757855876) (lf 12953575613) (lf 1062977070778040516)) (node (node (lf 6641530511650192507012) (lf 3539325) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1053944579064422562) (lf 14832738501) (lf 7449927727)) (node (node (lf 120409073885339) (lf 16644472884) (lf 120409073885339) (lf 120409073885339)) (lf 864788446912512144) (lf 103367511432038939215151174) (lf 1144052309766652090))) (node (node (node (lf 13221601413) (lf 3522861) (lf 13221601413) (lf 13221601413)) (lf 11476967587) (lf 33539064504365) (lf 53332690034775)) (node (node (lf 11879587985) (lf 3318163) (lf 11879587985) (lf 11879587985)) (lf 127005338427555) (lf 5704884293) (lf 131407277777095)) (node (node (lf 118207768879251) (lf 2031751) (lf 118207768879251) (lf 118207768879251)) (lf 130304812916909) (lf 663629) (lf 974899)) (node (node (lf 121506572230805) (lf 1597632) (lf 121506572230805) (lf 121506572230805)) (lf 12282388627) (lf 48934106603545) (lf 17114800321))) (node (node (node (lf 2751537157) (lf 3522871) (lf 2751537157) (lf 2751537157)) (lf 29140078370853) (lf 103916399599773) (lf 12986944728738600452128)) (node (node (lf 7748434236364146507923) (lf 3539301) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 89464347790445215167578120) (lf 6912925767) (lf 860261)) (node (node (lf 18143619751945) (lf 13892812828) (lf 18143619751945) (lf 18143619751945)) (lf 4228243495) (lf 14295916691) (lf 1859763)) (node (node (lf 4228128799) (lf 2031811) (lf 4228128799) (lf 4228128799)) (lf 99517816152213) (lf 136903762026649) (lf 3482023))) (node (node (node (lf 24740957888517) (lf 3342663) (lf 24740957888517) (lf 24740957888517)) (lf 125905692565667) (lf 106115691405471) (lf 15369789603)) (node (node (lf 86321931657363) (lf 3539313) (lf 86321931657363) (lf 86321931657363)) (lf 1044931881915957384) (lf 1679555) (lf 15906726059)) (node (node (lf 7969714099905612644488) (lf 126455112319016) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3288719405) (lf 117112149942421) (lf 16577781943)) (node (node (lf 14966841503) (lf 16644751446) (lf 14966841503) (lf 14966841503)) (lf 105015642841239) (lf 14967070931) (lf 3277079)))) (node (node (node (node (lf 873787397950718084) (lf 3211559) (lf 873787397950718084) (lf 873787397950718084)) (lf 123708011454621) (lf 105015911211163) (lf 123709890978005)) (node (node (lf 2214731789) (lf 3490133) (lf 2214731789) (lf 2214731789)) (lf 30239724216359) (lf 12953559201) (lf 1062975421309026468)) (node (node (lf 1237015) (lf 11543830572) (lf 1237015) (lf 1237015)) (lf 11068262641749675245580) (lf 14832738445) (lf 1144045712696983758)) (node (node (lf 981871590655615122) (lf 13087719478) (lf 981871590655615122) (lf 981871590655615122)) (lf 3557187619) (lf 119311441748119) (lf 208915397312572))) (node (node (node (lf 7231862348606289805445) (lf 3244337) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12013854883) (lf 4094124077) (lf 123710025195735)) (node (node (lf 1543675923) (lf 3440993) (lf 1543675923) (lf 1543675923)) (lf 8486285992611741450374) (lf 6778560517) (lf 9076870068535266394278)) (node (node (lf 100615985488019) (lf 12886147096) (lf 100615985488019) (lf 100615985488019)) (lf 6936768500368374268044) (lf 6510223377) (lf 811091)) (node (node (lf 121508719763613) (lf 14362869846) (lf 121508719763613) (lf 121508719763613)) (lf 1482805) (lf 6510288981) (lf 17047486656))) (node (node (node (lf 2751668233) (lf 3326269) (lf 2751668233) (lf 2751668233)) (lf 55528894308389) (lf 103915996946589) (lf 123709890961617)) (node (node (lf 46730922074131) (lf 3506535) (lf 46730922074131) (lf 46730922074131)) (lf 97318121824421) (lf 5436399685) (lf 136904835916005)) (node (node (lf 84628054144109948558278664) (lf 125354795368476) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 11879702695) (lf 8043744303020015894674) (lf 7986798679)) (node (node (lf 4228112407) (lf 15034081376) (lf 4228112407) (lf 4228112407)) (lf 99517749035156) (lf 1117015867454570648) (lf 3227913))) (node (node (node (lf 95117487743109) (lf 3457353) (lf 95117487743109) (lf 95117487743109)) (lf 125905692598437) (lf 140200686117047) (lf 8634112179769926238370)) (node (node (lf 117108525670547) (lf 3228023) (lf 117108525670547) (lf 117108525670547)) (lf 10994736874783114616866) (lf 1925315) (lf 15772442795)) (node (node (lf 972865490711117960) (lf 12886310956) (lf 972865490711117960) (lf 972865490711117960)) (lf 3288702993) (lf 121510330671253) (lf 136905775456473)) (node (node (lf 53328528793625) (lf 16644833376) (lf 53328528793625) (lf 53328528793625)) (lf 1107989974220161174) (lf 9224371956933029675162) (lf 3473689)))) (node (node (node (node (lf 2483200005) (lf 3424553) (lf 2483200005) (lf 2483200005)) (lf 123708011454609) (lf 138001260044443) (lf 123709890928797)) (node (node (lf 5435957257) (lf 3424599) (lf 5435957257) (lf 5435957257)) (lf 56628540203047) (lf 581699) (lf 65428391780423)) (node (node (lf 47830836387863) (lf 1597575) (lf 47830836387863) (lf 47830836387863)) (lf 97318390292621) (lf 778319) (lf 202317522337840)) (node (node (lf 85837127663781805736280084) (lf 16644489270) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 3691405331) (lf 8191327264458147414166) (lf 17114816735))) (node (node (node (lf 581639) (lf 3473717) (lf 581639) (lf 581639)) (lf 8338730055520019054755) (lf 4094074909) (lf 140202699612319)) (node (node (lf 10134659219) (lf 3539297) (lf 10134659219) (lf 10134659219)) (lf 26940786663461) (lf 125908377247941) (lf 9076870067985174806694)) (node (node (lf 7895918115861830975622) (lf 126454038577176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8707709974640019669132) (lf 5839167571) (lf 2056439)) (node (node (lf 8117288054694580748428) (lf 2031808) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 31339638464533) (lf 123709622509781) (lf 3227907))) (node (node (node (lf 92919001325701) (lf 3326271) (lf 92919001325701) (lf 92919001325701)) (lf 55528357404677) (lf 864795044384964764) (lf 6913040483)) (node (node (lf 46731190542357) (lf 3309935) (lf 46731190542357) (lf 46731190542357)) (lf 128104984289447) (lf 12101460473105837752328) (lf 136355080093924)) (node (node (lf 84628054252200188107194376) (lf 94569274638376) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12819226795) (lf 12544200349672429731860) (lf 17114800375)) (node (node (lf 10805829783) (lf 2080975) (lf 10805829783) (lf 10805829783)) (lf 65425170178103) (lf 8255152219) (lf 3211535))) (node (node (node (lf 95118293049477) (lf 3244363) (lf 95118293049477) (lf 95118293049477)) (lf 99517413499013) (lf 105015911309471) (lf 13134550210374361710628)) (node (node (lf 117108525703317) (lf 3187075) (lf 117108525703317) (lf 117108525703317)) (lf 102815948431523) (lf 5436448837) (lf 130307497500845)) (node (node (lf 32437673615379) (lf 16644407340) (lf 32437673615379) (lf 32437673615379)) (lf 106114751783085) (lf 990909030104334484) (lf 1007723)) (node (node (lf 10625473221738958618640) (lf 17047519332) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 31339772813353) (lf 6241869909) (lf 3277083))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfdc1b18aa8979b0fcc16c83d697972ecc57b879497931e2c1474bc788662af25e2c3d70ea215f25e1c8b70ca52f0622983da977f00ac0314bbd8e6a1ce43cc8bbb919619f25dcc53f0b5a12cc2b08ab10cf52ede36484b5176a1a9c351829d0e16284a5dac6650cce284a5d9c6050abd2ec6399855e975f0e4c5904bad823a04645104bab84ae2ea61c983c6945710cc5154ba78c0a27e25b3c4b316cd2e961e38ba38e76157a5d0c117154718b42d34821954620825cfc79915ee157a5cec8c90cf52e6e12b89fe97331e4c5cbca630e4d2e561528a72972704843ad83e688df11bc0c3842097231b7434a4b8f899e1a9a5c6c38706fe0242419c37b106602225c5c8cb0cf52e260fc865295731e44465cab911951fd63fa88fd116e2e1e2de8b6e970b11441e94b4f8b7a2d3a3fdc8fd0fe91f4e3e987fa8fbf1f7c0444b83941a21ca5c0c83b02bd2dfe2e78a0496fb28741e44b7b82160f525bcc081067d1f3e3e7882096ef0ab41fa481f91fa207a5bac27b07a52dce14083d896e3037c5a74b6f8a66194a5b6c4cd0d69293e09c83f890ff21fc2764891949e22425b5c68316d3231c40e4b678cbe19ea5b2c1350b452d8e324815896c312cc367868296bf012416a4b3b818a2cea5aec5c90ef52d6e0748b598c0e2d562db8b5496af12cc5484b55896615925a9c13507ed2d3e0fc8b4e96a316ec5a7c05702bd2d3636c8690969703942b04b49881a0c6c2308b4786d6126a0b3c16705cd2d1615283f4968712fc34b48a784a20b52440c8a70f8b13b43e28880968302041a04b3f852e118c1f24b3d86ba08d41874b3b83ca06623fcc8bd0ff11f3641e883f0f9a1f3c48488cb16731e64398867c966f10bc1ca8a3a966b2c6413e82ed0d221a54288802b098d2cce36a853309c92cc609a83f892fb1d6414d83e492bf1b0433d86830cbe097412b897d0db6257a597c6d905d12cb633e87310f252cae363829b05992c9e3a9842b0a9a2c9a594c42308421e34593c1e5032d2c9614d86cd05a12c8e07283ca9137244444d428f875611ac2124287850e00241474b21887a0f0a58fc445150d2c763f188dd10b51fa636e827d05d903b600180ed0f7623fc3f44b1b897e15e258cc27d098a1a5258bc6370aa2167258ac13101212c4e12083c2949b29344284b119446240a587c6f30ea52c36081857c961724043de4b098a6e1c9a583c4250be61eaa582c39508660f24581ca2f0f252c0647e890895ff1bac38d836706c2108a57ec4e3013e137257dc98f04ae27f257cc36506b60bba57bc909112723f44494af587062b92579c7350f2911fe4028091030e11fc212480585f62012578c77107ed21f643e84ec95df112c212480588fa108a3e8c7d110092bb613d83d695d71dac1fb4ae9830e07c2573c483090a0242572c26705cd2b8e17f8428956711b45594ae186fa02420d6c423035a10aa56fc48107ed17963a6857a8bc317942f0864e95bb11e423d809095b70bbc11682f095b318143294a7b8d4e234653d88d095af11ac1fb4ad585520242568c5cf15a12b4e525856095a303fc0b94acf8eca1dea566ca4b07912b2e1d983b1002d2b26335868e958f09b41ec4ac58ed612241fb4ac3855a0bb2436c8dd10d92b063c4842a957f289c3534abd8f061e5255dc73f084920b618d882d0f252ae6475890a8547099c1be82a305d52ade15283ad07f12ad650e867e956711bc0484ab1919623ac44a4aa785522a9c2398aaf8e8a0fea556c8bd12192aae1ac8aa983c20242553c47307e52a961c082a905dd2a8e3e7883e900f1f4c403482d921623ac4164aa18702024254fc7270d062394463c907118d2a7613483d2953711c42124a99874e0f4a54bc54d0af52a563e688b6952710fc30681a2950b1d343378a850af92a4629f8560951f1da42d0482b905620f2546c0f9150520ae47e882a9517194c533ca6711212a261d480f107a92a1e1d283d29387270c00b49d5924627540484a8581e6005a541c54f019d232647e88c895030ea41ea4a7f8cde1a5253ec1e9032d29ee48888e294f3211448887f094ef1c3c3858a75811213b43ef890110f929ce1fa83f903d604fa538c74507ad29be3a685690d2929b630f857a917722f445d4a6b8ef21a342be4a698b9e1dea482c90514cf241c45a4a658a96168a531ca2911c929861d480f907a9213e3e9884e94bf0e8c1fb4a5d91a21a9252dc66b0db21ada52cc1e5018a04f252bc54b0b41212647e884894ab23f444f4a538a9a1d4a421c7d3108529462a5859c907720ec527c9070fe523c639e879511e229364888902949728b44204a498c221e52523c8f10e79291608583d894870e6c1f44a4180f60d023f3c86f0f9702243e587e6947f01ec0484a3d8c1a193251dc24f078528e621e8a3784ba0f0a51ac235057528ce12b83c294631e641e28a2f94222422516c7d1112d28ae1ca83c49453241c48245558aaa1d4a513c8c5144b24444684a2392222112037c1a3033e01bc0be817b1443000c04487bd12021f7a3e0c0030f7f1f043df4a1f8cfa287641f8a1b91d6232a50cc04906d60baa50bc3930789285648388909427000c27687bf11f221fa508c7cd1079283e3c18792941b241c41d48338fba23fc4194a0b84e60f4a20bc44f082e0cf2504c215040e024227bc4f7002d281e14f870f0d49) (ReplayFast.packedGroup 6 0xa9411f874107f20fd4098847d012201841c282e693a711ac22389cf09360dfc5c681311391273e1c1849a9397131401a8701068127261d583f307ee1cfc3b7842305fe0ada4e3c2ff185e00524e2c3b31842004a4e1c54f0af126be5068846932f1e342fb49798b3e16843b684d092cf19b43a9494d87561204560492b87660ec427a4805831e1e344024929872e0e643e0492785c20fd2492c92318520cf4289857e92471454288857e91ef1e3447b842492430eac240891f8f12108a48cc05d0165245e3c48a9a922b111c1bf83871221244e3a28aba92232acc0488187084123e62f6878d11f2241e1d8842892031d242be48ff8ea215fa47ec39307cd23ee1c983e491f31e3427a88f7076610a235cc6b90e821af247bc19509e923d6252857e91e726cc181800b13660bfc1818013117923ae3ac8bac91d3113c565447f889e11fa46ec783160916463ad8590802f249c00b48d5925e2352460c919118122f648e88bc915f248c4e148a3924a22ba446c92b1145222e489888c911324a4445487d92662222430c91510f91c6648b886089f7248427d44a7808e129a292c36717691356022871889a7149426944d18a4a135224fc51d093e134227dc91f09f5005600a84fa8017002c27d4013802613ea00bc9c7002d23564e780169183265c00b48bd935e005a457c9c5002d228e4e58016911b253400b488b9392005a444c9d3002d21f64b3801690c325e400b44f589ea005a253c4a7002d12a6254801689df13bc00b44a5894a005a255c4ab002d1f2643087c890bf218442f485790c2215a414c8611051200643088008fb721843ed44ed915e13b2044c8af0111000e45780028f8723743e1475d91f21d722a4c8f90a911fb647c87ec90d723e44354863920221f23dec9010f791f7647f87dc904b218c412482f90c620ba39ec8fd0e7921d647e88749013241c404422b920e08aa429c90710a5221e45e88a290f322f443c450791d6141a441c8eb11d121de47588d4906323ac43b435592220d523aec8f70eb9204647d875c8e7b23d439e480991e61cf2334c8c10cd1152644485488fcb22342a447e191161522283c8870a0d13b644184ec86ab20c41aa422b902208aa0eec80903b902263f280888fbb1f7404447c78fc20222001c7c700051f0e3e180028f931f240014bb58f4a1bac38d4bad895e2eda037c43500dd135e2d884d696bf0ef45af4acb89ea2b2a5b8c03b17592cd60058b3488ff0eac23f4b0789462ed257fc5b716e114a62948afe955b1e345834a8589562a122c8c5af0b21281e3ac8a06900b11ac556462b8ece18aa349c6d90d251c461d58804854300f4150454989421522334c4a30cd118d629087108c67147c31a44bd8a3e18ca02cc49d097900e601c805889a300fc2684129807604a2093c03b024d297e2408c40946b01045df453b8eca297a263c4a5098d0196020806480c701040314069808201a2291c5230a7504fe021813e8283010c0a0413d808604f238cc35d14690ae602282b8856f011415b46458a521c6215ac04505690aee02282ba8a4f149c32245578952155a264c4a50991132e25284ca8e2f14a438b471b8a521c6a33bc4ab0ced190e293864289a7129c26944d5894e1352033c04100cd29660218a5898872ec43ca45918a7e04842c84427884e0222585c00316161faa2d2c6110b4931063b587890f5530fe1cc839704aa1f0261ec2ab06d11ef63de8002987701741734c3980c22bd261bc29b05a12aae31687aa90a3244442840af815e2aaa61ac7390cf930ce09c83f68f77000c13187bb11fe204a523c911148d230e00186690f9221844614c3185fe108a617c78b084530b6180823e8f7f060400187bf0ff930ae3b8813b07ed2e8e5d183c49853145428b833c984f010c02289330ed60ff25afc0d107822d7c0bb4c258756113c6104c23875630863c583030845307e11c82370ea5307621f84331291202e405808889af192c26b858e83ff02240ff880b8fba23fc4054c1b84ee1a622d2c43f01d228c22cfc59f0e86169240ac90110292c761b883790fc7119c58e8088884f23743f14421884e1d2c2104c19872625f2565c5ed183206f403f8aca983317ac2f6842494bb244452e4c17878e305641082cc8d2709dc3358692982714fc2af4c1180561a52607c5290a4a1af256ac3f707ea04c456a4c0d85520fd2237c44908dd302e2f485e70b39302623a84730121301e02280470d7930161c98a3a95430e245504489890e12240484c0380c202ca600c53f136d2ab61d584490849225e44b8aad0f352ffe3ca87330ab92ff629f859297f700a40b64b018a661c9a315c2ab0e2a1ada313c62b09e2189a41ec83d16021e525fcc26705fe0cda5fbc2ff047d2fd61ca843307912fce2a2862f0b1d2fc647f87bb0005219647c886497df039407481fe97db0ab435b87a507e92fae08c815a8faf23e43eb4be98ece19cc3a94a95913621c244fca95113d2f9e2d185a50aa2191252bc5a90b6e16c44f589f10ec6295a5f2ca030eb226825f1c9f10eb626825f0c3c517bf292c2af4bdd8afe16042a585d697b71e0c306879497b303745ea4885910a13b25ebc3a508960f625b4c2570da20b52595c65f0d8e2cac5b4867c908b244442283e897ab057c5e9c83b07892f461c983e8979f14d42724aa987f2)) (q (ReplayFast.packedGroup 6 0x364609a8b650b3e1d443d383f69b1f1e446c6c9050c95362e44f858e9b13232c3cd4d87895a19ea6c2c45118f9360e299865097cf168c2ce81ed017e04f20f7c59f0b462f9c3a881ef1855360626786a89aff31fc6b5cd6b0d1d1f663ee87d900e535f62cd86ba9af7152c2bc4d79809213926bbc0fd07a935d639b86a29ae719c43a94d71820615f401581729adf03745a74c9984ae32626b6c73b0e5a204a6b5c035098d35a66b287249acf14cc36a872494670e4c5194d6591a21a8a53cc3e914f2056a60bc39305360ffc60b4d6395621572410c82118d135864678d5f904a31a2569c0e515a535764d587af1345356e5038b709ab3152c3a94d57874e2e526aac2e905da02b40314d5383f205626a8c50f0d31353e44388d6917320c445c4d4d84de0a0c27b4b1196220fa26a2c3d7178a0ea41d38d449a9728943534d498cd61aea6a3c7510af5351626284a48f2f1e5c53187229a871e0c4c94d418856108c22481969a7f1cf448447ef87d20f943e181d70fde049a69ec9a30872330421b894b19af335c4bb4d3b84f61a5269cc7630b82294269bc4b30da62d5455886829a6b19643134d3186ba34c2618c3b1186134ce1d9818b084934c611a830a9a5f09cc1d2844b07a532861d183f495af0eac56b4ad3880a095c65087390e6e2b4c1e34ca184ae3282696c61f01fe15ea695c29b12fa1aa4694c8771095349e2bc8d258af6348e01984c89a4324042878ac0962b30241fa83f705662c5268fc3a307f134762a285471425346e3b8813514c93466183823e9a2f0eb41d784a49657094c1ba8b2a873b0e741cf87bc9a2b1d342be494988a6252266ec5330b76015c66e84b30e6219ec64b84e69a27298c38f4d118ff622da687c3a308ae0f5463e826d199528ee51d824f107e1f3c5924d0d9926342e50d890b0f2534263c98d0794c61c72682c2570f26340e51783c28bf716dc2b285fb095e29d267bc5b70c0a1e5448488c9112633da667c0df0c22333c5244cb5886632d4680ca2f178d33fe22983d499fb1d8435d86b519f70d9415a4cf99122056a67bc4b30da633d633d87370ab92ede36b8bb699e70dd45cc4bb78ec219ac35d86b50e2a0ad4004822d18fe2edc34a471987aa0f6c1d483a705020a1438c4cf1928e041c4604a918b5e2a42677c5b90c0a333c3c84ced87460f5a675c8311129335e22b8cd699d3100c4ca4ce79492241466f4ce587520e9c46a4ce38b5e304a670c5b90a6e07f456c4cdf8b7614cc0fc8ad894ef1c9c38f85370a6229da66ec5b90da2015c2598cdb8c0a14cc3c884e719b321d44844cd7874631f41ea803104da321265ac4051969335644988c90d0619ec120873707b603442b04cd38b722eca668c46508c61f1a667c90911261592520c387148133363308c928c9b07340ec864c9997041c07a88ae99930d441a482cc94931e0c21c8a48967f0e6c59f4cc78736047465d4bf18e6e1a9a132cbf104c9331643f86630f812e161408b84998709143de4cc18866261265fc5410ab922060fb811d02b91856440861495d711dc57541d383a610324aac95501ea041c00b4cb387522302453c4a1093a1572121c6631965012e12187c10096229a121c24305260b32409c3e518960f9a132c81304c932f63378696997711941f34cb991b218d265bc76b074611dc1fa4cb5872a316a659c2470cf932c60fd86528e1b1ef43e087df0e1a21fa585c3a307a9146e28d85210e49202e25484ab0ea504a658581288403202c1004caf8942128c5234cad8346159403584ad006d32ae0838ca984fe0f6a63ac1f90c0e14cc63a4ca788c2126a652c6d51601328e330867c8bf715042fd855e8a5714ac28c438f811e022c1c74ca18cfe233c4668843145a0f1c39d8b4a98c326cc6304c9f8ebe1d944d04c9d849e31a2643cc870b45326e38486b49933197c363867c992f231c4394c958b8a26e43038b550966225450d867e9927094c33e4c9187460b54169824105220f5c1fc8c8f81a2045c0ad4c8d8dd61912645c3f507f207ac644c0bf027d321e09d85270b3931d663a8724990b03d445e4c838b72037c303855e99030dd44bb4c7f8cd61b5c3484c7d87460f4a63dc6b50d760d9438d4c7981b603ac5094a9f86ea14cc54f4c77896619fa301c5fb0c06221263ac8ed18e722ec3294c7191061c9a5b1c1210a7e16e441c884111361fe45168b6298df21d44734c6d8cbe1a9a635c29105a12d460728403078e20fc3e78057164a039420183c7108220fc3fc88790f9e100c2dc8c6b00ae1b545a882d1166607dc14b851c96c716445b1855e989b002c62649af935e0f1a635c05103fa057a634c0570daa0b52633c04b05a101b61b9806d063531962a1855e98c72e0c2734c61802a004c00588bc98bf209443d4c5d820e03d446a4c5b81ca0f1262cc3a718af09b41e94c5590621fda5e1c3a901ea0f52413c6e90006209c17b4aff83f2181c2dc8bc315fd314e2668c5180ae2cca627c0570b7a2cca625c2971895313600a801311a9312e1498b70989312d42b24bc38a661fec5e14c4786ea1c9a622c7271883207c47347e78526090c168451d8a3a1f9c24f4c218dae19ac5dfc6950d222ede28884c6976b022c1c54bad84a60b52582c1e5018a0502565c44f00f60cda560c7490af52aee38986710df52a6e1d582ff04ce) (ReplayFast.packedGroup 6 0x12246ae8d3d180e1e0c1208e9113761a1c2bf85f90f262374486815118e53a466858e4c9d1b1d7c3bd87ad0f5e39146be85d5137214cc74683af0a9e0fd43d087529d1b24747228a73075a0eac45e8d5d1a7a2cd43c189bb1b2e0dac70cc2e900520bba70bc75f055a303e35c86bb0e2a303a6bec7af130a1d7c3bd87ad137217044da8e8d137a0ab470b87a50e2a0fcc70c8d7c9d1b1d7c3bd85a90f5e181429980e51d1e22d4325862d0b0626c448d869b0d923a340fb81fd0b2e357469e8783173e150431988ad173234241a484268b2f1e2424083ab14be0fd41fb82a90b2e191437887529d1f18147454e8d8c0a14cc56c88b51d1728545148e0e972b0eb45ca4e89870a0174743c27505e12d161d68b449d0b2fc42c94d4b9a9621c2741ce7f1d0339044e04e7f8f5a1ebc4dc4e7d855a0fe273dc2490f8138de0628e3689170ab435b83f507f207ac2454bc9875611ac22483f707ea0aa41528e6307060e24048891103ca2f241854e7994c61e4257bc27d05e10eee30283bb077e1e6c57b8bb29cef0f6c1eb842d074a1e543c18d5c9cd309a413c887c953b0e9c54e4d0f820e39a24bdcd0f12f539d605f8e150a7539ce22683d49ce3037c30888970abd39be06f8e6d8c222e7a735c88901ea255a734c27907b5399e4a38bc307a60f541348cf09ccb393446688c9145a24247074e638892027c24d4e6197ea10cc7114e5f848222544498a1b121239344ff8277130210f43cd4e43875a390a72ece230791396e3d789849cb3264420089a09caf327c20089909cab126c1b4809e9ca715ec2bc80f9094939461af830a9c9f0ea422083d501ea252a642ce4504d209e422683a5190a0f521dec605119a2324516890917660ef43cd4e4d8cbe1b0c33e4e4b8f06368a71dc3af181238ea724c237075222f2723c45707b5391671e89949c870ebc45e4e3b9c760242720c7b313f138fe32f86c30d4938f64c28401126d38ee09b83f69c73128424e85629c6f079409f4e3581c201340af4e33875a0ac41fc4e3180ca05d2717c0ff1be138b60b8802702e938ae35884d09c53259420289369c4f2594712c3ff1329388e4208a11145a24246214e218c22338a70fc3ad094d2b4e2dd86d315a5387600380110515301e17480ad05d92be615686db15f2301c1fa83f30e9e010c26986ba980f1b6c60382ad06ce303c35d8e1b808e134a607c2ad1c31301e15686db0d7a301c2694b0f875e0fd41b387a507f2032470c8b0f0e352be61568af9149f0ebc5274af98db61dec70b82ad181e0bb41778af9055a386435d859b07f20fcc1d683ab0922129c245827501160e3270cc74f0ce20fd43d2871a9c2f0ab436d86bd0d6e166c3a783f898eb19ac13e826b094e1aea607c6db0ef617142e485c10b520ab460780411c2e166c1fc83f30e9e0eb435b84a70e122cd4014805d05d230241b589b9129626ec49b89b50d9e31d270bc041055a1b6c60786bd0d761d1c3a7867307f20fd440581eb06ce01740484e158902116a577c3a515dd384e5068a2915e60f0a6b1c7370966358c5b04aaf8ec21b6c3bd43f3955e0fca708c0570b7a057a1b1c35f06c608fa54cc271153124fe4be8b93127d0ed600a8013001613ec1da880a9bc7378c1f44e0f97621e42522c4571489383612b839901aa0f1a705c5610e6e19ea662c46111f919863308cc487f70e241c08c09012204c41fd4e09826a1dc46e2c5c314c918063008dc49c0f1cd43c94e058c5e135a58ac76f1629380e0bb81df02e538061a483450d4937fe06c83c49bfb09343e04dfb84ae1a0a04fc213040a024204ec09d013e1c9a6fcc01d00b137de6ae89a897ff28a450a8bfe9beb17043bd4df385220bb26f8c54b0b8215ea6f7c6050b722e8a6f6c0e101aa1ef26f5c7630b821dec3d786db09a2376a3fbca1b0fed37a645484bc9bcf07f41bc815d0e4e220c3fb4297852e0a4c5104de59a2205726f1c2c102b504f60f6813c9b630f146d887949bc3090434a4d29944628941f486a7022e13342d148a58eb204842da84cf1142164c39d873707d234a435348a18eb22294450884f10ee0fa439c86a69adb100c6b64ddf87d2377639d85929bb7152c2e087631a7229945f381ed0af6179c2934dd98eb204842678bfc9baf035c07187bc98df1c9c63784e69bab034c3e04dd38cf6325c26e4dbb8f022fcc6dd87949ba3286c6ca4dcf8dba1dea6e6c89312121e426e5c20f01fe05c26e4c7430af9371e2fe8dc58f021e526e1ca150ab937062998d089b7f1d8436b877a952b2a542ca4dbd809205da6ddca291139362e6c5864a9b7318c43178a749b6f21dc44a4db58c1a2e5a6d9c375172d36c606885f90af536be3ef87c70f7a24a406a83c4986b095c5b4881d141a231c61a83c2972f2e5c3cd4dad8cf62f7e3988790974703945ef890f1212210c4498ba297bf0394579879518b61ccc5ef4ad389662b4a6d5c6d104ae0b3267fc3a319fd36a62b48d170ea5369e365870f0e4936963bf8792987f0f2c61f83c49b4714fc5e5c6051795368629f80e51765367e48287949b3b009c01882ec9b371b7413b82e8861f09d403f8341066e1bbc1874d9983f228f235ec6db0d79122e3d28367091533ae67584e699b712cc3678cef02a6336a6cbc6cf173136563618b669ad31b24267870f1ad1364e36484cf09c9))) (q (q (ReplayFast.packedGroup 6 0x33ac2ae42cf904a0b3a744c7510b3939de12e8e4c9a471d946fa854b0b821b7436d84d11a72321c27885e71be2348c2bc4e75931e10044cf4e71880210144b14e6f92da26341ff899c865f0cbc375870496b300240138d9d00660bc434a83570cd60aea545c1f90c0e2a2c06f8b589cd7005c4e04e4f8ce60a9c35b4df58ec637d2636c6c518d92e560088b949c2f154c09c85a69c2b227c2ca4b8f8d8a197c5c74d87896212dc5094d658cbe1b142598dd9192a19fa6b1c3f903d60fd26abc033098d255e4ab81071cd533d629f8e6e99b712cc2998ceb16a9326e01582e6992b221c4664c8584ba31ce5be8e4c96cf14cc4eb4a7f8f32242444988c919e927d621e825d0791255636784b31126232470583bf16c1249e6b2871c8a77133c3ab8533172e1e6c4818909121a289443a88bb0d46380427286530c961c2c04d8db8877b18146c48b66802f1ebc00b8936871b153c064875107ad032613482790951005e3d687af0ebe032436087790dba1b6c00b89b31c8a26e44dd89bd0b7a197c1c68533077a26d429d800712aa0424639892712b21d442a589f5136d249e084875f085a34f421e878909020eac490842512ee249c0c7847f04ea01ec53f88f298e7005c72d4a7f898200da4faca730eae133c14886a71d2e235c0a688791b2525662be857b095a17e46c4867a8a77005c3d787ad1372032436e89bb0db626f41de89b50a6616f43bc853b0a9e223407b8955930a252c21f89d6911b15f42bd850f099114ee3d7801701921b6c1c684d10f5a26e44de86dd137639143af88bd075a0a945a28a730f4e34e41de89b4871b0034002800f1179005e064875f071a0e8c00b845b808601141fc401794fe1b6c36e87790d8213446768c7d085a0e8c3d687af0ebe14ec44689bb12b2116c70a80170f122d14399880b021a2be44aa89e30b7639c24acc7af19da31f421689bb111a0e8c3af844d0216041c6ae88bd0f060a945a28d570f2611843d389031212167442888c90e9a08fc179840b0e7219ec25989b48a7710b43d6875f1a5e115c6ae8783002e27cc4ab8ce713ca03e4086853b1111005e3d6801713ea25645dcc5330b7a275a00bc793121223243d687af0ebe2d9c00b8af98a6616f457c401793c603e4086853b002d22366768c7d0f5e223473a4a7f87461b6c36e87af0ebe090416d826904f20fe41fa8481117a357405f83d5085a165e3c185968a772d146ab87a714a10e3606486db0dba1de436087ad0f5e1d7c1c689b9123a26ec4de85330b7a134432f853b085a275c4a5844d1aba1e0c66d8793136a242408588c91b0e2f1229dc3db153a0f4c068875107522f9c45e89b7021a2ee44da40c98f5a1ebc3af8c73019214ec4dc8a7f085a2a741e983a9074a22f46ae8d0f0872252a53fc533123a1dec2d48a7f07ae1d3c1d483a7074a22f46ae8783190a26d42e08b1909a626dc4dd86cf1d26342464d89bc990b0f5c1d28d5d0f061d3c299860519b639dc4dd8909121a1a5444988bb095a2b640a8856494ff14cc2d480d1190a26d474788b519be252c4468107117a2a742268d5d0f06336c67789bb095a29fa642c5a902162be64eb894a911b0ea407a83d68a770904134827904f609cc1c6877b0b5226e448e88bd137625dc29986cf0a7622344eb894b089a35743c18cdb1a121e4c4da87091212170446484d30cfa197435a49d783f21834329894f920a1e6a446c6cf075226e42d483d517862984068894b0baa26d43068d6319290e36139827b04f209a44dc88bd137a26ec4bb838d0a7710b4727438d8482393446489091d221e6c3c1860d1aba32144a540c98ebe1dec3d783a3071a0904134827904f614ec1fc8043117a3a6c09c80c907aa134c2168e17111914ee13c82690f5a1ebc3af8045055a134445e894f0baa04e42a9853b0f4e169a4a7c7af04d209e445e85c114c2153c21682ad04f609a412087af111b165c1d1875f0efa1e0c3a98d5d0cee120437b853b0f4338dc4a6459793763a444de438d8ebe0e8c4ea877b0b521ebc1e983d7085a3a6c1c685970b8204342ba894f05220114152880b0956223445187a10d2a133c364853b1112045c74b494f94e60104176438d87460f4c1568af908ae0e322cbc75f0ef61eb42ea83a307ae3a6c1e989d50f5e165c4a78457020e0e3415288bc871b0ba4603838c93ab0aa424383f4929f1d7c3bd87ad0baa0e8c1eb8e9b07a604446ce82a9129d165e3af84810b2e166429d494f800a1eb43d78d5d08b63a244eb813b13aa253c04849d787461eb429d8ac5091227544a7c9d719ce253a74dc7ad0ebe003407c80c3017e03d42ea853b15f21e9c26885a69d1b19fc0688d7d84820f5a1dec5b90d86336c5b38733077a2612639c7af0f5a26e4722875f0ef616a448e85331afa134c4db85d51c2e26f43ab86c9099e31cc14882a51d1a1e2424083ab07ee045c71b8425085a3a5c4dd8d4f1d361a9c32e8b190ea6153c45e4e9b91a63a6651487929a9f1d5c39887330d4e353c2c94e978eae197c35388d311ae28a44438e958f261ccc2c94e8d930a357469e87831d1a3a4e3648b990f260dac48482f110ea01246c94e8d8f0609043c988dd1212054c43a8d9298e71ebc722891d1afa134c70b89bd0ebe1dec3d685d5137214cc4c285a913663a343a6874f14e60fe41fa80bf0902) (ReplayFast.packedGroup 6 0x42c07b89911cb221f41c983c7045e20e40d68a23198929b65f8875f012a1a0463989430ec2280c4ff86c50ec627c464f87650e8a1d04763810b01ee264472c887d07262294148823f05fe260412e843d14d92fc664f875f0ec627c404a868118e6250c3b08a0313fe1b143b289ab17e23b1c0858e59114a0a443b98d549d8f1d7c04a868118e6250c3b08a0313fe1b143b189f1193e1d943a1888d14e21ddc72c8ec697e31d7c04a86810e862fc443e80f717a53b0e6878e9588a627025f8c2410ebe09a41338bf1130131ce3a185cf01fe22325f8c75f132210bc34089ff193e0e6c3b08a030e8629b45e9c775111929b64c880d118e51cfe41f8a1b1ced06b639f874503591a0634080950ebe2f4c120827b04ee26043af8991087a1d84501876313e2133c3a18e951286173c2be857b14da12b45f84e958ebe264421e8c9f07261d84501876313e2133c3b28755024239642da8b211072284474a4bd38d0202543af8ec313021d0436e8695095a1d7c3b08a030ec627c426787430e8a0f5c4c8843d17a6250c2e7857b14da2fc62fc8bf113f12f4e3b2875f1cb23b22340c0950ebe1d9408580ff01ee250c43e8e5904d63b2204acc9f0ebe1a044c8839312ba3b8476789f90ec627c43b280951286396406e8bd31141025604a875f12ba3b8476789f90ec627c43b08a030e86173c2be857b095a17e42678bf18b622fc26a9ca290f35228672c8876812b327c3af868113220e4c4ae8ee11d9e27e4068809507922844484860d0f3502563af86811322090404a895d1dc23b3c4fc876313e21d8450187411142260412e89ff0dba1a5425684cf0b6218345f8c09919b21e6a450c75f1382090404a88a117e2352c4ff4bf18ebe1d8450186c91d9e27e4299876313e216c42678095070609043aa865f0d4e235c43c84e500921dcc17848a187060a443b982e890ef04842d98d528fa3133c2d880998a661b2426e40958ebe327c3b08a030ec627c4340899112e60ffc14d839312ba3b3c4fc89dd12621d54306809510ee20e441f8a1114461f3c48488fb07d204943e8824f01320a6c1b686cd05991f4664f875f0d0226444b983ff0ec2280c14d875510ee20e451188fb08c20e4c1f4809512ba3b3c4fc89c10c1a1d8c4f887f7130222843e88b3f135522863af873f0e8a111c21182ff1dae21f243bc75f12ba3b3c4fc8ee10d0226444b989c1193e1d84501876313e20ffc3fb829b07261d541e280d101ba250c26785b10d9a211408b817102e60864032484587d22284425859310ee2fc23e8c3ff0726277449888391422288c48488fb07d2049404ccbc70fc502563af895d1d9e27e47708681132225cc3068c9f0ec2280c1ff829b03f62114420883f0fa21f3c77180d10346026404a86cb05a53b8e3af8681132225cc64f876313e20ffc3aa83930ec2280c14d88451072288c1f481211286045c04987f700ca05ca422c0930ebe257476789f91dc21a044c88973193e1d84501876313e20ffc3fb829b07261d543a183c501a203742be8943095a019426785b10d9a05cc57e8117108a21c25b3c3c50786039c66147f78b9e3b444a146818ebe1d8c4f88ecf13f216c43a1875f0ec627c44ae8ecf13f23b843fb8ee313023b943a283d716ce250c2e7857d095a18343b08a030d0225cc4e086cd092e0dd42998177009231ba340c7430b9e15f425682410ebe1d84501827b13fe197c6c486809dcb04144a18b678b662d9a771c75f08a227023fbc75f1d9e27e44ae876313e21d845018c9f0e8a29841ea83d310fa0344082824104e209a44a189ff12e604842d981f90806197c36381590fee19f2770c75f085a10fc4c88ed9085a1d7c3a283d304da11044c04e959136242474a4ed185363b4276fca2f0f353b760458061028205d276dc6170c3a005276cca6110f93b5e3af876313e2327c08b8121128603cc76ac17102e63b4e05580649da31b344524ecf8ebe3b363d989c09d971d0c07b8a6c9d93050c36e874116321d7c3b189f10ec2280c64f86c91d8f22941488d549d8b1b244524ec38ebe352c4e04e9393be0054009887c9a5b1d0c6964d4b8e821b7413b86950ebe1d8c4f8876114061d943aa874507062e146cd8991052213547498d4b1c813a4e3af893313be1cfc3a2842d086610fc19b8d5d12ba01ec55984229a971b741788049095a14cc36484cf0b623a4c27087311a95343e5e18a9d1a1e21f2760c9e90a9627ba728c077000e00d40148323063a0c9c21280b30a3206ac0cb4d41885607946a04d1b8b5216f42d885b7128227bc68d89e891ef06541d98011000e13e447b8e5108513afe36484cf1ae9028e05180a10e4526a62198ebf08d626a26bac89b144a35d42c94ebf885a10f424d838312fd3a7e3068e9e9d7b10b43cd4ebb81ee256a75cc3af11a93ade156876f1a913ad6497805d09a2385c46a4c3b871230ea759c10911a93ac612e897e9d5f12cc2b04ead88d60eac1fa4eab84ea30ea754c6470f693a9e3b88e369d4b3864174826711a9352636c8d489d4710144c74ea18ea20fc42d34e9d954a0aa41c08e9d00520ba274fcd9f0ca536a635d86b90e9e2c3c539c45b14e535fe33586b518f613cc3758d7e89a719ac2ea84d30d6a31ec37986eb0d1e13146d44e9d811a018c5524e9b981230ac0484e8f87560aa423e83f499d7)) (q (ReplayFast.packedGroup 6 0x289450a8bf30d5223ac38586030ab91dde29986cb0eaa2ccc02a82c70f8e1c3c39088d10d511dce3aa8c9f0ebe1d84501876313e202544f585ad035a0d5c4b9829b059e26441c984cf108a045c4a1877702e205d401387730fd11dde10e89c0842316b4365829b0726133c4228123024a045c4ee893113a21ddc4fc895f04220f1a4afc6cb053620e441f8a23144a1f3c4be86a7059a0b4458e866706f2013c3e08cd08eef16b4365829b0726133c4228123022e14cc44b804902e603443bb83c6912f2c9462f84e48fef257410789c08eef20e4420889b144a21e45f988eb01310d5e3af877713fe02544a1877306ae09dc4c0827d04d621f405a82410ec627c44f587611406133c1678991035a277449889d1193e10f45d788391422289448487f711d6177e3cd85df0f251fde04a875f12861dcc3bb89ff06ae09041678991035a327c13b8981175e2104516876313e227ac2d6853f1d9e2e9c2ae43578ec21d941ab87e88eef1d7c3b189f1012a27ac3b08a030eee3a02108c0d101d205c4108895c8eef12cc2d6853f0c0a15746e88894859f1dcc16745618cbe14fc26785ad09661a9c6db8560859f1d7c4a18745059e0f5c1e980d101fa25743bb842d0ebe1d8c4f8809513d614fc3a08695095a184444b8562859f1d7c16787778eee27fa167c75f0eea09ec16789728fe316b4267853f0cbe1b14259867f118a233444d8879145a164c2718561022e012406881728fd31d045df41ad8eea06b21abc00900be1fa4178835705751a063c18e6c835b1d7c4a18c9f035a25cc1ff8991059f1d7c4e087611406327c14d8943012a27ac3a2877713fe2e144c087b30d960dd44fc86050d020904138828510fa2a24078842d092e1e6c0bb890f00920b3a3bbc75f012a27ac4e0876313e21d8450187450f6627e42d586050d0209047268e65119203444848ebd07a91a063af809513d61d8c4f885ab0e8a0f5c1e98b1f01a210b472589aa897b04041f0c27907ad06b63af81ad132202544f58741097a0f8425684b31a7627fa1f0c4bd0ebe1d8c4f8809513d616b429f87611406327c3aa87450e821a041eb80d10202158444783e1177e27fa340c24104f627fc32f86c507c2231433f44bd8ebe1d8c4f8809513d616b429f87611406327c3aa87450d821b744ff865f09660f8444788c51d1a15820d6c75f0ec627c404a89eb0a7e1d845018c9f0eaa27042d686c9035a1b744ff865f096612f20d6c75f0ec2280c364876313e202544f585ad099e14fc4ee893113a21d543a087b3035a27e425684b3096a12bc299860513fe362c34a8d4b0c5e397c4c08bb3087a036c583853a897b0f8444788c50ac20efc33f43e1899e226c512859307c231b20d6c7b313f202643028dc310e502563af809517a606b44b984bd1cae250c2e787f6897b1d7c0d6897317a62644568868113fe025400c876313e21d8450189dd1262274464f8755097a16a43bb85cf0b96250c4fc84cf0d8a22940908291053e0a7417680491142257c3f8815b11020354510495f9446226c47e85950b26076c63948a18a6a07f42728c5502b912f63af81ad12e61a044ff8bd31322025400c876313e21d845018c9f0eca1d543fb89430242257c068810912ba3314511889b11fa04844ee893113a2133c36285b5114a0a7c14e85950b26076c2a285470f7a22a43ef84bd0a6a014c4508c5509c933164c88393107210fc1e2495f8ebe02540d689730fee250c3a1857d095a00ac4af4c738a8e28824afc75f0ec2280c64f876313e21a044ff86c5114a0a7414885b5024206b44b98bd313222b4404a801913ba24c44e8875505da0b9c639895f07062702639c4cf118a233444d8ebf10f2164c38584dd0a5e34723fbc0070ec61d943a1810300be35c40a0ce03028106b63af868113fe2f4c4c887611406197c04a876313e2327c3aa874305361b1c1ff82570fee06b44a181030afa12b433f88c5099e289463641ad8ebe327c3b08a030ec627c45e981ad13212f4e56880950e8a04341eb4ad18e86025401a80310eea15f2340c0950ebe1d8c4f887611406327c3a184c50d0209f4142803112e626442be83ff0fed1a0604a84c50ebe1d8c4f887611406327c3a187410d2a1b743bb89730afa04340818991128606b61ff8ed0812b1d7c3b189f10ec2280c64f8755012a06b44b9829b0d0226441c983ff0fee133c76886cd128603fc69689f90b62211408b8ad11da605c2340c681012a1d1408583d68d031d7c3b08a03193e06b44b9876313e21a045e94bf1860610a2340c75f0ec2280c0d6897317e227fc363865f0d02090464f829b012a066c2ac87550e86050c2e780ff0afa12b433f88c5119e288c4218825198a26441ff8c7305a133161368457178621f2639c9ff12e624c44e8899105160e4c5d5822307d202dc00d80ec97e31a043af87611406327c0d68973053602543b189f10eaa09bc140887d13220e4c1ff87f71d9627e426786cd0b623b5c42246818ebe06b44b9876313e21d845018c9f0d022f4e4a18a6d88063b42340c75f13021d845018c9f035a25cc14d80950ec627c43aa85cf1a5a27e426786cd0b621a044c8839307fe10f44228a3b022e012456846818ebe025407f87451d2a0f520d6c7430d022f4c536824117e2327c3af876313e202543408c73128604843b2875501a2) (q (ReplayFast.packedGroup 6 0x2b2c0408063002a0a8c4838dc383ce02426dbc2ff089e36dc6dcc92108d61eda6dbc7751bea386c004806705fe003c6db87b715ce2b2c11682330d7625944db89bd132a29b449b4db7889e124c559807b01660cf428685228eeb1d0c3ba86d2948b09b45224b798dfe00525b5c35916d525be4b786d10d9627ea4b7c96d0d8625ba427c393109e25f25b5c915091928fe2bc81af0af91b4e17f800f00122b8c22783b10da62dac137866f06c62de425f80150dfa241c19f81e7147d2de6337826f0af21a5c31186fd00292dae36982ff001e0024571844f111a2dac2bc8623035e241c00a4b6b85fe113c1d8800f00121324288850f0a262de419e8233015e0d6448a81c30836079c3a987650ebe1232369c2ff001e0024571844f1862271c2108d210c4602040c380ff021615e42568511097e2de419e824104ce0dac5c68937130a26ec4b28e290da62dac63442af845a08d41578acb1221369e2e48e1a9b471ca43c94da19382361e3d689b89aff01545e74d6d9a32056c6f687de9ad328345148af30789352e7228d43874a0f52678c0e712512b8e227818f0f1a24ac571499381ca157a4bac0d718c90e2e0cd838b133229840858d4b07aa0e94659899304fe0a1401a827912ea267447f89630da2187c4cd8d43086e23062998cf28717066c5e18d4b07160f54733810719e2258c4608a991ad235b248fc471123d35a66b4899c9aeb11b42104d6d93361ecc4cf438b83362f0c6a583a5079e32cc13f802d04f235b44cd8217038e06f430c8199011e022c0f3838b093535b60cd8bc31a9632cc13c8963050a267413f8d6992ea35962598a9e9a970f6c1e983a719e134ee3028cb49a5b131447f4307860e241a695c6050ac920b6129882c9a3b09c41ec4cb3874e32ca68cc1fd00a20572687c4b314fd241e3c58906907b1e0c41e8bf4918303d413688c099bb0bec19b4cdb8f1a063c2124c2f8dde30ba665c21300ea071a662c6090f35327e02b815c8f1f202c27b84f50f1d321e12a82450f812fde1d8867304ce2fda5d6c6d31759320e2278424909f213c4674c758c0e03a429f85ab17c1265e0c7899698e701840b6453b8d9214ea62ac6c31d2d29de0288a76989b1d846bf4c358da230d251dc3ff14752a7e1298a9e939713044e548a180a622825d5c5b717552a6e3678cdc9467003c54d48f787fe28ca43bc00d11ed1c1e33a88768e071c0c27987068bf738e42fd4a778a6e379a28dc51b14ed1c362018de28097100c02545218a421c32409c40310252d461c98b50908b1d6c4224bed8ee23ad25edc5451c0928ee1c98a3a953f1b5454f49cb805e272a3f8c7570fe122862de88a097a712746c34bab8d9e336a587c76f161d0ef636283bc8a3f147c6dc4297807a0a5a250c4a11ad92e9e3ab8d6897371dac5f64b958eb234aa5b2c7571ae92a2e2dd8a8a96c7003471d4b2b8b56368a187c009061d2b463b88c869223112448849c78762271a554c45b15512aee2028e0c94e31b6463a4a4f801e2e52520c43917b528861b88da693ab16e46d049af87fe2eaa47bc78d11ed257e1c28eaa91d71d1475048d18ed6275244bc1431cd522463b88b648d7b1d8435e4877876234623fbc4551481147601f851c8fd31dc452747778ee2385a3b9cea312e11a060858cca8c071e1455d44d193b631321abc0451c55011e02384d0859f113c0e381c100fe062c43e421193be002c74941ad846a0ada04ac75f012a27ac0d6821101ca180c4c842118ebe0d5c4b989c1042202544f5876313e206b42d7853f0ec2280c64f87450d02395c6b282cf16ea27fa340c75f13820d5c4b98211012a27ac3b189f1035a327c3b9868113211dce1c983c716c63902340c53f0b2225743d989f910ee2244641459188a6343a1abc75f1382084404a89eb0ec627c40d685af193e048429f876114061d543a2829b08060d5c4c88603059e0f4c1ea80310b2225745e1887d04e209b44ff8b2b130116463aa8c9f0ebe24c44ee876313e202544f581ad04221d84501829b0d96164429f89c1190639022c8c4030242223c44c8a23113620941f483eb0b220b341cd81db16390b3e2168453088a0b3a301c75f138206b404a89eb0e8a034406f83d508a625721abc39301ca26bc1f442118ebe27043af876313e206b404a89eb0b5e08444c882410e8a0f4c53880d1085a14fc58f8453059f26ac340895c842306b43af809513d61d8c4f887611406327c20083571da225cc10886dd059d0d5e0d6875f012a27ac64f82410ec627c43b08a030e8208442568695059f12cc4ff42118b5e14fc5a5888f113637620d6c75f0ec2280c1ab89730d96327c14d809513d60b3c4c88393035a250c3b189f113ba24c44e88755042216a42e889f9099e14cc4228117024a048c301895f112e0f1c02480d101d21fdc0b64603993e1d7c3b189f10eaa1d8450185a906ae25cc36581ad05360b3c4c883931286133c4228123024a17444fc809513d6277449889d1048a09543e087c90c0508463af835712e60b3c4c881ad128602544f5876313e21d845018c9f0eaa08445cd875f06ae25cc16789910eaa327c3b08a030ec627c404a89eb128606b41088255126227442d686cb05360e4c2678845024609143e087c9048204944ee86030ee627e2301c5ad099e1b2c14d853f0eaa1ddc43888731136) (ReplayFast.packedGroup 6 0x306449d483b85fe113c199800f122a0cdc1168e548a530d8c227800f05fe0ccc294883b120e02bc4b58267109e0cfc0c38c9e92d714a44b2490797f2259241dc529089e0bfc1998421030e20ea294c44f0762315c227800f00122b8c17f8333083614a42308a45186114a66db85289077213c4b24363889e0ccc17f800f00122b8c00a8907030e213c1d8836312ca247c4b9436387620d8c136844f07a50d8e227833305fe003c0048ae3002a241c0c3884f12d6106c41d836292d7113c007800915c60bfc199841b12de1b4415789ba9077113c1208337122a26ec12b898486c7113c007800915c6271c23082ff0666106c41d8985065a26f44e089211b6e0d8a41dc00f00122b8c227833305fe271c23082a308360ec448f82af08d620ec4d083ff132120ee4ff883b1c9a24ee34184b313cd20ee4c888c514061b4e5118c19134112ee368825909761a0a1f5c3eb0e5e0f8a196c2af089e003c0048ae305fe0ccc20d86d3065a095c4dd47b5907e284450d890916590cb636982af089e003c0048ae305fe0ccc20d89bb0f6a0dac19b832d137d1ed6227800f00122b8c17f833308360abc4dd86d30d160a8c4da8a331c4e19cc1d889bf065a08fc1488dab103a231c5b0432d845a0abc3b0832c8da70abc51989648d17113c17f82af0d15149615883f488df0ffc4cf42af87620bfc157844f123e1ecc50242af9076113c007800915c60bfc48a8a3306660cdc13682a308360ec448f80111276071c068811313a60abc39889ff132225cc4d086d1135e28743ba42af9076003c151800900220bfc2278333122a0cdc1368ae31276071c08989d30762247c519846f0a4e106c120833d055e19cc3da850d09362acc29286d301651ed641d800f0546002400882ff089e0ccc48a833704da2b8c49d81c70226274c1d8891f146611bc2938241067a0abc339841b002a271c3758ab30da6148c05946d381a201240b187b50ec21adc35f86c1099a1b4c4b6896912d618145d546d38da6261c52b46d393e6262c4f1899b0da62d8252bc87314ae2cca570c8e516012a6e299871c930f28a43c8860513ca261c4b488c7160a1a0c2598998927730a4312483b889e003c0048ae305fe24545198333066e09b420d82a30762247c10b820f013e11b4618877d107627cc4c5893b12d520ee4b983370482250c41d898d1536261a41dc40513d6132e07286050b721e4448789091086224c5d2438f90760562196c333054609b4227800f00122b8c17f838f065a0ec44e0878908462b9c5708b6b099626125b5c241041a071c06887ad136a26e43028d3695c330a43d6862489972fdc4da438f889e003c17f8333067a24541c782ff0d150e3e13382ff0666113c19e800f122a0e3c26582ff0666113c19e800f00122b8c00a89c70c062daa265cdb905fe003c199844f067a24541b582a300122b8c20d82330482088c27984fd18f22b843c484ca95c3088c1d8844f05fe0a8c120800f06660cf448a84fd18f2108c05789b5132a2d8446788c9108624245704c798da21cc43c0877f0cfa233c42189b5123626c44d6899518f226ba6dcc26d05fe003c199844f067a24544c2452b8bf22ae2265cc450d6e132c2954db79c4a2612295c6c1136a2d84464890911ce1e4439385f90a55352e3b28eac993f14540e14c4586b61c6a5fbcad3126d24ee4f18ad312752de63b28b30914f229c06d87bc968703944a042a385fe113c1d882a3137e247c5024b05941a28a4570c9af0f2203442fc81c68667003c0048ae3089e020419989c694670a9c5fb484f801e2fe41c28ae08eeb0cdc120867c8da728744d74529937a0d8e4c289bb132a213c64c42a386c60a8a20dc26f08fe0cfa1b1c7ad1d990a8e294877507620bfc007800915c6113c15180ff0b9e1b4c3a68749084610a419981e7083628cc19e833708fe08b46dc8b0506c62b9c106817086c7173c1b186e10ef528ce0f380af06b20244056817688370ccc17f844f001e2fe4519838515ce2daa151c44f001e002457182a3138e30c417f84210e92061c20d8a458f122702246c26f0dfe2d0a20dcb8d124a069424d42a38762291417f844f001e0ccc151836b015e0d6448a848d03ce02441c2841b067e090413789b9126e26144dd89650d9e1014565cc690a66311220dc2a3001e0bfc48a844f08361a2e49089c08837003c0048ae308fe0a8c19980af091a079c1ac8091070a0bfc48a836b08c214a41d88a451372106c4db45298a961704369441b88361b54367896c891b0bfc007800915c6113c0e189070c46005223fc6fd16f1106e72285330e4e238c5118937130a26541b3c39317250a8e199877507620bfc007800915c6113c15186c11596019c19e83370d1608b411986e106ce0054311851108361434046808b0166027c23f84290ea60d8c0d2854b090216046a58e1b0d7e1c244db85a903e625944dc85330e3a23bc3e98937132a048464f447f8eea0ec43a487890da615fc24685c119120fe220dcab315ce0d8c20d81c303c208821b1c7530a520d8a1b3c78b0dd61d4c1b1c6bf0a96386a199c2ff001e0024571844f0762020403d801515662b9c33a89070f16079c23f848d06c60d9c19986fa95970bfc007800915c6113c1d8826717f22b2c04080150cea241c1b18dc285470bfc007800915c6113c6db826717f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4a6edc57f098a12fc6e6896708b61d4c268866f095618f47654dcd875a3ae26d4c4d10c4612fc2bf4d2389a626fa64bc54d09a12b4e2698a0493c727fc4f58e9513f1270e394872f1a0922a63de88a90c6526ce39789e289a72b4c4d984d31d0526ce74687af17c9134e56984d30eaa1b6c3bd85a9192e26cc4e187af136a3a544dd49c38e5a1ca44f58e9313fd26ce2698ad30db6325c3aa877b0b521ca44e187af136a26cc0728e5519de12b46ac49c38e5a1ca44f580e51385325e64b8df50f5e39ba629c1d702b92b4e269872d0e52348c3d78da115a61ebc0a187290eaa314c0238ec70b7a14cc2e0854b1a72299431687a702722d1445e8d8f0bf23832691c4d302861cb43948755126627043d986ab1a4627ac07285b90c0a2e7c2198df7087e2f244ae4d2392661d546298d231adb31ac5014d598cd609dc34a4c9793421d643ad8a031bc627c2629caaf0db60ab46d444d389a63a0a355c7b30f5e27e2269c72d0e521aac3d784d315a726d40728cb0938718146e68bb289a71aac3d784d312ca39c44ca8e6f0eb21d6c6fa89bd0dae14aa355c4d30e5a25cc4d08759140616f435589eb01ca2b4c5d989ff112a1b5c626883118a51aae4d0875b13e21d64501864702861cac6ed85c11bea13346df86c113fe095c6278c970cf9134e2698e7f1d02134e0a184d30f5e38a435585590c0a26cc4b2842d087a34f4750805712ee120438889c9022e264a355c14309a61ebc71487290e5e1d544e187790d5626d44d889ad12ca246c68280570b7a14cc4dd8dbf008e26f47638a651d92152c08b82451d761fcc472815d144207dc6b646ab885a10f469e8ea1136a25dc1d5848112421c444e4842507ea06b471b86ab1ab1270e0a184d30f5e38a4394872f0eaa270c4da89651a0a0ccc6fa86d50a6626ec763866b0d6a3b363848d089a6f118455549c3885a10f469e8ea1136a25dc1d584810e2237d476689c889a725cc26989eb1a6e2702269c5bd00ae101432381430e521cbc3aa84d30d821de44e185331a0a27fc6dc804714061d5c4f8854b1a722b4475d85e710e635ec25684e698d71d5c4f849c3886610fc4e08e671bee257463582af08d620144ff8c250422188c25f8e4b138621f2269c6471bea27c43ab8a030eaa1dec02b84051266050c4e086d509a631ac4ff4ecf87ee3b3671b84249d9706342fb4ec98d9a1cbc1e18841107e21e43e784e50d420b42763c9b70eae26f275ec18d019d3a9e0688ea69d771ca43978a0d145236c275ac8830e453aae3a6856d0d2d3a9e2fc8df0827b04f42ce4e178ca6176c31949b38e5a1ca46d08e1713690abe4d982ae865b26cc196468b93661a2a550c9b3154111fe4d9847e9d4726cc76d42a393660a8a731c9b31cc50fee4d983fa876b26cc1da4bc993662f225b1c9b316c53a6e4d98e9a83df26cc0f7409f9366027a58ac9b31629002e4d9800a802726cc00949c5936627125c6c9b3171924564d98914922326cc4884015936600524e9c9b313a530264d98c08815f26cc05744899366122256ec9b315b92b564d98ad4955326cc5544ab393662aca048c9b3012128264d98a08943f287c1e14ea1876e1e2474bccc11bed3a5639687291d2718144fd4e8d932a1d644de4e6f932a1d6c4db4e6d8d9e2a6a5f4c78907622fa2733c43d130139960de81c70bda066272fc2570cf9395e0408337185200c40e34a3f8b8228fa72ac43d12ed390637f8e409c97042426085809c830a0c26186989c7710fc4a54e39895a1602715ca71165d389621989bf1d5a37da70bc0e50c0a16e45cf4ded8db237b2706c579006615ea702c72d0e5232c26f6c66b14e22cd46aa4da98b820ccc6d44cb18c0a32c26f3ca1b0cf5378e36d8df49bb310cc682452b8e561ca44db89bb04ae1b446d580d10cfa14ac6f84dc38afe1a5c068826f0506370c75d88d49ba31cbc3478691095a09042738b830785370e397843f03f22f526dcc66b0dae36fc6fa833309a6011435d4c6b84ae1cac394872f1a0a19f421988cf1bee20946358d4a9b571cac39782570da2287c1e34d3780ae10143aa86051a76264c6fb811715ad33fe52583c699f31b4433e4cf193660abc46a8005171932c66e68cd293271cb407285bb19f2264a64fc6db0ec229a263cc4ad0133133c04c4c578a6e32c260cc20f139d301613c8a5693b7035407087c8936726cc4ed4bf985ba126a369c5c30da52fde2e487631b9d2f660b182e69757133c2c74ba58c261e6a5b5c29707d12d4e1fa8ea707e52c16107849a93bf33c41e549b393be1ebc4d94ae7820a173c5348d4514d609c41428ae38a9e12a255fc6d11181295e08083da93f712cc6e6855c93e703f45e049e7846a0ad24f1c1f917b1271e12783ca93371dc45a9498b85022f5a4c3c29b07d525be13983da92d7170c528493b821633fa483c1170b4d213e32f84cf157e365241dc3ff18311c5e05b83e88da704146a2452987fe301220dc39f02320fa2199cdf51c350abe199832d055e261422783b118ad0d8e0eb81588667113c17f833312420d8c2798717138211ac41d433386c613cc151844f001e002457182ff0666106c1d88529122a247c5fc8337185209041368717107611845598213038e03444d0897312de213c4c68e6f13f60e4c1e386d31071213e4c883ff135e20e441f8a231436) (ReplayFast.packedGroup 6 0x24da269cdbf0b9e36e2034c4d3140a26fc3d884d300d227dc2c689bf076e1dcc73a87550eba21bc3aa84d3076e01a43b989bf1cea28143ae89f70b1a1cb439485bd0eee27a40728bca8eef27dc23b83e30b7a14cc589895b008e050c3bb879f10692f266e68c3311a91dde1f1854b13ee1d5423b8b450286011c2de85330eee23542628b1312b620d408487850f0e3ae42bf4b138e5207e474f458d89a628144df858d0f6227da2c6c06909a61d540a183b71cea1dcc50289bf08ee2b4c15683f50e961d746e6875107e61a6c200858d0b062044436849f13fa1b3c29985bd0e561ca43aa8e95177234246e989e912b61c2425681090f5616642be4ad3855a0fd41d78dec8b1b01a426989bf140a1d541db87731cea11dc15683f50e9e2aac384875d0e5227f43c9890b110639b2034cd230b1a01a2555ce1b0d7d286607b8eb293671c4c33886be934b0edc74b430f88662692034c4d300d227a40728e0513ed01e65e480451d5901a6269830f1a4601a43aa89f714021d644cf875d00f221be2de8a0113fa1b1439486df0a663a446d18d971a120904484836b0d3e0bc443a8d7880f31d5426980691a460c3c5008759133e2b4c3ae8477168a24bc4fb83e310de1d2c3c2878707ee234474d84d1064a04e446a827d00ba01e401b810913532ee44ad486f89a627dc5698d23061e0f8c3aa806914021d644cf875d0b7a011c23b8143106a256c06e81f9136520d64fb85330eaa152c5898b450e5220d413e81091bb617e430d86230f2a1344486866d11761a5c32586eb155520d646a80f717a91d76497843f135238944ad82a9013d0f8e4f7875714010dee3a782ad0d763864350430f861e348c56984d313ee0f8c2698069106e1d744cf84d313fa24b44e685830d3601a415e87290e5e368c4878909108621d450b8a390786038406a824d0f921ef44378835093e16f429986cf1b2e1394684805306920dea1f1c4d30a9601a436c866b07c61e243c287871bee0c942688ac90d2a248c12080d111b90f8e269875d00d220dc4cf85bd0cd601a436c84d30e5e1d542998da31206243c484890b121a288c4218875110622ec50b83c304821a5425683e31a921adc266870909be286439143e3895a152c3aa866b0ea61b6458c8291054e235406383e30e261acc192863d0b4d0f8e29985bd0e5e1d5435a84cd09be053c0a38d831a6e0f8a4c9cbe70af920de497842d087e10cc21e895b1bee25fc3c48471146634cc1c188d5021209d403f833706060bec04f8ecb038d1d7626985830d3601a415e81430e521cbc3aa83dd055a11dc3ae88111c4a1fa41f9883710da37b408b849f13fa14cc3678b991b463424450890f0692210c51c837a861f348c569806909a6050c394872f0eaa27bc3ad899f055a11dc75683f507e637dc3a587511b9a0ebc4c9813f13fa023c7128793121e210c51c8a2b12fe03741c1895b08aa0c3a647c78512cd314624083ab07f92f7615686a11a912f566e6854b0ea62c4c4b3866f17ba2354311861b002526ce2a5804713652e863188d82962724bc26284bf1a2e1d4c4b3866f09a2129431e8776936716f43978755078a21043fc88bb02b22e846c149938db219ac58c86e59b9a1d4a350c3af1c3d01a6269897100d2348c2c6c7b115a50c9626284bf09f6004c00a84a485fb1cac72f406989a6050c39689f700d2156407285b90bb2015c3028cd3132622544498117106222dc2998c510c9613342c6862d0b3e27ba0f1c66f0ea501a626989f713d2078c02b85bd0a9628141db87290a661b5417e80690e8e1e243c287871bee134421989b319e6256c4bf8623191d0bf636a85330b7a015c39589fd15f61b9433e88cf119a2324412887911ce0b44628871d0522133435087090d722802034c4d313ee348c4f481e300ae16f436a8533140a050c394875500d233cc4bf82fd14021b8c3ac8ec9133e090423b83250ae2134431e8ecd0f5515c625f86ff0d310c9633686fd1ba10bf626980570b7a0c9429987290daa33cc4bf89b312b61cbc33582fd0bf2188c30d85710f2a134448786fd10862c4c34b42fd8eaa152c33587530d36134c02b85bd064a14cc39486d519e625fc4d9895b0b06281417e8c8f09a218f42fb899702f237dc5ea80d111fe12b42738e9910e52f562de80570e521cbc1e28bd5107221040fe81f710a221e4208840d18a20d2c28e4c8f89a612fc37f8dc285fb19ac22a84d3140a1bf43018dc305fa0c04262857511aa0034065809f03810c9636a85330b7a015c2a587551d761fcc4398c5109ce13342568a65191e15f2034c42d087e10cc21e895b1bee25fc23882a31a6623542628109050601fc5ee80370c46186c03484d10dfa1fda0f1cd230286134c2eb8a0513de1d6c4cf847713ee0c9474081e3138627f2192c4d3140a1e243c287871bee13442198d2101a23a4a0f1c4d30daa27dc29980570286175c50289ef0eb6267c23b8757140216cc39487551d0226cc679895b12fe115474980d1192e13e437e87130c061eac32181e303d206f40e0807f064a37347558966992f325c765c61b1d73188c2684c9797ba15ec25f8c969d27015c2d9872f078a21043fc887902b616346284e81885a10fc219843d12b637dc4bf82a3100a309469984d111aa392e3118e4a95bf0eac56f4e718f6a0f0a6f1c7890756)) (q (ReplayFast.packedGroup 6 0x10cc3c94335808a27a419689630f6227dc0348941125e1ca43aa83350b86152c589858903e6086410782090926256c048843f0e2a1e5448688bb0f2e14cc327862d151e1eac0b08785064a15f23cbc7870c7a1eaa2c4c04500d2250419689630f6227dc58985c30cd624bc39487550b1225c436c862b106e2c642c6853301e6235415386b71c561c241b587968b131d54196804500d225042e189b316261ca4397858908de034407f895b087e28c24d9c477026a0d5a2c4c2bd008a01a44a08b130a96170c2c1869b125e24b44e689d90e521cbc0bb81710afa012409a812f095a1314252899f08de01941118be90a661b540498df708662f1c5b68ebb1206243c12a887310a2210c27083c5093e21a443587bd19a202e42064335808a27a419689630f6227dc0348941125e1d544f7875b133e11dc5cd85a91c3626cc2c48bb7066a25c41568d48976f0864104816901220acc1f94335808a14cc36a89c312fe1d6c4cf8069128224bc19689d3066a10cc6fb458982ca040c6e683f6866b1d6c4cf892f13a637dc36a853308ee19ac3aa8bb7093611544ad860d1482242448688751176192c2c48b33009205b40968525050600dc19a86968a4b373429288d4976f1ca41b58b989737258c19680450eb6267c23b866b0f6227dc0348941125e1d541ab813117c62edc4b886d917362a841bd4be388ee0d5c10c81611a6e1d446e684c50af92ede034804512821d6c4cf8755065a11dc1ab8131125e1cbc36a85330b62270c4bf89d3171a37dc24d843308aa256c3068a41121e2424486884310ea22ec3258589166601240bb80d1078a0b245fa4b798f1234ca5b6c72f0866340c5e349f9898a278e141869693871ca421e8cf292c70114502483580921dde068816c89a71cb42ae855f095a03445fd869486af24bc1fb83f31b9a0acc71681ef843208240484045865a01a43aa87b30f5e01144a18d6d106a2f92022c069065a1ebc3d984d3008a16a44a185cf13c50116196804509a61ebc3d987550ef61b0436d877716da07bc4fc8b6d12c627fc4b983ff138507be3d787b3026a07bc1ab8b7907e61a842498e2c96db01a44a147778f661ebc4fc87af00d2134c022843f0eee27fc4ae820f16da309c4f54b6d8a9603fc0bb857d157300ac44649638e522674691896315720bf25aec13515ad1dde3d78942808b1ebc02284d30e521d543bd8aaf0d8227fc4b98d0b05f901163d7806912862f8c2198d5d1a960eac0228b150432274c73344d380d21ebc3d98dbf09a617244a144d39b7e1b5c3aa8be31286134c3bb432d865a26fa50ec87309b9265e13e826b11a91a2e37f86fd09a10cb63458e8d065a1a2c03487550db624dc5ae8e6e8b1b05c40bb813300c20242295c20d01210cb63458e8d13821a2c1968965132a1b5429589bb05fa287447b452b92ca1b54713858d1cde1ca43978da10a6614ac5db89b5099a18142db87951c4a31c4487883110862ccc16383c28a5714cc33586d70daa1724394872f0eaa152c75d887311ca14ac3ca890f10860f141e180d10afa12b4393871d058e1c245b684e08a5717e43068df101fe252a196c9c10d163a842c68e6f1b42259436a85831c4e14cc19689bb0a56309c4da432d934a38ec72a832d0b921d5436b866b19fa13344cb89b50c0a16dc712883109ba12b434a868f05061bfc37e88bd18c204bc2a983b301de3af2712c72912161e424cbc54b01fe1d4c2be83b3098a22f2474c8e9132d237e31a800311bd1a2e34589be9c3f03ec07788d490df04d42c1892f07ba1cac3aa869b055a20441fc8e1f10da1d3c6e685a90b86171c24f8c9719a627a44fb89fd0d8221ba572c2ad125e2b941fc83f30e9e37342448c9712be3ac44fe4ae584820ab44978131025a38140308ae5180e25fc36c825d13f9387e49783f907e62f546e64e05855a3744048874f1bc71c545554ae592be0e1457288d48dcb160c4f48ec10dca170c3a9857d02063732589c5830c0a27a476085c316251b964f48ec1098a1b924d9c9b30f0a303e3c38324936719ac49784c5097e37343a9854d0a9e134440582b113651a2e4e0868b181e1d542c685c91b462f2c5674ddb812212246154c0f981e3b1a6e8c45b09122b526e1c27d00ea00da607c0690eaa24dc15686db155e369c607468b93821eb44e080690eaa1a2c7638937008e368e2e48d909987259c192468b80d21a2c49b89b90b921ac44da8dbf1376309e2db8e94984b1cbc1e283c3003e036c661468b938201a43948dc30d821b5c49b8965137226dc4dd85b10a663a5417e89b51192173c48488e71b461e44393842d1d4234f471d8e550bf20dac24083ab0d16309407f857b0b02309c69989cb0951370e4e08965137226dc3aa8069126e29a44da85ab1b8626ec3aa8a691d2a26d26e1c75500d224dc53487290cd636fc6d386b50daa14cc384879d0f4a34242168d3d1c7634cc1d58de3084a063c2ab4db98b6e16c44f04d7980b605da69bc45b09120fd41fb82b302620242689cd130f25348e2fc86050c1a2664717894699a7017c15683f307f20dec6ce80af02d9325e36c8b3497ab017c7168173015e00c41734bcb8db6011a589c5f90c1a15ec07f895a8d6304d43588df490df14cc2598dd28d63152c7048d710d621a845bc48358b9204d402381ee8eef369c626458d80d2) (ReplayFast.packedGroup 6 0x301445e4d69953a20341ed83d5075218aa69bc7630aa604bc3bd8bcb0b45348e15386ba9a170df466e4d038da21e444658dfa958703cc5614cf187661d4a669c967076622f2654c9030f290a8e151844f0ea21d242a6854f0952108c7258303001531d62118c750851325e0808c2498cb036c6324c7583ce065a638c101195115561d98554989b386c5db4c458766062c5f88012987b03f41d28e7297c3150c5f04c3984e20a1446a4c278e8a3a22612c26d1179304e01d803d07d52fee2e789be97cb0c942bf4be3805e13225dbc7610dae2eda5eec6bb0d6a08b467d4bbb912a1cc46f34bb78cd633f435d8009045a3082586c0a116192de6142827110c12b8e44680350af912f66bf851e835b0bec0d640c98fe227fa020c3a300822de4064404180be010408283d704d209ec571888c819304140b983d7097a010c13480c9094a15f25cdc5ab13d12de6078812d02e52b0e08188bc94e30ab43b786d914e22b0a5b6c10311a9287e39a8731143d17d62fa855690db21b41cc8dfe96bf18346b44b478cbe1b1c64940ab8ee204d40b9817101562aa2586c0a50ca108d61d5823495bb0a4456e4afb844a1a9a57ac26705ce0df41c2809095d309a413c88bc914709a413c88a291eb12a447a452b840614aa56ec24105d92a4e0748c750e6a2caa290c4af0a412a3e4f785cf13c1277e1d5842307ea270e1ae81ac92c718c42ca4235846a258a1fec03b007e165211ac3fd046a108a4d9ce6503ce06f24b1c3fd08460d7415b486f806a15fa303c60701d2304a372c1690dc921b664389df078520de29385a690231dbc719480d81e2040446a47778d761ae43388c448eab1b5c626472f9166192a396c5c9137d1ca639d8b9e88fb1dbc159847d07f91b961068aa88c5709a413c88d48b370f5c13c888c8b1303e4086880a89a704d42e18e091ae2129a1efc74f055a325c5ee435780661a5219ac2ad19a6352435083f8865b0ab41f942fd898a2c32170c0d1173d01a615683fa808b01a40228941065a0edc394875505fa0f8c5008759140a267c23b813516ba0fdc6fb8dcd08660b844fe8e9104822bec12e897112fe017c1c186df05e10b86022832d05fa2804502875500d225043ac899f07c62d746fb843308ee04d41fb8dcd0e961d3c1f987b113ee24bc3978b130dca2f1c48789091086201c44982e103e608641078209092e1264048895b05520d74074897107922a4c120824f00d60cdc4bf42e18e5a38b42d48bb309a6034437182e102d90bf6022832d12c61ec44fb82fd066a309c4fe42ef855a0fec1774335808a0cb44b187b113ee0bf4302806912821cb43948335041e256c074843f0b6e2e7a19ac66b008a0cb44b187b113ee0bf4302869b00d22504497872d0e521d5419a85830b1216a4299881106ae166c0b2816b026604bc4d98795173e243c484890d01d2210c43a88931176256c2ae8ad90c9612b40e883df12e21b643158d4901220a9c6e188d487bf011449689cd08de0f7c6128055101a2fba1abc8110a66160c3028069008a2504196872d0e520d5c3ca8b9f1206243c484890b121a03ac07480db10a2210c43a88831176256c56c864b0c5a1ddc022899f0cd61a6c0348941125e24b44e689d9065a1ca4397875500920f7c4b886d900be18ac0308add012207c40bc8185030e23546fb8223054e10343e08a5b19a21c240514357885a10cc21f8df712b611c45bc83570c822ba2408c5830c0a1a6c034804512820cb439687290eaa0f74437813516ba20444b88df710da10cc5e3849f173e2424068887502da0124599458992c60cb43d8804505fa0cd44fb860500d2250439687290b12034441b8133025e16dc5cf89b388660d5c2388df6906f258c022832d0f6227dc17e83350b120344302806912821cb43948e2d0b6e2e7c2168433087a10fc6fb897f12b611c41578b7911a916263aa832d008a01a44a089b3125e1ca4397817702e204cc09785330b1225c423786d50b4a270c4ad897f171a115424d847115ba029c73245898cd61b64315858c87bf16dc022892d139a11bc5998c2510d2127a19ac66b0ab201144fb85d306690d5e2168433087a10fc24d8df712fe33c44ad4335865a01144f7875b133e11dc0348941125e1ca43aa8357025a149419a817701a203ec595843f12b50cd6098805b1c3634dc04883f10e2a1afa17ec045065a258c3d889f700d22504497872b0e521d544f4833513fa16242e1854b1366267c17e81f30432083c104849912b60244306843f0f22243c484890d1086232445d88f712e20aac29986cf0c9e19f4316824102ce2a3a17ec0450eaa0cb403489410b8626cc4cf854b13fa24bc394872f05fa25c441b87931206243c4288843168e034408180f3078a27d446a83df12fe0a9c5198af507063a9461c8df702c62b742058a650b420bcc3578641187a02425a3c54b0b8605dc572c05f11190bf6034804512820cb4394872f08de1b4417e8d051b56233c2168433104a37dc5af8471168d162602289fd13d201a44a0892f065a1cac3aa89ef0eb6267c23b85890432083c1048bb71a6e256c70283570ea210fc4b881610da225622c4c04513de1d6c4cf89fd00d22504196872b0e521d5429986cf0b1225c43ae8ae514632eec3c9458980d201144a0892f065a1ca44e182fd12fe23244e989091bee))) (q (q (ReplayFast.packedGroup 6 0x1bd40db8457089a24ec085830919da3c3c11782710edd0c263b58597137e0f843b583a319da2b3c014828502ee1c0c53986e10c060acc18445978746116c40540cf8dea06cc311861b0c3e1dac49d83a3021621bc55480070022033c0098a830f0a282409c87530be21bc43d584c90b2d2aa63b583a318c21e1450487530de219d455489bf07c21dac1d18ced006a15f42e085cf14e60adc04784871e192aa61d1845b095521be311861b0ed624ec1d18c8f18c10f861d183e08deb0e8c5bd45979276042c2a7857f0afa165c2e089be8b2f042c58586230c36004c3b5854f0746187c0858ced04822824240893b085a06cc541812d0bae165c6ae45198f063a42110c54d0c361bd20dac1df027d02c6437854d0a9e1d243dc810b12761dac1d18ec9161633b422d8a7308ae06dc0da84a9006a02c411081df155102c604680b1056e0c2438185190c063aca504c7851ae521be1d187b910dd234649d89be90df042c1ea83d708ae06dc43782888f73042c49d876b07463b2458588d11dea0f5c21681b714120e34120857f095a3c5c3dc46f58f0e17da2f8c6430be213e437a4f179aba26ec3c187930d9e232c3414f1588b62a0c1fc822d09dd12263b583a3037e071c59d845707ee0fe422d8489045a0a2416b82d901653c4e2a7854d03313c4629986cd1a113c3e116823107e907660ec88fc8437086c0f787b69e1b1eac3d6864298a7073c62940bb8176291a785c6db055a2ddc3a786ba9397113c03f803713960c0c19b4e2f8dfa38ba784c7831bed30ce1d78c329d33301c74c82e895472a8c6c14f07978e28bc5154f058a2a1c122efc5df10fd3a9e5068a29142e3a9c3cd4dfd84ba3a421c7c38f142d09861308dfc9e07041c07a887c9e0311fc34b476f8f4a1dba77fc7910e6233e277ec05d04ea00da710c0df1c413bee02385a69df309745b04ddd8eb6377277bc48107e9282e1d18a0a9deb0e8c22d46f58cee1d4a1b0c6f506c21912759c4fb00263aca1b1c1cf06c50e3e090838e9de71a2c4bf4e8181be2caa578c13915e129f62f98a7c955b1dac52f8aad14f934c637a8d308c1f183c3cd4e738f023a025f8c78b17e1144e2898e729ad735ac3484ef1997e3bbe075825b079532fe3e0892904922c822ffc5ff197d3bb61f283e7053e0a745b84eeb9b7e011a5c0c0dd1701227e44f8d829dd30ecc2534b8197020f2a374c10d01f2235218cc6e906313b9e10a8aa89dcb1e2c4b34ee38bfe15045cf41ad875606b41fb4ee18dba2b3c13d8ced0aea043407c84ab0d293b6e3c687529daf1e3419246a38cca1a8a764c3ab1d9137760908a2311363772769cc8701aa30fa0d6ce3703593b2e765857a9da304240e34ddd9bba2e4a729ce0d1ca522e632888b909c93b2e2bc8e0d01ee1292764c44d16f52b462e0854b1a722b4427885e71a493afe2ed85450b1d1a061ed83d3074e1a025b6c0f316d93af601a84a48d0b0bf42bc8d170af21a143a94ebb8e921e2c3c683250af13ae60818d789d3f17443db4e7d8eca3a7a3b7c7030df500fe080828507ad00f601f803d0d4d104e0bc84128beb1dbc73e423d8dee08f433b40cd819a17d2759c00b002a202a758c3d91d430d5c5df46618b7627ec30786609ca313c472848a781d6229a1efc76f07bd0bbe3b782ee866b1dbc19a484f8eae213a303c5ab0c0d37463b58dd09cdb0e947364b5d8ee22d7229dc5b10a7539460458e509b7717f46dd43df8db20f7a3aec76b0eb92b4e3b78ad2947310f451c4a93887e2a4a5eac00517a914963b7852489a7152c26943358db20cd2427c6c5109d3a263ab8ebe859f0abc1674b5984fa2d626c8c7711b212bd60078af480d31dbc034437b8e8a0dea358c5c90d6115863ab8560907b10cc41e40cf875e033a69bc5c91a6d35663ab8e88971f1d5c5c74c45889e3112691c6d91ab10e2e229838a98e70864639448d8cde123247ec04511f923ee02288fa98a31d84691447d875611f23cbc7690f2d2f8e3b58c5095bf1dac56f496f88a225ba4f3c51317c50d761ae89e699670e8c6594e9f8ede280206dc0db07330e641e24043808604ec048439d873a0f9a74cc37d0121382e3b783f496631dc45984de78d222efc37f86fd0015324636e827b1aaa36746f38b348ddb1bb433b46618b7612cc3678e0b0cf6035c071866098b70e4c62d4b578b5a2d5a40fc27f17ad06b61d583f513be10843c581ad1a611fee3fd881f19213a5e24e84a30cf534ce3c68d329d2b015c1694c45988a1e2c0094137804e0b9a067c137030a033a5e4c771168a2f226cecd9d1aa925867138db712c13a4e03081769d1b09fc13688d49d1314fc2d68baa9b5709046d54e818bfe1e522b0c6c50ac118ae315897096f309ec5bc4b778ede2dda739c02f098d317662e895a9cbf25fc72f895a9cdb112c14083d29cbf0abc62e4a8b8a662a2a209c2f30825122e1d2842287bf19ac1ef848a9c9739dc4de4e478db60ab41744e338e6a0f22717c66d0d212f861cc8be08ffb24a41e141838ffa060a712c0fd1c8d28e676f8a3897cb1d243c6878b17c93816080828507b5295e54e8a891cd2295c43e4dff81e2040443e4d238db619cc6914de78e9e0f5a175c267054e0baa6e1c3a901e20f5a2cdc3d704f6166a692cd251af536ae06883da9adb08941504be181b62f82602ca9d1512) (ReplayFast.packedGroup 6 0x14cc26186e5050238944d1894b0f06292448688bb0c9618b42ce8c270a7a0b841eb44c399022e5a197c9b90b6e181437a83bd123626c44d689b70a7e0cbc36086dd0dae25944de8ec70a66133c6dd8d8b0f7218c42578533172e14ec332876e865f1bd404a89c11c360ef42ac891d0ef61eb44de866b0d6a1e943ce832f189a0e8c1fb8753025a059424383d6865f0ef43358559180a09ec61086950d22017c261832f05e11eb629989b70b6e181448d89b1135a133c36487b9095a12bc3d6896504f61a5432e853a8f5b18142db8533136e133c36487b90eae14fc6c586311b761eb43bf870b1e211ee65ff8a1c8f5b246c4d889ad095e2e5c3b7c37906e229d21dec9bb086a12cc4dc85b70c0a0ef44de87ad0b9226dc29f876f0ab91eb637a84b3155e259454f8cf712ee1e0c37289a2877b1bd41de476f91262424378c6f11b411bd621686f515121b944d184391296389413f8c248de32474378842d0dea1b944d1878308721e444a585f90c0a38946bb89b504da1d442e78e528de31e4c3cd87830c1a1bc44d146f592ee110418486f1987a252a372c3a508960f541e98a89192d1a8e220879a8d0f1dfc3c8460381be16e430885f103f222d430885b916dd17c650a8a291885159e3c5875288bf0eac70544598ed63bda191c24f07260ffc14d8c1516410c5638586a285172acc61742878606245419e4267889e027c17d8d7484670e8c576422f8dba306a036c9771902327200bc9bf046626ec117806d0062005c07980ff117a09bc22f4017846626ec00b8965045e10b4036898501a2090449b8e290796210441f87f90f9e159c2f8894a8467005c4b286d1138208cc117806d002e19e4143842d130a034412080ff089e38a418a83ca8467361c4a589c1002e01b40188679051608c4119822d045e0a1c1918e1d12ca10b44c280d10482116430687890de226543e689ae802f01b43018267045e1b944e08687002e26fa343c68700da2614301826b1376099c4bb822f085a034412083cb107e286c4df86db1c951a1e34389be8de32f8c3b58481164d1a1e0368985045e180c13380d1085a0904008822d04621a1c1e5883f143625dc13589bb0666314472546879bea1a1c372c0ff08bd1a1e722876514e5180e01888bd01e6180c73589be8c0700c445e80f7129608bc216806d130a034412083cb142224244df879b138218346c345978dfe1bf400945678062090407f80f7126e22f4634826f19010c564d287b4845f01b44c28031048208bc18a856704ee099c45e80f301ee252c4df893701a2165c4dd86cf155e26f42b5ce910f6a38ca2b3c315045e00c42b3894b0ad609ac45e80f3126e26fc04a8dcf0b2f172c5dc89b88ad725dc2b38315045e01b44c2803104820a34008810f01a226fc4dd8c9f137a39dc46788c91086242470383c88acf0c54117806d130a00c4068824101fe03dc45e826b137626fc2b387b51cd60f2a2b3c6c10d860ccc62889bc862b08bc03689851caa01b44c2803104ce22f407b8e3a845f0c542b3806d130a00c412085970c0622f4337822f046226fc2b5809501a2294c3c988dd121e268c4218c75079603fc714456b92ca034439a87830792270404a89a3107224843a98a530846288c4ca8e270a9615ac63a8461136e36fc07f893e8c07165c4b2806d130a034412080f301ee24dc714894b079621043fc89bf0be32d3c741459780da26140188596862b159c0368985006226fc18a85978b2e38ea18ac77d00da261401880d104821e4c487884307962fd471489a301e6173c3c58789117a0c5475d45979caa03dc13788bc8acf25940368985006209044dd82870516387411782330462159c07f82af1c52268c1ca89a50f0634122b3c98501a226fc2b38db70eca165c5298c7511ba268a2cbc6d10efa38ec3c987b512120f24464873919f1159e36880d10ace38ec3da4567929610fc1e543159d461eda036c567006203e445e826d07a20f3c138822f12ee26ec085810501a201b44d18965126e0c542cb406d8482034408285670216252c01880f9117a088c136897712ca24dc48d89b1135a01b42cbc9b9137e10d63d689c080db07e4306806c862b252c0fc860d08820c543c6842902f2067c40188c9168e26f44e0854d17d10c565228c7480db10d43c18799121e201c417806d00de0bd41b683148acf03e4574452b95622d5a284c0f7117912261528af488b70e8c57843e18b9e22320b9ca0f134505060a08172835326ec4bb825312c9033e1558de28163042c1d1893b0ed6033c1eb81a90afe16042a5854f016208b45fd8a728163042c1d1876b019e0f5422681a90b0215fc2a683d708b6153c243838d08ae0a24014802d07c202c424443e18dca0f840b644898a9e152c3b585d709123c4c09f8ee7037d12261038ac51c6e06fa058c10b07460f5c3b5845b019e06a42bf854f090e0e341ea8457051200b42a6854b0b0211343d685cf016206fc71b8ac50331121e142856683531dac1d1845b02160f5c06781a904e21a1c75e854f0b2d06a608583a307ae00d41ea8457089a1dac22d80cf11a237c44f384c909e2142424487b903520a2478a80111e1e077c09f84870a55165e2bf8c8f181e1d4a2b3c27109510f8659d81be861325dc0dbc4371345033e3b583a30c46186c06787491d66159c2a7854b0e9a)) (q (ReplayFast.packedGroup 6 0x144fd4d45800a3512405c005101524ae002892a971b00145c644a5800a1292255c005095513d600284f489ef001427b44a9800a12a247cc00511f12456002891489df00142774911800a24424bcc00512f1274e00289d29813001460440af800a02ba56ac00515a92ace0028ab2950b00145424091800a02424e5c0050212131401a802b0e062e344e549c787fe285a20fc66b0dae1a5220ec43b138d105e15386b882530014227850b0a2a01fc0c381ab171a395c1a0841705f6107c20e8e51012100ee01d81289ae31de45974d6d8b8204f241bc3750e3d171e3b88891026a171c41b4d4981ba348e21f8a16827b04f42d147298c2203a421f80ab9cba1cd4394400d8c0a1b3c259800d0e661cdc05549bd8f5e22f234dc375064508f634d823c86c31a6c1b0445f88be26f2067c0cf137926e64dc89bc948b29144de4c8d8d363232687c69b1df5341678589bc835b1a6c0d64cfd9c9e26f2376c69b0dd917d62fa89bc96ef2ddc4de4cf79d6e26f2674ce4713790bae17589bc98a331444de43df87be26f23bbc7771379277e34d89de94e329c44de42358d3608d25eecbdd1379313662689bc8eab1d544de4bb7976e26f223ec47d1379204640889bc80d301a44de4cb98d363b1a1f1c69b07c5296e52d89bc95a72b4c4de437b86f626f2196c32d1379149629289bc993f348c4de42ef85de26f219ac33513792aae55589bc8d631ac44de4c9d993e26f24e1c69b138531fe71589bc955f2abc4de4c7b9bda26f2519ca3313792fb634d8bec984335244de4bbb984226f2587cb0f13792cbe63d89bc95932b244de46bd8d7a26f258acdbf137928de67e89bc93f72c544de493398fe26f2349c693137924be59789bc85670acc4de42ab855626f2359c6b313790a9e15389bc85630ac44de47158e2a26f2389c713137919ce33989bc855b0ab44de46e18d361b82357c6af13791b5e36b89bc8ecf1d9c4de476d8eda26f23b0c76113791b6636c89bc8db71b6c4de44d58d36135215cc69b05710ade34d82b68c8b1a6c32242bb8d360aea35fc6bf13791ae635c89bc8d6f1adc4de46bb8d7626f235ac6b513791ab635689bc8cef1a6c33b46718ce226f2335c66b13791b7e34d86de808f1a6c02346e38d361b8a007c7af10f9003625985b70c0a27ec5dd855c800b003c002800d117a24bc3d78932922f0e9422289168e7f1cfc51b4c3780ae30da64bc1fd0ca52b9e3c18ae693c71d3c495803313c5312623583ab0845310e29b83790e4d30be48688cd1dfd30965168bb0983b388c50b4abd8c0a2af260dc0590042008c1e44c15969e36943cd860910c632e20b4c1ef02d22a9a607c1a504cd30163c08ee297ff10f46d94bfb872a1e0c5f4cb0307892f8e0fc8bdb8c1a2904482c905170d2e2e04a875286630e5421983c2851b0cc4016828c970311242358b0495ef017c57b4b7b813e099c17d81a706792dbe2a585c30af52dae1ca8410940316f402b8b80937b28044de4a8d87522a325abc74908452d3e3c085fd0f212d3601480b2923f0e9448f4b3987b60f4c3a78ea08a5714ac5b04b27874a2dd258bc40315fd2bd62208bb895e304341ed4a038d9e343a500ca030f5e2802573c4370f252ac62a6856f156129362068a4d0f252b1e03f8ed0958b113c13381c2956b11fc65e4ab18e9a153c78084a8955328a4463825316590bb6120804905d92a0e367867a94ab231c5148b38873303541cc4a498f1a3182522c66b169922666d2860f1ce621fa3dbc5510b3a2c5c31e87b682b304840728393008a223c44c8a231136210c3e9836707d22ff41e3815b02b20d8c1a7809b0112133c40c82c09057093c1ba83c910560c6a518c553025e168a351c60d0d45289e7168e30865f22342be8007065d287e2a3854517a619ea50ecb8f144e3932093c3e907ca075c0934a09875203e42cd4305860a0da24a2cc1d087225124dcc22d155513ee27d80150016004c25284a90af10b061608d6c935f39c450f873914610a6638782990d5124fe02a892186f20b4a48ec7270a663a0a468c6ff0dfa3182422c4cf1089225e32387b690df310437248038f06291a3d6c05303fa05720eec63102f6165452a81dc8deb0eac53946f18736331c5b540e381c63122372c6cd1d2914ee51589a28a1314244a544d7956a0f22261c3a7158d1136301894a886b298445e43bd912e33a44b242e1889a252a15fc3d5002e0f4a0a0c8cb168d02c63c58ed681572e2c3c84041886a1bd417089b50b9e041448e891b136226b44dc87b70ebe29a457386c113761bc44818909121a226c46488bb028202c41d180ab19da01044a589b70482259430686830cfa328c39587370a662f6c26b84b1172e18c43b7414185c226d408287b70ebe247457389bb0de224244648a690d8226e437a85cf057e0ef43a8854f071a0f5c0a08965048200a433e88bd0e6209b44608976877b1d7c48e82e1136a2b9c4dd86f11212232453486c10b9e04142be84ad0d0609046e1888d065f00ac0a042bf85c226d408285cf0dea1edc3af8a690d82247457389bb065e265437889091192240c51189b91be2152c2fc857d12b212b439c865f0d0626f464f8965111a14cc6b88b97022e0b1415f83e8865f1cac737854b12b10b8621a86f5077a26e430285b7065e1d8c2e48bf71b7e1dec4b280470d82) (q (ReplayFast.packedGroup 6 0x9ec5e689eb020a2dfc6a24bcd940a01e678b860500f10bb6078812d17990aee7888e2c80f301e44c88a570ab22fdc6dc89f10a66225c73884450b22125c63589ab12ba20d45204079940a15645fb8db913e21b740228e710a661b24267807912ba181c074843f111e22547118b2b144a20c439a87310d4e364c1e4829105d901e650280951b9e3a7c738804517ee27c41078835141e1e6c6fb842d1cce01e41578c190706366c23682ba906b133c4818909113621d44498bfd1b26157c08b88349e2f02542e88dce9e2b008c01083ca9de3036c7784f1381f603bc43e4f11875a0ebc43e4a718b8a167219ac335025a29c210ac2150121381654c8a891c0a22ba786cab308451c062288c71151222ba10fc4f109f21c02105c20b043e024259ac66b04f61b6459a8bbe9e170a6c02b8c370dca1f9c128836d06e62dc2729c5c51c3502ee2768a130cd202ea55cc08b1ca5067e0828ae302ee2ae45e240d382fa034c0cf4c5f849e10141ba8c5e904303744104f0188a62f0a62fcc6918be313a77fc3a31cfa1d4a77dc86510fd26c6267853310f2221c6c985930b2a01342a386310f821f1a2afc53f0b5a157a2efc9b10bbd30564d88c14943f26c450f41599362056244cc9b111311dbe4d8876e8de326c43784a139362284a6b7c9b11add19864d8866083ff26c40ff4833936220ca5e9c9b117a50a5e4d88296894326c42504daf936236ba3ecc9b10fb11f8e4d887e28bf726c42fd4d5b9362356a668c9b119a108064d88200902726c44094a75936229d230ac9b10c2913b64d884ec8f8b26c43e248639362218a442c9b111091f2e4d887ca884f26c421347df93621f7a044c9b101111f764d887dc989726c4625487f936221fa3e3c9b10f8d2c764d88b1c960f26c45834b7193622dc2037c9b100dd2d0e5a189e89def33dc15687e91c3514961fb812d0a492ed60478bb4821f066c0874821880a0dd4127882108393bd603d8ab29ddb21cc2734eeb81ea041c4bb845718b222f2773c70f06de1c926ecc27b1b8535c608285cf065e2b8c67645ef8bce17bc2bc4d258a963492378c4030de135be3ac8eec82b310040ac41dd83ea0772500c405140129363c18a4c9aa31ebc6b8406d880a01b21c7c6c912390c26200838e82e70c240b94c5b8f063762556c481155930de3668c36979f16f45e74bab8eae2eaa4fbc4051add0a663658298927f1b5449f47ad8b7a1eb21b3c40106cd25162008c5a8437023410d4647880e25122e9c6470ba5176632385d88c53191c31446258c8e18922ebc6470bad175632385d48a47191c29145278c8e149a321c6470c85189e3238626843f087c4fb4207840e27da105c20b13ed18de31b89f68c3318644fb46178c2e27da10ec21d13ed16fe2df89f68caf195c4fb45398a7227da32dc65b13ed195632a89f68c7718ec4fb46398c7227da30ec61d13ed188631089f68c3f187c4fb4215842a27da32cc65913ed17362e689f68ba317444fb47b18f6227da2e2c5c513ed172e2e589f6842f085c4fb49dd8a2a35424ecc277148926c64d889d90f5e2772771c65f124d330e0638cc2960710f45814263942e0f0c00f82629dc31b6c36b89731d9227fa76bc391072a1d4c3c68df69907063c6414ed18d6a2cbc3758ac885470abc1518dbe9d9714b4304865296f71b6c35a4b57874611441ea481f821a207a4e5ce63158e081404f8b7b13960bec47f8b570afd3b263688257135d3b1e1998b2e9d7b16d46c947fd987e321c07587fc9ca3111c48a833699bb111c102809f171a33725dec31d16f6126a18ec31d12292c3e5de8e50870b2c3c35e437d870a0df4048416783de0aa40b38aa69d771b7475bc0950ef5158e25985630e6e2a0a751ca111212283a750ce7d1d593a6e1d3826907ad200e1cd88029d2708647494e99843227ea5e6c3a3154e31cc0f78c09179a05b26d1c7650b923bac6d14e958d92133c6a7445987561162742c66f095539c664e8e6b962a369c3aa49f79d0627da731c915171a0c7c0c38ac49ca704c45134a0f8866283a6c4cd89155d39463e683c89b2b2a2408285cf07aa0f6c3a883a71bd615f26c4cd891b292ede58a8da7176d393e3b0867314a631d2725c54f090e29ba723c25316c135866b08b60807f0e8c01f4e3382062a1264dcdeb193538c603081749c5b302456a4e2b8e861d440f7821908e62b52713c6731cfa0eb43a94e25808e3822653cab308490f961488ca707c938762488aa11c1704c41f94d7382620242218c43107912b46018810e8f6734e43d98e070f5e07b456885271ae6179c0828b6e979f014c5e74e078ec617046fa8bcb14c937b63b280789997226c5128e8498eb004417f82af18e9278e2a5876d0ea50a2e47f8ccb0515001600289e282d300140b44c0f800a303a5bdc00516f52ac60028ab0958b0014562421b800a086a143c005050d121e0028486851700141454267800a099a6f5c0051d79378e0028e989bb700147704dbf800a3b2a342c0050d090a8e00282a2871b00141c648f5800a23d2034c00500d123a600288e89b4300146ed41ef800a07ba2c6c0050b190bbe00282ee866b001419a4589800a1622369c0050da52a860028aa08f1f00143c74d87800a398a1fdc00507f535d60028e9a9ae700146f5409f800a027a68bc0051a2d35360028d4c93f7) (ReplayFast.packedGroup 6 0xbb419a83e11ba22bac23b87b10f5e0e2408b849b16da0bbc2168b9b1d2a2caa1f0c16904f20a4415282a9051a033c0f782ed066a01a45028e831bfe3c4c3b28dcf132225744ff82670c1a1e6c4818a25171d0cd64f787af13e10bb609a8e3107c10a360f78e931ae605c213cce1d05ce018460480cf15aa1d946e88a0482d305a46048477092201841788779140905a60b480cf00d2266c13c8291051a045c098816b0b522a8417886c10ef20f8c4f784cf1996240c6a7849b085a1e4a146c0cf07ee2bac3b28a0484f338741f9816b05cd059e2f38642819f01a43a783a307560eb4067827905ce0bc40b382a907e20fb424d817502da1de415d828d0d2e323417682ef96da27a2176c2ed0f622812176c5591d52174c3cb8e1f0d161172146c7790dbe01a213cc0cf07560e8c3a283910e9e01a455083fb041204c416f816d04f21ebc15d869505190aee0198d16851b03444c7838313fa25fc1468df684f32a8410480cf026205b4068874507f60b7c1c183ab07460e443a7806904f200cc34a8991135627fc4c0828d885e321213cc74507120aea067c3af075a017c43e87af1b9901a61568069019e33a4173805f00c205966e689fa819f01a4067806105ca0dec4fd40cf855a39f4067808d02ca0e8c5bb82ed04d209e45988477051905960678219011a09041568e7d02ca2ddc59883f908ee04b419a867313721c6c27c86f305de14aa2abc98d11ba269a177c2ef0db60a1c75485cd02ee14e6068898f11ba37da295c5571c4d0cd6156816516622ddc23b8e7d07f204b40678219011a0bbc36d8335048201a41438deb051a00c4016891902ee14e438d84f309f2148c59d85cd0cae06fc4fe898f13de27a44ad80e90a5514e610c817705de1b6c1568e7d155614e4291865a8a731d3428585390afe174a146c4f709561c6c5554165819e08640458751075e0eb40b28135065a05b423b80310d4213d42e34165875a0ebc3a780cf043202341568e7d1556059423b83ef0e3605b401884f682cb39f43a782ad15560ebc1d68deb019e086404682ef0db60cd4034832d09360a34601816502ee00c427b84ef0e36148c3d8416582ca196c2e985230a1623fa067c2ef0db639f44fd8c090e9e0cb409881350122033c502450d8a9e12a2236ca291de2226220ccc870f8d105615582e887cb0f94170c44505c10f964a489a2871719ac348432193060c761c58946859f197c64e89eb051700347414287855a3a82133c433087e399c4d5800512b9084654c8bc31e0621f41428bc083730ecc6538191012104a61c38077068104763e688f6800b047409482af000a13cc27c8c4510fa0c0c03f8e51088e00a448a81b913d6187c10889110167148c059421188da126a0dcc11d000a13cc27c85590c4a16b2094c1ab04cd0476157800509e613e4622887d060601fc728827512e609fc4c88447050e1bf44ff8deb00620a2c16789eb041e085c6068942800b111c0028e63023a303c09482110f1a063c562807b00fe24ac6534129855e02040e1818b030e21f40188e57004e0d0417d850d0166024208ec005055e111c167820f04ce085c04f81a71286062c2368cdd10fa09fc1418275132227fc4b989cb181a27aa002c4470252099c0028515042217a42f3811d11d23bd40de411d800a14541088805134218640948267176227ac2fc82af088e101c0688f0303723c4c4c88943008a0e4c50285b91cb2087c74584cb108e1fcc40e88b504823384728832105f61c6c08e897307ca366a08ec9911cb2132c04a85b913420e4c02289d112620af412a870d10260d7408e8c4b163a1b9457840058252099c5d889eb055e111c18e87f715662d042108383063e25cc0de80d11e0628144c88f1312861054108878d190618640028c0d13fd105622387f715662d041c1897306d617e431085b9181a27fc4998e8b0d962b8218ec12904ce2ec44f585f9055e111c120831d177a11842c88ab308d6281403d89a1067a06f420a841901a23c0c018899110fa03bc06180bf128639645d488391082288c516836713e2306410886210a1602cc0338b5504ee27fa60cc5f90c32179c2d3804716aa27fc3358b8a8253063c0948210977b111c5de4129855e062c094887c9763188c30d821096830abc5a08341067201fc181887d1a660842265c5b90c0a0394265873519fe2ec2606c4050b7218140728257185e30942654bd1880a2f3621e8dee84b309646334b7f84ba26ba578c6d70cd61ada51ec04517a12486028892094071d441d4813c929f183421f894f1479164604a8a0487c31dc46048c0d1ae90cbe197894307c227ac4e08591140625742168a0514af2ee47414a0394c22a7473487b395e221f21f0c32f12860f842dc865487c30cbc4a189c107c227fc13d8591163e25744d58a0519ce3a0a1f0c4b307c2224c4848ec312ba19541978943199e26ac69786a3130119564e085ad8d5628121f0c32f12863b0c4ae80df0c221592197ca0513820f8452b842d065e2dfc4f589ff13e62574308800d0ba236221f0ca57085a0cbc5bf89eb13fe39a469b89f10b5a27042228453135625743c1861114050cbe5bf8105071a0cbc13c83e114090cbe1978c9d14090cbe5bf810507ae0e346e183a710fa017c6768047065e28146b887b3112d0cbe2e6857b065e05dc32a8c2696ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d0c1d58df71c3225042dd86c10276302409f86df0e9e265c34b82e7004a009c024867907e6045c00c8045125a27344bf87830866085c41e8799173e243448187370a7e150c3fc8a2513de1eec0ab8043044a07cc352849b0e120ca41b442178c0a18444ad821708aa071a16bc45512b504ee1d58df71b9a0e4409d895f187627f44bf82410cbe12cc21784d6827f17e44a089e9168616ec02383af075a373464d8e1900320eac6fb87450e9e24b44e683f3022e1e0c21986df132e0b9c34b8049107a1e645cf890f121214fc2a085430fa6224c4f781570aca07cc257849b027e25fc78282490dce284a09fc68b08aa34d4605413b875e37344cb8c3a826f0a344b889bf04d2054410e837b027625fc4c783f3027e37dc3c1843305b60fd43a58751075e373475282750d820b9c013802b026e15f432c85d70b3228143d587091b8104fe1d584471d5a2d4c489413b86f60b5c4fe813b05b60fcc1fa874f0e960ebc6e68997027e131404781ed0d2e32343d58a0482770c443b887e90a96265c173837b07e62f241fa813b004e131461d874f01221a5c2bf8f050dde1bac1b442d7931e097421e8a0508b214646fb428d937e32dc50242878f0637f2134c36b02a208744b889bf07062a844bf8475050e263c14683f303da0c3436483ab1bee10bc3a587450f06281413487aa851b0e0c4bf8aa106d6250414882d705be0a343a783ab1b9a37dc3c18a0505ba27f434a8b19095a27a45a18cef0f610b763c1842f1bf90a3623a8c2b13de16d423a8c2b13de133c02286c9140a2bac08b8ccb11c60fe2143c15112e226fc5508475043a25041d18c2b13de16d419682a505ba0b5c14389e9051a2dd458f8ced085a37dc62e878319e90cb61d1830d85b6358a143c2a505ae08fe3748cec82a305444df41379b9a23fc018813682a325c410e832d050e39f415683e113fa0f441f6815107462ddc676847708e6043407c8c8b0f1e152c339823f1c4e1be41864151865a25fc1f089fd050e37dc1568941131e0e5412e837b16ee1d446e68151140a0fec29c857e87f730ec36784ad146a1a0c17388c906d6239c1fccb010f610fb64b8821d07c227f41e8832d12fe0a1c6fb8e7d055a2504120837b19422ddc5a2898f07221d441d78dcd1bd600c42bf81518bf210bc36787cd066227d452a815101ba22d44ad8b870c3d0f8e33886fa87c30ab456986d91dee30244cb8c0687a308744b8832d12fe0a1c6fb83d1131e0e8c1bd8b7687a327a41ca825d085e2d0c5be8ef8865b0a1c6fb8e7d055a25041c1832d0db227f41e88c0919422ddc4c783910ea2373413a82e7146a009c01283e1068210b41f143e187a230245bb8dcd07060ab413a82e7004a009c1968a350db227f473e8ca1131e0fcc3a88391050e37dc4a0821f08662cec1f083e388aa256c06e8bb90866283c487890910860f141f189e90afa19642bf43e38b7625521f0c3370dde283c00589090a2a248c44988c9038a27a45a185630c22256a1e8c2ad1cfa257c6e683f506f711dc50243359196283a196c3831cfa0ab4752837b0fd20fd423b84731c361aec35c830f8ce21c6a172c60701d22b32146c9fd0dbe37cc42742698e12344a10ec97100d226fa01bc4c504fa00da10dc7390e6210320f0c4090e6a103a0b4c3a30be905860b080690e5a01a40b08771026a2adc0b488bd00be05d410e8bd503c20aa41568091008e364410d421d826a266c1968751008e22420b4c06902c21fa41568553008e1cb4448416180d226da08ac78909020eac211842514fa033e1b0876b0f56297c3c28b3c8193017c743408588ea382a03cc395086101a60678069026a2a9c08a81ef02ea05b42e4803102d101a6067806900f204b40988aa1010a05ac064899702c2235436f8ada82c3032403c812d019e265c4fe89ef02622a8412080690dbe38641488a1c819301e409680cf0f5e032413e826b10f9032603c808500d21ebc63585cf0b52045c0678241019227fc4f584cf17fa325432f86c518ed0326042807902622a842e8812d019e09040348a8f13da228c259865f0d8a262433f88cd119228b44848b5b12a62e046fb830f1579021603c80cf048201a41468085043a38ac0b082690eca373c57187af0192278400689ec84d30a340428219181201e40b08e2b025a033c120806913de0b6c56a8b451b9a37ac13e857d04d227f216dc76b14090a3603c812d019e0904034802900c20b940b18c09159e37344f788d515aa09ac3a189fd111a09a63f889e8810b01e40988aa1025a033c034817700620214604809109360aa455283d1051a1d943d78d4b168a3c4c19a4085819e05dc018807902622a840968069010a23541468ada810b09e40678177048201a43b28dcf0f5e2b3c16d8d4b010a03fc4f880c9819227aa042c07902622a840678031025a0cd4139826909de021219acdf70eca373c06780d1048201a432385190aad0216291808518050bb627b84f509de18a427d428d91aa09ac36f42798f6216b203ccaa703de04540ba80cf154e07bc08a816d006201e40b4cdcd15d6281203cc1150b9e01e208ac0cf05b2018460483f280f32a9c0f7816d019e00c43d78765156e3c4c08a829100f227aa08ac3f91a3e0ebc08a407981a201a44f8856100f227fa067c0cf00d205a413c829105520a940f7828d01a2) (ReplayFast.packedGroup 6 0x3c04655856685db04342b982ec8acf13bc27a86248ac718c40e786508ac315144c745578c121e422a2ce5b1321150677b82ad18f514e62b487790ec219ac2628d510d6a345c37989668a5719ac76845198ec617042a58992837f1d8436b81be89f718143c844d79b3e192a24ec1f91bca0aa223ace151b0511ce2678879179e1d5c4528121053a0a7c4d8445b8eae133c18a8e010a3e0f82223c4470085116615883f48117022c10481ed144d10c645d81f315b110be1b0842a881f1d443a485510aa6108c618880b0606390400544098b5615721fdc4a50d2900f6361865f0f0626443558045072a10cc50783fb120624241268a25148e232401e867b095a12cc4f580470a6634243858a1f13e2381c69c85c103da17bc29343fb8f063a44219899087f31b6c3b08b2e87e71ebc4ae4059893a3bec02c43ed8f8204943e343e1899e2eac2ca8545023e29d210ac5e30bba192a103c20704290f4666888fa873f0ddc584437b876e1dcc4a04369876e0cb673a894086530a4451e430d8b7a250216bc57f05ae160216fc2ab05cd0b76012899e85b7097434142d78a96175a154c60d17110a964908a7483d317cc0f48642851b1cdc50f41fb83f607d441942878cde0ec43a9427d94b225e2134c48707b108fe299871d0692139404e82c700721f543ee812512c508ce3bf878110fd006e00d801f05a108861cf8716814b1c7c052871c843b3b4c19840a5814a20ca0f1c3ad03c5085e5d2843f0c0221b46d2887e841739f40efc6710acd06fe33586b5165e2f743758932836b12b420f41998c0a223c4818e0e82cf2b5c6fb41578b7205644ea41518daa28344638a291576090c6fd8ca3169e2f4a09bc29b1479045636b8ac8819f16d42678ebf0b262eac431811f1bd102f626785b70c0a1ee425a84af195202a63ad889b144a332c5f986a702462c1a03ac6cd099e0a6c3ad853f0aba223c44a889b144a332c4188bf30d4e048c26e84e30cce1994296804f1425010e4bf804313010176493870b0a3d010e3d78976806f02f40908548804f25c45308a9d0c561ba41ed4025940a009c1d18971004a0a9415489bf04d208744a084770f6202a403a803708b62f24315805d047e27a43d180431bee11146c38aad122d010e06780431579033e216843918ba0f6a01bc0a900ea022c4df802707462bac01287b1043a38dc321891709f22cf401b40a9937e009c4b8847704d2009415487b107462bac3b582a5043a25040488da116c6077c0f289ef0c56126c48b823f085a114c6fb89e912b61e0c7404075811626fc013815112e211dc01287b1054a08744a080cf006e116c5e48bed0c5601d421683db123e317421c8df680eb08fc4f486050f36010e302890d1176010c66f8c5c80872424449890f100e16e45e0895b01be07e46564037937e009c0a8897107462bac10e8c8902ce25bc6fb897f0f0610dc01b823313f900de748824119d9009e4b88025054a0aa44df826902a208744a0898f026e27a450284770eba010c4f780270f6216cc0ab80cf02ce37dc3c1803713fa045403a8e910c6206d424d82410e0602a419b40379bee11dc3d88037093607cc04f8bdb12b5059e3d08ade806f1ec46fb803708aa2f8c4ad4037931e1d7423b876b12fe117450c80371b9a2354575854f018a323c1108da880eb25c410e815104d226fc0128a0508ee263c09b89e91282010c01387b102ae033c4f785b30eba0a444fe81150cbe1b0c0fb863100ea253c71b895b129a11546fb87030369055e04581670c8606640ab41b58f06283c748890d0482097445d897f1b321fdc4ad41999912175c54b41578a9a2bac6e685d71c19009e4b8821d1282054413489bf004a04dc4f48a05008627bc3b5898f054a0aa40488b6311aa16d4013862d03da18ec5758adf0bae14cc3a88df71c1a17e46c68bc6804f05444b8821d128209a44df8025026e27a4502804313de133c2da86c9054a0aa43b58b6311aa02440e48477131e011414880cf0f62045413e84c5004e2bac3a7874b0d2e32343d5402793de11dc08b8e37036a332c4a6849b120637dc5738a41004d04564b8821d02a209a44df8025140a27f4361898f0cbe250409b89e9008627bc3ae8477008a0a4449689cd019e01d408b8e3718aa25346fb83950f06283c74889031216243412e8a25148e220c45d8e3f0a8a161428d870f161a20ca03ac4770ed601145758adf0e9637dc3d58a0f0e12297448140438ed60aa42a580750122010c3208d0e80eb1dac23b8c33131e0aa403a849b03e6027c105895b022a18346fb8905178d01d603a8455088e256c6fb8be30f6104fe45d8b8680eb11dc5e4898f0eba0a94154897f0f6226a401bc05d1432361c03a80371bee0a1c4fe413b8b7e299209bca0512820aa44c780e50eba1ec430285b908ee1dac2ac81371b0e37dc3c18b2b173e27bc29e80470bb214cc2ce862d1b1d04de4c7875d128216e407286050be222d466f895a804f0b5c4bf4025937e00941bd82db07e900961468137131e08745a189e912e226fc134815112821d3c1d783ab075a373470c8c9b0d8216ec09d8c0907e604fc36f899705ce1a5c0248027004a085c18881171bee263c507890f0fa6055c0f9849b08ba06fc0f2819909e213e4382421792e209a44df83af075a373464d8151051a263c09b89e9043a)) (q (ReplayFast.packedGroup 6 0x2c2c67689fb091e125c7878d7905111ac63b0877b0d8219f432e8683095a1ebc3558267165a0fcc48580e9110614cc38e870913d61d8435586b10b0215f470d87510a9a153c35f89fb0c520ac410c8eb909dd0fce4ad83f31295193612b81508c4f26ac002895c898709bc313444d875203e438b444b879628ac1278005135510d60728611087e1594525894486432684536897285db10cc21b800f0a8909ce2868cf084db03745af41679382250c0348972827f19d418086fa81e30e6c3268cba801f09b4741800f01e204fc4ca89b50746335c17683d312960a0454589ba827f03c4136800f1d060dcc0b3899912f60e8c37e87b112a21bbc120896903f218344f2813f185d059e078800f1d060edc0b3832104e6112c3bc42739d060a04006899c82cf0dcc40280f1089a3a0c1d186fd0dde09fc3b2800d1112255c05f8ce702cd03c6078826d001e3a0c49a89390ad20e8c377843481e3050c2b4800f089a040465980f104da3a0c1b986ef100a130c380400f801e15a4007844d06e61ebc4028dff1285003e0078e83001a228a007c3dd04e6003c451875f04fe00242268e8312ae26ec1b98a870ef3339c6fb475f84fe3a0c3af8df70ef223a417683d28ef31134019827f083e3a0c2dc8107028603443a787450d2a1de40238a030c0a1e0c6588e8b0a7e22d466f8952914709b42268273001e041c4a8827f1d0626d41b98a8717c637da139c44d01a209b474183a901ea228c4a881f9136a23a4139860d12d2100c47948a385160ea474188a313760bb414083d291473a0c145844d0752004447486ef11462c5c4ab400f82861134136811108a220140078eea89870034444444d889a0dcc26183db04fe1c641ea83a9111209b4741800d115d228e140827312d911361368e830ad226d417684c3089a09fc54088bc889b3a0c2b4826d136a0f6c176c42d08a21132136c26d06e611444a58569085a295a136c26d05da3a0a136c26d0f66298445183da8f6723fc46c857e84db09b43d987af057d23ce5c38d111c211ece07c810d04da0e9c4de426d8f6609fc13688f906e63b62225c3a508960f4a3d9c8f311f20dcc53087b291f3225c74148f39d060e9c44b88e986e60f4a46cc4c307b209fc28645918b220fa21acc9b7117a2d845e188cd129628b4710435786be0d6419b40c38e9a030c1ab84a891a311fc34848a384da37aa032c5110a2a15e2021c065008516162c2804281930324021440f881e010a002c005008522664fc80428e031c0402141298252010a188c311176922465ab8042911f31c4021487d9c9e010a43bcc7500850df61be8042909f27640214831993e010a349c6930085207e5588042900b316402142eb85d6010a3fbca3300851fc656380428fdf0c44782422f845e010a3f4c8d1008501b6188806c8913122402145978b2e010a1a9c3530085130e261804282e70c440b941a9862206a23f3cefd00851f3668580428f63282c02147a39bc6010a3d0ce2f00851e5e5f880428eeb0c4469847739bce010a3b8ce8d00851d7e73680428ebb0c4472a45718ae2010a157c2af00851cb64c580428e2f2dcc02147119c82010a23fc47f00851c363ba80428e0b30c4021448d891a010a381c31110ed1bfe57780428dfb361402146f99a9a010a377cb8500851b961888c808d8b23cc02146a5938a010a350c9cf00851a2e5c680428d032724021467f9852010a332c9250085196e4e980428cb3308c021465797ae010a328c711008501ee03d804280ef01dc021432b8656010a18fc31f00850dfe1bf804286070c0c02143018602010a323c3110e0918ee37e8042864f0c9c021407f80fe010a17fc2ff00850e0e1c1804285130c44144430b86220c2a19fc33f00850cee19d8042867b0cf402140818102010a03ec07d0085117637f804286730ce402143418682010a22bc31108b9112e225804284eb09d4021426d84da010a13fc27f00850a0e141804284e709cc0214387870e010a22ac4550085113e227804288a3115c021437388a2010a1b6c46b13bd094614d8057186e3c2c37287e704a2261c1b9836d0f82314c3e340d781ae2faa1a9c67518590d460fc8a00811f023c104858c813b1c744318a7511b202746c9863485f70bec02141db86a20d4c47d41d983b6076219bc33700851886252857c84cf099c4e042a38546010a050ce0515122a6431084c50949026e0ff809b01420b4a110c393044209141e1417582ea02fc0bb42a38c3e0a8a110c3930786285c12a822080cb01940158d1513f1189e55a80428c4304145e284870af9185670b8650842f28a410b422184421fba300c3a71a390a0614080428bb7176c30a45f588822aa21a4c72706921c722f1c4e51bf213722eecdf707ca350a2e8cb03164109be13780428b8f30e41ed45bf887a3b7c5d745ad9a020cc2176c2ed008516663b189b68b230a6c368840304b224841218b7106e21c3c38f45898eb234a22b9c375159509de13b8042886b003449e42ed886a0bb444b875f0b1215cc6ae4589874a112c5eb881f0f12162417f88f918e916162a688d11d5515ce1768041126e10d42b98be3129515ce2ac84570d0110d6136827f05da10d422b8435085a2be42b4c041126d0bb62288c590d561ebc2b48a6105da09fc43e42ed94c215641ed868105d915a62288c590c4e) (ReplayFast.packedGroup 6 0x284445d89090a410c3e32a803b134225cc03489430a6616f45028095013e2644133893113d61814072800d0be230144ff88b511ca373c56c8ce10c9615042ea81f70d92160c0cac633069206520a9ca05012a268401d897300d2054c15686db1d3a0ccc35d830f0d79054e22c85430caa00ec4d0897300d2250c29985bd140a027c4c88267008a1b2428d8df513e2133c75e804902a605345dc83f31bda0db44d5890317ea2b7466545438caa00ec4d0897300d2250c29985bd10e621d451488b70a430db415483f28a37281432a803b134225cc0348943013e264413386dd13fe2ee401e83f31bda26aa22cc655007626844b98069128614cc2de8a05013e26441338def13d6112c1f98ded06da26ac484890b066221d4441824108b21b2401e89ff0dba1c9c6fa836b13e20bc40248ebc88b3195401d89a112e601a44a1809f1322099c6f789eb140a02541568ee119d20ccc3bb444b855209b445a436d940a00ec4d08973013e26446f6832f941e26aa190c61f07e50876361856a835b1cec3998be881170e543c185d080b728a4307403b940a270404589a100b63a0c04f899104ce250c2028ec913fe268404a808b07e60af46f789eb08b200ec6ae84491a9611ac1b689c3035a1d240588a3f084100ee04583f3057a027c4c88267080a3b244ff8def13d6116436589d112620e54507890f1212242c48688430fa621d444188bb0732112c198821d01c209143e488670b7a2c04299805706e200ec19081f71d950876202821c8643243c484884310ea306c273405b87e6270402d8e83000a0cbc4f5860506423572197c455041e03fc2e78171025a04c43458e65160a01ec6044321813e2644507890d1176242c44187831d06050c49889eb001a27fc73586cb160214cc2db837106f20b266c7865303a207fa02dc09f1322099c4e08095057a3a0c164879b141e1e4c3028d5d0efa27ac224836d01fe173c02d42c99216085e441816786ea3292062c5331b65022e502808b0c1a3a0a045c6d5140a2684062842d02ce27fc04f8991012a0af43cd890f1212242c42188751126220c10b89c1059210144a1832113d639ac2af804713e2172409a808b1d050c864e0809f132210144a182bd08b2389474189f1071e14cc2d884cf05961392164cf07083a111c6ae4217921221d450289a1018a10b40b389ff013e264406880e901ba27ac4a185cf162a38944f884cf13823a0c24b85b11b7a2cca0b3c09f02ce2642062ca05013e264421f80c513fe059e36882571d9227042028943042e27ac2e78e830c1a1e6c587890901a2232464c8166842f10fc30880e9161d0316502809503360af404f8991008a274449882c9042e17e44e08e8308b203143658d5d178e240c484890b121a226c43a888311760c8420289431c4a27c429985b1099e364c3298bf3059607d428d43218bf2027c4c88bc7121221d4487884303363c1c59b80d101ba250c2e78e250eaa27c425687d08593281404f899113d603a4308843f13823a0c1648f071bde2a4c6ae894316ba27c2164c09f132227ac0748611087e02540cd82bd13a224c420289431cd6031436585330b6e35742f88e61180a1e0c43988b511ca0b241628255048a2e7c62b865309ce359c2a181f50a41085e04f8991087e02540cd82bd13823a0c3068459018a1b2c6ae8bc70f06242443a8217080a250c71289f10a6616c46c982cb1731085e306809f13222f1c48488751e0e034406e8df1128627c42e785b118f216020f2c43f141a085a04fca05013e250c0f28040842327c470d8321037d027e32a89c1013e281457a800e813f2814007832f12e60fcc229821113fe027c0858d6513d5027e502832f12e60fcc229821113fe003c7808b0b0bba0f545e08d4313420e9c1448019005a1c7c04f834308061b441ba893105da1e0c6868aa919e620b439588470a6e14c466387d88e3f39944d9831109350796007832f0d561c7c1f984531e0230f410780fd13e608446bb8231051200b401481bd1cca07940b6471f801e0cbc4b9853986ea14e4351434786ca0b9a0edc1db0e3e0d141a388fa818b0eac2358ead15ae270c21080c516511d7e2238cbd05fe0ec40588f0d070e0ce201dc7c71a322c3401d8d7e8eab15f468a854d0a9e18a4261845d113213ba243c54f090d06563e588b083230894509407d8766108c21282fb032a064404886a506fa01f41a0470191321432307c0db1ce6183c6d287fd10fd1ac6080805f02ed196e51488c717be324a2a2c51d189e07fa221c44310ae2212128c0570806035c12845399216220c6524459962a1b5c3b0833308b206fa295ce7f0b96394c3aa408b8b46167c2a8808b0a4d116629c852a87e30ecc5c5403b8b1600ea09ec7630b82152c28c8a5114ca04f45f3857b0162179c661415f8b7a1fd40af43ef86f2147a0b3c7610cf21dec36087010a8a016c48789091086232433e81670e7223744fa8df7015b196c1d58e9880b71d843d786ab141e37dc1d58d4b15ae27ec1588131025a08640bb865b00b602b4351888a82cf1d843bd86c10f5e01a40a1867d0cba1cc4358820f02e205dc55c812d026a386c0b380ad07de0eac1f88d5d0d7e0bb43848d1306d60dd422a8b04815b083c4fd80ad00b6029c5c08e650f1e123c22c46b18cf21c0435885448e031d84034800f0746))) (q (q (ReplayFast.packedGroup 6 0x1c54002447188e2001223bc47700091e963d380048f3f1e94002479d8f520012240c48100091e263cf80048f0f1e7400247678ece00123c2c78700091dae3c280048ed31da400247578ed600122a2c789000909462dd825087fb151410043e187fa0f82067c757019d01d62d8807484430ffc11042638726098a1cec6cd1e15026621e8098847f304c1ce4007800e08fa136c43f04d9128e25188c280771d7401d4541876221f20b0c1610a8116be3b18d6c82b316bc0ac478f872a316a2cdc38d0b3510062008d488ebf09bc3af47798d9e2c023bbc6d1106d1dc613788d084d31d44134476d8e8a280a3adc43d16fd1d562a78a088aab1e342aa43e38f160f8a09bc3ff026d1cfe1d8887684170eac105471f9b46001238dce7d1a09038e2dd80e28df701dc3f346ab801e397a22cc66d08b119562228b268c93003c3b84519801e14621dec3bd137d05860b08cf70b06386a11fc0f3047d18ee13b8b9084430114110434d869a209a02dca0d00b518e63a6856f0d2d18ae0f785c316da16321e7c62b07b508c6118855905de0f3a06dceef01b639ec1e1463789aa0cea227c44f07e5176e32485da87c70c0c1f14627808a1e0c1ca8cae8c3f34fc3c9461b8c720012307c0050f5e27f22eac561133e39d450b456b95ce283c28c85608a8715ec6a388d88a53336c1f945198a5214644df4529901a26fc1b9888f19ca0f520e3c1c707e5149e0228783072a1cf2290c75b07361cf228dcb1f088a2a2461c451986e62012236c93b07e50f3e1188a1901820f3c56844598c7622621aec35d0df5115621b8df6889704142e68d44882f0eac76d43f98c360fca1ddc43d0a5109f631b827d0bed0e0630e8b1a86af199c57d4333887a0e641e5832f81c232fa187c2ad1cfa29ca150ccfd082e1db470d4099941a11b2001c79b121e210c1cc890910ea240c51185b3123626b41c985bf06ce04842948a390482092412d8a3d12ca26ec001834f0cda2e4440c84ad01320a82172c3810935085e10b883e859f1d3c0148c10855f0df413a83368217042c1f942a3886e2af2133c96504c308944b8423f825a3b52112c7af000908463ab8834840f18143cd41bf96f20f5a0bac6051b1d027e41c89030c1d00f603081751db900ee4d282071c750016498809f1322011401d8a05012a00141ff840112e6250c01e89eb14d232742e786c10dba2f2c74189ff04ce0b3c0a989f10a96168c69c81330a4e13c46058d2482a714cc2d884cf1ba612b425b80ff0f362e5c48189091216226c43a88c9110608fc72640ff8bf218342c080bd81fe0fca01ec09f132200ec002840112860ffc4b98a05012a0e4c1338655007a27fc6e78bf70b5227c429f830f07e60eec172403d801a1952002c005017a00f436789fe817b1b24002403d817a27ac01e8a0502a639c44a140bd807a027c4c88267000a1b04502803b0726274449886c9193a250c05e82410786270435585bd1bea08444f840bd800a281436789ff0d821b243358095126602f437583330d6902f650280050d921b3c4ff86c10cd60254763403d800a1b544b94005940a02f44f58655000a16a42e785c1128627c470d803d0076048404f899113a224c41338211142e0e6407081be842304842998393107221045088a230ff222ec4848a3d17261eb46d28dc7198a0d3c2b18a74837f281404f899104ce3b8401d839313a224c41e18241037e28f44238a291b4a33142ef8cbf04c2321c4ff89730cd61e841fc41bf940a025404f899113a224c414882250d761ae43de866b0ce2205c4ff871b04ae0d0c150403d807602f44f58a05000a173c4a185c113e2048432a85330b52027c4c8804513a224c42678473114a228442688d7121a210414e829f062a099c6dd8a17073203846d78a130f26076430487331b15001632a82a31286281404a809f13222704133800512e62abc6e789ff0a6616f44eb8b7f007a189a002c655140a02f44f582a3055e27fc15e809f1322099c4e0894300760e4c1ee82110a6616f42a5844b07e60cbc0df84cd189e317c43d8873000a210c51489ab0f0636c2197c09f1322281405e89eb0caa0a8c299894304ce16f402b82bd055e27fc01d83dd0422011c28c8ea7095a3bb2151c0bd13d60a8c50280951b9e25cc1ab83f31382027c4c8826701fe281404a8dcf12e600ec534820f1b963b840bb8117009204dc51d8847000a28a419743578caa02f44f58a05012a00ec04f899113a224c413381e5108e2074472853314d23b8414d883b026e288449f81d70fc61f1c22a8a40854727fc1518973055f027c4c882671d910a8e32a8a05017a27ac04f899100760e4c02289d11262327432f8267112e1cfc4d7803d135600141f9860d0f36240c48789091086232450b867b01a20364258895904c214f41198a46840f187c157844f054636fc286810900fe1fc42c08207006a0d5a22ac90f108621b205eca05017a3a0a1b6c45507e502f64e08605140a14cc04f899102a6250c133803b0b6e307407483f3061e25cc5ff800d13fe15641ee804513a224c40028bb713560a6c3c18abd017a0886481890f1446210c110430f940a00344ff85330b6e181404f899104ce01145fb8e71112e27c410788350f35054e502809f13223a0c1338dee8077270432a803b12e6268403489430b7a14cc18781531082) (ReplayFast.packedGroup 6 0x37ac2878b51031624dc3d381c4818705a414589bb0dae00c44c2876102c210fc4d2875d085a19ac2ac85b70a66030c3f487710ee604546b584ad0a2637ac287818b038607140f980d115b2299c69540c3875613c43c6818f082e35ac21485e9064e0cac17f80c3038905a6145816913750336066875282e714fc2044161851626ec0b98241083e12b40188985162a05842d4852b0c0a081c6f78909126e224c2e48c010ab905ce14589bb02e628444848b15040e14aa0b9c28b137600c44c287610cd601044b28559135a246c58a852b02c22c8c1e583c30662016c49b80e907220e4c4d188e50b922654240854502ce1d4c22780cd819a10920b0c28b13761b5c01889850ec22c54295866b008225947148da70daa1ad429987091a0e081a088c48113bd010602084de8157083404840419d0600c44c28111126e0394020891b0b7218143648533015617c46f78c0510e622d44728ce1170e192c0fb81551b260652055c0ab0dba00c44c2842d087a10fc4d287a102c2061c0c7837d0fd23184040834082c300c44c289a5085a15140b083ab090210920b0c031130a26942a28111085a05844db843f087a01040238937012a16e407280ab0dba26547228199144601243a6874f085210941af8461090a024447e837d00f6045c1a085a70c7a1fa2024c5590d2a2efc3b984ad0a2600cc0244161926e025401889851236160c0ab8995075615142408ece822305847418bf7136e16ac0188985008a181402084cf0a7e14cc6c5862f0c6218b4364809501561b744d6891b022210b421f89a50a8a05cc50a8a290aba13ec2568731045e18ec49387e90e9e1c240c780050852121424084d50f4505ce29984cf0d9216ac469887311ca0c543e884af0139058601889850eba0442055c277048200c44c2875d022202ac49b411180823a0c5fb86050b6e14cc10389b7121a10c410840ab8062261407285bb1d06181405540418dba00c44c287610cd6156402089371d06373c5fb86050b6e14cc6d389b70d6a14fc3848111083e2eec2568af70aba0dac75a88948223181448d824104ee1ca43ae82071216243444188bb0e462b64325836f06ee18c40ff4041806201044c24049932a16ec0188985086a03940a18049142e210451685651a562d2c54885f90a7a26dc3c285c504f901262dd80e5085a26940c781c5037a17e430c81f30aca299c5c340418b76039433587610dba156458a81610a560ef46f784cb0c0a10b421e843f134a0904745863b0ee62eec45a8513031e00cc5c381f3037900c6007856900921d84018842d00821b5c335817302220b84103890910ea06a413d8a4517220f7c28883bd0c8e1bac35a84cd036906a60b98031085a003c103890b1106059c4b24111822205ce020804902d314ac58a4041937600c42b4800f135a246c02083e505c21e0c0b98909112623242dd84b3150617fc39b8660808326ec2b48a8b1d0500c602487610ad2003c15180d1008231f40d489bb00622a743398f0f045a259436885bb00ae391c25988cd10f228b42718eaf099a14f435f879d1dfd00c60188289117a02fc0b441a98546010463e80490ad209440074041854601242b4800f008206a44dd825184e22c5430182510a5506a61518041006209042b480490d3a2abc54e8603022217141ac41118ad2094400740418ad20a8c02480410ab206a436d8aaf153a0f4c2d4860307520e9408889a316b226ec2598cce8353003c1c589bb03521a762b483bd12ca003c3728d6087170a8c02485590dae0e2c20f85111aad0a8e1ed856916160ef40078241054625943728a8107aa0e9c45e82851ac226ea301c10701ea22f2128c4410c05012674185690b76003c024825102ce181430dce8b11c9156e6e7896489cb025430d8a7084a3012406886c90ad2003c4d6891b1d0614cc0b3860511c623bc6d98a230fa62094216825116162652024c4df0d9215a42dd800f0ab226b448d89650dba09ec7418b390a6610b43028603040e2e5c1f28909121a0dac1b783770f0621d444988bb05e234245c380490e1607dc27384e50fbe17ec2ad869d0d3e375c1d0873c89bf0a2c4dd42a387aa0ea457440cf899e226c5128315019d06d62dd8533054622d466f8ad9036a137c4c2875d1bdd137e2ac827b083e2ce425683e50f0633ba0dac5bb01ca053c2b084df04f606d2151c605135a246c51480991d160a8c3cd856101a2268c2168d428f4f03ec07788bc8c53061c0f841538286054a04ec349013902ee65780ba88af16cc4d8419b833618a21f9c19b08ad04460cd81108107066c04141978336065a0dec1bd07e5070e0e183f2838b07141f941c183820fca228c45107e5186630c83f28407080c1f94205840a0fca03dc07b07e501fe03f83f2835f06bc1f940fb81f60fca084c10907e5041e08383f2834b06941f941bb83760fca109c21307e5083610683f2841f083c1f9444988920fca229c45307e503be07783f281ef03dc1f940f581ea0fca07ec0fd07e5020604083f28c47188c1f9418f831e0fca0d5c1ab07e506ce0d983f2836306c41f9418983120fca0c3c18707e506160c283f2834f069c1f9418d831a0fca0c5c18b07e500163d580048e271c4c002463f8c7e0012241c48300091216242800488f711ec002447988f2001231ec63d0009190632080048e2b)) (q (ReplayFast.packedGroup 6 0xaa429e87330f2217e42bf805382121422026c031136a172c29985c1136e16a436484cf009a044402e404d809a00c44da85cb0a66173c49b85c1136e16a40a680531b25017606185a9006226d42e585c1136e173c49b8cb9099e03ac05483dd0d92025429989ad00ba21c443a88511136289474488b70b2616545f983150e120aa439d87330a8e18b43e281730ffe216c4d18d3d030211a4206405d818616a401889b50b9617044db85cf126e32e426780eb0d9214cc4d6891b179e026c44384570b2a199c02e40eb823e03aa061c04d006226d42e089b7099e32e42e585330b9e24dc2d481271d7a030c0a680ea824f02a401889b50b9617044db80950a6616a4438805302ea1c2474440c3809a00c44da85c1136e133c36485cb0a66173c49b85a9179e3af40a68155013622ec765404d815200c44da85c1136e133c3648cb90b9614cc2e789370b5226b448d80c3023e046c09381611376014c5e78ebd189e1f2c3e3804d0292051c4b288670f82178c1118ecb1bb622cc45f8985144a210c1cb8357078d014e01889b50d92172c299887511ce014c384871c80a700c44da85cb0a66173c49b85a910ea22dc15486c90b8232e44db84cf10e2289418a889b17e621cc5148851024e046c08f80a907ba02544d6891b02ea29d4442805303fa2004414885f11720604234862d02e6268c69e878303c210341d08ae705ed05d643a88b710e628a43048cc50c9634f431681738a8a120400241618236133c36485330cbe374c49384b1096e1c2c0b0887110e6226c51288c717e61a9c0c88e4c82c3133c3648533179e3af428f8149113e0f82093c031136a17044db84cf0d9232e42e585330e1e053c7718126829f1c3c4388875144a239c35483450e49049e01889b50b8226dc26786c91972172c29985cf126e16a43e88ebd003a05241a488e311da226c51288bb17e60c547658058818700c44da85c1136e133c3648cb90b9614cc2e789370b5203ac06181118e1e2d94471834881d707dc3188474818700c44da85cb0b9e24dc36485c1136e133c4508cb90a6616a44d6891b013621e444388bb08ae1f4475e8c4f0b2616544b2873b0e66030c4698a251452238c2ab851f0e161c72061c223015200c44da85c1136e133c3648cb90b96173c49b85a9135a246c18a83570a3e12c476585571376053c4878ddb10860f1c4c2409b92361f2c43380a9006226d42e585c1136e133c3648095197214cc2e789370b5226b446b890d11da233418a809b0186268c2a283ab090203ac662871d085a1c2421281e9000903ae2f1851f1529030e3c182ed198a147c53a85fd09ad02a601889b50b9617044db84cf0d9232e429985cf126e16a44d6891b132a0ef45368121114a11cc4b288a105220a7414f884d11ae24344768841119a0c5404d89bb1922261447e80a90fc61f7c6608ae7102a098a054c8fd03b238542b1409b8d92197c3bc8a83169e12c422d851f14ea226c0fb88b31b0501d60fc88f280930e8c1568385061d0106240842f000900c603a87470e8201044b280490d960a2c4dd8031130a01144d6891b015238a44b08e830e3e14cc4db809b142a28a4303860501862f1c4d1844f022102a674180a90082259402486cb0062261429980c3887a18146d940a980ea1974024804112ca00c44c28045135a246c05489371d0618142db8533018626dc29f84cf032a026c6c58cc1142a18c4317855f02e6319407583c1077212bc40482330efe1f043b781991109030e024804700ea1d343a0865d00822594365828b137600c44c285c90e3e16744ca862d07260a6c2c4872e8153012403a874d0e8201044b28031130a3a0c2dd805701ca1b2c4d6891b0c0a14cc0af81f701521ccc3bf878119d63a2c25788e50ede2c02054c5330c0a16ec072804502ea18b474585bb00ae011c4d6891b0fe6026c0ad8907136d026e2db889d10e635643e884af02d101d6020896500921b2c0188985008a26b448d80c3132a36dc14d8e830c0a16dc299809b107604dc0eb8127136e14fc2678075032a362c25784b5198205a40548b1d1d16206c1e082cc824f160c01889850186265402089650092246c4d68db705363a0c2db8533013604dc08b883b03ae18140238127103a22d4472893f0c96288431687e30b3e32d42e48936824f04dc41d81d705360e4c3658045142a28a402d8e8b18ca2f1c07283c1024e2c743f587ed059a229c42c881b0cce119c5128a06813718143658847109621340f28e8b0f9e220c45d80e51442192c56c81d10135030e3b2804112ca0124365828b137600c44c280450ab226b448d8e830c0a16dc2998bff018624dc38f89b70a7e133c6c586310c5e05843dc84af096a06540b48a15145217c46328da5178e2bcc1df8b070ede22145098199974e20a414a82f9045505a626786cb11a605a20cac5b7099e14cc36586050f7212bc022853f1b16027c02d8a2502d321cc18a82990979058621689a50a8a0eac24080cc818701044b28031130a01243b284051a7637bc4d1842d0a8a0442024c031008225940618db7051626ec36b89850ec205844d2875d0cd6156462681690aaa1e342a88287117a0a0c0248bb7126d05a60618559051626ec0208c4d0b0626540b486d7006226140b0843f134a1d74216866b12ca246c3f487710ee604546b582410a26) (q (ReplayFast.packedGroup 6 0x2abc0078031136a02546e7877b0eaa26ec360865f00ba1d441d283a7036e22f4086895880bb01244b28021006226d42b482bf0b3610b452b810a809b0a447624049801e00c44da8049009a26ec5a388c9121202a4741404d8ad2012402b86cb001e1b940108031136a0174085809b132a0ef414d804d05a631040b3409b959e33b42438a6a80bb003c2b4844114ad01360238569006226d453689b70a961392024c6d500923a0c02689bb0dae19ac00786e50ad2059c02b85330b7a23bc6378825095a3784634404d8092003c3728569004200c44da8057175a094c40e88c70cb617d434185f9021638e2024c00f0dca15a40108031136a0ef458a83a313760afc2168aa911ca2472010c031136a16a42e085cf0b96386c4db8937009a1d840108121132a04444b286d500ae01242b0800f02ce1b9447388ed0ff621d445d814b189e162c6c14049806226d42e585c11c3601342e78937136e008409089950222259436a87610a661014024878305da1e3c4dd86d70cd63b3435a4049806226d42e789370b8226dc0108121132a045c02689a308fa0eac2e58e1b0222259436a811b023e1d8429985a9135a246c04d805d06f21b94061871d0e12012445f82a9089e12042a2817303d21092024c031136a172c2e08e1b009a173c49b89b7004204844ca811112ca246c4d68117023e046c4d1847d013601741bc88430fa627dc02440c3880a23bc472884303ca012202ec031136a173c49b85cb0b82386c02689b7004204844ca811112ca015c36a85330b5231bc02e8b00813700c44da85cf126e172c2e08e1b009a26dc0108121132a04444b280570daa14cc2d48371018631bc02ec8ef095a20940934049880a1f1c64383330902113c3404021809a00c44da85cb0a66173c49b85c1136e386c2d4891b00ba051c04d89bb0042259436d8049022226541de80f9130a1d6c0a4814d1096213444187f911761c9c3d6883303ee2e820a6c533147a0d9c14886bd0e121c7447788ed0fa622ec3d685630fc505263c182ed141e3424481870914460ca435c40f9801e02a4481890b121a288c44188bb0e3a0aa4384810b0d7217741488a4281532b9c35180a88043026c4dd8147006226d42e580210ac2003c0b388e5145217d457380a982161772010c0a9006226d42e7893700ae026c4dd8147009a1d842e585330b8216a44d6891b080a1e3c12b8a77134605443f9881d10e6056c0ae82d109ce008406a81f705220a5c37a8994815300c44da85cf126e015c04d89bb028e172c29985a91236153c05480f90afe12b42738a9f10e6003c326898481f3026c4dd8147006226d42e585f901f2158400781670cb6239207cc031136a153c2e7893700ae026c4dd804d0ec2172c29985a9080a1e3c24e89a30c460fe41d981df18c102a601889b50b9e24dc2e580f901ee261421f8bb88137013401889b5015225940a68149117a026c2ba81548293013401889b5098a05240aac017083d053601889b50b82386c02686d70ec219ac35d86b5046e08b420f869114de12fc37587530f0a31820a4c04d006226d42e789370b96131420f8149050626140b38c4100d9026e02686d70ec200c44da85c11c3619ac35a80110a9e28dc1d787530de61e141928c61022a026c22e40a9806226d42e08e1b009a1b5c3b0866b0d760a4435a8709028e172c29985cf126e16a415e8c5102222c6438e8995077a22f447188ed144622ec51e82a90ac203dc0544147809a1d8401889b50b9e24dc2e08e1b0d821b3c36a89bb12ca19ac628811118422c644ca83bd052222f40a38849147a158407c80a8828f013401889b50b82386c36a896518a21b3c4dd866b0d822c6445e850d0ec230842e585330b9e24dc2d48909116e0aa407b80a9130a283c4d1854507e102a64b28e4915d9026e0a3811480bb01343b08031136a173c49b85c1136e386c2d4805d10e221d4473814d13761b5c33586bb0522030c36a8965009204440548995077a026a0a6c031136a172c29986cf0691017601889b50b9614cc2e789370b52017405489650daa015c1b884e7095a030c47788e511da209451488bb024e0aa42b0810b001e2b9c2ee4149801e1d842e08e1b0dae19ac72581150d6a051e2bf86eb0fdd049e01889b50b9e24dc02b86d5009a10145b482d51376090420f40c3806226d42e58533069102a60548031136a173c49b85cb0b82386c0268111077a26540248127052228f41f583e90ac2118c1c882bf085a2ee41f240a9809a1b6c3b08031136a172c29985c11c36211c4258a2911060d2436789bb0cd602a406186b4824f00c44da85cf126e172c2e08e1b009a04441de86db0ec214cc2d48c210d7626ec32e874d0e9e1b3c1a488ef11ca1f4c4638a290cf619f425684db0482056c6ce83d70afe26142fc83c10f350446156871b0f3e1af2024c04d006226d42e08e1b0b9e012202ec04d006226d42e789370b82386c2e58c4f12ca0174024c0451cde01242b0405d809a00c44da85cb0b9e24dc62789650b82386c62886db0ec214cc4db85a900ba1b3c4dd866b184233dc35a8291132a0ef404d88e3120602a4061c70906de1c8a054c04d006226d42e08e1b18a21b6c3358b19117a1d84007884f130a1fa450785551345026e511889b1bbd017629984dd095a0d2447188e511da226c51488bb0b26) (ReplayFast.packedGroup 6 0x10fc4d280f7021222f4061c3b1023e1e2c524401181a2010402e852f12ca1b2c02489850022243c485884311060f141e482c50e4d0046020805d001226ec0238965006226d400b879b174a0044084881e80bb14bc4b286cb000601244c283910e6a0e541c989a3132a1d9474185571a122424384887502e6151424087d113be0fd41fb89b7089e270c09c81ed0c7a065c2154041801226ec0108eba802314bc15e80d10092261401889b50c12184c05e89371c52015c1e2884110f23af427289b6800700244dd8049130a008401889b5095a140428180030cba1ce4398801101a2005c5c8869712ca01043f4854d0af217ac1fc8617087e2ee404a8557126e1d4c48781031086390c4e3899480831d74415401189fa01244c28021006226d42c0857d1b92153463080110eba1e64487882f008209041278b9112c9010602489850eba008418d86e50ab500462a780c2800713fc28084ad09fa00244dd8049130a008401889b5000624dc00880951b9e25943658041132a001c5ff80f90b0215f42a6805c81f3008401889b5012a373c0038049130a034400b81031e0e22f4542881f1346105c26140eb8efa1e0c14389a2808300244dd8021000624dc2568501012a373c4b286cb09fe13f40248985006226d45ff80410f3610fc05e85810afa0fe42a7805d8b0a1be4630404185361b2c0248985008a008401889b51236240c484890b14462894441813710761a9c393811703ae133458e8a650a4e161c4db4011800624dc27f80951d0600244dd8049130a0114010877b1b9e1b044b289610e3e26dc26785b1124e1c240ba8d9305960b0c53d838e800700244dd8049130a00840a18003077a38a43b28dce8007140c28084e9009226144d6891b000610fc06e8f070082243c008404181ba210c40383991e2a0f140d081a31252072c0c140118092261421f8ba4800714042568009137601244c28021006226d40018a11121200442bc857d07f203dc084879b117a1d7426140119422242428084ad09fa00244dd8049130a00c44da854d18c21e6c3ae84c308b21432001c4ff0a0212b427e8009137601244c28021006226d4032832107f20044630842d037606cc3cd89010afa372448687510a7a152c45d805d136e113c2d980030c962654316804080cb01244c28021006226d42c0857901a2005c084874d1722207c4b2824f0eba0f2a008c4ff0a0212b427e8009137601244c28021006226d419083f918c20044480857d1b921d4429e854f0a9626dc02e80650f361d74061c6f90b09019620385b30092261448d8903121a288c45d864b0ca618b431881fd00ca26540908367147a0a7c3f14065890205cc1b0842280bb01244c28045134626943c183950c3d00460248985006226d406880f7021206bc51588bd060e268a004c679004200243708eb6801301244c2805d132a0e4c32f86c3008a008401889b5135a246c004801100ca04244ac853d0a96187c4db877f0f02133c74185330b62054c4938dd3126e391438784b101d604844508a7480cb01244c289950cbe1b0c0228021006226d448d806512b2152c4db8e831772054c49b4065806203e44da4011801219e40108031136a004445e850d02362234079809a802300240868049130a01744ca8393008e197c3618679008a008401889b51236004406181270f263a4430f89091216090412e853d1192220c446867b071e043c256836b1d06054c2bc8095136e1edc532819b02c6019428b863705cd049e02e810d0012030c4ca80470cbe1b0c33c8049130a01140108031136a246c3be80951d0614cc3068bb90f362e5c49b890906d6054c46489b71c9a152c53282410ea622340b1823905cd030e0248985132a0e4c32f86c30cf201140108031136a246c061861f0efa1e0c4d18e83023e39dc3ad88c91c7a24240a980bd0f3626dc2fc8b6e823f113c08f40c38a7a223406880bd018500260868679009226140108031136a10b401d843f134a1d7404a85450012046c08fc2ff0e7e063c214411b804200c44da88bd0a1a03dc44640098a66197c3618679004200c44da8009021201fc13a87cd02361d4c529854b136e133c2d88dd3095a160437d8623012231840c38796823708f4376833e821b01244c28021006226d43a8810d085a10fc4d2875d07620ecc45e8e0d00fe0fe431186c5055e12140c38420821b1d4432f86c3004200c44da895901823a0c299810d0f06268c1d888bd0212040c088cbb9126d043602489850cbe1d4401889b500421b0c4ac80d1043a093406080170e8a01744ca8393008e011448d87930c3e365c6848909035a0dac38588c91c7a0a3408189b7117a299411b8bd8818739140d6405d8cbe1b0c0108031136a01743a88e43075634f4061895881f3040c04d405d804200c44da87650cf201244c2805d085a00ec4d2875d1d1e12042a28659168a109433b86450ea605cc2a581e880bb008401889b50eca197c3618049130a01144d6891b00ba256429e854b136e133c74185330b62374c4938dbb095a12c425b87090e16160443f85f9125223c46c587830c5a05cc4d1405d806226d40238049130a034410e825d01f20174079809b01ed017601889b500ba22f207cc031136a030e08181090137295c49b405d8eca2adc5a281eb0912058c52787a51a710126010804912ca))))) (q (q (q (ReplayFast.packedGroup 6 0x147c32540118022000c00489bb0092261401889b5135a246c0328937009a2594714806d019e011c04a89b714da26543b280b6819f01040088021006226d42c085f90f3502de2da84cf00ae1b2c3738045095a131468b80cf12ce21c443d88730a7a143444d88430fa607942c782231aa60e642ed8ebf1c6a284a04ac065008200244dd8021006226d43b1854b0b4615f44b380c7098a0252036c06d016d025672185ae80db243c412884300ca01244c2804d1c5224dc4b28095002200244dd8031136a09041e1839112ce153c03686f8816f242443a890f104a01940248985009a38a449b8965012a1b2c00489bb0cda13e401889b500ae01b43f484590d2e12b405b8e4312ce152c4db80cf899e16d427140b79216220c48788251086240c51189650d9600440248985132a0a6c0ed893f016d01360328937001226ec33684f9002201244c28045004200c44da89ad12361b7456789951c8a0e4c04a804d1206243c4858a231086220c50b83c301c209043d08691008e092437586c9071e076c1bb8daf1ade0724663846113460014741813d0c85013601889b5001226ec33686dd00422b3c4ca8b190082004402489850f36283c2fc89a31be215ec4db850d04d601343834065801226ec0108ebb0dce01040088003001226ec0248985008a008401889b5135a259436580650eca3a0c38f89b70a66133c2d88dbb10fe21942f1887110ea226c473816708b2390c76a8967022e14f42c9406592ca1b2c0248985132a049c4b28995053601244c286cb028600244dd84f9008200440228021006226d44d6891b0fd2116403287450ea2351c2fc80cf117a04fc07587090f2a240c1108a251b01033e0108041018e3b52032c4590cda0194137850d1715019622c80650a1a02544b3406586a604fc1b282b880a7185c54b40419d0600244dd8021012a373c0688031136a0104561810d00a5010604a80470a66259401889b5008215340088003001226ec0248985008a00844d6891b01d6019425685ef0af234e42fc89b70f2616c451481691b1d01960208031136a153404a8049130a00244dd866f1dae011c4b286cb01a200440108065017a1edc0a389b7121221d43e840658a6625940248985126e38a42de805718c60f12020c031136a005c0688011000600244dd8049130a26b448d80650dce19b407980bd01ee042449b88bd019e03e425686c90a6601044b28e290b7a015c273887b10e6210c5148c3f0bbd03e649b8049130a2e4426189651c52059c12786e51abe23ba067c031136a03cc08480f7117a02f449b80091376019433680170022000c0248985008a00844d683210d9203e45c884c30af235ec4b28e2900da14f44db824f103620740678e1281f300244dd8031136a03cc08480f7117a02f403280d1095a15bc07c89950eca1dac0f140f98d92011c49b80110092261401889b512360f741c98e3d0b5e0f144db88391082133c2da88a50ff221e41848ddd15fa0d8c14f820081e700244dd80650cda00c44da801701a201244c2802101f212b4262856f0aee04443d086dd021e03cc45e813b132a25846918a1112123a0c0a3c011001226ec306809501d61e5209dc7650ed61a12087c009137600c44da801702221e8436e89650d92011c0688049130a24dc0878e29021a015c06080bf0276133c53685b5132a138c3b2887b1dca210c29d413b806226d44db8599027504460888e82824f1b9419141118d92004400489bb0042183404a85331b9e36cc4b240f9801226ec34b8b910fd225943728e83071e298c3514065806226d400b80d1001226ec0108c61064a019407c87e90c721a5c11783811c66043630689650092261449b8e2900e903e60328031136a005c07c810d020624da086c011001226ec0248985004200c44da8821177225941c0874d172103e60328011001226ec0108031136a03e428688bd070203cc08840f980ca00c44da8017001226ec02489850cde2e4434a89650d823a0c30680c38a662ffa032c031136a005c00489bb0092261405e80f70212188c49b88bd0cde12345c889651c5203e40324011801226ec0248985006226d421f89a50eba004407b8109117a12340614011809226143ae89a5087e10b400489bb004200c44da809500ba043463083250c461602001c009137601244c28021006226d427e8011000610b421f89a50eba025402e8c61021b11643c5873f0a1a334a02ec3f9152d000e00489bb00423aec2978003001226ec024898512ca1b2c09385051d061e6c5cb8903121e24241b883791446210c43a80b700ba38a438f87d1136d01764b28e830a5e049c28286cb009226145cb879b121221d41b883791206288c4878843016e051c086805d0785051e365852f000600c44da82c7008e1f4427389b70b7a382449b40b792ca01244c289ad123626544b08393053628f447d89c70786075c05b8418824f14bc00181270a0e242c3cd412792ca1b2c086852f002213f400489bb004200c44da85f90c2616042bd8ac1152e351c262850d18c21fa408f813f13461c243c18d08821b01044b2810d0c123a0a086c52f0d9636ca008c049130a00c44da80110eba01044b286cb021a02f4741860d0a6236ca086c01100922614068875d0082259412789371c520f2c07cc83f0f9e01b2008c4fd0092261401889b50022) (ReplayFast.packedGroup 6 0x36546b441758ed227ba0b4c2030312070207dc0fb01de23520b0c70b17a5056e03f88d482b31e6c53f89090e622e720aac39303b607fc0e781cd07cd054e07e8b0a829f12040a741518e260f8a0a7c18f0849053625685f911fd052e13c8002819f24b44f78561133e033c4f44149854e1ba20a3c54919a104f60988085056e0eb41fb413b888a15142454033820a17343b58033158104a621e837500ae30d2093c00f0a32250208fc7090009026e227809b0092024208ec545090600141ad834682372cf419d40c1874a0302019c61d006503ae0758090823328a408c879a8183114406040e58a8a0392060c0c10136024208cca29118e36b43c8868709721e043c18442822b120422f41118e2a0012087c43f0c2216ec5d1410d889e06f4212851700fe24ac31240ff889e063c0c3862501220bec33f40f9882203ce2f087be81d7151438282fb009210841d981ab034e069447f8deb066d019603d81c7037a063c0c586250cfe019417f85668023061c00840e58762047a00bc18f002e070c559832b0841033e072815919c503061d28048816f188c04081c6815f329c0c380908157084c048409d8c1e26ea04dc545090a0252024c5450906012204ac44f030e109203bc33d067200b40414051884e346402881190f860a4c12382d0804314b4010406f88c633446ea806e80e31b3c4fe406d8ece1c4c3b5835d0d7d019603b85150a162d341a0405385061174094404d86e60e1c23b849a80930bec21140418892126a01dc18b038100d650b841d05b900ce30b85cd020a002c00a801309521882018c061005f11ec23c809080571e143b584d08043182c03884b10a0d005e03d81c28023070c18f84208007000c4df4009817a2dba001c031136a0084024898500060024008802b002e107c4dd802f00da25947418ec901fe38a2017c009000600c44da802b002e107c4dd86cf01a2004402489850042014c587402b802200240018021006226d44d6891b120216042be85f90ea2152c2a689b71c3600ac2868c5112ca1b5474185330b6200bc6d986230986047c63089bb13461b9c3c18035172e363c258837107dd00ae0158e83005f00c44da8009004215f42a589b70a9a16042fc8011000601244c289ad1236066c29985b109fa145408a89bb0d9e2ee43cd89371212242c4868c9d1192220c45d89650692315c32582571946147a015c031136a0024010857d0a9626dc2a685810bf234540088049130a26b448d83210c4614cc2d88c610dce00bc22c802b1376268c3678783178e363c6848909121618c4317870910ea2324441809d09620102015c02f006226d400480210afa15342c0862318c21d44227802b0f2d00be01889b5001200842be854d0b02188c63083210a96386c2fc8d150022000c3b0879b1216220c0b389650e262dea015c009006226d401085810362061c2be854d0c4631843a889010022000c024898508b20c0c15789bb08462594764848100c9004600480030ec201244c28021006226d4216843f134a1d7400889010b0215f468a805d0a82188c2a58c610d8a386c389802b0d7d00460248985134a10fc21680090006008401889b50022042407b8579117a188c1fc81af060e3182015c5450ea21434214842300fe079c157803a80231d24216843f134a1d742a081090a19002601584ad0092261401889b5001226ec367802f0bf2143c63083f9087e0042017c02b004200c44da802f0066130454b8c60805f00244f384ad0006008401889b5099214440178095009a19cc2f2811b1586026a04ac049130a008401889b5085a10fc4d2875d02360bfc08f833f002e3482026c9bb0d9e000c3b08049130a00c44da80351346025402689650eb61fdc28685450ea502560018049130a008401889b500ca2abc7148007090222f4158845e806b26ec3678003009226140108aaf12ca0cd46fd402f800601244c28021006226d46a380c10576034445e80650762268c4d28bfa80570024001867109e612b40108031136a26ec01785f9006a1324692803300561c4c70d80030ec201244c2802100821ad435f88cf0db6210c4b288f7132a0acc0268e2902ee3a0c701860d015501360248ec91309010600187610092261470d86cf0d6a37ec36d8964805f00bc01a89bb095a1b3c008c0110f3500ee2418481056900460018049130a008448488c91bf6004201ac4ad009a13cc0248985004200c44da842d087e26943ae83030992349c4f38109006a1d440e38337015e108a017c9bb095a013400186710ec201244c28021006226d42b68753008210b401d89a50eba15041d983031bd622f401783370d9e0dac3bc88e5118e28a46d64041806226d400184ad0ada26ec02489850082082c4ca86cf012a01b44b2409584ae0472036c00300422aba032caaf12c101064dd80030092261401089a30f060102029c2570021013600184f3009226140108031136a1d243be80091376349c2fc80419a06004655789648013000c0108b148007000c3b580108007010400489bb009226140108031136a000c2c0857d1a2a17e42a68c610c3a145434786c10dba14cc4b28bff091a1c02001c041000600244dd8049130a01140108031136a26b448d84ad064a011c54b805d00a61b242fc85e70a6634e44db84cf0fa216c44388875029e289445b831518ae)) (q (ReplayFast.packedGroup 6 0x3b2207cc43f0c1a1e6c4878843080206a206acb7103550296000800306da01040a5809d014a10141128c0d0f1e27a46fb80eb0a8a039424c838706fe01c40dc80a982122352052c00100060db4020814b013a02946fb847101ca039c10282130122026c17d83b3044a108446a8971034e0aba052c36d0f0610cc1ca8a0f1206243c485890d144621443138843110622ec05480e703e60814109868b01220894012897105ba24b41a18395008a175473a8cc701aa03841e18241049a36bc29b80a50d821b0c20a40e7893608941c1897081530db42308477005e293403d821302f206f411280d10ba90296052834d01f1023e38e85e7023d01de31a871c8083010400181290ac2000c03b8225013a052c306843f0f3624244648c991d920004001846f015a37dc496809d0da2095c0a5860d087e1e6c48488c90cfa1cc464c8e97034214cc1b880a91a1101de0008003029602741b68225041e01dc6fb854508e2039424d80fb00e101de3c78a0f08de242c23b888309360dac3bc407186da0e1c345837f030e06e40ad81bc8083044400185610252010400182610002000c1c180711bee151423884470e0a1a8411282ef043207bc10489e900920bec3a883b3084219940cb821f00ed01c600180010706052c21f860d013a1e6c48688bb1216220c48488c912061e0c1ca8627044a24b44f480710ef214cc1a4871d02821d9c054824103f6193c329862d0b5216c476089ef0b42023c5b68163054e0b9a054c83d01b220f4651867d01ce02a20a0c071029602743cd890b110614cc38e892d000600041c189091192240c51280450cbe393436f80470e1623c433d8241049a0a3429e82e913de0a443b485c30b3a31b431684d91b1d04a6112894082230004001814b00820442075c36d08e2126c238836d040a084c075411186da08944b8894113d20e0c10780bd093602dc291802f00f6300a037c38704260192025c117028a2a8a014c7670ce21c4c35b402182220242000c02106ea0274368814b000211040cc40018296027401083750da2094c15e806f0006114c000810b00522c2c18e8225005b25042018aca800301bc00184530296027401083750da2094c0008767044a273449689e90c0a196c61788e5145a311c3bb8531005a25042dc89750096267c23b8ca105623174585404b8c0a196c40e82530806012c66488db046618d427d88cb199900b6010806f00060af4014c453041e03f41ea8d4307b60e9c1448029005a05b40e381bd0bda2cea047c5c315c62b94047817715420b7c0f740218006052c0948021044a009e57a8940804304a404e806f0006099c0008767029608944e6892d08821834351890912162324441804113d2009c0828445092e123c1c68df7033e01c40d087830b52170c2998021073e0dbc68489ef1b1e1c24316851f000a328c3a58d7c825301bc001814b013a114c11280d3804e00344f440ab840a02aa037c003044a158403780d3029610ec1ba81a081a701bc04e85610006034c11282bd12820dec09440d380060894001820f00de0af42b080010ece052c04e843d01a637dc2a284710892126c1888ec908de0eac0a7811516ba3124076c6430eea05ca069c561087a0274037814b0f062afa037c56100de000c112843b013a0974000814b139a24b416e83930d46243c484890b1086232444183c901ce036403881a10a66328c33e836f0e3a02a633188de80df000c037826080e70894001406f8006089404e856104ba10f403780a9107e284450d89090d9e2cb2037c43d013a0b7400080030296083c02089e9017a01c4299806f1bee11c4224849b06d62a845cb81870bf20702037c393087a09743da83c9028624b44e687830ad6365c684890312120dbc1bb885111920b6c651867d096e18d433188e101da1f2c0bf8465043501060a5800d013900060b080410006052c04e806f057a094c3638225139a24b44a08b4701a60dd446788c908a620bc412890911ce2b9c5a78777073e1c9c6fb870b0a621514238813b074a221443f842505e6270c3ed831700e600040258b53133d034e0a086a280df197c3618159044a25043518441121201bc4648df70cf61114259802713d101be0fc86c30cbe273449682dd0d4618343c1839b1206243c4858e91144a201c441824b04be281c069839f00de1ef4526817b0fbd05661338453044a250401389e90b7218140ac8df70a8a11c41d28425030e062c55083cf034a126a0acc6c3086e12cc0ac41af873633446b741ad81ea041c27b41ab8fc608fc3ef41618082000c04e856102c2089436382bd06f61d6a0c1c44913bd058604e80410006158412e8e77119e210c11280a98ac20b74012832d175d010604e814b00822d1c46488e702cd0106133809d0296000c02086c30cbe06a43ac8533044a24b436f800d13d2060c082838d015210b42228495035625644818909121624346fb85c3144a200c4648883117627bc5c7867b0e3a08542a3829d02c101062b0814b013a39dc46489090d4601020d5c9e90b5216c47608ae515c60bc2020c09d1cee232447389090006052c1078779141e0dac6fb8471008106a611282dc811b018404689e91d8227bc3b4862b0b86307c33a8e9305ce08c43a941a3887a081a0d0c071033314cc6da41918a8a062c3a984250852120c37b830a8307) (ReplayFast.packedGroup 6 0x24b43b38033008a073c2ac81e302c2077c0ad814900560414323853305421ad437384f70a1a386c05a81630b060ecc6fb808b0f062b9c124825b1212243405f87c90e7a22ec10a87e4806f0c344a0836900c600dc21f8433009a03946fb403781a214cc49680450ab2285c41c88411422288c3fc88bb12120aa46e38cc51b4a013443184ed0bbe088c07281731bee200c66380370f5a28f447e834f0fbd018e031843f086637dc2a280e500eb03ac24c807080c725041b4806312e2062406e860d00e906264a0806312e2015c36a8533061a073c0cd822b025212b4273887110e621d45118a2911ce06220cdc94100ae1b54299830d0ece073c3c2854d07f21d4c2bf823d125612b46fb84e719b2283a031c9410ece073c0f181610706086404e8bb9005615341b6818d0ea60bac11d8063014e0cda014c237041a08cc3b381cf17ba129c0dd813b034a1dac389835d00510636286878507f2017427a85d7031a18f42fb415980ba05642eb418986d2066a0acc54b06da073c3c283f90c7a278c2bf85f7047a05640658189094a1a2c11d83388337076c60a8a9a820b078c0e781df02b61bac0a48646813b056c0db81a4807f1124381403380e626fc04e856108da0e8c73e847719420fdc158824b020a00fc096880b09ea13bc47a819b0065092e1d1820b08da11044a08bb904f10006742800080a7014c000424788b20002121c2cf000108fe28d8000847b34b400042398caa00020dfc1bf000102fe05f84a28087010c000423785060002119c277000108c638b8000845f1be4000422d85020002115cef30001087e3498000843b213c000421b9132000210cc5710001084623f8000841b09bc000420b8dde0002104c0bf04c9081e41880008407265c0004201850e00020ffc40f000107ee134800080b302fc02c41f9817e1eea0f6cdd9000102ee05f80ba83d72cd400041e995ee000201fc03f0001079e4ee800083c71b6400041e194b600020efca450001073e3358000839b2ce400041cb817e306a0e4cc2100010716497800083872f9400041bb8b2e00020dbc7a1000106d6772800083673ac400041b1987200020d5cb79000106a617e8000834b0c9400041a18e5a00020cfcc7f000106663888000832f1b4c000417f891a00020bdca99000105ce05f866882c7259c0004161963200020adc695000105663448000829f09ac000414d88ba00020a4c4bf00010516346800082831314000413b8d1e000209ac691000104a634b800082331a6400041118cde000207cc6dd0001030613d80008143153420b409d800600042b0809d0cd615643b38941018203e422580330b9a0a1413880a10a1a0f343a940f9820a03e400083730e3103e64b880f70a72114a07bc0011512171a060c001020a19ac36c8b1904f6376474d83fa8163000433588990ebe0f8c058850d0d5a1d4a04ec9bf0182158404e899f080609e457a860d03f223cc068800102860c343968df70a6610e44eb409d8002267c0a1866b08a6042c006876701ee115402b8279005b0dd436a802d061a14cc1208db318de05341ec400d8002042c300844d0e2e235422c8d2d001a027207bc001074a15141ec84870ea5034e24f851d10d607f44558614818300040a1866b0ac225c436c8b1904f633941eb81491aa902fe33c8000800f01a42e18135000e204426940a980de02dc04ec3f909a10206112899e80230db4008868a80df071c0e0808100fe062c0c784d100de2352049c27f020e0f62037c78b0e7d014609183ec809b03dc054404181220bec210400f92e2114c54e8c5d15020f3a006c10b0c4613043d9400180060004020800f001a267c448875708ee0e8c1fb80bf0c921bf2006c14b0222013404e80010082003c069800306e600344f48093080607e430680d111e501360698111000600040208373001e052c04e80510ece03044f4806f063a11dc65082b3056231741ed864916c6084c02640c18006000402083730216024a052c3f90be60702049c3db14c21922037c3730ab2024c6fb86ab00dd024e1db86d10c0a029445a8ce1108e003c2dc892d139a0dcc3c1839b09f6242444988c912ea12ec12187c119a2204c250872b196236ac67c4051801e0af41b9809300a20c743ab8ca1138604ec6fb8783018203e44f440c18da216e427d890909663352028c373001e100c06089e900a2042c6fb86570a8a1bfc0c5864881830a6c201865f0da2003c4e68373076e156430280a5108e234c40e8259124204640948df700df01bc060412988061e0c1cd814109f5046614d84030eb2106c00789cd18ba1aac1118df71ab61bc2049c00f139a0dcc1db846108e211dc0178493092237dc4cf809300f604a42018051801e27a4085839b0f061b4449689cd0eb2046423181410f222d3c2fc87b30a8612b42d4805082830a6c3ac8903121e24244858a23104a2324441859082530e6c3c186d10c0a13ec05289031212211c42888c9097612844098cb10e560344386841303790466007865f12fa211c4638a290cf613ec3c884ad13d217e408587b280a30e6c201865f053619ec46288cf1446291c3e98825198e0fa420d825900a204843f040d3800600040208373001e052c069809c82230004093804081f3042c44840a5918e3a5c08c40418ac20104001814b013a029421f80f9080a))) (q (q (ReplayFast.packedGroup 6 0x25c41ff86051bde34ec216843f1bee151423880e50bb223cc36a81f303ee126c1c3868b013619047458c27000a21cc47286af011d003e00389e90c0a073c15e81e3006208e4060800f02b637dc03684ad0f0610e44a087990b72037c48488931a5500c600389e90c0a27344968561010e0cb4018843d034624244868893117616dc2998c6515b2192c0e8803701d21ca4303804c806f158400389e9010e0cb401881a3121a22ec3b385b70c0a14cc325862d006e125401e80ef008203ea01ec1e303d2010c0f78767000e01ac70d85d3039200f40b882a7012204ac46a406b808607bc2c68077040604bc639806a80ef010c0f781e305e207140f4806102d60a9c46a806b805e02440c281f0806f15843b38087065a010c0f78031000e27a40d189091126267c1c981e30c0a00dc4f78e1b0ba6157c0e4803d01a200bc5fc8176806f27a40d1890d117616dc30285330c962b640e889091126319421e89cd125a160c01b8e5d009b301412d8249115100de03b8df70f0627a40d1890f105e240c428843d01a20efc0358037040604bc639816d005e0b8c24d4037806e0132035c1c1038e05e40358b48809b079c312403789e213e432381190a2606f42f681c68063010c0f781e3070608cc01882f1038a0324223848f00c20a9c46a8037012206ec09581930099021e2b0800713d218144cf80870142025e074843f0b6e3072043c393000e27a430289cd125a10f40d18099121e22d44728843105e285c06d880f11b616dc2998ad90c9607445f7808701460ddc04b83190c69028602181e3000e27a4302836d014207bc01840a186da08cc1c187670ac2078c00381cf12822d0c0678f071bee1514238821d0fee07fc11585550ea6235412182f0813b019407f408f811e1acc05d408f839e1aec35b84cd0e1235fc6b3837107f900c61c182330d4200c417840438ece1c540214077841e11c424d8aa102661904314406d800e073c0f581ed01820aac153815b03de1294358810103d2017c2e98aa1026605b2020c2a7033d00de00381e304660e0c10f803705d2144c279811a806f001c0f18383043e07a42634017831e005c019c213040a2acc020400780e6001a014cdf7049e022a003c007000500862fc85ac800f09e401b8021000e00cc21e80251bee1b543c188c0800f11dc01480070ece073c1d580a10a8a045456b812d026203b46a04021806e11dc01480ad000e1d9c0e780251bee27bc36a85b10a6600843068a411216243444188bb0c9618b4036821b04561c743c2811e80db373429240218052083c010405588661e0c1ca860d148207942d68f07120622d400f824501b2214462b86530f8206740fa8411081a0d2c3e34021806e11dc01481cf06da008424d822b070e086c0b240438556078201bc14b006e267c0218df715ce243c42189bf039e00cc1dd897103c60584014876700aa041438a814f040607bc3158b6d0a1a386c0e482d902da031c3c3875280ab078c01481cf0d6a1adc67e8e1b055618aa021c0370066267c05a85450ece073c0f1816100860414389814f0a1a1d4c49583b3034a13bc323813a8087073c35a816119fa037470d4037806e00cc04789bf1bee267c4e6892d076e1d9c0148559039e02c44b886d508de015405e820f06da008405b822b00560ed410d871300da04fc2868e1b094e1d4c2e1812f019605bc0de80a7008501562998433072601143068a4103ca16b4783890f108e21cc472801f048a03644218b3f190e2d9c3e488db10d2205c4338055013a072c2758076813b139c27085b1093d00861b68020811f00cc3b3809d12e211bc29980030ece02744b886d50a8a27344968029039e11c4223870516da023c115821b04e62352047c4470ece073c047802103ca2392010c029041e02f43b3878507f205a405281c700f600bc0104055808a2cfc02a82c107a1023e2a2844708e21c142a685550ea613d4047823c813b073c0f181610466081c3fb809d0aaa129206ecee913c502ee0e786bb19f61ad2058c7670052073c0f1816104660e0c04e82f105d215343c2806105560a9c3a9802f012207bc27a80cb018e013631f81f0805301cc0148033128226fc026827907ba0b7412784050daa15ca026c9bf04f2250401483dd05ba10144df8e7d039e0134115854d01421e146fb8753141e37344878141046e210c0ad8a2b01a203740ac404d87ba0b7420286d51cfa073c10d8dcd00ae16f429980bb0ea61df40158545016205fc6fb8241009a10cc1a840bb8a9a14340bf82b1041a0d4c00a404d809a02ec2bf81c3095a37dc2738b83066102ee2fc85eb0c4616b4268878b1bed02c629983dd05ba1b544968045039e04a425684e710e221ec43988431452155c0588df708660e541988a2b1b4a371c12a8245017502c60e78129029204d410d8dcd1cfa028405884d0817f050408482d680c70ecc0c84029939a00a401bc279137d00a64cf89bf00660e4c1b48037048200a406883c7108228443fc890900c602fc351804c817f053c05a4063928208cc106897113ee0132014c02904820e4c1b48767039e02d4101854f011617446fb877d19e100a61208941046625c4014843f06a100a611b820d04820da40c6822b0052051416b85f90c4616b426881511bed00de019839306d200dc03180b592e2085c1dd4063861a) (ReplayFast.packedGroup 6 0x111c073870503de012417d874507660ce421088d50456017c2f9811c8023004401284770eae01a402080650051004600386c9133e005c34d8007002e0af4371899f139a24b40088df7086600640ca89e9017a16c400384cf08660a6c1c986c9008a21146dd8123004221c443d8873144a210c4128a290d4e285c00d8cc5160d0086003829b07261b2442284cf004614cc6c987d11afe013c256802100a1008e00384630e1e2e52010c223048a008402d4019800e10cc14d8143139a24b44f7822116262f1a008c36d041e00dc2388011017a188c1fc80a90d4a08bc0db4017800e267c1c981430a661b2402289cd125a25c4030843d001637dc57387830116240c487890b121a2e6412d824914462144421888311760ddc1898a1716d6102c05c815503aa03ca005c007041e14cc36484710a8a1124172849b06d62a841c48b97030e02bc0dc85f90c0a07041d888d5020627a2000c00712821b242b08001004a10140058375049e2b2a005c0070a6625041868025080a005c15e86e30eae2734496800b1bee0e542198019121a21046628da507320f0c64385de8033001c4a08d3b0f0610cc1ca8533061a101402b86c9139a24b402387f910f222ec2738d9313de3b045078903121e242c42888431106024c1e18a2b1e2a2884122804b1a3236ba000c0070ac20c344a08533008e267c1968017000225c4371805714da0a6c4f78769003237dc04280228033001c4a08a6d13de0a6c18686c9008a273449684331a763b0400c884d121a208c6638b3f198a36946e382a48033001c02b85330d921fe443c88bb1102139c00c8903121e288c42181370096285a011c00706da1da41c9830d12820114023847103fe008c53c81170b46169c2ec86410d1603aa011c54508e20db438280d100ea2d0a00ccdef198a36946e380590ede03840118072802f09b445a82a88003001c15e832d133e158418689410d9227344968001003211cc4f78769002e37dc5738a2f012100662b0843d12822734496890d108233146d2807107320cbc2ef4017800e11242a2840712822f344f4843d061a14cc3648045139a24b445d84731d82080403188d5003202fc2fc85bf0f362e5c3258b87010e0924481836f03a2288c06a4001800e0af4196899f061a250436489cd125a011c0008df7006611cc0ba801680671e0c2b08433133e0e4c1968941008a2734496884d10aa24344208cc7198a36946e3807107320f0c44289db1002089c02640178ac23a8c003832d0ac225042198def061a267c49689cd0d9211cc76089ef11761fe43c18393008a01c41cc83c301c2012c0fc87ad053a199c1138a3d108e214c51488090816371c0a34001800e0db44a0804708e2151400080330456063c00b89130bf20fe42f4810d0bb22f9c0674065800e1d5c23b808e8083001c107836d00d5002e003836d0eae11dc2a283ab008208d432886590e0a019404a809b001604e4055868b00f6019c27780b280030db4382838304660d0403e807f000212940944061800e0e0c119820f06da1a84017806100f60b9c26a8336812707dc62981d302b9024600387830ac210f44cf8045139a24b45d785d50732096c12489db197e22c43c98903121e243451187d31176331c0d7853503fa1eb40908614811f15140c140878a6a325a042c43d147501de21e8d08806708cc0558033034e1f32039cc17000d01c64a080250ba901be00384770eae151422389de80db29041cd8b1080230db40088017045501ae24d837f027a1a2a01dc03b0e9e044404984aa806711240194065800e11241478e370469016e2bf87430afe23fc3a687490a9a143410d8247029a3aca007c3a901ea0f52003c073137e09e44df800f000e0e8c01280430a72082a021c45318fa2c2c07a81b0800f26fc13c800f004a1584021800713d21814029c6d50185010e4df8279137e014c00389e90b6e18142b0800f004a02b46fb8433008603a436a8e611e0e17c41628ae080a7001c4f486050ac2003c01282bd128226fc5a1837b00b6015c6fb846b088e19642a2815f021e07cc02084d1088e11ac1d58651051e0254057818b0d160194029811280b725040078025000e34ec4f4404d83022daa021c00f08ee083c0348e7d000e0db424d83870d1627ec0428ab90e96174c32080050d6623aa005c199001501061d5846b089214a2007c9bf001e09e201ec45301fa03da008c44700de004407d82ff041a0ce201dc3a901ea08c2018c0f5007500461c38ab30021003e4df800713d218140078971006200f402086d50a661e0c6d98df7085a001c4f485b70ece18140e78545074a11c43a980cd0aa607ec0b380d10c3500f61db8971000e27a4302899f139a24b409385b90806015c57f86d50a6600f46fb87830086243c484890b121a1f4c41288751126220c45d888101ae313c0718ce1052e0b441a4820901a608a429f852080871e0c27d40419cf2059a01ec6ab034100c60078971000e27a4302899f0ac20ffc018824f0b7d00c6007803112e2267c2b083ff000e27a4302809707fe011400389e90c0a273449685b70daa00dc6fb84330b5a027c02d8be1144622d44728c87167e03c462187c6806f083c1b6854508e2039407d807100de0274086403192e2158400389e90c0a25040678bd1133e001c4f4892d1282055c2dc8b430ece)) (q (ReplayFast.packedGroup 5 0x2504371840314da27bc00689e90bb22bfc3b6800f06ea21bc0b3400f8002114c116803b0365003600382250a66002c15e86e3061a2504000800f08a60032007c00714da27bc2a5876900ae100c4e68001008e0aa424e88bf022e20942d3839d0c7a08b40db821909a100364a08057061a0004006810b001e1154016400b8016000413382391bee10e41128bb9128100460bd880d01ed003e00380010216100c14d86cd114a27bc2a5805708a60e941ec824103622c9401f818b1036208c5468a230ff2045c0ae83eb03e6118401889130c4606d4009400b8002114c007817b03560f6c0858107035a073443084ef09ea03e42684001844a000413c4009800e1b2426785b10a6621e46c987d1003a00e43ea87d719a200243ee836f05ea1c3c14f835511c61c82004c12503b9000600380010a661b242b08047001210fc30680110d462ffc4818909121624345cb8a2510ea224c44188bb06d6002c2d485b70b6227a476089ef03521da4518896b11aa18b432781f30f4a1e2424d820107e5004600380090c1a10fc0088533139a24b40238015057a11bc1ff8d1b00de37dc1ca8a410f06240c487890b121a21444218883117628843298c5703ea02243e3885d08d210340be819d190e01e200ac0070012011c4b8801704660e0c6fb8a4112062424485890d144a21d444988831176002c2d485b70b6227a476089ef03521da4518896b11aa18f40bf8211002a0c04015833b011a020a005c00705ba18340a185330d9224b4329864b18ae07d40058d930fa2007401c87d506921f72005c0070c5a10fc49689ef0ed225ac4f480e9180a2ecc3198737115a281c2134009800e004429986c9003210f400482bd08de33cc0328f088013001c0088019087a083c29986c9008a011c4b882dd001637dc57387831206243403b8b99113622ec384870f0e160dac1bb801b0b5216dc2d889e91d8227bc05e8009035201743b48a311d26163431184d111aa00bc0158c1f0609006e0038143139a24b41648b130bfa18244f78a750a3e133c09285948033006415e846f08ee1d5c020401992e200940304011800e14cc4e6892d008e00443068019133e0b7468d806900a601540378df68033001c008860d087e14cc36489cd125a006400d86a30b7e240c487890d172e096c1248a23108622ec1b78377006a03643de87df03ea07643274019800e14cc4e6892d05360794423881d11ca04dc41d893f1442075c3f180550b62006200dc0070726183402289cd125a011c00b8df714821e0c2d68f071206169400f80d9144a27a40fc829d06ae01b4267811713de1da46e2401792e20e0c11984710a8a) (q (ReplayFast.packedGroup 2 0x20411280070016000411f8df70f0600f4306851908aa24b400887590286123c29986a30d922424485890d1b66224c44188bb0e3a3b9c1cf87090e16001400489ee800b099c0f680c10a6624b43b4819713d216dc56c8d8f03a218b42fd800501a21d2c0df400b810209e4003800b05360af40008047044a) (ReplayFast.packedGroup 1 0x304f2001c00080050746082c00580090882183403482670d920312005c2250002001402183a3004e082a004c0050002114c0a9400584f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h36 h54 h56 h58 h60 h62 h63 h92 h100 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3449,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z782 u32 32),(R Z4159 u60 60),(R Z782 u32 32),(R Z782 u32 32)⟩,Z1397,(R u62 Z2339 62)⟩,⟨⟨Z293,Z3666,Z293,Z293⟩,Z908,Z1592,(R (R Z2566 u54 54) u58 58)⟩,⟨⟨Z480,Z3868,Z480,Z480⟩,Z1056,(R u37 Z1910 37),(R (R Z2800 u120 120) u126 126)⟩,⟨⟨(R Z621 u5 5),(R Z4016 u63 63),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1213,(R Z2169 u122 122),(R u62 (R u57 Z3111 57) 62)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3512,(R u1 Z44 1),(R u1 Z44 1)⟩,Z809,Z1494,Z2370⟩,⟨⟨(R u7 Z342 7),Z3721,(R u7 Z342 7),(R u7 Z342 7)⟩,Z940,(R u37 (R u1 Z1677 1) 37),Z2614⟩,⟨⟨Z503,Z3920,Z503,Z503⟩,Z1106,(R u37 (R u7 Z1974 7) 37),(R u56 (R Z2882 u54 54) 56)⟩,⟨⟨Z677,(R Z4049 u63 63),Z677,Z677⟩,(R u57 Z1253 57),Z2219,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3569,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z864,(R u62 Z1520 62),Z2427⟩,⟨⟨(R u65 Z421 65),Z3773,(R u65 Z421 65),(R u65 Z421 65)⟩,Z973,Z1756,Z2647⟩,⟨⟨Z545,(R Z3957 u60 60),Z545,Z545⟩,Z1128,(R u57 Z2070 57),(R u121 Z2936 121)⟩,⟨⟨Z701,(R (R Z4078 u32 32) u63 63),Z701,Z701⟩,Z1305,Z2252,Z3322⟩⟩,⟨⟨⟨Z184,Z3613,Z184,Z184⟩,Z884,Z1553,(R u57 Z2493 57)⟩,⟨⟨Z454,Z3825,Z454,Z454⟩,Z1006,(R u36 Z1841 36),(R (R Z2696 u100 100) u120 120)⟩,⟨⟨Z573,Z3981,Z573,Z573⟩,(R u71 Z1171 71),(R Z2141 u58 58),(R u121 Z3027 121)⟩,⟨⟨(R u71 Z739 71),Z4132,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1349,(R u37 Z2285 37),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,(R u65 Z22 65),(R u65 Z22 65)⟩,Z790,Z1468,(R u62 Z2343 62)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3701,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z913,Z1598,Z2579⟩,⟨⟨Z484,Z3876,Z484,Z484⟩,(R Z1070 u69 69),(R u101 Z1932 101),Z2806⟩,⟨⟨Z629,Z4026,Z629,Z629⟩,Z1225,Z2187,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3525,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u1 Z821 1),Z1498,(R Z2379 u126 126)⟩,⟨⟨(R u71 Z362 71),Z3752,(R u71 Z362 71),(R u71 Z362 71)⟩,Z948,(R u101 (R u65 Z1703 65) 101),Z2619⟩,⟨⟨Z519,Z3928,Z519,Z519⟩,Z1111,(R u101 (R u71 Z2000 71) 101),(R u57 Z2919 57)⟩,⟨⟨Z681,(R Z4062 u60 60),Z681,Z681⟩,(R u121 Z1271 121),Z2223,Z3252⟩⟩,⟨⟨⟨Z141,Z3575,Z141,Z141⟩,Z869,Z1529,Z2439⟩,⟨⟨(R u65 Z428 65),Z3778,(R u65 Z428 65),(R u65 Z428 65)⟩,Z984,(R Z1761 u100 100),(R u56 (R u36 Z2653 36) 56)⟩,⟨⟨Z551,Z3964,Z551,Z551⟩,(R u7 Z1139 7),Z2086,(R u121 Z2940 121)⟩,⟨⟨Z705,Z4092,Z705,Z705⟩,(R Z1313 u58 58),Z2259,Z3327⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3644,(R Z192 u100 100),(R Z192 u100 100)⟩,Z892,(R (R Z1578 u32 32) u63 63),Z2511⟩,⟨⟨Z459,Z3829,Z459,Z459⟩,(R Z1018 u92 92),(R u37 Z1875 37),(R u37 Z2716 37)⟩,⟨⟨Z579,Z3990,Z579,Z579⟩,Z1177,Z2145,(R u121 Z3037 121)⟩,⟨⟨(R u71 Z746 71),(R Z4137 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1365,(R u101 Z2307 101),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3479,(R u65 Z31 65),(R u65 Z31 65)⟩,Z797,Z1472,(R u62 Z2348 62)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3708,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z917,(R u128 Z1641 128),(R Z2589 u122 122)⟩,⟨⟨Z488,Z3881,Z488,Z488⟩,Z1076,(R u101 Z1937 101),(R Z2832 u63 63)⟩,⟨⟨Z637,(R Z4033 u63 63),Z637,Z637⟩,Z1235,Z2193,(R (R u62 (R (R Z3179 u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3536,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z845 65),Z1506,Z2389⟩,⟨⟨(R u71 Z369 71),Z3757,(R u71 Z369 71),(R u71 Z369 71)⟩,Z958,(R u36 Z1724 36),Z2630⟩,⟨⟨Z525,(R Z3937 u63 63),Z525,Z525⟩,Z1119,(R u56 Z2025 56),(R u57 Z2923 57)⟩,⟨⟨Z687,(R Z4068 u32 32),Z687,Z687⟩,(R u121 Z1279 121),(R u36 Z2228 36),(R u128 Z3300 128)⟩⟩,⟨⟨⟨Z158,Z3589,Z158,Z158⟩,Z876,Z1537,(R Z2460 u64 64)⟩,⟨⟨Z440,Z3784,Z440,Z440⟩,Z994,Z1791,(R u56 Z2660 56)⟩,⟨⟨Z558,Z3971,Z558,Z558⟩,(R u7 Z1148 7),(R u121 Z2102 121),(R u121 Z2944 121)⟩,⟨⟨(R u7 Z714 7),(R Z4101 u63 63),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1331,Z2268,Z3337⟩⟩,⟨⟨⟨Z267,Z3652,Z267,Z267⟩,Z899,Z1583,(R u121 Z2525 121)⟩,⟨⟨Z469,Z3833,Z469,Z469⟩,(R Z1022 u92 92),(R u101 Z1891 101),(R u101 Z2738 101)⟩,⟨⟨(R Z595 u92 92),(R Z3996 u60 60),(R Z595 u92 92),(R Z595 u92 92)⟩,(R u56 Z1189 56),Z2154,(R u121 Z3041 121)⟩,⟨⟨Z754,(R Z4146 u63 63),Z754,Z754⟩,Z1381,(R u101 Z2316 101),Z3432⟩⟩⟩,⟨⟨⟨⟨Z35,Z3505,Z35,Z35⟩,Z801,Z1488,Z2359⟩,⟨⟨(R u7 Z337 7),Z3715,(R u7 Z337 7),(R u7 Z337 7)⟩,Z924,(R u128 Z1652 128),(R Z2593 u122 122)⟩,⟨⟨Z496,Z3906,Z496,Z496⟩,(R Z1100 u54 54),Z1957,(R Z2855 u120 120)⟩,⟨⟨(R Z651 u69 69),Z4041,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u57 Z1245 57),Z2203,(R u62 (R (R Z3183 u54 54) u58 58) 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3563,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u65 Z853 65),(R u62 Z1510 62),Z2414⟩,⟨⟨(R u1 Z392 1),Z3761,(R u1 Z392 1),(R u1 Z392 1)⟩,Z968,Z1729,Z2643⟩,⟨⟨Z535,Z3951,Z535,Z535⟩,Z1124,Z2052,(R u57 Z2927 57)⟩,⟨⟨Z696,(R Z4072 u32 32),Z696,Z696⟩,Z1294,Z2236,(R u128 (R (R Z3316 u120 120) u126 126) 128)⟩⟩,⟨⟨⟨Z162,Z3609,Z162,Z162⟩,Z880,(R Z1549 u126 126),(R u128 Z2473 128)⟩,⟨⟨Z446,Z3820,Z446,Z446⟩,Z999,(R u36 Z1820 36),Z2677⟩,⟨⟨Z569,Z3975,Z569,Z569⟩,(R u71 Z1163 71),Z2117,(R u57 Z3014 57)⟩,⟨⟨(R u7 Z723 7),(R Z4126 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1339 u122 122),(R Z2275 u100 100),Z3372⟩⟩,⟨⟨⟨Z286,Z3658,Z286,Z286⟩,Z904,Z1588,Z2541⟩,⟨⟨Z476,Z3854,Z476,Z476⟩,(R Z1047 u5 5),(R u101 Z1901 101),(R u101 Z2746 101)⟩,⟨⟨Z599,Z4004,Z599,Z599⟩,(R u56 Z1201 56),(R Z2164 u122 122),(R u128 Z3095 128)⟩,⟨⟨Z771,(R Z4152 u63 63),Z771,Z771⟩,(R Z1391 u92 92),Z2329,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3454,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z785,(R Z4161 u63 63),Z785,Z785⟩,Z1402,Z2340⟩,⟨⟨(R Z295 u69 69),Z3668,(R Z295 u69 69),(R Z295 u69 69)⟩,Z909,Z1594,(R (R Z2567 u54 54) u58 58)⟩,⟨⟨Z481,Z3873,Z481,Z481⟩,Z1058,(R u37 Z1912 37),(R (R Z2801 u120 120) u126 126)⟩,⟨⟨(R Z625 u5 5),Z4017,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1219,Z2170,(R u62 (R u57 Z3112 57) 62)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3514,(R u1 Z45 1),(R u1 Z45 1)⟩,Z811,Z1495,Z2373⟩,⟨⟨(R u7 Z343 7),Z3722,(R u7 Z343 7),(R u7 Z343 7)⟩,Z944,(R u37 (R u1 Z1678 1) 37),Z2615⟩,⟨⟨Z509,Z3922,Z509,Z509⟩,Z1107,(R u101 (R u71 Z1988 71) 101),(R (R u56 (R Z2883 u54 54) 56) u64 64)⟩,⟨⟨Z678,(R Z4050 u32 32),Z678,Z678⟩,(R u121 Z1265 121),Z2220,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3570,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z865,(R Z1521 u32 32),Z2430⟩,⟨⟨(R u65 Z422 65),Z3774,(R u65 Z422 65),(R u65 Z422 65)⟩,Z978,Z1757,(R u56 Z2648 56)⟩,⟨⟨Z546,(R Z3959 u63 63),Z546,Z546⟩,Z1129,(R u57 Z2074 57),(R u121 Z2937 121)⟩,⟨⟨Z702,Z4086,Z702,Z702⟩,(R Z1310 u58 58),Z2253,Z3323⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3620,(R Z189 u100 100),(R Z189 u100 100)⟩,Z887,Z1564,(R u57 Z2497 57)⟩,⟨⟨Z455,Z3826,Z455,Z455⟩,Z1008,(R u36 Z1842 36),(R (R Z2698 u100 100) u120 120)⟩,⟨⟨Z574,Z3982,Z574,Z574⟩,(R u71 Z1172 71),(R Z2142 u58 58),(R u121 Z3028 121)⟩,⟨⟨(R u71 Z740 71),Z4133,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1362,(R u37 Z2287 37),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3469,(R u65 Z23 65),(R u65 Z23 65)⟩,Z794,Z1469,Z2344⟩,⟨⟨(R u71 Z320 71),Z3703,(R u71 Z320 71),(R u71 Z320 71)⟩,Z914,Z1603,Z2580⟩,⟨⟨Z485,Z3877,Z485,Z485⟩,(R Z1072 u69 69),(R u101 Z1933 101),(R u56 Z2807 56)⟩,⟨⟨Z631,Z4027,Z631,Z631⟩,(R Z1231 u120 120),Z2188,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3530,(R u65 Z65 65),(R u65 Z65 65)⟩,Z833,Z1499,(R Z2381 u126 126)⟩,⟨⟨(R u71 Z365 71),Z3753,(R u71 Z365 71),(R u71 Z365 71)⟩,Z950,(R u101 (R u65 Z1704 65) 101),Z2624⟩,⟨⟨Z520,Z3930,Z520,Z520⟩,Z1112,Z2011,(R u57 Z2920 57)⟩,⟨⟨Z682,(R Z4064 u63 63),Z682,Z682⟩,(R u121 Z1274 121),Z2224,Z3263⟩⟩,⟨⟨⟨Z155,Z3577,Z155,Z155⟩,Z871,Z1531,(R Z2456 u64 64)⟩,⟨⟨(R u65 Z430 65),Z3780,(R u65 Z430 65),(R u65 Z430 65)⟩,Z987,(R Z1762 u100 100),(R u56 Z2654 56)⟩,⟨⟨Z552,(R Z3965 u32 32),Z552,Z552⟩,(R u7 Z1143 7),(R u121 Z2093 121),(R u121 Z2941 121)⟩,⟨⟨(R u7 Z707 7),Z4094,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1314 u58 58),Z2261,Z3328⟩⟩,⟨⟨⟨Z247,Z3645,Z247,Z247⟩,Z894,Z1580,(R u121 Z2516 121)⟩,⟨⟨Z460,Z3830,Z460,Z460⟩,Z1019,(R u37 Z1876 37),(R u101 Z2729 101)⟩,⟨⟨Z581,Z3992,Z581,Z581⟩,Z1182,Z2147,(R u121 Z3038 121)⟩,⟨⟨(R u71 Z748 71),(R Z4139 u63 63),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1366,(R u101 Z2310 101),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3488,(R u65 Z32 65),(R u65 Z32 65)⟩,Z798,Z1473,(R u62 Z2349 62)⟩,⟨⟨Z334,Z3710,Z334,Z334⟩,Z919,(R u128 Z1642 128),Z2590⟩,⟨⟨Z490,Z3898,Z490,Z490⟩,Z1077,(R u101 Z1938 101),Z2843⟩,⟨⟨Z638,Z4034,Z638,Z638⟩,(R u57 Z1239 57),Z2194,(R (R u62 (R (R Z3180 u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3545,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z847 65),(R u62 Z1507 62),(R Z2406 u63 63)⟩,⟨⟨Z386,Z3758,Z386,Z386⟩,Z961,(R u36 Z1726 36),Z2639⟩,⟨⟨Z526,(R Z3938 u63 63),Z526,Z526⟩,Z1121,(R u56 (R u36 Z2028 36) 56),(R u57 Z2924 57)⟩,⟨⟨Z688,(R Z4069 u32 32),Z688,Z688⟩,(R u121 Z1280 121),Z2230,(R u128 Z3309 128)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3591,(R u36 Z159 36),(R u36 Z159 36)⟩,Z877,Z1538,(R Z2461 u64 64)⟩,⟨⟨Z441,Z3786,Z441,Z441⟩,Z995,(R Z1813 u100 100),(R u36 Z2663 36)⟩,⟨⟨Z560,Z3972,Z560,Z560⟩,(R u7 Z1149 7),(R u121 Z2106 121),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u7 Z716 7),(R Z4102 u63 63),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1336 u92 92) u122 122),(R Z2270 u100 100),Z3339⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3653,(R Z269 u5 5),(R Z269 u5 5)⟩,Z901,Z1584,(R u121 Z2529 121)⟩,⟨⟨Z470,Z3835,Z470,Z470⟩,Z1023,(R u101 Z1892 101),(R u101 Z2740 101)⟩,⟨⟨(R Z596 u92 92),(R Z3998 u63 63),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1194,Z2156,(R u128 Z3083 128)⟩,⟨⟨Z758,Z4147,Z758,Z758⟩,(R Z1388 u92 92),(R u101 Z2317 101),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3508,(R u1 Z37 1),(R u1 Z37 1)⟩,Z802,Z1489,Z2362⟩,⟨⟨(R u7 Z339 7),Z3716,(R u7 Z339 7),(R u7 Z339 7)⟩,Z926,(R Z1653 u92 92),Z2594⟩,⟨⟨Z497,(R Z3909 u32 32),Z497,Z497⟩,(R Z1102 u54 54),(R u37 (R u7 Z1962 7) 37),(R Z2856 u120 120)⟩,⟨⟨Z652,Z4043,Z652,Z652⟩,(R u57 Z1248 57),Z2205,(R (R u62 (R (R Z3184 u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3564,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u65 Z854 65),Z1517,Z2418⟩,⟨⟨(R u1 Z396 1),Z3762,(R u1 Z396 1),(R u1 Z396 1)⟩,Z969,Z1732,Z2644⟩,⟨⟨Z538,Z3953,Z538,Z538⟩,Z1125,(R (R Z2058 u100 100) u120 120),(R u57 Z2928 57)⟩,⟨⟨Z697,(R Z4073 u32 32),Z697,Z697⟩,Z1299,(R u36 Z2238 36),Z3317⟩⟩,⟨⟨⟨Z178,Z3610,Z178,Z178⟩,Z881,(R Z1550 u126 126),(R u128 Z2478 128)⟩,⟨⟨Z450,Z3821,Z450,Z450⟩,Z1000,(R u36 Z1822 36),Z2682⟩,⟨⟨Z570,(R Z3977 u60 60),Z570,Z570⟩,(R u71 Z1165 71),Z2126,(R u57 Z3015 57)⟩,⟨⟨(R u7 Z725 7),(R Z4127 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1340 u92 92) u122 122),(R u37 Z2278 37),Z3380⟩⟩,⟨⟨⟨Z287,Z3660,Z287,Z287⟩,Z905,Z1589,(R (R Z2562 u54 54) u58 58)⟩,⟨⟨Z477,Z3855,Z477,Z477⟩,Z1051,(R u101 (R Z1904 u69 69) 101),Z2748⟩,⟨⟨Z602,Z4008,Z602,Z602⟩,(R Z1203 u32 32),(R Z2166 u122 122),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z773,Z4153,Z773,Z773⟩,(R Z1392 u92 92),Z2330,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3456,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z787,(R (R Z4166 u60 60) u63 63),Z787,Z787⟩,Z1408,(R u62 Z2341 62)⟩,⟨⟨(R Z298 u69 69),Z3670,(R Z298 u69 69),(R Z298 u69 69)⟩,Z910,Z1595,Z2570⟩,⟨⟨Z482,Z3874,Z482,Z482⟩,Z1062,(R u37 Z1914 37),(R (R Z2803 u120 120) u126 126)⟩,⟨⟨Z626,(R Z4019 u32 32),Z626,Z626⟩,Z1220,Z2181,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3515,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u1 Z814 1),Z1496,(R Z2376 u126 126)⟩,⟨⟨(R u7 Z344 7),Z3724,(R u7 Z344 7),(R u7 Z344 7)⟩,Z945,(R u101 (R u65 Z1692 65) 101),Z2616⟩,⟨⟨Z512,Z3924,Z512,Z512⟩,Z1108,(R u101 (R u71 Z1997 71) 101),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z679,Z4057,Z679,Z679⟩,(R u121 Z1268 121),Z2221,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3572,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z866,Z1527,Z2432⟩,⟨⟨(R u65 Z424 65),Z3775,(R u65 Z424 65),(R u65 Z424 65)⟩,Z981,Z1758,(R u36 Z2650 36)⟩,⟨⟨Z547,Z3962,Z547,Z547⟩,(R u7 Z1135 7),(R u57 Z2076 57),(R u121 Z2938 121)⟩,⟨⟨Z703,Z4088,Z703,Z703⟩,(R Z1311 u58 58),Z2255,Z3324⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3635,(R Z190 u100 100),(R Z190 u100 100)⟩,Z889,Z1565,(R u57 Z2499 57)⟩,⟨⟨Z456,Z3827,Z456,Z456⟩,Z1012,(R u36 Z1843 36),(R (R Z2699 u100 100) u120 120)⟩,⟨⟨Z576,(R Z3984 u32 32),Z576,Z576⟩,(R u71 Z1174 71),(R Z2143 u58 58),(R u121 Z3029 121)⟩,⟨⟨(R u71 Z742 71),Z4134,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1363,(R u37 Z2291 37),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3470,(R u65 Z25 65),(R u65 Z25 65)⟩,Z795,Z1470,(R u62 Z2345 62)⟩,⟨⟨(R u71 Z321 71),Z3706,(R u71 Z321 71),(R u71 Z321 71)⟩,Z915,Z1604,Z2583⟩,⟨⟨Z486,Z3878,Z486,Z486⟩,(R Z1073 u69 69),(R u101 Z1934 101),(R u56 Z2810 56)⟩,⟨⟨Z632,Z4028,Z632,Z632⟩,(R Z1232 u120 120),Z2190,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3531,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z840 65),Z1500,Z2382⟩,⟨⟨(R u71 Z366 71),Z3754,(R u71 Z366 71),(R u71 Z366 71)⟩,Z952,Z1712,Z2625⟩,⟨⟨Z522,(R Z3933 u60 60),Z522,Z522⟩,Z1115,(R u36 Z2022 36),(R u57 Z2921 57)⟩,⟨⟨Z684,(R Z4065 u32 32),Z684,Z684⟩,(R u121 Z1276 121),(R u36 Z2225 36),(R u128 Z3296 128)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3578,(R u36 Z156 36),(R u36 Z156 36)⟩,Z873,Z1532,(R Z2458 u64 64)⟩,⟨⟨(R u65 Z431 65),Z3782,(R u65 Z431 65),(R u65 Z431 65)⟩,Z992,Z1765,(R u36 Z2657 36)⟩,⟨⟨Z554,Z3967,Z554,Z554⟩,(R u7 Z1145 7),(R u121 Z2096 121),(R u121 Z2942 121)⟩,⟨⟨(R u7 Z710 7),(R Z4097 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1319,Z2262,Z3333⟩⟩,⟨⟨⟨Z261,Z3647,Z261,Z261⟩,Z895,Z1581,(R u121 Z2519 121)⟩,⟨⟨Z462,Z3831,Z462,Z462⟩,(R Z1020 u92 92),(R u37 (R Z1888 u5 5) 37),(R u101 Z2732 101)⟩,⟨⟨(R Z593 u92 92),Z3993,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1183,Z2148,(R u121 Z3039 121)⟩,⟨⟨(R u71 Z749 71),Z4141,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1378,(R u101 Z2311 101),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3489,(R u65 Z33 65),(R u65 Z33 65)⟩,Z799,Z1484,Z2351⟩,⟨⟨(R u7 Z335 7),Z3712,(R u7 Z335 7),(R u7 Z335 7)⟩,Z921,(R u128 Z1647 128),(R Z2591 u122 122)⟩,⟨⟨Z491,Z3900,Z491,Z491⟩,(R Z1098 u54 54),(R u101 Z1939 101),Z2850⟩,⟨⟨Z644,(R Z4035 u32 32),Z644,Z644⟩,(R u57 Z1242 57),Z2195,(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3546,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u65 Z849 65),Z1508,(R Z2408 u63 63)⟩,⟨⟨Z387,Z3759,Z387,Z387⟩,Z964,(R u36 Z1727 36),Z2641⟩,⟨⟨Z529,Z3943,Z529,Z529⟩,Z1122,(R u36 Z2029 36),(R u57 Z2925 57)⟩,⟨⟨Z692,(R Z4070 u32 32),Z692,Z692⟩,Z1282,(R u36 Z2232 36),(R u128 (R (R Z3311 u120 120) u126 126) 128)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3595,(R u36 Z160 36),(R u36 Z160 36)⟩,Z878,Z1540,Z2465⟩,⟨⟨Z443,Z3789,Z443,Z443⟩,Z996,(R Z1814 u100 100),(R u56 (R u36 Z2666 36) 56)⟩,⟨⟨Z563,Z3973,Z563,Z563⟩,Z1151,(R u121 Z2109 121),Z2999⟩,⟨⟨(R u7 Z719 7),Z4115,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1337 u92 92) u122 122),(R Z2271 u100 100),Z3351⟩⟩,⟨⟨⟨Z284,Z3654,Z284,Z284⟩,Z902,Z1585,(R u121 Z2532 121)⟩,⟨⟨Z472,Z3837,Z472,Z472⟩,Z1025,(R u101 Z1898 101),(R u101 Z2742 101)⟩,⟨⟨(R Z597 u92 92),Z4000,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u56 Z1195 56),Z2158,(R u128 Z3084 128)⟩,⟨⟨Z762,Z4148,Z762,Z762⟩,(R Z1389 u92 92),(R u101 Z2320 101),Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3509,(R u1 Z39 1),(R u1 Z39 1)⟩,Z803,Z1490,Z2366⟩,⟨⟨(R u7 Z340 7),Z3718,(R u7 Z340 7),(R u7 Z340 7)⟩,Z932,(R u37 (R u1 Z1666 1) 37),Z2606⟩,⟨⟨Z499,(R Z3910 u32 32),Z499,Z499⟩,Z1103,(R u37 (R u7 Z1971 7) 37),(R (R u56 (R Z2880 u54 54) 56) u64 64)⟩,⟨⟨Z653,Z4044,Z653,Z653⟩,(R u57 Z1250 57),Z2217,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3566,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u65 Z856 65),(R u62 Z1518 62),Z2420⟩,⟨⟨(R u1 Z402 1),Z3763,(R u1 Z402 1),(R u1 Z402 1)⟩,Z970,Z1737,Z2645⟩,⟨⟨Z540,Z3954,Z540,Z540⟩,Z1126,Z2064,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z699,(R Z4074 u32 32),Z699,Z699⟩,Z1300,(R u36 Z2241 36),Z3319⟩⟩,⟨⟨⟨Z179,Z3611,Z179,Z179⟩,Z882,(R Z1551 u126 126),Z2488⟩,⟨⟨Z452,Z3823,Z452,Z452⟩,Z1002,(R u36 Z1839 36),Z2688⟩,⟨⟨Z571,(R Z3979 u63 63),Z571,Z571⟩,(R u71 Z1167 71),(R Z2138 u58 58),(R (R Z3024 u60 60) u63 63)⟩,⟨⟨Z728,(R Z4130 u63 63),Z728,Z728⟩,Z1341,(R u37 Z2281 37),Z3382⟩⟩,⟨⟨⟨Z289,Z3663,Z289,Z289⟩,Z906,Z1590,(R (R Z2563 u54 54) u58 58)⟩,⟨⟨Z478,Z3861,Z478,Z478⟩,Z1053,Z1905,Z2786⟩,⟨⟨Z605,Z4012,Z605,Z605⟩,Z1209,(R Z2167 u122 122),Z3105⟩,⟨⟨Z776,(R Z4155 u60 60),Z776,Z776⟩,Z1393,(R u62 Z2332 62),Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3458,(R u65 Z21 65),(R u65 Z21 65)⟩,Z788,Z1447,Z2342⟩,⟨⟨(R u7 Z305 7),Z3675,(R u7 Z305 7),(R u7 Z305 7)⟩,Z912,Z1597,Z2577⟩,⟨⟨Z483,Z3875,Z483,Z483⟩,Z1067,(R Z1931 u54 54),(R (R Z2805 u120 120) u126 126)⟩,⟨⟨Z628,Z4025,Z628,Z628⟩,Z1222,Z2185,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3524,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z817 1),Z1497,(R Z2378 u126 126)⟩,⟨⟨(R u71 Z361 71),Z3746,(R u71 Z361 71),(R u71 Z361 71)⟩,Z947,(R u101 (R u65 Z1698 65) 101),Z2618⟩,⟨⟨Z515,Z3926,Z515,Z515⟩,Z1109,(R u101 (R u71 Z1999 71) 101),(R (R u56 (R Z2885 u54 54) 56) u64 64)⟩,⟨⟨Z680,Z4059,Z680,Z680⟩,(R u121 Z1270 121),Z2222,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3574,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z868,Z1528,Z2435⟩,⟨⟨(R u65 Z427 65),Z3776,(R u65 Z427 65),(R u65 Z427 65)⟩,Z982,(R Z1760 u100 100),Z2651⟩,⟨⟨Z548,Z3963,Z548,Z548⟩,(R u7 Z1137 7),(R u57 Z2080 57),(R u121 Z2939 121)⟩,⟨⟨Z704,Z4090,Z704,Z704⟩,(R Z1312 u58 58),Z2256,Z3325⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3641,(R Z191 u100 100),(R Z191 u100 100)⟩,Z891,(R (R Z1577 u32 32) u63 63),(R u57 Z2503 57)⟩,⟨⟨Z457,Z3828,Z457,Z457⟩,(R Z1017 u92 92),(R u36 Z1844 36),Z2700⟩,⟨⟨Z577,Z3986,Z577,Z577⟩,(R u71 Z1175 71),Z2144,(R u121 Z3036 121)⟩,⟨⟨(R u71 Z745 71),Z4135,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1364,(R u101 Z2304 101),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3471,(R u65 Z26 65),(R u65 Z26 65)⟩,Z796,Z1471,(R u62 Z2346 62)⟩,⟨⟨(R u71 Z330 71),Z3707,(R u71 Z330 71),(R u71 Z330 71)⟩,Z916,(R u128 Z1636 128),(R Z2588 u122 122)⟩,⟨⟨Z487,Z3879,Z487,Z487⟩,(R Z1075 u69 69),(R u101 Z1936 101),(R u56 Z2813 56)⟩,⟨⟨Z635,(R Z4031 u60 60),Z635,Z635⟩,(R Z1233 u120 120),Z2191,(R Z3155 u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3534,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z843 65),Z1505,Z2383⟩,⟨⟨(R u71 Z368 71),Z3756,(R u71 Z368 71),(R u71 Z368 71)⟩,Z956,(R u36 Z1723 36),Z2626⟩,⟨⟨Z523,(R Z3934 u60 60),Z523,Z523⟩,Z1117,(R u56 (R u36 Z2023 36) 56),(R u57 Z2922 57)⟩,⟨⟨Z685,(R Z4066 u32 32),Z685,Z685⟩,(R u121 Z1277 121),Z2227,(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3579,(R u36 Z157 36),(R u36 Z157 36)⟩,Z875,Z1534,(R Z2459 u64 64)⟩,⟨⟨Z436,Z3783,Z436,Z436⟩,Z993,(R u36 Z1773 36),(R u56 (R u36 Z2659 36) 56)⟩,⟨⟨Z557,Z3970,Z557,Z557⟩,(R u7 Z1146 7),(R u121 Z2100 121),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z713 7),(R Z4098 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1322,Z2265,Z3335⟩⟩,⟨⟨⟨Z264,Z3651,Z264,Z264⟩,Z897,Z1582,(R u121 Z2523 121)⟩,⟨⟨Z467,Z3832,Z467,Z467⟩,(R Z1021 u92 92),(R u101 Z1890 101),(R u101 Z2736 101)⟩,⟨⟨Z594,Z3994,Z594,Z594⟩,(R u56 Z1186 56),Z2152,(R u121 Z3040 121)⟩,⟨⟨(R u71 Z751 71),(R Z4144 u60 60),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1379,(R u101 Z2313 101),Z3427⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3500,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z800,Z1487,Z2356⟩,⟨⟨(R u7 Z336 7),Z3713,(R u7 Z336 7),(R u7 Z336 7)⟩,Z922,(R u128 Z1648 128),(R Z2592 u122 122)⟩,⟨⟨Z493,Z3902,Z493,Z493⟩,(R Z1099 u54 54),(R u101 Z1940 101),(R Z2853 u120 120)⟩,⟨⟨(R Z647 u69 69),Z4037,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u57 Z1244 57),Z2200,(R (R u62 (R Z3182 u54 54) 62) u64 64)⟩⟩,⟨⟨⟨Z87,Z3547,Z87,Z87⟩,(R u65 Z851 65),(R u62 Z1509 62),Z2409⟩,⟨⟨(R u1 Z389 1),Z3760,(R u1 Z389 1),(R u1 Z389 1)⟩,Z966,(R u36 Z1728 36),Z2642⟩,⟨⟨Z531,(R Z3945 u32 32),Z531,Z531⟩,Z1123,(R u56 Z2031 56),(R u57 Z2926 57)⟩,⟨⟨Z694,(R Z4071 u32 32),Z694,Z694⟩,Z1288,(R u36 Z2234 36),(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3604,(R u36 Z161 36),(R u36 Z161 36)⟩,Z879,Z1543,Z2472⟩,⟨⟨Z444,Z3791,Z444,Z444⟩,Z997,(R u36 Z1819 36),Z2675⟩,⟨⟨Z568,Z3974,Z568,Z568⟩,(R u71 Z1161 71),Z2112,(R u57 Z3013 57)⟩,⟨⟨(R u7 Z722 7),Z4119,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1338 u92 92) u122 122),(R Z2274 u100 100),Z3353⟩⟩,⟨⟨⟨Z285,Z3656,Z285,Z285⟩,Z903,Z1586,Z2537⟩,⟨⟨Z473,Z3853,Z473,Z473⟩,(R Z1046 u5 5),(R u101 Z1899 101),(R u101 Z2745 101)⟩,⟨⟨(R Z598 u92 92),(R Z4002 u32 32),(R Z598 u92 92),(R Z598 u92 92)⟩,(R u56 Z1198 56),Z2161,Z3086⟩,⟨⟨Z765,(R Z4150 u60 60),Z765,Z765⟩,(R Z1390 u92 92),Z2325,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3510,(R u1 Z43 1),(R u1 Z43 1)⟩,Z804,Z1493,Z2368⟩,⟨⟨(R u7 Z341 7),Z3719,(R u7 Z341 7),(R u7 Z341 7)⟩,Z935,(R u37 (R u1 Z1672 1) 37),Z2611⟩,⟨⟨Z500,Z3914,Z500,Z500⟩,Z1105,(R u37 (R u7 Z1973 7) 37),(R (R u56 (R Z2881 u54 54) 56) u64 64)⟩,⟨⟨Z675,(R Z4047 u60 60),Z675,Z675⟩,(R u57 Z1251 57),Z2218,(R u128 Z3240 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3568,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z859,(R u62 Z1519 62),Z2424⟩,⟨⟨(R u65 Z415 65),Z3764,(R u65 Z415 65),(R u65 Z415 65)⟩,Z971,Z1755,Z2646⟩,⟨⟨Z541,Z3955,Z541,Z541⟩,Z1127,(R u57 Z2067 57),(R u121 Z2935 121)⟩,⟨⟨Z700,(R (R Z4076 u32 32) u60 60),Z700,Z700⟩,Z1302,Z2250,Z3321⟩⟩,⟨⟨⟨Z181,Z3612,Z181,Z181⟩,Z883,(R Z1552 u126 126),(R u57 Z2490 57)⟩,⟨⟨Z453,Z3824,Z453,Z453⟩,Z1003,(R u36 Z1840 36),(R (R Z2694 u100 100) u120 120)⟩,⟨⟨Z572,Z3980,Z572,Z572⟩,(R u71 Z1169 71),(R Z2140 u58 58),(R u121 Z3026 121)⟩,⟨⟨(R u71 Z736 71),(R Z4131 u63 63),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1348,(R u37 Z2284 37),Z3384⟩⟩,⟨⟨⟨Z290,Z3665,Z290,Z290⟩,Z907,Z1591,(R Z2565 u58 58)⟩,⟨⟨Z479,Z3866,Z479,Z479⟩,Z1054,(R u37 Z1906 37),Z2798⟩,⟨⟨Z611,(R Z4014 u60 60),Z611,Z611⟩,Z1210,(R Z2168 u122 122),(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨(R Z779 u32 32),(R Z4157 u63 63),(R Z779 u32 32),(R Z779 u32 32)⟩,Z1396,(R u62 Z2335 62),Z3446⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
