import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139653278580836) (lf 155653) (lf 155653)) (lf 32438747504683) (lf 8191327264458147414166) (lf 9445881521099197104318)) (node (lf 5436088337) (lf 1466515) (lf 9371950412022486253726) (lf 3244383)) (node (lf 119307280507029) (lf 1613893) (lf 62129454227529) (lf 139648178307096)) (node (lf 53328528744465) (lf 663631) (lf 508967238281003056) (lf 14227767360))) (node (node (lf 2508919334607006007301) (lf 486415151055273996) (lf 8255152219) (lf 3326211)) (node (lf 3025491222364862709779) (lf 9076626847213796245654) (lf 9445746397716005126304) (lf 10200743943)) (node (lf 1269787) (lf 1630279) (lf 4501501009324950700074) (lf 139649252048936)) (node (lf 12013854883) (lf 62128917192721) (lf 811059) (lf 15301640259))) (node (node (lf 40134926082057) (lf 12819226791) (lf 6241820749) (lf 3309861)) (node (lf 14295441557) (lf 35738356244511) (lf 468429893160960036) (lf 1105999)) (node (lf 2214846487) (lf 876621) (lf 132507057823949) (lf 12214288438)) (node (lf 56628003282983) (lf 102157552558725185994768402) (lf 1144050110474928310) (lf 17046683720))) (node (node (lf 9961593105864873607174) (lf 62126769446953) (lf 52232909938719) (lf 3227975)) (node (lf 118208171548823) (lf 105015575691422) (lf 135255904018598) (lf 92369177608216)) (node (lf 14966579355) (lf 6241787981) (lf 110621361574202983892762670) (lf 1597498)) (node (lf 26940786663461) (lf 121510330785989) (lf 1941725) (lf 123159530176596)))) (node (node (node (lf 1204359) (lf 58827831861283) (lf 9076798001593970114710) (lf 17249067233)) (node (lf 11879456905) (lf 1466517) (lf 53332555735073) (lf 3342687)) (node (lf 101715631349909) (lf 46734143692805) (lf 57731139051561) (lf 11274813480)) (node (lf 123705863905425) (lf 1712335) (lf 132507192107185) (lf 15435874368))) (node (node (lf 581639) (lf 3154468903) (lf 14832853203) (lf 3326217)) (node (lf 7748434236364146507923) (lf 12416639129) (lf 7181475939) (lf 360455)) (node (lf 6107389979) (lf 98531217821735768159698950) (lf 1941613) (lf 548908)) (node (lf 55528088969251) (lf 101553901350691461298454544) (lf 2023635) (lf 16107044931))) (node (node (lf 92919001391241) (lf 26941189365801) (lf 123709890928845) (lf 3326247)) (node (lf 47830433718291) (lf 69823350956087) (lf 15839568068) (lf 14362001415)) (node (lf 4228112411) (lf 12175328519692063703106) (lf 1957999) (lf 12214403126)) (node (lf 88858040197222780681601030) (lf 14698602707) (lf 8523833403) (lf 14362992726))) (node (node (lf 1302663) (lf 91882494649641645491191824) (lf 105785658228184424664121374) (lf 3195211)) (node (lf 6715326495144419672198) (lf 4362584112) (lf 1108016365720617126) (lf 10201071640)) (node (lf 2214846489) (lf 5167947789) (lf 140203907735783) (lf 14227767354)) (node (lf 468400752277372964) (lf 972894631594852500) (lf 69827243663423) (lf 139652204838996)))) (node (node (node (lf 1597603) (lf 128654538793122) (lf 123709622493337) (lf 3162371)) (node (lf 14027202705) (lf 34638307581975) (lf 53332488618016) (lf 3211631)) (node (lf 101715631349897) (lf 55531042021381) (lf 7047028777) (lf 11274936360)) (node (lf 123156108083344) (lf 1712209) (lf 1085498367919390896) (lf 1597512))) (node (node (lf 1630343) (lf 7449600047) (lf 9224371956933029675162) (lf 3260687)) (node (lf 5704425491) (lf 549473243359494186) (lf 7181459491) (lf 475143)) (node (lf 6241394715) (lf 40136939708425) (lf 62129722662957) (lf 1695788)) (node (lf 55528088969221) (lf 1008921229322190992) (lf 1728691) (lf 647240))) (node (node (lf 3020005381) (lf 62126769446959) (lf 1826911) (lf 3309873)) (node (lf 47832446984211) (lf 34638576148511) (lf 61029808365639) (lf 15301640199)) (node (lf 6375858207) (lf 1794255) (lf 69826572574823) (lf 117659958689846)) (node (lf 127004935774371) (lf 1744981) (lf 2056427) (lf 15302516836))) (node (node (lf 1695919) (lf 1466419) (lf 123710025195679) (lf 3178833)) (node (lf 18143619768341) (lf 4362469408) (lf 57731273498665) (lf 10201194520)) (node (lf 53330676293663) (lf 14832771277) (lf 8855513644349823500462) (lf 15435874362)) (node (lf 101716705222823) (lf 52232641372183) (lf 69827176415294) (lf 131955757547606)))) (node (node (node (lf 4630585349) (lf 26941055082509) (lf 123159866671256) (lf 3252619)) (node (lf 3422724115) (lf 34088551759894) (lf 123709890961569) (lf 3342703)) (node (lf 7969822190145161576596) (lf 125908377247941) (lf 7449960547) (lf 123156577386536)) (node (lf 2886000675) (lf 53331750395921) (lf 1007715) (lf 14228676692))) (node (node (lf 40134925950981) (lf 16040468655) (lf 6241869909) (lf 3227927)) (node (lf 5704425477) (lf 4501284809600976371738) (lf 55531981545509) (lf 1597575)) (node (lf 17593931038732) (lf 468414498119122952) (lf 132507057873125) (lf 15301640236)) (node (lf 25841275035683) (lf 6107603027) (lf 17114783927) (lf 15033172040))) (node (node (lf 385041) (lf 35737416605713) (lf 69825498701911) (lf 3227973)) (node (lf 84023517546408279781031942) (lf 69823216672815) (lf 495453140528414758) (lf 16107044871)) (node (lf 12819112095) (lf 1925339) (lf 69826438324271) (lf 131953610063926)) (node (lf 127005875364007) (lf 50583239802900) (lf 2105595) (lf 16107823216))) (node (node (lf 2214731785) (lf 3959840803) (lf 140202699612375) (lf 3227987)) (node (lf 17593863946248) (lf 811075) (lf 7047274569) (lf 123155503644696)) (node (lf 4362346513) (lf 15906611405) (lf 62129856946257) (lf 1597504)) (node (lf 101166412513416) (lf 51682885550102) (lf 140203773386943) (lf 131956428636256))))) (node (node (node (node (node (lf 286725) (lf 131956831289446) (lf 286725) (lf 286725)) (lf 32438613270563) (lf 9076798002144061571222) (lf 9445881518900173848766)) (node (lf 5436219409) (lf 12282388643) (lf 1843297) (lf 3277151)) (node (lf 101715631349911) (lf 46734412161093) (lf 62129454227497) (lf 11274649640)) (node (lf 53330676293657) (lf 647239) (lf 508967238012370992) (lf 14362001472))) (node (node (lf 73735) (lf 3288719399) (lf 6376087579) (lf 3350935)) (node (lf 10134659219) (lf 9076653869361651826838) (lf 9445746397715736690848) (lf 10201653272)) (node (lf 2080595987) (lf 56630687899719) (lf 16040960235) (lf 12214255660)) (node (lf 12013887651) (lf 101553310987325458780586000) (lf 679987) (lf 15302418532))) (node (node (lf 79790579942186610048679940) (lf 16040452263) (lf 123709890978005) (lf 3211559)) (node (lf 1237015) (lf 69823350956091) (lf 486445941139210276) (lf 1695879)) (node (lf 4228128799) (lf 745551) (lf 16175177933) (lf 12214337590)) (node (lf 56628540153895) (lf 14430150867) (lf 2056315) (lf 14227767375))) (node (node (lf 1187975) (lf 62125695639569) (lf 69825364451359) (lf 3260743)) (node (lf 118209782161559) (lf 139650795946142) (lf 130857387475110) (lf 10200907800)) (node (lf 12819095703) (lf 7315529805) (lf 132507192090855) (lf 589882)) (node (lf 22542605918217) (lf 119311307415701) (lf 140754267504860) (lf 125358553464916)))) (node (node (node (lf 1335431) (lf 10994736874783114616866) (lf 123709622509781) (lf 141304358904033)) (node (lf 14026940553) (lf 1515669) (lf 53332622934096) (lf 3195235)) (node (lf 119307817394325) (lf 55530236715013) (lf 7584161865) (lf 11274838056)) (node (lf 88521290481808) (lf 1695943) (lf 132507057660081) (lf 16107044928))) (node (node (lf 1122439) (lf 7449468971) (lf 14967070931) (lf 3162383)) (node (lf 1220629) (lf 101717107875993) (lf 6778806307) (lf 1105964)) (node (lf 10604470418) (lf 963883583311200390) (lf 62129722712165) (lf 1597484)) (node (lf 55528357404707) (lf 132506252353741) (lf 2023603) (lf 16107724912))) (node (node (lf 83572548509830) (lf 35737416622125) (lf 15101305045) (lf 3195179)) (node (lf 30238650343447) (lf 69823350956079) (lf 1876164) (lf 14362402902)) (node (lf 6375596059) (lf 1679555) (lf 62129856929895) (lf 12214460470)) (node (lf 88859811084653856798556166) (lf 14430134419) (lf 8255266875) (lf 15033172047))) (node (node (lf 1433735) (lf 132503030849705) (lf 105785658223678075989245982) (lf 3244363)) (node (lf 7895918115861830975622) (lf 4362584096) (lf 62129454243941) (lf 10201096216)) (node (lf 4362346527) (lf 7315628109) (lf 132507192058031) (lf 14362001466)) (node (lf 468396903785332744) (lf 990909030104334484) (lf 69826438225983) (lf 123159664394326)))) (node (node (node (lf 106663500726406) (lf 15704899755) (lf 123159866687700) (lf 3187075)) (node (lf 7674638256168252833928) (lf 34088551858214) (lf 123710025212121) (lf 3244399)) (node (lf 119309428072601) (lf 97926090784102505085681668) (lf 1925227) (lf 13892911144)) (node (lf 1335331) (lf 53331750395977) (lf 9445818464107209818288) (lf 1597519))) (node (node (lf 1122313) (lf 11879702699) (lf 1810525) (lf 3293455)) (node (lf 1677893637) (lf 549473243359494170) (lf 106993846205060452603936802) (lf 1105978)) (node (lf 2214764557) (lf 44535120453641) (lf 62129722466349) (lf 14227767340)) (node (lf 55528357404677) (lf 1080978823360118928) (lf 137455463973042) (lf 1695816))) (node (node (lf 5167751181) (lf 35737416605737) (lf 53332690034775) (lf 3350935)) (node (lf 47832447049751) (lf 69823216705591) (lf 61029808365607) (lf 15301927012)) (node (lf 3468267126628559306774) (lf 1925327) (lf 62129856897071) (lf 123157516910646)) (node (lf 100617059377319) (lf 51132995625029) (lf 2056411) (lf 15435874383))) (node (node (lf 927837191354318982) (lf 3959873587) (lf 140202833862871) (lf 3211601)) (node (lf 13745439023113) (lf 565315) (lf 7584161895) (lf 13892780056)) (node (lf 2214797329) (lf 15906513101) (lf 9372026984762365821102) (lf 16107044922)) (node (lf 828759099802173576) (lf 51682885648454) (lf 69826371108926) (lf 139652339056726)))) (node (node (node (lf 2483200005) (lf 59926672416805) (lf 1794139) (lf 3260675)) (node (lf 5570207763) (lf 7010591510958326464662) (lf 123709622460577) (lf 3252619)) (node (lf 7969822186296669536392) (lf 116561924366530) (lf 8255299691) (lf 125355600674856)) (node (lf 3422871587) (lf 62128917192777) (lf 1007699) (lf 14362001475))) (node (node (lf 22541666230281) (lf 11745452199) (lf 53332555767885) (lf 3277079)) (node (lf 10268876947) (lf 1564735) (lf 59930162274341) (lf 589831)) (node (lf 50579682574356) (lf 468418346611163144) (lf 16175177963) (lf 15435874348)) (node (lf 30239321546787) (lf 5704933395) (lf 16577781975) (lf 15301640264))) (node (node (lf 647185) (lf 62126769446957) (lf 53332690001951) (lf 3293509)) (node (lf 100615582834835) (lf 69823216672799) (lf 468430992672604198) (lf 16107233392)) (node (lf 14966595743) (lf 1053962173398220994) (lf 69826438291503) (lf 139650191573046)) (node (lf 6715398561535624495238) (lf 46734747664404) (lf 2056429) (lf 17046683727))) (node (node (lf 3288473609) (lf 3959840787) (lf 140202699579551) (lf 3277139)) (node (lf 17593863929864) (lf 1614019) (lf 7047274537) (lf 125354526933016)) (node (lf 6509830161) (lf 14832738445) (lf 62129856716849) (lf 589888)) (node (lf 828759099802173576) (lf 122610110881991) (lf 9445881521099734106334) (lf 139653010145376))))) (node (node (node (node (node (lf 286739) (lf 139653412798566) (lf 286739) (lf 286739)) (lf 58827831877675) (lf 9076770979996205891734) (lf 9408965512754617893054)) (node (lf 2951695242168969035784) (lf 12282388627) (lf 53332690051153) (lf 3293535)) (node (lf 119307280507017) (lf 55530505183301) (lf 7047258185) (lf 100066832859176)) (node (lf 53330676293649) (lf 778319) (lf 508966138500743216) (lf 15033172032))) (node (node (lf 188423) (lf 4228259887) (lf 4501428942933745877018) (lf 3178761)) (node (lf 10403094675) (lf 9076653868811560468630) (lf 9445746396616225063072) (lf 11274616839)) (node (lf 3959676955) (lf 98530627489893313900199942) (lf 16040943787) (lf 475180)) (node (lf 97867944738979) (lf 101553901283135817486237712) (lf 67076786634802) (lf 15435874371))) (node (node (lf 79791760533807327459983364) (lf 16040583343) (lf 15101305051) (lf 3227943)) (node (lf 17044108140563) (lf 35738356211759) (lf 15839568068) (lf 14227767303)) (node (lf 6375612447) (lf 876623) (lf 15906676941) (lf 12214362166)) (node (lf 56628540137507) (lf 14698586323) (lf 8523833451) (lf 14228774996))) (node (node (lf 1302673) (lf 62126769446929) (lf 69825364418591) (lf 3342663)) (node (lf 118209782145171) (lf 35738356162593) (lf 135255433986214) (lf 100065759117336)) (node (lf 14966841503) (lf 6241755205) (lf 140203907735787) (lf 647226)) (node (lf 26940786663433) (lf 990910679573217476) (lf 2089087) (lf 126458065109076)))) (node (node (node (lf 1335443) (lf 10994736881380318609451) (lf 119311441764505) (lf 17248952545)) (node (lf 11879587985) (lf 12349489300) (lf 53332622934048) (lf 3228003)) (node (lf 101715094446217) (lf 55531042086981) (lf 7584161833) (lf 13087604776)) (node (lf 123156108132504) (lf 1827023) (lf 1153054011731837136) (lf 17046683712))) (node (node (lf 1237127) (lf 4228243495) (lf 16846151899) (lf 3211535)) (node (lf 1677893651) (lf 12416524441) (lf 7181492323) (lf 12214255623)) (node (lf 14631026843) (lf 1035941177349128326) (lf 62129722712109) (lf 589868)) (node (lf 24741763391493) (lf 123709085556881) (lf 2056403) (lf 17046683715))) (node (node (lf 3020038157) (lf 35737416622121) (lf 15101305037) (lf 3309867)) (node (lf 47830836387863) (lf 69823350956063) (lf 15839568068) (lf 15033171975)) (node (lf 4228112407) (lf 1794253) (lf 69826572574827) (lf 13893025846)) (node (lf 88859811120685952352403462) (lf 14698569875) (lf 8255135803) (lf 15034081376))) (node (node (lf 1433759) (lf 132503030800529) (lf 123710025195735) (lf 3260747)) (node (lf 7896026205551489900678) (lf 35738289045536) (lf 7047274597) (lf 13087473688)) (node (lf 6509830175) (lf 3984911095072614285324) (lf 140203907735727) (lf 15033172026)) (node (lf 468400752277372936) (lf 990910679573102740) (lf 69827176546398) (lf 125358687682646)))) (node (node (node (lf 1409359877) (lf 26941055131685) (lf 119311374647448) (lf 3195139)) (node (lf 1543675923) (lf 34088551858198) (lf 123710025212113) (lf 3285391)) (node (lf 6789122479188201341064) (lf 97926681079912863791333380) (lf 7449976939) (lf 116559507521576)) (node (lf 2617548835) (lf 62127843418185) (lf 1153054011731607728) (lf 1695939))) (node (node (lf 22541666164741) (lf 11879702695) (lf 53332555817045) (lf 3326223)) (node (lf 5704458261) (lf 549473243359428634) (lf 1876069) (lf 524295)) (node (lf 6241394709) (lf 44535120437257) (lf 59930162339885) (lf 14362001452)) (node (lf 10773348923200854310916) (lf 1728595) (lf 17114783975) (lf 14227767368))) (node (node (lf 1179789) (lf 26941055115281) (lf 69825498701915) (lf 3178821)) (node (lf 84022336846697872777953286) (lf 69823216705583) (lf 61029808136231) (lf 15435874311)) (node (lf 10805829787) (lf 1794243) (lf 69826572574767) (lf 125356540198966)) (node (lf 127005875314855) (lf 46734814781461) (lf 17114816747) (lf 15436734566))) (node (node (lf 1187857) (lf 3691405347) (lf 123710025162911) (lf 3244369)) (node (lf 17593863946260) (lf 581699) (lf 62129454243913) (lf 116558433779736)) (node (lf 4362346521) (lf 14832738501) (lf 9372022478413690945710) (lf 17046683706)) (node (lf 101166882300070) (lf 51682885648406) (lf 140204310388959) (lf 125359358771296)))) (node (node (node (lf 4630683653) (lf 59926672416781) (lf 6376104027) (lf 3285391)) (node (lf 1812127763) (lf 9076653869361651925158) (lf 9445746397716005191888) (lf 3187075)) (node (lf 7969822190145161576584) (lf 125358017388738) (lf 7449960491) (lf 126455112319016)) (node (lf 3615787041520735256611) (lf 53331750363153) (lf 1007667) (lf 14362894422))) (node (node (lf 40133852274697) (lf 12819226795) (lf 6510321749) (lf 3178789)) (node (lf 117108257235091) (lf 35738356244535) (lf 486445941139456068) (lf 1105992)) (node (lf 50579682574348) (lf 468418346611146760) (lf 15906726117) (lf 16107044908)) (node (lf 56627600613411) (lf 6107619411) (lf 16577781943) (lf 15435874376))) (node (node (lf 647199) (lf 62125695672337) (lf 69825498701855) (lf 3342661)) (node (lf 118207768879251) (lf 140200551833775) (lf 495453140528185382) (lf 17046683655)) (node (lf 10671579287) (lf 1679437) (lf 110620845065368920025317422) (lf 524346)) (node (lf 8486285992611741450374) (lf 414377900465750036) (lf 2105581) (lf 17047347326))) (node (node (lf 5435957257) (lf 1499315) (lf 8265145767599913156766) (lf 3162463)) (node (lf 88520954929301) (lf 1630403) (lf 57731273269289) (lf 126454038577176)) (node (lf 6510092321) (lf 8707854109071898083468) (lf 62129722499121) (lf 647232)) (node (lf 101166882300040) (lf 122609976631495) (lf 9445881521099734106302) (lf 126459138850916))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139654083887216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 32438747488291) (lf 9076798002144061472918) (lf 17249067249)) (node (lf 10805715081) (lf 1515699) (lf 53332689952801) (lf 3318163)) (node (lf 88520954912905) (lf 55531042054213) (lf 7047258153) (lf 11274764328)) (node (lf 123705863954585) (lf 909391) (lf 132507192107217) (lf 15301640256))) (node (node (lf 319495) (lf 7449485359) (lf 14967087323) (lf 3227913)) (node (lf 10403111059) (lf 12416639145) (lf 6913040483) (lf 11275395112)) (node (lf 3959644179) (lf 98531217785703672605851654) (lf 1126030764565946538) (lf 524332)) (node (lf 24741763391523) (lf 101553901350691461298487312) (lf 2056439) (lf 15436636262))) (node (node (lf 79791760605864921497911300) (lf 1450033) (lf 14832853205) (lf 3309863)) (node (lf 30238247673875) (lf 35738356211743) (lf 1933541) (lf 14228185172)) (node (lf 2080595991) (lf 876635) (lf 1080994218402152652) (lf 13087719478)) (node (lf 56628540203047) (lf 14295916691) (lf 8523833435) (lf 14362001487))) (node (node (lf 1433745) (lf 91882494582086001678942224) (lf 105784551419033653416149022) (lf 3162443)) (node (lf 118209782210711) (lf 35738289045536) (lf 1108016365720617126) (lf 10201022488)) (node (lf 1318945) (lf 7315497029) (lf 132507192090799) (lf 1695802)) (node (lf 26940786647049) (lf 990910679573217428) (lf 69827243663455) (lf 131955623329876)))) (node (node (node (lf 1597587) (lf 11678343330) (lf 123709622509721) (lf 141304291786976)) (node (lf 14027071633) (lf 1499191) (lf 53332622835744) (lf 3195245)) (node (lf 119309428007061) (lf 55530505150469) (lf 62129453998121) (lf 11274879016)) (node (lf 123156108132496) (lf 1958095) (lf 1153054011731837104) (lf 589891))) (node (node (lf 1368199) (lf 7449468967) (lf 14967070875) (lf 3244303)) (node (lf 46730922074131) (lf 279255615845777434) (lf 6913024035) (lf 12214919222)) (node (lf 2214813717) (lf 44535120453701) (lf 59930565189677) (lf 647212)) (node (lf 55528357437477) (lf 132506252353681) (lf 2056371) (lf 17047249022))) (node (node (lf 42334217707533) (lf 62125695688745) (lf 14832804045) (lf 3178801)) (node (lf 47832447000599) (lf 34638576148527) (lf 1892455) (lf 15033491552)) (node (lf 6375596055) (lf 1925325) (lf 62129856929839) (lf 116560447045686)) (node (lf 100616656707747) (lf 8043744303020015894674) (lf 2089211) (lf 15301640271))) (node (node (lf 1695903) (lf 97318457376912) (lf 140202833862875) (lf 3342667)) (node (lf 1253401) (lf 35738289045536) (lf 57731273498697) (lf 10201137176)) (node (lf 53328528793625) (lf 14027432133) (lf 140203773485287) (lf 15301640250)) (node (lf 468400752277356552) (lf 1761367) (lf 69827176546366) (lf 126458199326806)))) (node (node (node (lf 2483101701) (lf 59926672416811) (lf 123159866687640) (lf 3227907)) (node (lf 1812111379) (lf 30239925518358) (lf 123709890961617) (lf 3309935)) (node (lf 7969714099905612644488) (lf 97926681115943859833552900) (lf 7315742819) (lf 117659019165736)) (node (lf 6644080675) (lf 62128917192781) (lf 1153054011597390000) (lf 14227767363))) (node (node (lf 40133852209157) (lf 12819243183) (lf 6510321755) (lf 3211543)) (node (lf 46730922074117) (lf 549471593488007194) (lf 59930162520133) (lf 1105984)) (node (lf 6241394701) (lf 468418346611163204) (lf 13429720636300764741676) (lf 15033172012)) (node (lf 1368103) (lf 5839167571) (lf 17114783959) (lf 14362001480))) (node (node (lf 1671309) (lf 62125695672361) (lf 53332690034719) (lf 3195205)) (node (lf 84023517438318590189256710) (lf 69823216705567) (lf 495453140528414790) (lf 15436144742)) (node (lf 10805829783) (lf 1925315) (lf 69826438324327) (lf 126456051843126)) (node (lf 127005875298467) (lf 50583239802948) (lf 17114816731) (lf 16107044943))) (node (node (lf 1140957193) (lf 3691405331) (lf 140202833862815) (lf 3342673)) (node (lf 13745371906056) (lf 680003) (lf 62129454243881) (lf 117657945423896)) (node (lf 6509830169) (lf 15906480325) (lf 1974385) (lf 548928)) (node (lf 96768366002312) (lf 47834259308566) (lf 140204310388927) (lf 126458870415456)))) (node (node (node (lf 4630814725) (lf 486415151055323172) (lf 6241869907) (lf 3293443)) (node (lf 5570256915) (lf 9076653869361651925142) (lf 9445746397716005191840) (lf 3219847)) (node (lf 7969822190145161560200) (lf 125358554259650) (lf 7181459499) (lf 131952670539816)) (node (lf 11476983971) (lf 62127843385361) (lf 811091) (lf 15033983072))) (node (node (lf 40134926016521) (lf 16040452267) (lf 6510321741) (lf 3195173)) (node (lf 14295408787) (lf 35738356244527) (lf 486445941139456036) (lf 1695751)) (node (lf 50579682525196) (lf 647245) (lf 16175177957) (lf 17046683692)) (node (lf 30239724216359) (lf 5839151123) (lf 16577650871) (lf 16107044936))) (node (node (lf 647215) (lf 35737416572945) (lf 69825364451415) (lf 3211591)) (node (lf 100615985504407) (lf 140200551833759) (lf 135255904018630) (lf 17046757502)) (node (lf 12819095707) (lf 5436448837) (lf 110621361578709332567638062) (lf 548922)) (node (lf 1384489) (lf 50583239688212) (lf 2105565) (lf 117661971955796))) (node (node (lf 3288604689) (lf 1466531) (lf 9371954918371161129118) (lf 3211615)) (node (lf 84122774184073) (lf 1728707) (lf 7584161893) (lf 131951596797976)) (node (lf 35736342700049) (lf 1695823) (lf 508967238281003088) (lf 1695808)) (node (lf 1400875) (lf 9076798002144061571270) (lf 9445881521099733975230) (lf 131956697071716))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaf4404c25b05d1 0x10dc229848c9017 0xe5c21f8490901b 0xfd42d18294901f) (w 0x34c22d82c71023 0x71c2a984d89027 0x205e2d08292902b 0x7ea40cc1c309b2)) (q (w 0x1a74327481b83aa 0x99e03082670c56 0x188600386230c41 0xa32327c44b0bc5) (w 0x2ac38786ef055a 0xa541ec81c3019e 0xedc3b182730526 0x178c219844b0f6a))) (q (q (w 0x1edc30082bb0b56 0x1d242da87bd0b6e 0x19aa40ec5fb0b72 0x1c1a486170d36) (w 0x172c0d9830d103f 0x12fc25e81c501a2 0x129c14982950566 0x3041f5482184e6)) (q (w 0x12f406783010dde 0x9cc41087b5052a 0x111421881210ec6 0x1eec1ad84a70836) (w 0x14a429f853b0a86 0x1ec43c786bb103a 0xaec2d487b30f22 0x1ef42db87b70c02)))) (q (q (q (w 0x16e43a4872d0b6a 0x19c170481d8bf6 0x5f4175482180ca 0x1dec412c2bb1047) (w 0x2076300881d0f72 0x1eec413c53f098d 0x1ef440e882989da 0xd6a40ec5fb0b6a)) (q (w 0x1ef2415c445089a 0x20a640e85691052 0x20b6223844f06b5 0x20be00386190c2d) (w 0x18430a869f0c59 0x49c0928831800e 0x49609f813b00a2 0x1dea419c2a90519))) (q (q (w 0x1ecc41587b91046 0x20d62b282bb0f22 0x129c41bc1af097d 0x20ee13e85b29073) (w 0x56425088230f71 0x1dec15d828f05c2 0x1c3c15381f4907b 0x136425f81b7035e)) (q (w 0x1d243dd87bd094e 0x162429f872d107a 0x20d42f185290b0e 0x15a42b685490bfe) (w 0x3e241ac829103a 0xcc37780cf02ea 0x6dc0fa81f7055a 0x1c3c3bd84a709b2))))) (q (q (q (q (w 0x208a41ec7b71072 0x1d8c3dc883f857a 0x1e442f1882b0ef6 0x20f4396482b8f66) (w 0x14a429f87bb0b12 0x16e43a485491056 0x159441488350b6e 0x207640e85690f7a)) (q (w 0xaa4414c0c10519 0x60c175482b84fa 0x1843118634906b 0xa5a31ac6650c47) (w 0x189241ec4d90b42 0x184023862b0d3a 0x18960ba82f0808f 0x1ca420c4fb0f79))) (q (q (w 0xf1c1f348438312 0xf0c1ff40bd817a 0x211e0e184d8908b 0x1312424c3c50b65) (w 0x754272484b8632 0xa0413f8012909b 0x21461298624909f 0x3a2429c4590919)) (q (w 0x1232053c15d014e 0x215621e815d82fa 0xa3242bc5b10519 0xf0c202484f909e) (w 0x216e22583e690b3 0x3aa42ec30107d1 0x217e14e82a102c6 0xd24316869f0cd1)))) (q (q (q (w 0xb4c2f8486180c2 0x21962db85fa90c7 0x1e12433c2ad0e11 0x1acc00948698c12) (w 0xf1c05447618ec2 0x1b1c3e2807290d7 0x1e663cc801290db 0xf7a325c69f0c95)) (q (w 0xedc1ed486f887a 0x21ce1e283e690e3 0x8dc43ac15900e5 0xa8e2d582a290ef) (w 0x21e625384ed0981 0x21ee0e782830541 0xb9a43ec43d027d 0xab441442e7857a))) (q (q (w 0x198e34a866290ff 0x178a440c5690bf9 0x7540fc48838b9e 0xddc1ba85e2910b) (w 0x16e416f829e910f 0x222e0ad818a9113 0x178a446c49d094a 0x2246294888f8866)) (q (w 0xd6a449c1d300e5 0x17c244ac5d10ba6 0xb4c3c6489788b2 0x11cc2db85fe9133) (w 0x1e2a44ec6091137 0xae244fc7870a7e 0x19a41a448a18a3e 0x22962df829e9147)))))) (q (q (q (q (q (w 0xa52453c5510afd 0x18343f048a985a6 0x16742f848ab8fce 0x22be2e482b0915b) (w 0x22c619c807d066d 0x11fa459c3b707e9 0x12f20b0c161085e 0x64245ac5150a32)) (q (w 0x4aa0c6c18d00ca 0xe842c2419182be 0x185245cc265116f 0x71441848bb8d3e) (w 0xa5414980d1038e 0x22fe25384be917b 0xf4e2d283d30979 0x184e30986670691))) (q (q (w 0x1ca333c5cf1101 0xf141f2488184d6 0x159429d858c9183 0x111c1e283ea9187) (w 0x70c27e81ea918b 0x13c40e181e8918f 0x9401382969193 0x23360e182929197)) (q (w 0x210a467c0e30541 0x30c07a4843830e 0x94c39f48d18542 0x7bc02087c091a7) (w 0x3da469c50711a6 0x187433648d58082 0x6b40f7461d8692 0x235e0e7829c8cdb)))) (q (q (q (w 0x3ea46cc545098d 0x23760bb88db8082 0xbc246fc0e3053d 0xc1c1ef48e184b6) (w 0x2396183887091c7 0x239e260859f07b5 0x3d2474c43d11c5 0x6dc0f448eb8306)) (q (w 0xc1c28084c291db 0x23c6071840491df 0xf5a479c4a70979 0x14bc40f48f5876e) (w 0x23e60ba82ea91ef 0x1864335c66b0691 0x1c1eb86170872 0x2c42cf84a90956))) (q (q (w 0x185e47384c10172 0xee41dd88f707a5 0x6cc0d5859f0b46 0xf4e30b83db07be) (w 0x16bc14680ab0e7e 0x1eb436e87db0b86 0x1ebc3ee889506ba 0xf4a30cc3070b9e)) (q (w 0xab4380873f016a 0x1b743ed85c30c32 0x1f7444a835d0f5a 0xf4e18385cf0f5e) (w 0x1eb444a835d0c2d 0x1ebc3ee87db0dba 0x1cfa1aec3070b9e 0x173c390835d035e))))) (q (q (q (q (w 0xe6c248435d87a6 0xd76282835c87a7 0x185e13982bd1199 0x1ebc3ee88d91129) (w 0xd762e7835d1002 0xf6230cc0b511b9 0xd743e048f7876e 0x5f4178435d8b9e)) (q (w 0x23f60ea829c91f7 0xa4a47fc2330425 0x73c3ad8273057a 0xa743ad4901836e) (w 0x16bc2d382bb057a 0x12941b783e49207 0x241e0ba878c920b 0x104448249098b9e))) (q (q (w 0x43c1f5490b8b5a 0x1e32087c5ad07ca 0x1c0448587fb02fa 0x1fa441688951212) (w 0x1f742e887af06ba 0x2412484c1670b9e 0x94c17849058b5a 0x3042d7828c9217)) (q (w 0xab42e7835d0fd2 0x1e3439f890b0e42 0x135a486c5cf1212 0x2446191890f894e) (w 0x201a425c5451095 0x23ec123825b0b2e 0xddc1b7878d0e7e 0x173c3d787dd112a)))) (q (q (q (w 0x240448182ea9227 0x1cfc47d82530e42 0x24243ba828b0f1a 0x244c1f580bf0026) (w 0x16b43ee85d1105a 0x1b7c3d7835d0fd2 0x96c47d49038b9e 0x212e42588009227)) (q (w 0x1cfa316c62d00c1 0x173c484878d11c2 0x1d6c48082a0922b 0x10406180cf0e42) (w 0xa2c07d80f50026 0x16bc2d380ab017e 0xb9a480c6df0f5e 0xa9c2cb875b048e))) (q (q (w 0x234a48bc5af051a 0x240448b8721035e 0x1dd420587c10fe6 0x1e3439f83ab1212) (w 0x201c2a1890d0e02 0x1ebc3ee8895122a 0xd743f489030ff6 0x2342cb48d38b9e)) (q (w 0xeac4698905111a 0x225448a88070a86 0x1ebc1ae87e9105a 0x1fec48687dd0ba2) (w 0x225442585cf1206 0x1f743d7835d0fd2 0x212e2ec882d8b9e 0x136a446c1770921))))))) (q (q (q (q (q (q (w 0x33c14a48958646 0x24060e7885e91a7 0xcf2481c4510811 0xc1c47949058736) (w 0x32c063883091e7 0x24362cd83d89213 0x245625684af103d 0x245e14685b107d1)) (q (w 0xa8414f824110e9 0x24661ce833a90eb 0xd2248dc4470861 0x1b7c025466f8cde) (w 0x1ebc427491d810e 0x247408381110dbe 0x101c1e4847e820f 0x150c2f14111880a))) (q (q (w 0x16d42d9484f8b4e 0x16d42b484de923b 0x189e34d8626923f 0x1a32cc69b0cb1) (w 0xfca308c69d0c22 0x842490c3bd08a6 0x16fc2d942118a4a 0x1ace35980728a4b)) (q (w 0xfda491c0c30805 0xe242ca4925876e 0x169c3004927871e 0x12404946018c06) (w 0xb7416f80728127 0x2106420870e8c07 0x210428884f90e39 0x10a421383fe9083)))) (q (q (q (w 0x24a606d81148853 0xa7c14e80df1125 0x167c1ea84c09127 0x24ae18084c887ab) (w 0x136a273c54909cd 0x1a54318492d87e2 0x24be06181188c63 0x101a31fc69f0c7d)) (q (w 0x17f2200c4010b52 0x15242c744078ade 0x24ce1ea83d69263 0x24d6232845f10c1) (w 0x1002359c7670d65 0x16e4152493781c6 0x24e6016802f0dbe 0x39e2df80e7053d))) (q (q (w 0x1574334869f0d21 0x23443b43498692 0x21de2a484d88cd3 0x24ee283850d0ffd) (w 0x1a49ec1c303d5 0x22ec31b46158c2a 0x18c403048bb800e 0xedc06783f48c63)) (q (w 0x250625384d8927f 0x582053c02d014d 0x8fc1084161871a 0x8fe17e832c8423) (w 0xcaa196c38f0ae9 0xe3423e432b85fa 0x12061c6848088fb 0xc7a2b9c38f0ae5))))) (q (q (q (q (w 0xbec18e431f85f6 0xf3e17f83ce863b 0x76a23fc38d08fd 0xe3c2b841db805e) (w 0x77601781dc8ae3 0x3a2076c02d01d9 0xb407540e9805a 0xec61c483b081d7)) (q (w 0x12a1d9c3890765 0xbec18d404b8056 0x35e01280d68637 0xea206cc02501b1) (w 0xe041d343a98702 0xe8e1c083a2874f 0xc9a192c0290649 0xa419443278052))) (q (q (w 0x10e01180428653 0xc4a022c0230089 0xbcc18b431385e6 0x11a61c28468862f) (w 0x11aa233c38508cd 0xe1c2b0446b870a 0x15761c3855c8ac3 0xe9218ac2f30629)) (q (w 0xe1c2af43a58702 0x12ce17c84b28abf 0x72a1e0c2f70781 0x9406a41cb804e) (w 0x72601381c881ab 0x22a20e6c0270399 0x13b445f457584e6 0x22fe30388c29153)))) (q (q (q (w 0x11a461c3c51235 0x13c441c40478046 0x245617c89149073 0x24221a4c3870691) (w 0xaac4494909804a 0x186e30d80069127 0x182003c61f000d 0x18ac030461f8c5e)) (q (w 0x18631980608c57 0xf02317c67b0781 0x1a2c25943c18cf2 0x12ce34684b28c67) (w 0x18aa33cc69d0cf9 0x1a7c32b462b8d3a 0x19ee34f868e8caf 0x228a30ac69f0c29))) (q (q (w 0x1a7c319467d8d3e 0x198634d86608c67 0x191231cc69b0c71 0x1a6c1e046458d36) (w 0x12ce34d84b28783 0x1a1230dc6950c35 0x1a1c32d46858d0e 0x1e34380068cb7)) (q (w 0x18a2030c68700c1 0x194c32446298ca6 0xbee17d80128c93 0x4a1a5c34b0025) (w 0xd5c00942ff85fe 0xbf617e801286af 0x4a1aac3550025 0x1e5400946538f26)))))) (q (q (q (q (q (w 0x1a2e3c880128d0f 0x4a346c72b0025 0x1ebc009468f8e1a 0x1a6e3d180128d2b) (w 0x4a34ec7a70025 0x1de4009469f8f3a 0x1cae3a380128e1b 0x4a376c6ed0025)) (q (w 0x1eac00947478f3e 0x3e007835a8027 0xd6a008c01106b5 0xbd4192435b8d72) (w 0xc9e17a8326864b 0xc92194c2f50651 0xe0c19343258706 0xca61c18328864f))) (q (q (w 0x8fa343c6c30d0d 0xe2c195423f8716 0xbf601882fc8657 0xd6a329c6c10ca5) (w 0x174c461435b8d86 0x1a2e35e868a8d73 0x1a3a346c6ab0d19 0x1b7c34a468f8d4e)) (q (w 0x1a6e369869a8d2b 0x1a7a34ec6d70d39 0x1b1c3cc469f8d96 0x1b0635b870c8d7b) (w 0x1bb2361c6af0e55 0x1b3c3a346c78d46 0x4e36d80128d9f 0x1b02369c5bd1099)))) (q (q (q (w 0xbec1f546db801e 0x1c3600786bc8ddb 0xfa2395c5b107d5 0x12ac2d247478b5a) (w 0xde41bb83ea8ef3 0x100c2dd823e8f23 0x15bc29347938802 0x7dc08681f48f2b)) (q (w 0x7de2d683e6821b 0x1e66388870b1061 0x1e7613981bf0525 0xc6a3cfc1af03dd) (w 0x1e8e26584c706ee 0xca23d3c25b0b09 0x7aa3d5c3830c6a 0x16123d7c1bb034e))) (q (q (w 0x6ec484484d84ae 0x1e76167879c9147 0x228a461c68308cd 0x8141a448a3837e) (w 0x1c36008870c9237 0x1d82451c8a30525 0x1b1a4a1c011001e 0x15d24a2c011001e)) (q (w 0x251e16982731146 0x16ca4a4c25305d1 0x14a42c2494b84fe 0x253e2a484e0929b) (w 0x254600780110d19 0x1e003864d0415 0x21824a9c3210801 0x30c2ba4955872e))))) (q (q (q (q (w 0x18434b855c92af 0xae4115851d12b3 0x23ba4adc5c90bde 0x4436d495d8a62) (w 0xf624afc77f0db7 0x3c34d49618776 0x1cf42a1895092c7 0x13411049658e62)) (q (w 0x12bc0ce496784aa 0x60407d49698406 0x1174430496b8076 0xe442c2496d88aa) (w 0x142418388e692df 0x25ce25384da92e3 0xc9a4bac1c309e2 0x17ba4bbc61f0cc2))) (q (q (w 0xe4c4b649798aa2 0xb0c174497b873a 0x25fe21d866e92fb 0x25e24c0c5dd098d) (w 0x172444b49838b92 0x261e12081dc930b 0x262605a843d07b1 0x1d34008800f0d85)) (q (w 0x58c05180ea9317 0x15c2075c29d0542 0xb0c44b498d8a46 0xb3430f498f8b92) (w 0x8c07b49918596 0x440094993804a 0xedc4c44995801e 0x6dc06182a4932f)))) (q (q (q (w 0x1cdc4cb87349333 0x267616188f89337 0x267e09084510861 0x262409d848d076a) (w 0x17c24d0c0b5087a 0x10d41ec49a385ae 0x12a425f49a58772 0x15442f649a78a56)) (q (w 0x26ae055828c9353 0x260a4d6c1e10981 0x3c34749af8586 0x96c38149b18022) (w 0x139e0db84e69367 0xc524d8c7131361 0xf641ed89b58876 0xc3433e49b78776))) (q (q (w 0x169425c83da9373 0x6a40d886150776 0x269c4dc88e68363 0xc4430a49b98362) (w 0x9e413d83db1377 0x17ba4dcc9b90b46 0x26f62e482d50aaa 0x26fe29685330cf9)) (q (w 0x27062e4845d1345 0x26e431d89b701b1 0xd431686310cae 0x3d407d89a512d6) (w 0x98c1d08084936f 0xe142f649c38076 0x5142f849c5870e 0xd9418a41438286)))))))) (q (q (q (q (q (q (q (w 0x18541dd83d907b6 0x516315862d0caa 0x268e2e4814f1345 0xedc1dd88bb01b1) (w 0x10d422a84249177 0x6044e144358772 0x270e4d289b88303 0x271e1dc841d07b1)) (q (w 0x17240a189a301e9 0x1e34303878a8287 0x93415f82e89393 0xd406c80f69397) (w 0x195431d83150002 0x27364c9862b0c62 0x273e3e5860d0fad 0x21c24e8c2c105d5))) (q (q (w 0x251c4db88f7136a 0x18b428685c91386 0x236c4c9862b0caa 0xf6a4dac0fb006a) (w 0x183a4dbc2f705e6 0x15dc2f2860f8906 0x27564e3846693a7 0x172416988d30be2)) (q (w 0x110428f867c93af 0xf642d282b70872 0x27664db83bb024e 0x169422084b10cf9) (w 0x1dea4edc9b707b2 0x276c1db80d911aa 0x271c21249db938a 0x10961dc81290872)))) (q (q (q (w 0x4c433e851f056d 0xedc47b85a50882 0x185401a80f701b2 0x50c4eb89d913b6) (w 0x264c4db89c5084a 0xfc426b41318b92 0x3dc2a681cd0bda 0xd433e89cd03d6)) (q (w 0x1854220801f0612 0x9e413d83d907b6 0x4c42d085a304e6 0x14344db84251372) (w 0x1a0c03086470c5a 0x264c4de86310c76 0x4c60a185c9138a 0x147e13c827b0c29))) (q (q (w 0x274c09888db0ef5 0x26e6297867c8263 0x169418684a90cf9 0x141dd814507b6) (w 0xc9a4e6c62d136e 0xfcc2d285ed09a2 0x273406c83b708b2 0x1984318863b134a)) (q (w 0x18b428f89c50c3e 0x13464db85c9138a 0x10ec437835f0921 0x27406c86370cfa) (w 0x25fa28fc9a5136e 0x9e413d83d90c42 0x156428f82b90b46 0xb542f789850456))))) (q (q (q (q (w 0x3ec01a894709a2 0x26940bb88db01ea 0x50c4c985c9138a 0x18343c544d1936e) (w 0x4c4268897f8f0a 0x12ec31986428263 0x31c1ed85a5039a 0x732268c1950776)) (q (w 0x18ce321867f13ae 0x6b41ef836b0a6d 0x19ec0d88615003e 0x26dc2e484d10c66) (w 0x185432141b1832a 0x9ec1ed81cd003e 0x6540d885a304e6 0x160c0f785150aa2))) (q (q (w 0x264c286858503da 0x25ac02c89b70286 0x3ec040807f01ee 0x25ac4bf80598076) (w 0xd941ed40818262 0x2674040413187b2 0xe5c21d848a8103 0xdae18a886e8363)) (q (w 0x5dc07d44d18c32 0x11ac0d884d1006a 0x270c4d28989076e 0x19544c989b70a1a) (w 0x18c4341862d0c56 0x4c433e44d19326 0x13442cd85cb0a6f 0x264c4d289b70c5a)))) (q (q (q (w 0x12cc25c81e889a3 0x12ce1278553045e 0x16041cd84b70629 0x19ac32a84b30b06) (w 0x1602259c24f0c26 0x12ce25985190a2e 0x14000827b0b4a 0x65c0f444b7849e)) (q (w 0x7c0f741978372 0x65c25944b9806a 0x14ac18a4197849e 0x153c2c185810736) (w 0x20bc308866b0caa 0x12e40cb85a504f2 0x26dc1ed8131096e 0x65e1278993134a))) (q (q (w 0x7a402081a906d5 0x26dc31081b903da 0x7b40df80d886d7 0x19541b540f781ee) (w 0x26944db866f0c26 0x1604296872686d7 0xd41b544b38a9e 0xeec23580f70362)) (q (w 0x264c4d28197076e 0x19fc31b824f0a1a 0xfcc28f80f481ef 0x16142428489055e) (w 0xa4c19381e90976 0x8c42a9822b045e 0x93c25c831507b2 0x184c32a83db0a1a)))))) (q (q (q (q (q (w 0x65e4d289b70262 0x274114822d055d 0x122425d80f503d2 0xc540cb85830b02) (w 0x93c1ed84b907b2 0x4c430986550a1a 0x160a0d8c9a5136e 0x1041cd81ed045e)) (q (w 0x6e40ce4229849e 0x160431084bb040e 0x195418a81970362 0x4c425c866f0c26) (w 0x16742cc859b07b6 0x26944db865f01ee 0x1434114824f1326 0x16141b383de81ef))) (q (q (w 0x3dc33e83970876 0x1434268824f0966 0x26944db877d1392 0x65e13082f081ef) (w 0x9e441741b18306 0x12a423585a50192 0x19f41d28315091e 0x26944db83db0262)) (q (w 0x36415e88a28373 0x81e2d183b70776 0x4c40dc85cb0cf9 0x19c4341863b040e) (w 0x18b4318861f0caa 0x60c4d289b70c56 0xe041c2848e8373 0x264c0d881b8840f)))) (q (q (q (w 0x3ec01a88db11d6 0xbba0d8c183040e 0x6c412681b9857e 0xc5207bc0f70306) (w 0x188432a82790ef2 0x16920d8c66f0c26 0x14742c042299142 0x269c29582b503ce)) (q (w 0x9e43088655062a 0x26dc1ed81b10452 0x8a42d182b28453 0x7a40cc82ae8453) (w 0xc540d484bf0afa 0x19bc30986210caa 0x16642cd85cb07b6 0x272428682290b3a))) (q (q (w 0x82415c4229936e 0x20bc33e82790b96 0x9841d286750ce6 0x123421d822905de) (w 0x3140a38035091e 0x3d407d814d029e 0x3dc02e816f11b6 0x3164d289b71326)) (q (w 0x158207bc2ff0b65 0x5d40cb42098d2e 0xd841af83de8453 0xe041c38582849f) (w 0x182430387f88573 0x201c30687fa86cf 0x21a43c6436b86ce 0x3141b58229090b))))) (q (q (q (q (w 0x12140bf80fa818b 0x204062803b12d6 0x9401180f88103 0x31616188348047) (w 0x25220bfc04103d5 0x2d404044898586 0x18b42a7866a8103 0x7b2259c615105e)) (q (w 0x23ea00bc1e9002e 0x1be437f86e904c2 0x12de38086090c0e 0xb0c25dc26105d1) (w 0x1be228bc4b709a3 0x1bfc306851f9046 0x12de25b82c30a2e 0x1bcc2e885d31289))) (q (q (w 0x20425b86e88a2f 0x12de42887248103 0x6a425f454f8dce 0x153e2a7875c8353) (w 0x18ce16d82d90c59 0x1c9a040c0810a9d 0x21922a7c25704c2 0x23dc246878308a2)) (q (w 0x18943c68177087a 0x80c10f467b86ba 0x180c03a84b3034e 0x12e421c85b90bfa) (w 0x23dc0648743019a 0x1e0c49f88b310e2 0x1c9c250845108e6 0x1dfc35b878d0f0a)))) (q (q (q (w 0x152433d824f0452 0x16142c083810722 0xd742f185290a9e 0x33628689b71326) (w 0xa7a259c18305e1 0x19ee1fa84b98186 0x26d2066c0b50199 0x271402c89b702ee)) (q (w 0x1de64de81430b92 0x93c2a684250cf9 0x26dc2e485850b02 0x14da432c9930c5a) (w 0x271c233854d076e 0x26dc4e285f10bde 0x10944df88648a6f 0x14dc161854f0e4e))) (q (q (w 0x1a2431689b70ef2 0x264c4de80590c46 0x14342e489c50286 0x254202cc0cd016a) (w 0x1cc429d85431342 0x60c31282530e7a 0x5dc4d086da819b 0x1e2c3bf853b0a86)) (q (w 0x11bc4b240cd819a 0x1cdc2dc853b0bfe 0x94c391873f0e7a 0x23e417882bb057a) (w 0x1dea29bc35d02ea 0x14fc3c381af12e2 0x33429b878b0e4e 0x1ce2066c35d0bc6))))))) (q (q (q (q (q (q (w 0x33229bc73d0a7e 0x258a066c0b500b2 0x1ffc3e885430022 0x1de63ec89948db7) (w 0x256a432c53f0a8a 0x6c4316812705aa 0x16842cf84a90cfa 0x259c18683110363)) (q (w 0x25c447388a9097e 0x2714294889f035e 0x10944db89930286 0x6c2434c99d0b92) (w 0x271445484bf12ce 0x7a20d8c1af0b92 0xb5412485ef045e 0x5cc07d48a18b92))) (q (q (w 0x26e40d848a38076 0x228418683110c5a 0x27140d7897111ce 0x10944db89930286) (w 0x1e1a0d8c8a30b92 0x1c9c43481b1098e 0x150c3c541b1933a 0x9540f7486992be)) (q (w 0x6c605a81b09143 0x1dea36dc8650db5 0x3340d88511133a 0x12dc3ae405980b2) (w 0x6c629f85e2819b 0x16604080590199 0x4dc44d88f70ded 0xbc411082bb0266)))) (q (q (q (w 0x94c47d86f91292 0x1ba43718529035e 0x16e437240cd8bc6 0x252415d82bd0bfa) (w 0x95c2c085490dd2 0x178c37f85290dc6 0x33606686fb0362 0x143437d81b10dfd)) (q (w 0x1c041ae80cd0a0e 0x4de24486e2819b 0x16437380cd0dd2 0x1f1438640598102) (w 0x33622885f08103 0x1bd43c088510e65 0xb4414a405980b2 0x6e60c181b8896f))) (q (q (w 0x1c360f7819503d9 0x172c2e681310cdd 0x18f40da47c58b36 0x19b601a866c8c7b) (w 0x3620dcc2510371 0x18e4000801910e2 0xbc24a2c61f008e 0x152c26b495b84ca)) (q (w 0x10ec0e5867d12c7 0xf7c14983250b3e 0x9cc15e80cf07b6 0x11c4a280030032) (w 0x1914330862d134a 0x12c42d240038c3e 0xedc064879904f2 0x123c21d846b0cfa))))) (q (q (q (q (w 0xc01b839b07a6 0x18c431186830f8a 0x1c2c35287110c5a 0x60c07d88eb134a) (w 0x60c4ad89d10372 0x267439086090e32 0xe37080b50e3e 0x1c220dcc03d01f5)) (q (w 0x31439040038006 0x181c38480c58e32 0x1c5437080030c1a 0x10ee0ba88e08007) (w 0x1b8438484b18e06 0x11bc2dc85fe8f33 0xaec15e87190e0a 0x26c40ba88f91342))) (q (q (w 0xd742f185430a76 0x1c7c384899d0e42 0x1c543708799128b 0x12c438f40038006) (w 0x183430380c48963 0x142c38740c58962 0x31606287088963 0x1b8406284b11289)) (q (w 0x16438380030e2a 0x1e8436888608007 0x26dc43040598f9e 0x12ac0d440c59326) (w 0xe041c3857e8353 0x251616982928f33 0x256e17b82f307ad 0x17ba495c92b07ad)))) (q (q (q (w 0x1eb443049718a9a 0x15642f7497f8dba 0x264e03f80fa8ab3 0x1a524cac27f0025) (w 0x194413449a184fe 0x194616985ee84d3 0x18b24dac2731199 0xb2c174464b8c96)) (q (w 0x94c25949b9849a 0xa4614881ec937f 0x270e33584ab105d 0x27162b285d50bf5) (w 0x136a31ec6110c79 0x50446d49cd8b3e 0x32c25b49d191aa 0x12a425e44b784e6))) (q (q (w 0x275e113834893a7 0x7a24ecc1b503d5 0x16924edc22f044e 0x12324eec27b0776) (w 0x20da0a0c141029e 0x2d41ec49df8952 0x141c28887ba93c3 0xf3414085b293c7)) (q (w 0xb44167861e93cb 0x146628c85a493cf 0x21824f4c27d0519 0x27ae1ef89a50606) (w 0x135a4f6c4590bd9 0xb242f849ef8a92 0x27ce0e181ec93e3 0x27d613a82770c29)))))) (q (q (q (q (q (w 0x23260d782571191 0x118633584610c3d 0x27de141828505f5 0x27e61de83bf103d) (w 0x27ee13e82a90541 0x17ba4efc52f13bd 0x2cc07d49fd8b3a 0xdd40fb49ff806a)) (q (w 0x55c07447478e8e 0x70431a832481d3 0x19aa31ac4d909ae 0x2202500c3250cc2) (w 0x197c192488184da 0x17f2502c6151407 0xbaa503c2410486 0x282e1638a0982e2))) (q (q (w 0xf9a506c82d0361 0x11443c94a0f8b62 0x9fc17d4a118186 0xa3448b82811427) (w 0x27be4f785fa922f 0xc7250ac8870639 0x3d250bc3e706ea 0xa9c4804a1982ee)) (q (w 0x20544844a1b84fe 0x287e0ad8480943b 0xf9a510c3d10f45 0x14c42c04a238182) (w 0xe6c2878582944b 0x289e19184d68a1f 0x165c2c682390659 0x25561d08954865b)))) (q (q (q (w 0xf9a514c5c70bd9 0x167c26b4a2b888e 0x28be0618400945b 0x2182518c0330675) (w 0xf0c1f24a338b8e 0xb2c12882ee946b 0x28ce2e28a32946f 0x39a51cc53d098d)) (q (w 0x101408885b102ca 0x166426b40e78802 0xe6c247411192f2 0x24462a889109477) (w 0x243a48bc0c1122d 0x35251ec4eb0aa2 0x6dc26e4095812a 0xe6c27a88a681ab))) (q (q (w 0x15542a68860914f 0x290618083ea947f 0x27ba521c45f1351 0x114c43049ef88a2) (w 0x6144304a4588b6 0xba41788a0b058a 0x2926056882e948f 0x1852148c29101f1)) (q (w 0x249205bc0af016e 0xfda525c0cf0646 0x168c14b4a4d8b46 0x293e067832307ee) (w 0x6ee0df81bb1061 0x12a234c67f08d1 0x27341f9483180ce 0x1f403c848e94a3))))) (q (q (q (q (w 0x17ec0b285fc80f3 0x17ea529c5690b6a 0x161252ac4730c16 0x199a52bc07b00fa) (w 0x187a333c6070b6a 0x1244246808302a2 0xaac40d4a59844a 0xaac06f811c94b7)) (q (w 0x2216155888494bb 0x184630886550625 0x297e21b84550915 0x38c2df840d10b1) (w 0x298e2a884d894c3 0x122a4e1c4a91385 0x11542464a658736 0x168425f4437886e))) (q (q (w 0xf6c2cf84bc94cf 0xf34052843094d3 0x8f412081a4814b 0x135c2cc85ec879b) (w 0xa6a535c32308b2 0x414442429b8546 0x7d404481f8820b 0xa8e14182fc8113)) (q (w 0x221614181d70541 0x17fa536c56309d1 0x216a537c46f0bae 0x15ec290485b8816) (w 0xbcc1ee457b92aa 0x96c37143dd85ee 0xe3c1c685fa94e3 0x68414086c094e7)))) (q (q (q (w 0x18b422e85f08343 0x2fc17d46338c66 0x11a53ac3e707ca 0x96c39943118622) (w 0x96c39a4a778f02 0x19c41d24a798f06 0x29f613f86c294f7 0x29fe165855b0bdd)) (q (w 0x1692540c1990391 0x7541504a8384e2 0x27364e683f6950b 0x240246bc28311ad) (w 0xb7414e49018506 0xa0453e4a8783a6 0x2a2613f86c094fb 0x2a2e016802f0541))) (q (q (w 0x16ca50bca1707d1 0x8142904a8d879e 0xa72547c54b0a43 0x7e2548c2a102c6) (w 0xc2c40f404b8096 0x129c44a4a93860a 0xe74247489589de 0xe740c28490952b)) (q (w 0xf2c0728408952f 0x12e044804a9533 0xc741f54a9b839e 0x24060068900953b) (w 0x13824b9c4ef12e5 0x2d44744a9f83a2 0x13d42a88a6a9543 0x2a8e2d883fe94d7))))))))) (q (q (q (q (q (q (q (q (w 0x217a195c0310655 0x1154500485f9516 0x28b41fb4a0188b2 0x2a9627a8323145b) (w 0x2a9e25384ef097d 0x12a2bdc57d0af5 0x70c5274aa9836e 0x28660678a189557)) (q (w 0x200229cc539098d 0x2ac08d4aad8996 0x19bc1928962955f 0xee41dd86210cca) (w 0x8f4122852692c7 0xc411f45a78b4e 0x250e3b38942847f 0x1e524a8c73112a1))) (q (q (w 0x14f443247958baa 0x2ac629f84c490cb 0x1eaa54cc5bf1531 0x171c21a47ab8052) (w 0x23c62df88f0886b 0x2a1a52ac5b714a9 0x13bc4794a878b72 0x25a613c896891e7)) (q (w 0x2402275c4eb1221 0x2a2c43a49018016 0x24463ed897e90eb 0x27e245dc0251175) (w 0x3450d497f85ee 0x286e2e38a4293f3 0x2802308c2f30c21 0xe144b64a01870a)))) (q (q (q (w 0x10962e6842492db 0x11822e6c3851269 0x9c0dd4461870a 0x24d61c28a448377) (w 0x28fa4aac38112a9 0xe144bd4a3f870e 0x290e1798a9292f7 0x27aa522c20714b1)) (q (w 0xe042bd43dd87ba 0x5164db81448af7 0x27ae1c5838f09c5 0x22ea42dc3c310b5) (w 0x2c4fc42f785ee 0x27e617a8a009177 0x178a500c27d14f9 0x253a52cc82d088e))) (q (q (w 0x14243cf494f836e 0x1e7e45688cc8a13 0xa740d2823d05c5 0xb243aa4a7d9522) (w 0x18ec06c4a939002 0x18434b4ab38c62 0x17c411885ec956b 0x2ae62b28600956f)) (q (w 0x1414534c30714d1 0x16541b9858e9577 0x2afe1da83d8957b 0x2462057c0af12c1) (w 0x141c3f14919807e 0x59c17749618e2a 0x16042bd857e9583 0x251613989448af7))))) (q (q (q (q (w 0xe3c2de838b09bd 0x1a1e05d86868717 0x2b0e13b80c7052d 0x22a2562c17505cd) (w 0x172415882e9042a 0xaf417086010fba 0xe341c7828f04e6 0x1d9c3bf807100de)) (q (w 0xefc0ca8a42958f 0x155c45484bd077a 0xc8c51683f712e6 0xa6c2df80c30f92) (w 0x1bc2f282e3053a 0x129c35f837f00e2 0x16e4539406f89da 0x1f7403787b280e3))) (q (q (w 0x1d34153827d00e2 0x14a42ee85db158e 0x29ca037c9eb0faa 0x1b6a1bfc5cf0c0e) (w 0x1be1a8835300de 0x19f412582590c59 0x1be037873086a7 0x73c31286870de5)) (q (w 0x1a1e15e82e8877b 0xa343b383bd0e9a 0x1d9a1dec2470b56 0xef41bf87dd12fa) (w 0x249a1bfc927048e 0x1f64037837f03e2 0x1be38985dd0efe 0x21920f8c2c31045)))) (q (q (q (w 0x23b44f5435186a2 0x6bc12988a90faa 0x1f4428385290e62 0x1be03783510efe) (w 0xa621a8c3070985 0x16fc46f437f8386 0x1dfc12388fa877b 0x16442c6860d0f9a)) (q (w 0x1bc3ec8389071e 0xe2613e883280df 0xfca2c8c0c307f1 0x67c0ed46bf8646) (w 0x1bce22c885483b7 0xe3c2e785b90c09 0xe2c3ea438d871a 0xe3e07f81f28717))) (q (q (w 0x20ea389c40d122d 0x188433247b38b7e 0xb0c1c687dc8f93 0x1f42c1438d8576) (w 0xbb41c6874c8fa3 0x26bc1c5438d85ce 0xe2e3b3877f00de 0x1c4304817d0f99)) (q (w 0xe2c1c687dd0b9e 0x1bc3bf873104b6 0x202c39840718ece 0x1dfc038874d0ece) (w 0xd84247406f80de 0x10b42d94071891a 0xe2e50a83e486c3 0x210a039c06f00e5)))))) (q (q (q (q (q (w 0x1bc43a438d80de 0x1cc60378892885b 0x19a2301c06f0c05 0x1bc008466980de) (w 0x3e037800e8023 0x39a3a6c06f1101 0x1074235406f80de 0xf8426640e78922)) (q (w 0x1d9e225838a87c3 0x12ca3bfc44f12bd 0x14a444144b384b6 0x1f5615d829a8f9b) (w 0x1f7606187d9836e 0xa6a421c0ab01e9 0x1ca43ac02d005e 0x17fc2fe847b0ada))) (q (q (w 0xc4202447b8c06 0x181c0d84881805a 0x144428687be9127 0x1e2c29d886891bf) (w 0x245e008868a90d3 0x295242fc1d710bd 0x151444149278ad2 0x1a724f5c44f12fb)) (q (w 0xbea52ac00f0022 0xc641ad800f0022 0x3c00886ce8633 0x16cc4fb8a3494e7) (w 0x27de22583c30816 0x2b1e00780110d3d 0xa8a4bec44d12f9 0xf2c2d942a3850a)))) (q (q (q (w 0x75415184e49593 0x142c27f87ba9597 0x1ffc28287be959b 0x113c5394acd959a) (w 0x2b2e56585b294e7 0x1332567c0330671 0x15bc2744ad18a7a 0x173c30485fa95a7)) (q (w 0x76406f807295ab 0x2a2c301829d053e 0x1524228860095af 0x19c0c74ad98576) (w 0x7e60e781f895b7 0x2b7654586030e61 0x163a56fc32b123d 0x2b8e2c68ae18122))) (q (q (w 0x103c239823f0801 0x1d3440d4ae581c6 0x3c008869a9037 0xb1412882e895cf) (w 0x384024807284a3 0x1b1a574c119023e 0x2441d84aeb801e 0x2ac42c6858f110e)) (q (w 0x175c23c85fa8123 0x101e2ea840695db 0x242444c0df1111 0x4457540918a7e) (w 0xce4458804295d7 0x173c30487668087 0x2bbe05f80f68ecf 0x29f242fc00d10bd))))) (q (q (q (q (w 0x2bc615381d504fa 0x39405481611531 0x75c4fd41618796 0x16f405d81010d9e) (w 0x75408289fa95e7 0x2bd618d8ab0820b 0x24ce183893311c5 0x1c92442c5bd1109)) (q (w 0x2bd257bc735131e 0x5f4485437586ea 0xa449286c895eb 0xe0c4bb4af9804a) (w 0x28261668a0892ef 0x2bee0b581790c3d 0x2a5257ec25f1321 0x192c1054a9582f6))) (q (q (w 0xacc15b84a9057e 0x12243b6420b8b4a 0x12a606188b2856f 0x9f4325c825053d) (w 0xe2257fc0e30552 0x16f457f8af395e6 0x1c5c4c787069603 0x9f42de864a9607)) (q (w 0x242c5814b058552 0x2c04583caf702fa 0x2c26080828c9603 0x5f4585c90b0e7d) (w 0x2c065808b0d8e42 0x2bca587c2b70e6d 0x2ec3604af39602 0x38c44283891603)))) (q (q (q (w 0x26143ae4b118552 0x9f42de829f0576 0x1e0c5848b138552 0x1e34154827d1622) (w 0x1382579caf30f0a 0x16f40824b11848a 0xa41fc410595e6 0x156c5194af3804a)) (q (w 0x17c42f981710726 0x2c5654b848d0916 0x1daa325c0e30c95 0x2bfe57f8b1783e2) (w 0xf4457f85bf0825 0xfbc57a8af695ff 0x49257fcaff15ef 0x192a092ca7f152e))) (q (q (w 0x94c399464b8b7e 0x2bdc58b840d11f6 0x2ac0924af795fe 0x17240ee8193051a) (w 0x1c3c38382410e06 0x16fc07189fb053e 0x41438e82a904fa 0x5f4352870b0e22)) (q (w 0x214c38b412595ee 0x2bdc0be843d024a 0x1c542068b02824b 0x1cda092caf7024a) (w 0xaec429c2e904a6 0x1fac2df80e3053e 0x49438c82a904fa 0xfbc1e8841295ef))))))) (q (q (q (q (q (q (w 0x2bfc41487e095ff 0x494154827d15ee 0x2bde3d187f4824b 0x10224c3c98713f5) (w 0xa340b280ab157e 0xa7c11f824105c6 0x9f42df80e313f6 0x171455b4aff8552)) (q (w 0x18ec21a867d0c62 0x5ec097835f0c6e 0xf641eb8141012a 0xedc459848d0916) (w 0x10f457f878308b2 0x1ddc3be828f01de 0x41409287850d6a 0x10d641487808283))) (q (q (w 0x494154827d0282 0xaa413e864a824b 0x104c092878d0ff6 0x20a43f4414187a2) (w 0xaa413e814115ff 0x85c25f4125824a 0x166c06684088283 0xa140b040cd876a)) (q (w 0x1bb617f86ec82c3 0x167c2f887d909b5 0x2c523ecc3f30b36 0x1d8c358875f087a) (w 0x17c42f985c9070e 0x17c42e487709607 0x17243b44b039606 0x2c0e15d8b030be2)))) (q (q (q (w 0x11442048a9905fd 0x2a2c14f823f1606 0x4142df840d10f6 0x2c0e13e81250556) (w 0xaac209c8290825 0x2c0c13e8125162b 0x9f4155828c9607 0x2c5a58cc0c1162f)) (q (w 0x4060928b030202 0x10f406689ab07b1 0xa7c3c0823f0576 0x49415585bf081a) (w 0x2c52066c10504fa 0x4940668b0384fa 0xaac13e8b090202 0x190c0e440cd824a))) (q (q (w 0x58436741018c2a 0x58405d86ce82c3 0x104c15585bf10f6 0x49413e82ab047e) (w 0x9f458480cd020a 0x4a066c1250556 0x2b6c171416194d6 0x2a6434a441382b2)) (q (w 0x1fa411f885508a2 0x16fc071840d10f6 0x1e3458187fb0556 0x3360668105024a) (w 0x4162d882a311e1 0x10b2092c3910921 0x38c08d8119010e 0x8fc03742a38b7e))))) (q (q (q (q (w 0x1cd2535c5bf01c6 0x29aa56dc17d1216 0x2c1c581c4cf019a 0x2c0e1548b02960f) (w 0x1c92583c2a9160d 0x3044f44b0984a6 0x2c5621e88f693d3 0x1e0c05580c10f02)) (q (w 0x2c0e58383891606 0x2bec1758afd05e1 0x2c3c38c49b99372 0x2c0e5818afd8f0a) (w 0xbf2583c1f10ee1 0x16f4071806f110a 0x30c4598768961f 0x2b6c5828459131e))) (q (q (w 0x3041548b07161e 0xe2458180cd0176 0x1c54379871695b7 0xaa405d80c1161e) (w 0x3341c48adb0e3a 0x5341fa4adb9606 0x7fe0ff81a4960b 0x2214587c0bb05f9)) (q (w 0x16f407182a300de 0x2c4a58bc2a904fa 0xedc22c83f50186 0x1dfe223877e9627) (w 0x2c5c3c18b130869 0x2b6c3c4827d0552 0x10d657e8b03019a 0x1f62037c0e300dd)))) (q (q (q (w 0xb8c43a45918b22 0x16423ecc06900d6 0xa6a56dc32308b2 0xc8c3da44138826) (w 0x13e456d4afd87f2 0x2c0e3a681fa95b7 0x13e42c8c3230b21 0x2bf64598afc9627)) (q (w 0x1a7c34581610d39 0x1fb456d87ba82c3 0x1edc4d588e89637 0x9f41558b1d8fbe) (w 0x21c40618aae963f 0x2972557c3071166 0x1d3413680df085a 0x36c08d4a5d8556))) (q (q (w 0x29740fe411b8176 0x29f20fec2ab04fa 0x9f41558161039e 0x1bc3ec811b03fa) (w 0x33421a82ab047e 0x30c43d86ce82c3 0x1ee43f58323124a 0x1bc0b087f70fc2)) (q (w 0x33421a82ab0236 0x1e8c3f64161847e 0x16420fec5bf163e 0x1ed22c8c4590556) (w 0x164452ec45910aa 0x16461558b1b09da 0x1ff43f28aaf0f79 0x7f422c87a30b22)))))) (q (q (q (q (q (w 0x4720fec5bf0556 0x73c1fb80c30826 0x1fac1db83230d9e 0x7f43fb87e10f72) (w 0xaac08d81610b7e 0x29aa0b0c0cd086a 0x16644d441fd8556 0xcac369441389b2)) (q (w 0x2ac4724591962e 0x20a42c8816094d7 0x9f421a82ab019a 0x21ec07f828c82c3) (w 0x3fe13e82ab0d3e 0x1ed2557cb1b0ff9 0xaac37987e51626 0xce207fc0ff08b2))) (q (q (w 0x1fd42768323060e 0x1fdc3f087b90fd6 0xcc3d180ff162f 0xaac0b0823f00de) (w 0x462037c0cd086a 0x1bc05d80db085a 0x12413e82ab019a 0x2972037c43502c2)) (q (w 0x1f9207fc4591626 0x9f458e80ff0de6 0x1e8c58b82ab155e 0x58403785bf0066) (w 0x2c44039406f886a 0x16f40ea87311522 0xac024882900de 0x9f421a82ab02c2)))) (q (q (q (w 0x1164589877a80df 0x1e140fe80ff8f06 0x10d4155806f0f12 0x10d40668591019a) (w 0x58606d869480df 0xa8c20180ab157d 0x1fea0fec5bf01c6 0x10b6037878d161a)) (q (w 0x7544fd8af102c1 0x1a520b0c8050b7a 0x334155811b03f2 0x24ba08dc06f085a) (w 0xc8c1ec89250156 0x11440fe87f3076e 0x41c3e08161091a 0x9f40be843d0236))) (q (q (w 0x1fec066842d0556 0x1bc3f4806f0f1a 0x97c00b406f9056 0xc1c43c40cd8c62) (w 0xb241618740820f 0x5860df83488237 0x7f639c83070e59 0x1852216c38712b1)) (q (w 0x35c31b863b019a 0x9d413b814f0ab6 0x23343cf837f1032 0x24b2066c2c90386) (w 0x13ec3cf837f102e 0x1f2419344358386 0x164613086868ab7 0x1bc0be890b0e45))))) (q (q (q (q (w 0x9401382988c6f 0x1f2616488228e63 0xb2417546378c6e 0x1bc31b817d0e0a) (w 0x168c0dd82928c6f 0x2e4184886e919b 0xf5c05888cc925b 0x209c3c3830711d2)) (q (w 0xf4c22e839d0f16 0x1ddc3be848d0922 0x1e043bd892d087a 0xa4c1c98160919b) (w 0x122c53285c50b8e 0x17c43cf88ad0be6 0x16142998a3e82c3 0x1ddc393854f0a1e))) (q (q (w 0x1154413878b0d6a 0x1d0c3bd851102c2 0xa4a287c77700de 0xf5c19e85a303c6) (w 0x143c3c383071266 0x5ec0b68161090e 0x1ddc3bd8511119a 0x1bc3c0843d0e86)) (q (w 0x121e169875c83c7 0x1c24037874303c6 0xb2442941e38c6e 0x1e1403787530a1f) (w 0x97c0bc82ee8f3f 0x1e7e3cf871890a7 0x263c3a048cd83c6 0x10343e488e98ea2)))) (q (q (q (w 0x28ca496c06f119a 0x34c149822f087e 0x225c45685f302c2 0x121c22c8a951022) (w 0x1d0c38487830ef6 0x24b43be87770d6a 0x2336466840d00de 0x1e12496c44714e5)) (q (w 0x23343a987190a1e 0x16ac551450f80de 0x139e2738292919b 0x112497c22f0525) (w 0x248c14a4933802e 0x290a138c2710b62 0x299c2f784c10a2a 0x16742d0827504ee))) (q (q (w 0x9c62d5827084eb 0xa4a13bc25905dd 0x88c113892393fa 0xf2c06e879292b3) (w 0x25060e18940931f 0x205c061895309b5 0xdfe0e184fb06fe 0x137441e8321145d)) (q (w 0x2024a9c1c309f6 0xeec06b49fd8a76 0x28cc2f74a2f876e 0x15442094a5d947e) (w 0x299622383188827 0x29ce140827f0d35 0x188a13ac1e104e9 0x15741a486990732)))))))) (q (q (q (q (q (q (q (w 0x21e43c4434992aa 0x16cc2dd87888733 0x584228827106fe 0x5861e187770ef6) (w 0x17242ba8a110be1 0x1bc0b0874284e3 0x113c4af85d10866 0xf0c06083e7088e)) (q (w 0x1bc3a1850f090e 0x5860f186370e12 0x17cc3c4832109cd 0xed421a83f3115a) (w 0xd24245437f8b52 0x171c1498433037e 0x17cc1f380d30b8a 0xdfc4088897115a))) (q (q (w 0x1ad43bb877d086a 0x1e0c060848708b2 0x1d0c0f1850f02c2 0x58603786370e12) (w 0x78e27e832314a1 0x3321a4c0c110ad 0x33616484fb086a 0x35a0b0c1610f3d)) (q (w 0x209c3ac437f8c72 0x10d60be82ed04b6 0x22d4248824b12f5 0x141418385ef05da) (w 0x17c43a484350eaa 0x10f408d87410b92 0x1d0c3a286ad02fa 0x10d6037872300de)))) (q (q (q (w 0x1d3a273c5050e91 0x1c8a21ac06f086a 0xe142f9450f84b6 0x1f2421a4637870e) (w 0x2046276890e8f3f 0x12440bd812f07b9 0x1df43bd843d12f6 0x17242f886b50eee)) (q (w 0x80410289c105a6 0xb4c2e482b3115e 0x14d41b6412f84e6 0x4bc393417b861a) (w 0x4be21a879f0eba 0x4be097879f0f01 0x1404298839b0f4d 0x10d618e8a3487bb))) (q (q (w 0x23a415686af0e25 0x20a406e8a128a03 0x30408f81190056 0x56c23f4119855a) (w 0x11fe004898e823f 0x16ac13f888105f5 0x46408f847f10fe 0xf0c1f483e7088e)) (q (w 0x1f2428041198182 0x47e097816100de 0x28aa23fc5051169 0x26143c14501878a) (w 0x1c4a3cfc40d0e27 0x1d74169879f0232 0x4bc08f806f0e86 0x49c1bf411982c2))))) (q (q (q (q (w 0x8bc17582b315f6 0x25142ba85ef1346 0x1f2c07785c904e6 0x47e3a982c90d9a) (w 0x4be14080bb0519 0x169426984e30fed 0xedc0db85490656 0x47c4a285ef07de)) (q (w 0x1db413985c90592 0x1f843c2806f0ea6 0x1544088411f8232 0xdfe13f86ce8223) (w 0x47c15688290502 0x1dd208cc11902c2 0x1d6c3c687fb107e 0x291a037c11900de))) (q (q (w 0x17c208cca0b06a6 0x4e208fc5c708aa 0xdd45584353809a 0x18a433b43758362) (w 0x8b611684d88b8f 0x1b9a314ca7105d1 0x1c4e31486cd8586 0x147a3cfc5e1098d)) (q (w 0x147e03786cd00de 0x3e407a8015008d 0xe844c8863901b2 0x124405783d308b2) (w 0xb240c18a37091a 0x94c2844047859a 0x99c02083a48a13 0x11a1d2c6230cee)))) (q (q (q (w 0x672023c183032e 0x8341eb85a30b3e 0xe940f2834106be 0xbc405b804704ce) (w 0x193406c88eb01f2 0x2644030862d0c72 0xb2c16682c30592 0x124410380af12b6)) (q (w 0x11e0c1848d08b2 0x1244023808305e1 0x60c01182eb0306 0x3d415384b8808f) (w 0x94c3b587070b7e 0x46c178827d0de6 0x11c41182bb0586 0x11e21e80b50306))) (q (q (w 0x8fa057ca911605 0x11c28f40b783aa 0x147c4ce876c808f 0x164a023c04701b3) (w 0x14440f74125824a 0x94559419d8082 0x11e2f2804683cb 0x1c920f3c1e705e1)) (q (w 0x86443e420d9216 0xa3439280ab05e2 0x1b9c08d818304fa 0x79c07d43418586) (w 0xa9c38380b50306 0xb0c1a086e70236 0x208c02385e500de 0x79e14086ce808f)))))) (q (q (q (q (q (w 0xd064a2894f0bdd 0x11e02385e501b1 0x218206cc5bd11f9 0x135c1b1839f095a) (w 0x13d450d85830b02 0xb8a1d2c3230aa2 0xa743ec881b1062 0x16f413e81d51522)) (q (w 0x13d61db86be8973 0x147e17a82f909ad 0xbb2326c4ed0f75 0x86c53f882f15f6) (w 0x17244ee81b30356 0xc1c43c88f30e6a 0x1fb43cd876b094e 0x1ce2176caf90c6e))) (q (q (w 0x4c402c817904ee 0xa341db80ab11ca 0x117c2f78a7f0aae 0x179c26b467788ca) (w 0x2c4c19186770b32 0xbb627c827d05da 0x1f6443d80bb05fd 0x16fc07182a311e2)) (q (w 0x9da2f3c27d081e 0xc341eb427782f2 0x9dc2e686778882 0x17bc53f85f10aae) (w 0x1eec3db872d076e 0x2c3a2e6c78f0d76 0x38c15185e710f6 0x179e13e840f0b7e)))) (q (q (q (w 0xcb2379c9ab10e1 0x96c51247a78756 0xedc54186f28f93 0x2c422089c28f97) (w 0x1f2c22f83d70172 0x178a22fc3b710e2 0x73c0fa47d9889a 0x6cc01b802090fb)) (q (w 0x1040f6402180a2 0xbcc17c84bc806f 0xac40cc81ca91d3 0x72e232861e8333) (w 0x2542232c00f122d 0x29ac14648fd8a8a 0x245e29488f2921f 0x3e2467c5bf119d))) (q (q (w 0x2d407a494f9332 0x4c4519495582ea 0x5e4178498f8b36 0x14b42c0499984ca) (w 0x4c421c8a3f10c2 0x1124d1c3b711ee 0x23d4492870d0662 0x2c409a8095105e)) (q (w 0x11631c86270172 0x1d7c3b289a30e49 0x11417849a38d62 0xb2c16489911346) (w 0x1ac43af8765059a 0xaa41de876b04c2 0xb0c15d86e704fa 0x5e410640458a1a))))) (q (q (q (q (w 0x1161618707008a 0x16042c183630745 0x19c42a883a5041b 0x13cc17881790c56) (w 0x1c943b5877104b6 0xaac13e85e701b2 0x1b9c3b2875f0d62 0x11c24185e5008a)) (q (w 0xb3416582c30576 0xd8e28684b0808b 0x46a1d2c50d03d9 0x8ec0ed4045808a) (w 0x8ee25a853683b7 0x101a258c5b515a5 0x16dc57644078b6a 0x1d7e304897c8d63))) (q (q (w 0x25da496c44b1259 0x16f456b49778052 0x217e141885e92fb 0x25024d1c2ab15b9) (w 0x172c54744f189e2 0x11ee2dc847a9283 0x2bc24d5c5bd1595 0xbe44e149dd8b7a)) (q (w 0x179e15485e685f3 0x82057ca8b015d 0x1cc445e40218616 0x270e31b8a5c917b) (w 0x268a42fc5bd10bd 0x14b44a049a38b72 0xd4628283509283 0x824fbc5bf13ed)))) (q (q (q (w 0xedc4b140218166 0x18a6022862892c7 0x11417482611365 0xe2405d868c9423) (w 0x1c944d7873b13ba 0x114174825b0bca 0xa52314c6291422 0x28460a58147115a)) (q (w 0x6fe2aa81bf1245 0x18a4022850f05d1 0x155602284ba8a1f 0x9cc2e481991289) (w 0x2bec32289af0333 0x143c02287310c6e 0x94412d87250aaa 0x143c02282e905d6))) (q (q (w 0x10f40be83d2808b 0x155600880f68a1f 0x2a12314c2a71149 0x362452c2a70b7a) (w 0x23843924923854e 0x1160228175133a 0x5d411489b305e1 0x51c04e81e49367)) (q (w 0x16f40ea82a4813b 0x19263248698828f 0x8bc28e81990aba 0x9cc4a288af0bde) (w 0x157428e88ae9427 0x28bc2d24a1b8bde 0xa401384da944b 0x179c17685cc8053))))))) (q (q (q (q (q (q (w 0x1932515c0470bca 0x179c364464d89f2 0x2fc3634a2f8d4a 0x285a523c28d146f) (w 0x1bfa50bc28d0b62 0x29fc5404a51904e 0xf9252ec2b1112a 0xc2c19c4a6b8632)) (q (w 0x2a0605f801294e3 0x29360678a4d11a5 0x135a1d9c08b0765 0x2fc3674a83895a) (w 0x15062a084c4950b 0xe9e3158671074d 0x10c2545c0c30c51 0x29aa547c409014e))) (q (q (w 0x29ae2d685d10ba6 0x1422075c0eb0519 0x96c38f45098082 0x1c453d848e9547) (w 0x71c0e2890880e3 0xef20e3c293052a 0x1dac53dc27d0552 0x11c37a4aaf8dce)) (q (w 0x1d8a023c5e500de 0x1dbc154827d121e 0xb0c15d86cd155e 0x243e16187690236) (w 0x12e2559c0090d8d 0x86c08344b9854e 0x1bf43778abf91e6 0xba424486e10972)))) (q (q (q (w 0x1bfc2f286e70dc6 0x122648786fb008a 0x28cc099813502f5 0xbb451583a9131e) (w 0x18ac33882a90f52 0x4ce0b580450db2 0x7541c4838f1149 0x92c099880302f7)) (q (w 0xba417585e7048e 0x1cf44a482770e3e 0x120c2f2827d0552 0x11c2448637008a) (w 0x21dc2c74133921e 0x23cc083852903c2 0xba412384a70a0e 0x7864a4860d0e5a))) (q (q (w 0x1cd42e4845f0be1 0xc1c31b87250e52 0x1aa4154840f071f 0x117e354838e8753) (w 0x19841948acf0239 0x18dc17581671372 0xea422f83ef01c6 0x141c39683070d52)) (q (w 0x7860f082a91292 0xc1c472813511e9 0xe9c05c824e826b 0x1eac31383370086) (w 0x141455f824b15f6 0x10e0b58179060e 0x10c1c785e70e05 0x120c2f28135145e))))) (q (q (q (q (w 0xca61548637008a 0x1ef449280c31149 0x17243308a2b064e 0x92c3db876315f6) (w 0x1c3c35d872d0bce 0xca4154827d0bca 0x78431b82e905d6 0x122448780470266)) (q (w 0x7864a487388267 0x5ee13e82ab02f5 0x5ec3fe82ed0f75 0xaac2f382e9048e) (w 0x4cc48781e10e36 0x4ce2f280470912 0x50209bc1370dcd 0x129c27682e9042a))) (q (q (w 0x17241398a13115e 0x4dc02286e70dc6 0x9d414c41378dca 0x188c0a78463052a) (w 0x17c445a855d0d32 0x50628386370bde 0x16742cc89ad0525 0xc1c174824d0282)) (q (w 0x5062838853008a 0x33606682f512e9 0x1cc40a089490e59 0x25243918731019a) (w 0x2afc3a440cd8c6e 0x9ec13c89ba8283 0x5042ae8a1b116a 0x5ac030862d0d2e)))) (q (q (q (w 0x9dc17482eb044e 0x1143a286ad0e96 0x139c3a085c90e46 0x4cc3a085c90bde) (w 0x14d425e4141921e 0x1664519830d02f7 0x5ac4ac826683c3 0x1cc417482eb02f2)) (q (w 0x4d4021424d8c6e 0xba4398863705d6 0x255c3b14043808a 0x1734228840f0802) (w 0x1e3c11f81e10be2 0x13b431b8731099e 0xbac13b824b02d6 0x172450941e185d2))) (q (q (w 0x7843b18275808a 0x4dc02384830086 0x5044878133019a 0x4cc0668045049a) (w 0x2522021c141121e 0x134c51240cd921e 0x18e42ba89450bde 0xbac125816b15f6)) (q (w 0x9d413985c905d2 0x3343e786d10ede 0x10c48781330eaa 0x1cca021c0430e72) (w 0x336021890f1292 0x297444a82790391 0x36c35e413394fe 0x4de13e88a513ba)))))) (q (q (q (q (q (w 0x29fc13b86450395 0x1f943da81331626 0xa3c2f387df026e 0xab436287c30bca) (w 0x4ce3b485c90e2a 0xba410a8217154d 0x17244048a13115e 0x4cc3a787b504e6)) (q (w 0x33439987e30ed2 0x10c37a890f008e 0x3340228a50819b 0x4de3d180cc8267) (w 0x26741788b090e0d 0x2afc188414182ea 0x129c3e541cb80f6 0x1dbc3b8876b0396))) (q (q (w 0xa9c452862904ce 0x1ec413898f04fa 0xaec16682cb0236 0x26dc3b987650186) (w 0xbac178802301f6 0x5d405a899d12aa 0x5060a081df008a 0x78613c8203115d)) (q (w 0x3da101c2f90981 0xc7c1be42178b72 0x99e46f871e849b 0x2b9a13ac4150939) (w 0x59c0cb4299899a 0xb360a88b048597 0x1daa176c07512ed 0xc362e786091136)))) (q (q (q (w 0x250c2a1888f0919 0x17f422884790aca 0x1db40c186070bfe 0xaec18685cf0b6e) (w 0x4ea186c7730ed6 0x65c38c4311887a 0x1db42598724863f 0x173c15d876b113a)) (q (w 0x6f44b4430d861a 0x6bc0f44327834e 0x114424643298a06 0x181c0c185ff087a) (w 0x22742db87590ea6 0x3da1c7c14106ba 0x18a415388d701ca 0x50449c835d0b6e))) (q (q (w 0x3c2aa40e584fa 0x1c6448587368753 0x177c2ff8451091a 0x3bc0c680030866) (w 0xd7444e85b707a2 0xaf41c780e50282 0xc420c6c1750576 0x23ec07a8265013a)) (q (w 0x1d2c132c0b50306 0x5041ae889d0ea6 0x1c44132831e8623 0xd7444e819701ca) (w 0x5d415d83110282 0xc3415e82bf031a 0x150c226888281cb 0x181c5378ac7031b))))) (q (q (q (q (w 0x99442a87ea84cb 0x17fc2fe84510aca 0x5042dc835d0c0e 0x5d453c82f084cb) (w 0x3943a882650fe2 0x39618682bd0576 0x2a32132c0cf12a9 0xc460ee830d801a)) (q (w 0x342d9842b079d 0xea21c7c1dd063f 0x6344c543a986b6 0x1c8a0c6c7590aca) (w 0x63422fc17511c2 0x17f45378451127e 0x5041ae82bb0bfe 0x1226226884e88c7))) (q (q (w 0x14ec4418495117d 0x1d640c686011316 0x18042c38274831b 0x634222846f0bc6) (w 0xf4407787590912 0x114455c418d87de 0xaec132818c84eb 0x636231814106ba)) (q (w 0x6360c6826508bd 0xedc22fc9890ea5 0xedc4c4876c88c7 0x6360c68463057a) (w 0x118e1db898906cd 0x18241db826508bd 0x1d7c1d4418d831a 0x7740f484071276)))) (q (q (q (w 0x6dc5378193034e 0x99630485fd0486 0x18b413289ff0c29 0x1dcc39e871f057e) (w 0x94c15d87a90fae 0x199c39e871f02ea 0x1cc03a830d03ba 0xa7c15282a70486)) (q (w 0x94061814d0192 0x17f42ff847707de 0x9f430482bb14de 0x17fc22888b30b72) (w 0x16e41ae83d10c12 0x9f415d81411272 0x90e42a87f883bb 0xa7c15282a7071d))) (q (q (w 0x199c2b684a904fa 0x17fc2fe84510486 0xaec1e881dd08c6 0x16e40a0835d07de) (w 0xa7c15389b283bb 0x17fc22888b30186 0x5042dc835d0c12 0x96c4cd424384fa)) (q (w 0x774121817505e2 0x3941f782bb031a 0x1db415e875281cb 0x221c2a284c4831b) (w 0x1d6c15e877483bb 0x121c14101ca 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,990908477529653400),(3,2150098839976533167854894152990724),(7,128657491853459),(8,128657491853475),(9,131952268165232),(11,468400752277372933),(16,454903697558937605),(17,2147688455),(20,57181517660167),(27,3837251556495415623705),(33,8412670130557251231768),(34,69826572361793),(35,1008922873286893592),(37,101166412513432),(44,564532698138107373520033136656),(48,14942214005766452543494),(55,17047486617),(56,117269937010192386619605008),(57,95668115996806),(60,53332622319625),(64,1053962173800874068),(68,101166412513425),(72,9445858998153257984224),(73,62870636635070971071570060),(74,10256632915856673923093),(78,25994783057009696403808272),(82,9224371956933029175443),(83,100065961246871),(87,609139343898264952382946590856),(91,109413689270439),(94,990910679572750483),(98,17614096571487847502423012084151386128),(102,1026937271796375576),(106,752161617890566214),(107,10256777031044749778962),(108,8523251547150365376681),(114,1148464638586249241),(115,866596112242180292797012377630),(116,819743653069250706),(117,74356833941526190629372056),(118,963870386419859607),(123,9224480020230516654214),(127,64684320575430343671947328),(128,1338772745269375909803418336673796),(130,972895729294401689),(131,463926292661215268),(134,792726454291079317),(135,9261256434031359631513),(136,4685981958661636407358),(140,17614238560734473457059873699915997190),(141,100064081485887),(143,69825498669118),(146,633898146676459607517467213856),(151,12349284499),(152,46734747738132),(153,7822104104220903350296),(154,454911396825079841),(155,116556755902488),(160,69824693149721),(161,571989590349651988),(162,136127071398036826470888273034426607255556),(163,8523251546600273944726),(174,53332622934081),(176,1144037461929959551),(189,3837377684775188856877),(191,3837251552646923583513),(192,4169401032363879833612),(198,1008906378532102207),(200,12819062930),(203,62126769381408),(204,727947130257991412769911849000),(206,328789163828871193),(208,12013854784),(212,486445941138989091),(216,1153058959735431388),(220,328780366661976081),(221,1582191373794258791636246970105860),(223,4685981935568670810153),(227,2089281327771814240621441486815236),(228,10846928735012546469922),(229,140213118399071387322104630646326520168457),(230,10847144912193109418018),(237,100067035119783),(238,140754267447501),(240,571991241496305699),(241,3800452665382795550758),(242,212949262803023434589264822288),(243,123157316124768),(248,69825498456123),(251,1130524467246309524),(252,828762948092846216),(254,125350030385196),(255,97867676278827),(257,17282012691426659095524608977703845892),(259,6510207008),(260,14905536726140376105006),(261,11145076283906238189301179624172574352832548962310),(262,831929862612931781365135179792),(264,16040419490),(267,77078245196726063879831686),(276,62126769381401),(278,4058752127208773902383),(285,130307496738860),(287,1884359),(289,819701865788203033),(294,71335036063469213077577868),(295,46734680629268),(296,62126769496111),(307,131952670539881),(308,122105640140007374858846224),(312,534855084482324628205791043639),(314,9445881516151193190495),(315,35738289020945),(328,257510570782376071020819980296),(332,8707917164964172300388),(333,855785096552431766),(337,65289927187904619238072468),(347,8264713354955475755049),(348,62129386938416),(357,88518269870121),(358,47834259251231),(371,292766415063482400),(374,5350015188124945465374),(379,25692736069540179337207812),(380,250093812170447533423001124868),(381,108312768168070),(382,13355991186),(383,116009349562502),(392,41543364910559431763773509938099585191),(393,11953868503918762827780),(394,11953940561512800755716),(395,11953940565911115702276),(396,1053968221517553861),(397,14228750533),(398,15302492357),(399,75566940528418967394861219),(402,179226167279687),(403,463903200232415267),(404,4169419050612022386726),(405,1753287),(406,77380624486822979907141840),(416,74357460874085975103856695),(420,117112149835929),(421,112710814679174),(424,486444290798067748),(425,202679577162711057),(426,120407396073606),(427,129203489095814),(429,128657491853447),(430,16845357141),(432,1108008118578200754),(433,11275214953),(435,141304357847136),(437,141295700803680),(442,1153058959735431380),(447,123157315993696),(452,12282175636),(453,77380476854314797773791442),(454,1013405584475758726),(460,1035883444196343844),(465,12396644407632368042000),(466,508933148923707400),(467,2271867584580155762065474714730502),(468,9224480051020600803506),(472,123159329734800),(473,131955422757001),(478,7932955736791659724953),(480,14647120165776485146642),(486,105015307264163),(487,981902380739747986),(489,508960090381426720),(490,3837377677628765667349),(494,4169419077551936512045),(496,1062975420973621459),(512,999917878962077846),(515,1153061708111863998),(521,4685981958661636603942),(530,50033483800596),(532,9076793500193768792262),(534,277332120402588623616199491590),(538,8412706208291262996684),(539,69825498669088),(541,62126769414169),(560,8032096675049588280127517135863814),(562,128657491853384),(563,12913153249393756520478),(564,14462814860124271362078),(565,12913288357382577635358),(573,633902378359572655932993306758),(574,1008928926708973726),(575,499958389288804420),(576,1144036915530088606),(578,141295700672576),(579,69823283847223),(596,83019436843093),(600,1148547113099509926),(603,32439284260889),(605,62126769553449),(616,572019279445581865),(629,4685981958111746515017),(632,495452590638030889),(634,463922444504834121),(640,120411020501140),(644,3726571101399275610137),(647,508960089911664705),(651,138002400739352),(652,549500184615862322),(655,60480119693379),(656,36876296268389996135145517),(658,1126018118436970674),(667,130299644903468),(668,16175161573),(672,132506520756420),(679,7583703081),(682,619044377214654560520776073350),(684,572024230066503727),(685,252561531298705554139634515972),(686,13503521126143666995246),(687,13503584177088541573166),(688,13503584176538450182190),(696,1080995317913796782),(697,1144046262788374702),(698,69822948237334),(701,11145210126494039864279878252958586797879931944966),(712,508942495980642345),(723,1112518866104737967),(739,2760969),(768,1153061708313116862),(769,1148522920622030982),(775,141304291786849),(776,207996898847158477818741964804),(777,14352044320389790793794),(778,14499438098204019703812),(779,463906499706937385),(780,436895897998401561),(781,14794586003383372529668),(782,14794766178158820032578),(783,14610172612439680614406),(784,15089733908562725355524),(785,15089787958356128956422),(786,4362469401),(788,7932955736241568293014),(789,14351918195407746891782),(790,14462598659850004201478),(791,14757800630218742456338),(792,14794640053176776130566),(793,7951019038277249810684646955024390),(794,149741523498488979248837703033949887004678),(796,3252503),(798,247607956756579826726766428164),(799,3219749),(802,3252519),(804,3006759),(805,64986552030362041867575361),(806,15301681255),(807,1153058959399854293),(808,572024230267805751),(809,10872832079),(811,3219781),(812,3252549),(813,3318085),(816,3252551),(817,3285319),(819,140203907670206),(820,105015240040582),(821,14610298737421724516418),(822,3837138964855463813125),(823,15053020595190753755202),(827,55531042127949),(828,3187039),(829,609123930094064865855935275090),(830,14499618272979467206722),(834,3318111),(835,35738087776304),(837,10872832072),(838,10872832044),(839,92369849565224),(842,139648849559678),(845,125355198398564),(846,126454710026342),(847,117658617004118),(856,1153061708313092311),(857,95668115996730),(860,122060489269402),(862,116559105376340),(863,463922444504809545),(864,10872832064),(865,100066430959670),(867,89070643593240),(870,684616966711271448),(871,123156175143008),(873,127006882062505),(877,1067481769177907300),(886,8117526748223207784582),(889,828760193810210884),(902,468400752277348360),(905,684616969932513304),(917,990909029164671124),(931,1130522268021661844),(934,1085464828318040198),(944,10872832058),(947,9408866422016467181778),(956,1080992568060772464),(959,128657693253696),(968,1067470223769706644),(969,8191327264458147020934),(970,1148547663124029610),(972,62129655578703),(974,32439284391977),(975,1876189),(977,1876180),(979,633902075796053851399306092749),(981,3763523139640452431888),(983,3837170490052855488520),(985,137453383598263),(994,123314971882583162079371284),(996,4169459613798752591917),(998,140754602917997),(1000,4169459613795195428873),(1002,828762947891413055),(1004,1153058959399854285),(1006,828762940978290711),(1028,62126769553453),(1029,508942495980642349),(1030,53332421566496),(1031,62128917159968),(1032,60480052568134),(1033,436896996973273119),(1034,4169432591651031146543),(1035,54429986775078),(1036,4058752127206357917737),(1037,596756921190862108112477814918),(1038,9445881521099398430792),(1039,2150158270771006118228631549427716),(1040,12819284113),(1041,6510092350),(1042,12818587713),(1043,1974501),(1044,117110337847449),(1045,14295687321),(1046,17181925502),(1047,14647012050793696116740),(1048,11745296521),(1049,100617260572820),(1050,53330676531225),(1051,3984965149814423920681),(1052,486445391383207977),(1053,137455463973047),(1054,4058752127205888016406),(1055,53330676506679),(1056,15436415081),(1057,81915763957782),(1058,9076798002144061595846),(1059,4058752127208773836841),(1060,1126035161471426738),(1061,2056318),(1062,4169450606598088400937),(1063,1153057310467915981),(1064,35737148137497),(1066,53332622876737),(1067,14161477780),(1068,9076770979996407218326),(1069,123709488275604),(1070,972894631594459205),(1071,8523359633541422145688),(1072,2150158270771006118235229424582662),(1073,572024229194063927),(1074,130307497607280),(1075,101715093749800),(1076,130306758541376),(1077,7859114700806403817619),(1078,954858789118541908),(1079,53332018757652),(1080,47834460618772),(1081,990912329042010260),(1082,104465954168967),(1084,56631627382820),(1085,9076626847213192241302),(1086,828762948562657443),(1087,117109935120537),(1088,1108004270019068039),(1089,140754603049180),(1090,1040432681274597526),(1091,140754267250885),(1092,9408668240540568117401),(1093,122606352269456),(1094,53332488618009),(1096,140754266464349),(1097,1148555360108060892),(1098,463926292795432998),(1099,572024229395619902),(1100,1143949493952536631),(1102,1148555359034204350),(1103,130299644903488),(1104,3837125451857222836232),(1105,22541666254865),(1106,1040432131183288470),(1107,4685981960860659884105),(1108,59380540940324),(1109,1157541659983741012),(1110,69825297104947),(1111,571991241496346666),(1112,468414498119122961),(1113,51682885672982),(1114,499958389490360388),(1115,4169450606599229276177),(1116,4169450606599229415441),(1117,9076761955202013356184),(1118,17115575208504905251150354186911219716),(1119,140203907702992),(1120,990912329042010308),(1121,14757827656764711682078),(1122,120410819035284),(1123,3800358072196287201288),(1124,4169428086949006385193),(1125,3691397127),(1126,999917878962077875),(1127,7932928714643804045465),(1128,609122116668419431165386235924),(1129,391847256133091353),(1130,328785314464317460),(1131,9076653869361651851427),(1132,1876173),(1133,328785314934104084),(1134,436889298781020180),(1136,62126769414176),(1137,454914145604149268),(1138,454911396825079828),(1139,3837377677627759034388),(1140,59380608049219),(1141,436884899660742676),(1142,752158315597078564),(1143,4169450604949156732964),(1144,7969961829224420925593),(1145,486445391383535689),(1146,50583374045252),(1147,50583374045204),(1148,4362584089),(1149,6510092336),(1150,1067481769916973100),(1151,15704924331),(1152,74356833941526190025367704),(1153,9076766473646993752159),(1154,4169432588350818648072),(1155,139646432714777),(1156,1582191373794443236556237485244420),(1157,35737148137504),(1158,67626139820052),(1160,628911625031406149845175746576),(1161,62128917061677),(1162,255045572327589054522597621764),(1163,1067409743314329673),(1164,3837359656632314044433),(1165,18611443541021799205431631442608496683),(1166,1148555359436816562),(1167,140203907670214),(1168,53332421566534),(1169,1040435979809603753),(1170,47834460635158),(1171,9408965510005369086167),(1172,55617339931263982684496008),(1173,1062975412315529298),(1174,128657693253728),(1175,499933647189983279),(1176,1153054011597127791),(1177,5354813648654648176182131672875017),(1178,2150175607069896720337866078683142),(1179,8191327264457341984921),(1181,131956697014313),(1182,3837386668332527419400),(1183,423386199433338905),(1184,4169446102449913290797),(1185,128657491853370),(1186,69822948237350),(1187,2576059158259343650326785458044932),(1188,35738289020969),(1189,137455463973027),(1190,1067415241073754160),(1191,609123930057148783290159931400),(1192,128657491853356),(1193,67103352950386161659338793),(1194,46733606461462),(1197,6174711875),(1198,4169419070954866581540),(1199,128657491853376),(1200,1026937274548166740),(1201,10323015092612445390802234088533407480576980598788),(1202,1067481769177907244),(1203,486413501519396881),(1205,436871705521192977),(1206,2576128492272046993798200480104454),(1207,941314451776012336),(1208,572024230469525566),(1209,463926291855884326),(1211,3763460089245669244944),(1212,572024230469492798),(1213,2576128492272047016320048250077190),(1214,77077544224957612397109392),(1215,262469585527588075253608267780),(1216,2105573),(1217,572019281995743291),(1218,572010484828979259),(1219,609136019610515423686621864086),(1221,1053962173263822902),(1222,1080995318115123374),(1224,119688341966159519812812806),(1225,220690126978818056),(1226,131953409015920),(1227,53332153114649),(1228,7583834129),(1230,69823350923289),(1231,9224362949183414198299),(1232,139649990410366),(1233,9408663734191557648528),(1234,53332421550100),(1235,508965588745101348),(1236,572024230469492830),(1237,1126026914529992873),(1239,572019281995767867),(1240,1053962173263708200),(1242,463904850439495721),(1243,5704802324),(1246,69826572148783),(1247,436884901003075609),(1248,69825498406943),(1249,21103786568222931218296436754846187526),(1250,9445881518900375281886),(1251,52232909922324),(1252,141295700803648),(1253,35738087710761),(1254,3837386685926659637270),(1255,141294761148495),(1256,328785314866995220),(1257,486447590608248900),(1258,105784551419031454325391380),(1259,277332120402588647808542720049),(1260,5922721126019228111402469926436868),(1261,499956736397221924),(1262,1144041311227420835),(1263,481942341511651369),(1264,50583239802905),(1265,15301681193),(1266,137455464046739),(1267,119686534117683002794442758),(1268,117110337888409),(1269,1153061707709063373),(1270,572024230268117079),(1271,5192928283521803164900276073914438),(1272,572024229194113079),(1273,3837386668332997222408),(1274,14499438109751106387972),(1275,9224385464982729842822),(1276,38387305919409498479984711),(1277,1107986124788408470),(1278,8892398116500686864468),(1279,22542136057861),(1280,1466422),(1281,215510050996295),(1282,212947450041573385342862540804),(1283,9445881521099733590183),(1284,69825498456095),(1285,53330676473887),(1286,1153054011127726206),(1287,990910679572963476),(1288,571991241227755547),(1290,140754267439301),(1291,1026939476591968404),(1292,436896996301938708),(1294,1260133678297417632908114007417335278865612804),(1295,1144036915530088609),(1296,1876053),(1297,990910679573217433),(1299,4058752127208774099017),(1300,69826371108955),(1302,4058752127208035762198),(1304,617050328923709510),(1305,2576170576490284032236265043787782),(1306,990910679707459780),(1307,959355791273533464),(1308,1925349),(1309,508960090515644448),(1310,572019281996062790),(1311,2576145827663652890332513010057222),(1312,990909030103941189),(1313,2150185509078721673959301611405318),(1314,119687235224564391571881990),(1315,7859141735599112912920),(1316,119988322720105807885680644),(1317,3800421139085892444185),(1318,391851654649405465),(1319,3800421132487614578713),(1321,9445881521099398504607),(1322,1053968771273293926),(1323,508966138500227081),(1324,1153051261677510782),(1325,8523220017553987543176),(1327,69825498669136),(1328,968391031162069145),(1329,4685981958661636636710),(1330,1053968221718880453),(1331,486445941139071012),(1332,3984965149813551734804),(1333,1130529415317094613),(1334,9076883580983415718054),(1335,9445881518899301408958),(1336,3837377671030823256069),(1337,15302287460),(1338,8117540287063797284998),(1339,116555816534065),(1341,118210252169369),(1342,76775866172376166390087843),(1344,1080981019430133872),(1345,495454789863006278),(1346,1008923425392205920),(1347,9408668240540568248489),(1348,12013682752),(1349,7932955736241568292887),(1351,41543364890752995782598201984075350168),(1352,9076626847213796245663),(1353,9371972910221762240575),(1354,53332622778385),(1355,436899746289295377),(1356,999917328065290387),(1357,828762948092846232),(1358,8412706206641659936916),(1359,1108016365720379555),(1360,454916894383218713),(1361,8855193795855399624744),(1362,4169459613248057319446),(1364,101166412398631),(1365,3800421132487614603289),(1366,139651131097188),(1367,855784540286173208),(1368,16175112388),(1369,89070643503128),(1370,13540261456164526620678),(1371,69827176415279),(1373,486444290798067732),(1374,1153054011731583152),(1375,3800484189480675581997),(1376,88515048620080),(1377,30239120105491),(1378,292766415063482393),(1379,1053962173935091798),(1380,1126035161202704531),(1382,16107995241),(1384,15772459204),(1386,1148553160883445982),(1388,1153061699789250623),(1389,55617339782617703767531593),(1391,140203907670230),(1392,9445818464107209826449),(1393,1153054011731837073),(1394,9408875429215654568089),(1395,1053967671761666148),(1396,4381532844222661455497714086346886),(1397,1053962173263577112),(1399,75566940483363176556175494),(1401,6308945927),(1402,53330676391977),(1403,123159530209376),(1404,14361993223),(1405,14610172622886114959366),(1406,954819752160321558),(1407,9371774749642691952724),(1408,89070710726720),(1410,423386199232077855),(1411,1035897740129476673),(1413,1143983578947067936),(1417,55617339782617703566205001),(1418,53332153114644),(1420,117110270664857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ec09f80770139 0x1f6c05a817512aa 0x3ec14780e50282 0xafc12185e30866) (w 0x2d41ae877502ea 0x1f0203bc0e50282 0x14a429f88011576 0x50407288e1100e)) (q (w 0x2d40ba80770e7e 0x51203bc0e50282 0x9ec12988db0416 0x1f1400280010776) (w 0x188c0f2809d0e42 0x3ec061807b0c52 0x1b7415d82f111d6 0x5043f987ad0fb6))) (q (q (w 0x60c13e828f01ca 0x1c82002c2c1057e 0xdac11489551516 0x3940a087f30576) (w 0x1de03b824304fa 0x1dc12180050ee9 0x160728141016a 0x1de00280b511ed)) (q (w 0x3ec43881cb1009 0x189458587211246 0x50407287db0576 0xedc05a82cd02ea) (w 0x2834400827d000a 0x1dc219843d06d6 0xaf4470875b100e 0x5d43ba873f057e)))) (q (q (q (w 0x1c6a002c0e50282 0x9cc14a40778f46 0x27648b87ec80f7 0xc1c534889107bd) (w 0xa9c14640e58a0a 0xbf448f414184fa 0x56417041458d3a 0x1b6c29d87fe8397)) (q (w 0x11e454741e590ca 0x14175420b8792 0x150c3ec400582ea 0x16c41e483a88453) (w 0xb840b1823f0812 0x9144e289270452 0x227423985b715aa 0x99654c812a8487))) (q (q (w 0x21e334808703f5 0x7ee1e484790805 0xb364b2853b0e79 0xc362bd85cb10c1) (w 0x20ea1c7c5cf1125 0x240c51d44038b72 0x118e18c854088bf 0x23e2244c2bb11f1)) (q (w 0xaec40444b3857a 0x131615e82ea8973 0x134e13982bd11a5 0x139e1c38ab50abd) (w 0xf0c2a0c5b70b65 0x173606188428af7 0xe561ca839f1385 0x179e19184f909b5))))) (q (q (q (q (w 0x1e1a313c5d70861 0x6bc0ce43998732 0x19c61298aa28c6f 0x2522356c2bb1291) (w 0x6bc38446d9857a 0x28ca36dc7870e4e 0x1c462f685f3044a 0x25da194c2570651)) (q (w 0x1cc61fa83f301a6 0xb54158822b0bdd 0x1d2e11e820e8457 0x2a0a3afca390631) (w 0x52c2f847c58a96 0x7fa3e5c2d70566 0x9cc14982b1036e 0x4ce09986f483ff))) (q (q (w 0x29d23e7c45907f1 0x16ec1e185b304fe 0x19d632c86748fb3 0xfe230cc6190ef5) (w 0x33c5268a2d15b2 0xde27e80369077 0x19421fdc3fb0655 0xb4c13846518b92)) (q (w 0x154c0e084dc84e3 0x8841b484c28aa7 0x16a41d442218a6a 0x210e28083e706d3) (w 0x3c17d82ff07c9 0x1e1a1adc35b0022 0x214e38487891072 0x28e07e80a301d1)))) (q (q (q (w 0xa5c149814d01ad 0x185401c833a81af 0x2464430862d0726 0xf2c06e84048073) (w 0x69c0d6881e81bb 0x8c4068803881d3 0x12bc2568817052e 0x248426e845b0b42)) (q (w 0x70c19181e30bce 0xc8c41d40398a22 0x3242ad40fd89f2 0x1e220d3c3f507e6) (w 0xf0c3b38805133a 0x12d442d80c10dfa 0x16dc138880483c7 0x29ac4fb85b30eae))) (q (q (w 0x29d413f81e30ffa 0xa7a0f1c3c30dae 0x9f400680db130e 0x143c3de42978552) (w 0x1e2430384059006 0x1bf40e788d08a1f 0x1b5c05580c115de 0xa342adc2a704fa)) (q (w 0x5f42dc827d0b9e 0xa9c3c4850f0fca 0x65c30388028a1f 0x1e24287871d02fa) (w 0x1c7457a873a8a1f 0x1d9c2ad81408ecf 0x1bf400281830fca 0x156e41688050b72)))))) (q (q (q (q (q (w 0x1d9e38e890b0e75 0x1a740e780af0809 0x268c02482a90b72 0x1f943b3812f04fa) (w 0x156c154817d1056 0x2c1c3c488050a1e 0x26743b840af8f12 0x143e18084c2880b)) (q (w 0x1014402455b8a52 0x1bf23b3c789080b 0x1d9e13e87671066 0x1d9c06084050df9) (w 0xa9c54d44058f12 0x205e00281368ecf 0x1e2420288338fca 0x16e44244405900a))) (q (q (w 0x10441f6483b8b9e 0x200c21d86fd0182 0x212622583770a86 0xd2241dc83b14a9) (w 0x16cc21d86fd0552 0x212441d853b1006 0x18242e785e30e76 0x1fdc3c4827d0896)) (q (w 0xd2620285b9015e 0xa745378a070621 0x1cec12982e90576 0x18242e785b90e3a) (w 0xaa405787f7080a 0x1e2413e80050dfa 0x222188c3490fca 0xc444d1869d039e)))) (q (q (q (w 0x1bf4154827d080a 0x1e241a487e5000a 0x1a7405d89288d3b 0x2a1c4d1838d0092) (w 0x1fdc13e86d70622 0x1bf41548405015e 0x1e241a487e5000a 0x101405787f715ca)) (q (w 0xd243f280050dfa 0x131c3fe40af8f12 0xd2621e888c8623 0x184c23582d90ab1) (w 0xc5432a86790c56 0x1f4065801906be 0x24342468349066a 0x3ec07a886f134a))) (q (q (w 0x1ef218ac43d016a 0x14143de4349860e 0x174c2e88a54871b 0x156611187aa880b) (w 0x5a6065816901e9 0x218a309c0a70801 0xb640df46798b92 0x19b612b866c837f)) (q (w 0x2bc3ab883f0ee1 0x6bc39d469d8f12 0x21fc38e85070986 0xf9c1f685b10602) (w 0x1bf236bc44b0822 0x216c3f786d711a6 0x2bc3ab82bd04e6 0x102c0f146d78f12))))) (q (q (q (q (w 0x30437e88d30fde 0x112c15e82730dae 0x78e3c480af0eae 0x1e2405784b30ead) (w 0xfb4280875e8daf 0x140622584110182 0x1ff428086d70df9 0x20cc3c441e383c6)) (q (w 0x1b5e405873a8a03 0x1404402838f1006 0x2bc3ab877103c6 0x1e7c34e87f70f12) (w 0x2bc36b87568a03 0xd241eb46d78f12 0x110440f43498866 0x2e40ca83d713a6))) (q (q (w 0x1ef40728351060e 0xe3414a829301a2 0x220c29d8a550836 0x8a43f783b70692) (w 0x182436b88030486 0x1ff4021880506ba 0x78c3f280050a02 0x1e9436a869d0fee)) (q (w 0x1dc415e82730fa6 0x78e3c480af0eae 0x90c1a483b70fdd 0x10c402835d1106) (w 0x1834057878907a2 0x1d1c2024043896a 0x8a632784110182 0x1bf411480430fc9)))) (q (q (q (w 0x78c29483110c1a 0x17443d384048087 0x1f94225864f1106 0x1e243068043000a) (w 0x200a021c1e30a52 0x10e3b880430dae 0x1fdc057883f0ead 0x181c44140af8f12)) (q (w 0x1dc402180ae83c7 0xf0c20683e68087 0x28fc3888580815f 0x90e32485608453) (w 0x2aca188c8170d79 0xbc4fd434991f2 0x18c359438d805a 0x1aba202c06b00d2))) (q (q (w 0x1224152438d871a 0xb41c68ab31402 0x1adc357802f0016 0xb0c1548348854b) (w 0x1b7c00580090d82 0x16e403482e310ea 0x1abc0358405054a 0x60e0c186b6854b)) (q (w 0xd26454801f0979 0x2acc00481830d9d 0x15640f541838016 0xe36020819d118e) (w 0x24f2105c5b70415 0xaf435944058082 0x1ac034806305d6 0x243608183054a))))))) (q (q (q (q (q (q (w 0x16dc20441838016 0xb40c781148a03 0x30403480630056 0x24485868c8ab3) (w 0x1a9c0be86498016 0x1b040c18559055a 0x156600580090d9e 0xed41db85010d95)) (q (w 0x1a9a280c031005a 0x2ac08a82ad0c92 0x2154228850107b2 0x1b04037818f02fa) (w 0x1a4031802b005a 0x1af4367843d0306 0x45600580090ab2 0x4de00283d1026d))) (q (q (w 0x91c35382ad03e5 0x1d8415e86871292 0xac00580090d56 0x1435182a5005e) (w 0x1724359402f8d6e 0x100422882a513e2 0x16dc36f8031005a 0x21b420583c31102)) (q (w 0x18c0358069005e 0x1aca018c6b7022a 0x18c035806909a6 0xa9435b80310d96) (w 0x59c26287608063 0x1a8c20880c1022e 0xbc43686b70062 0xac005802d0012)))) (q (q (q (w 0xa94035806900c6 0x3041f64009822a 0xae26785c08017 0x10a016c4cf047d) (w 0x137c021402f8ad2 0x18e27280428063 0x10a034c4e10085 0x13a4021406b89c6)) (q (w 0x60e2678570822b 0x10a0c7c5bd0085 0x16d4021423f8b76 0x7560ea8042854b) (w 0x10a26fc5630085 0x15ac02144e18ade 0x75e0eb804289c7 0x10a0e8c1d10085))) (q (q (w 0x247c02141d983b2 0x13a648e804289cb 0x10a280c4cf1081 0x294c02145598f2a) (w 0x15a633380428ac7 0x10a196c4cf0659 0x2b7c021456b94da 0x15c64d580428adf)) (q (w 0x10a258c4b10085 0x206c0214407880e 0x16ee4be80428b6b 0x10a2dec85f0085) (w 0x221402145c193ba 0x193e36980428c93 0x10a06cc0d90085 0x229402146679246))))) (q (q (q (q (w 0x1a8e54f80428d3b 0x10a0a3c1470085 0xd0402146a794b6 0x1aae267898c8683) (w 0x214a1ccc4cf0731 0x1f6402146af899e 0xa5e26782968087 0x2a9406187d50221)) (q (w 0x133e19184f90aa2 0x1a7a359c2570b01 0x16e42db86c309a6 0x15542598a008d6f) (w 0xd541ab86c10d6e 0x243b085cf0696 0x1044496835a8aab 0x26744a146b78906))) (q (q (w 0x241a5835506ae 0x1b2c2aa86948d97 0xd5c35b83108aab 0x1794037834b06aa) (w 0x1be00485550d8e 0x243618a01042d 0x85c41f8942842f 0x1b3c03786950b9e)) (q (w 0xd5c2aa86c70d6e 0x85e00483550696 0xd42188c1d100d5 0x240394357835e) (w 0x180e004860280e7 0x1e4a334c0090cd1 0x241a546b78012 0xbfe00482fe8697)))) (q (q (q (w 0xbea1aac00906a9 0x2407b42fb8012 0x1b0e004874c81ef 0x2bba365c00914e9) (w 0x2423d46d38012 0x16d600485b488f7 0x1bb236ac00915d1 0x2404346d78012)) (q (w 0x9c60048270810f 0x16ca004c0090085 0x2ba021c3c3047e 0x33c2ba46df8182) (w 0xc8c06a84ce8ddb 0x220a06ac55109e6 0xbc04844cf8a7a 0x8dc30182e08123))) (q (q (w 0x17ec2c78ae302ca 0x5ac17542378bfa 0xa0c2d9416b8582 0x1c460ea81f48dfb) (w 0x1c762e884df0a4d 0xa3239dc1910bfd 0x143f08a8503ce 0x1faa0f3c7850df2)) (q (w 0x15ea3a3c6f909a6 0x1d4a2bdc5cf04fe 0x1d1e3c2876d0e8e 0x15ec3a385b91175) (w 0x1e1437c80050fc2 0x26743fd41e783ce 0x1be43b681e70af7 0x15043fd41e78f0a)))))) (q (q (q (q (q (w 0xa1c00287e10786 0x26740f387850df2 0x15063b687850df2 0x1db42a085cf0af5) (w 0x1aa2a0c6f90f0a 0x134c3b6457b89aa 0x1d4c2a087eb0f0a 0x79e37c81e7054e)) (q (w 0x79c156812f06fd 0x1fd407287b88a83 0x202c3fc8367104e 0x2ac39b876d0ea6) (w 0x3bc023835d0ff6 0xa3406087e10f0a 0xd9e0f382ad0a82 0x73c3a3c0891345))) (q (q (w 0x11c3fd83670e9b 0x150414680c10d9e 0x3bc1568785025e 0x1b6438c404783ce) (w 0x17ea0f3c76d008e 0x214437c4367805e 0x11c38c87fb02c2 0x11c428871882c3)) (q (w 0x1b3e20682a28a83 0x7a40db84a913f5 0x6dc356829c8953 0x1be415485b904fa) (w 0x6bc283825303d2 0x79c3a981610a82 0x2420b0c0470e32 0x2bda048c5cf0c0e)))) (q (q (q (w 0x16e414b41e782c2 0x150630b8752852f 0x13a43b68719052e 0x173c0238281078e) (w 0x63425d429783ce 0x1c6414682a90eaf 0x1d5a3afc0c1008e 0x11c38c875f04fa)) (q (w 0x15023abc0910ff2 0x1d5c1bf828d0552 0x1db40238719052e 0x5843fa81e70182) (w 0x24425d87f8852f 0x1c643a9818d136a 0x1db40b087f5008e 0xe3c1f085b28123))) (q (q (w 0x9f42e787f90a7e 0x1be4048843b0b72 0x79c0b087f5052e 0x24415b87fa8123) (w 0x11e39b80470e32 0x1e12048c0430b79 0x8c42af4047808e 0x6360eb81a482c3)) (q (w 0xd7c18986750745 0x1804016802e83cf 0xb4c0ff429787fe 0xade169834083ff) (w 0x124424680831269 0xd0653b87e68107 0xdfe1c1838709ad 0xdfa1f0c0050f85))))) (q (q (q (q (w 0xc1c19b437f8b3e 0x13be1c1838109de 0xcee28880410675 0x194a1f0c3e10de1) (w 0x1f0a2a0c011001e 0x182402345bd902e 0x183630680468c13 0x11a225c44b008d)) (q (w 0x124c02344118822 0x182e30580468927 0x11a226c44d008d 0xeac02344498892) (w 0x11ce23980468757 0x11a237c46f008d 0x11dc023447188e2 0x11d623a804688ef))) (q (q (w 0x11a24ac495008d 0xeb402343af875e 0x126e24d8046875b 0x11a24bc497008d) (w 0x102c023440f881e 0x126624c80468817 0x11a221c443008d 0x11b40234445888a)) (q (w 0x61e0c3804688db 0x11a0c4c189008d 0x127402344a5894a 0x127e24f8046893b) (w 0x11a250c4a1008d 0x120c23e40478946 0xec624183b088fb 0x106220bc483082d)))) (q (q (q (w 0x13dc2a944198906 0x118e1a684628907 0x1012080c0270201 0x17243e5440589fa) (w 0x8ae2e4822a8947 0xc520ccc2d30331 0x1e64114431582ee 0xc363cc830c8453)) (q (w 0x150227ec4730bf5 0x11cc49b4541888a 0x1d9416185f28aa7 0xe1e1c283870efa) (w 0x1cbc12d850b0571 0x1f5a15cc7b10efa 0xe1c3ed82b90ade 0x81e0be82068ca7))) (q (q (w 0x17ec3be865308e6 0x181c2e782a5005e 0xe1c3ed82b90fae 0xe141bf86be870f) (w 0x1ec41c387c709f2 0xe2c2d485fa86ff 0x112c24e853f0b0e 0x81e103877c870b)) (q (w 0x1506103844d0a81 0xdfc207840b07c1 0x28321f0c77d040e 0x1f0c27780590b7a) (w 0xcfc02f805d00b6 0xe1c3be83450686 0xae43eb89cf0f62 0x3040c54059840e)))))))) (q (q (q (q (q (q (q (w 0x55c02c83c307ce 0x1274047802d0802 0xf841bf8387093e 0x16610382b9139e) (w 0x13e41c18381066d 0xe1c51a83010f62 0x1f6c2de837f07c2 0x1df41bf805908e6)) (q (w 0x11cc4e24059840e 0x16f43ed805b8b6e 0x273c02c844b0a82 0x81c1bf82b90fae) (w 0x23c24e40598efa 0x112424e405d893e 0x28c146405f8756 0xc943e2408f8206))) (q (q (w 0x1a0433f86610cfa 0x14393410380b2 0x10ac1b042078dc6 0x3c008806e8573) (w 0xcfe2a2806f92be 0x3c00882fb0995 0xd0e46c85d30ba2 0x12021a2c4750941)) (q (w 0xeb425084a5081e 0x16445e436180ca 0xe0602c890886ff 0x251a1c1c0591229) (w 0x16430f438780b2 0xf8602c866a875b 0x182215c0590c55 0x164316406180b2)))) (q (q (q (w 0x13be02c86308893 0x19ba2a0c0590c45 0x16433e45bd80b2 0x187602c861c8c3f) (w 0x2182062c0590189 0x1644c8462380b2 0x18b602c89e68c57 0x2872318c0590c69)) (q (w 0x1644bf463580b2 0x6ee02c81ba8ca7 0x290a319c0590c65 0x1644b1466180b2) (w 0x19be02c8afa8cd7 0x28ca17cc05905f1 0x16408c467580b2 0x71e02c81c68233))) (q (q (w 0xe9a101c0590405 0x16440f43a780b2 0x3a602c80e88cfb 0xc5201cc0590071) (w 0x1524018405980b2 0x112c26783a8862b 0xf8233fc34313d6 0xd9a340c3130cb2)) (q (w 0x198c3414367854a 0x9f40c785b28cc7 0x1114226806e8de3 0x94c0ce87b48df3) (w 0x16520cec733035e 0x11de23b85f90d86 0x17e62db84730bfd 0x6b412482550701))))) (q (q (q (q (w 0x10420280370f5e 0x14ec2c741ad8386 0xebc03980810ace 0x150c4fe47198756) (w 0x1cde1a181b08e5f 0x3343a9c99d0ed1 0x13ec067883c8eaf 0xb740c1475f8386)) (q (w 0x1bc216ec5ff0bf6 0x11cc1ff47619152 0xb2e16584a08ecb 0x79a3b6c2c31011) (w 0x161452b8019066a 0x6bc12b81ef0986 0x19f219ac4ff0a62 0x119a3b8c1270252))) (q (q (w 0xacc32384230d0a 0x66613985c90332 0x222211c43b0e65 0x79c1978973036e) (w 0x22a425e85850366 0x129c03a84ff0a62 0x1e041a082e88113 0x2244d144678576)) (q (w 0xaf43a7827d0cce 0x108c37a82ad05d2 0x1e041a0876d0fd2 0x1c543f387e30e66) (w 0x244c3c0408988ce 0x22604487e70e66 0x17f21a0c80b0f01 0x160415d8549105a)))) (q (q (q (w 0x1db40c787e91292 0xd043a787811152 0x14c404481af04ae 0x1f9c3f184ff0e66) (w 0xc4c32b86328113 0xe5c1d080190b32 0x7bc41b84c30736 0x14c419a81bf0b0a)) (q (w 0x6fe12b81af09fe 0x1584189865b0d2d 0x130c1cd83970032 0x16040f789db13be) (w 0x13fc29883350b0a 0x6fc4648257035e 0x2260448768837f 0xdfc0bc825905cd))) (q (q (w 0x9cc15e829501a6 0xc2c26040d38f2e 0x1da406981798366 0x13b425387330f02) (w 0x1e02069c7e30e9e 0x17ac47c41ef819a 0x142438a43419626 0x1e0426b8341054e)) (q (w 0x13b4253873303de 0xd0606983230fc6 0xaa438a85090de9 0x814273437f854e) (w 0x166c15982b10296 0xfdc03a822f0b46 0xaec30184d715fa 0xa8414e87690186)))))) (q (q (q (q (q (w 0x129c3628895036e 0x1fa42dc832309da 0x52e22685e280eb 0x15dc399837f00e9) (w 0xd0413e87e30112 0x1e0203ac78101a6 0x2a6439d40d38eae 0x178423c83c90862)) (q (w 0x1062150c5bf0e5e 0xf24214840901c6 0xd062df8445084e 0x576228815d08e5) (w 0x50449b810b0125 0x23e438a86f504da 0xaec1b8837b1292 0x5744e285ff0102))) (q (q (w 0xa842f184330682 0x34c3f4882d08f6 0x16fc01680890e66 0x34e3c080750fbe) (w 0xaf41738259038d 0x1da40ba802104e6 0xdc4023410b8f2e 0x23342008081011e)) (q (w 0x103c2398429138a 0x20fc3b442a18b6e 0x1d3c04482a105cf 0xa8607780cd0fd2) (w 0x2334200808f093d 0xa84173840f08e6 0x1fa4069874f005a 0x1d43ef80ef019a)))) (q (q (q (w 0x1d408586f480eb 0x34c3a787e30e66 0x9f444440758f02 0x1d603a87b4811f) (w 0x42e222844d0101 0x6763c0819d0fc5 0x7c43f484890ad1 0x1d404487810ed2)) (q (w 0x11dc36187188543 0x15a41b3856308de 0x1d4c3c042e78b9e 0x1d438a82e70fd2) (w 0x6760ce82a10112 0x15aa150c1ef1059 0x1134195808111da 0x1cbc0d782531106))) (q (q (w 0x11cc237871512c2 0x1fa4152836705ce 0x1ccc1508781019a 0x67403a87e30112) (w 0xaec41187808543 0xa8403a80890ad2 0x2240f787e88113 0xdd2044c7a3033a)) (q (w 0xc6c568419d8686 0xa862e585a483df 0x1372173c4f9144d 0x154451681110fba) (w 0xc6e22585e28223 0xa321a0c2ad025d 0xd0415680c11342 0xdc451087e886e3))))) (q (q (q (q (w 0x2e405882f886eb 0x6ac33e437b897a 0xeec05c83d506ff 0x10661eb83df0772) (w 0x188421c84410b79 0x12ac00d80b107ae 0x29a426189d30b3e 0x108e2828307097a)) (q (w 0x10cc21e860d0bc5 0x14d429788070832 0x1cfc21185290a62 0x1b74183850506ba) (w 0x1fa41ba88010f5a 0x14bc1bf437186e2 0x2a442da43758a6a 0x1f021bfc27d03aa))) (q (q (w 0x15e4273437186e2 0xcdc0a7822f116a 0x225426b88f31162 0x129c18384f5124a) (w 0x23e438044298646 0xdc43c68775057a 0x209c30744678eb6 0x2fc3b3855488ef)) (q (w 0x1c0400287e90282 0xdc6233878d06e2 0x12fa233c0bf1539 0x13dc25381af0a62) (w 0x12261408ac888f7 0x27ca255c61d1185 0x2fc1a5450984be 0x6dc190857a8697)))) (q (q (q (w 0x166c2a4829307e6 0x116444b85f3115a 0xfcc164848687e7 0x121e28a855c87e7) (w 0xd5228ac8670dd1 0xc441aa455d83a2 0x104422580bc8ac7 0x12840b28480817b)) (q (w 0x127a240c34d0756 0x92c1d6456b882a 0x156c2f1457984b2 0x113422287788ab7) (w 0x180c12281ca8af7 0x16f62fd85ff0b47 0x17ec02e85a3093d 0x168e2db840f0bf2))) (q (q (w 0xf441ae83430199 0x61c039435d800a 0x16dc3b246338312 0x11f232bc40b0786) (w 0xc140bd4427884e 0x8cc29c821282f7 0xa0c0e781a510fa 0xd04345465b8556)) (q (w 0x7e4345465b8cb6 0x20a406646858556 0x12432d89a30f82 0xaac077827d0d0a) (w 0xa0c414465b8ef6 0x1dec02287b50556 0x196e32d87bf0d16 0x12434582831345))))))) (q (q (q (q (q (q (w 0xd0432d87c10d0a 0x154e20785528cb7 0x50406088170fbd 0x1a7a342c7f30f06) (w 0xa0c3a6468b8682 0x1a1634282ab0d16 0x2a640af842f0259 0x2a607183cb0152)) (q (w 0x18a4580802d0d82 0x38c43d827d0d3a 0x4b634282ab0b7e 0x472217ca7b0d09) (w 0x24da08ec0490312 0x4740398165005a 0x41446781d303aa 0x1a1407182ab081e))) (q (q (w 0x414342411d885e 0x41405b88ce820b 0xbfa05bc6850556 0x21ec05b88f101ba) (w 0xaac34285bf01c6 0x16b41e580f6816f 0x16fc071887b0b62 0xdc206ec6850556)) (q (w 0x16fc06e840902ba 0x2dc206881701c6 0x47421e812d0d0a 0x3de13e869c81bb) (w 0xaac43d80dd0d79 0x38c2df80b7081a 0x2ec05440b78d0a 0x1a1421780b7050a)))) (q (q (q (w 0xb40ea89fa8153 0x1a1407185bf0152 0xabc2ce82b48153 0x1a62a48068816f) (w 0x37615582830e8d 0x4c44e3861f08d1 0xaec4a4873e820b 0x4b6154808f0e42)) (q (w 0x94c0f481af1559 0x2ac1ed83010e7e 0x63c1db84fb051a 0xa6c14f87f3036e) (w 0x37c13e812d14f6 0x2bfc154808f0e42 0x23e154808f04fa 0x1ccc12988fb1155))) (q (q (w 0x1c543b484d1102e 0xe2406088170112 0x9f4379408f811e 0x904171412d8552) (w 0x4b43f98a7b119e 0x1f04154827d060e 0x152c488412d811e 0x16044cc89cb02d6)) (q (w 0x1dd439f880704a6 0xc0426685290a7e 0x23dc1ed83650872 0xedc14680ab09f6) (w 0x63c0eb8a7c82bb 0xb8a0b5c27d0552 0x5743f98a7b079a 0x2004097869502d6))))) (q (q (q (q (w 0x23c154827d025a 0xaa413e8aff0e42 0x11bc22284a0811f 0x984129873c825b) (w 0x5ae41f877282bb 0x1c920e9c36304cd 0x23ec12d81d7907e 0x73c06e416b82d6)) (q (w 0x26205800881bb 0xf3a120c40b10b1 0x12c41fe84270896 0x68c00684e9033e) (w 0x15642fd81650e96 0xd64152840709c2 0x2302006c5e10ba2 0xf141c5419f888e))) (q (q (w 0x23f20d1c4470ba6 0x7e434642678a7a 0x1cfc4d18049025e 0xaa413e8727026e) (w 0x25bc1654137840e 0x99c29b815d0572 0x1824266838f0a52 0x10f418081fd060e)) (q (w 0xedc47b83db0866 0x205c39f872d0a22 0xa0e14680ab07a2 0xaec01688230aa5) (w 0x1cd407183bd0c92 0x9f4097868d0506 0x4dc38182070552 0xf4440b873f0b72)))) (q (q (q (w 0x182c2fc41378e4e 0xaec13a873e8507 0x208c4a8899d091a 0x10cc225844f0bbe) (w 0x2674392427582ea 0x1cfc41586e3050b 0x4dc39984030537 0x240436942ab8e4e)) (q (w 0x9f4153828d0182 0x1cfa157c3c30b52 0xb3413a828503c6 0x5d40cb87250e7a) (w 0x20ac37187030e4e 0x1ccc15583c5055e 0x173c14d4197826e 0x4dc3998727032e))) (q (q (w 0x65e42b83ea826f 0x135c26d822f0391 0xa16166831a84eb 0x28f425e832f0afd) (w 0x1ca14dc4a70aa2 0x14440bf42ab82ae 0xad627d884682ff 0x5600a801b03d5)) (q (w 0xa1200dc5b70481 0x104430681f70346 0x75c39342418aee 0x4dc39184b50482) (w 0xfcc39f41d78182 0x1c8c39b838f0c1a 0x75c39c4241826e 0x75e36f87350482)))))) (q (q (q (q (q (w 0x3040fb8a1507d9 0x16c443f42418822 0x30425d83e70e06 0xfcc20887270592) (w 0x1cd409b8723050b 0xb2e0eb873d0dbe 0x12f44e984a70ac1 0x17f40b2847c85c7)) (q (w 0x17742bf85490bf6 0x10421b1c5cf0a52 0x1c8c06083ed02d6 0x18221b2c1d7026e) (w 0x5ae09b872302d6 0xe6c2a3835906c5 0x5ac1208883110e 0x12d436f82a506ca))) (q (q (w 0x142c165873f0b9e 0x12f2120c1d70e7a 0x1cf4285816b0f9a 0x5ac180836482d7) (w 0x1cfc0eb8241094e 0x15fa0b5c7270596 0x220a120c529062a 0xa9412082cb9302)) (q (w 0x10441cd83370646 0x1b7c195873507ce 0xc040eb873d0a16 0xb2a120c16b0e72) (w 0x5ac39c83c504ce 0x1cfa120c0c10482 0x4dc3918241050a 0x75c39e86df0e6a)))) (q (q (q (w 0x231413384cc83af 0x5ac39c81d70182 0x1ae405386b682d7 0xac453840b08da) (w 0x12cc39340a7878a 0x1eaa0ebc1370e46 0x23e4393424189aa 0x1b8c09b872305a6)) (q (w 0xf4120428582d6 0x11fc4bd833d066e 0x1b8a120c22f0a0a 0x5ae392816b03ae) (w 0x19e44a282410ca1 0x104c228895283af 0x4dc34387228483 0xc56214872c8597))) (q (q (w 0x1cd219ec6091105 0x1aa410385a3062a 0xc561b384ed0bca 0xc54399816b0e59) (w 0x1ce419e82cd08de 0x18242e7873d071e 0x1044507887e82d7 0x23e437182cd8182)) (q (w 0x1c0c09b8723057a 0x5ac18ac2cb04c2 0x7cc1d9812c867b 0x108c39c82670a8a) (w 0x6dc15685e30a52 0xbac0b3872d0526 0x1c0c19e8733040e 0x18240b5857704c2))))) (q (q (q (q (w 0x9cc39486a90b9e 0x91c09b8723057a 0xc54399416b8596 0x1160b5873f008a) (w 0x5ac39f82850e59 0x99e00280cc840f 0x183439b82070e66 0x5ac39f80450e7a)) (q (w 0xac40ca8006808b 0x166c1dd80b907aa 0xa4c1eb83df0446 0x1aa439c81fd0a0a) (w 0x4dc39182730e52 0x1c8c15e81ef0e5a 0x25443998513026e 0x10cc222844d0896))) (q (q (w 0x1c8c41f82cb008a 0x6407d4007826e 0x54a00cc313003a 0x1160658a1108ba) (w 0xe92003c0070e49 0xb1c17741379266 0xb14497415382e2 0x65628d851882d7)) (q (w 0xf9a02dc60b00b5 0x1c9a0f7c3c30816 0x267c33c4007800e 0x9cc16985c90566) (w 0x5bc16d804483fb 0x15440e18240808b 0xa0436b416f8a1a 0x16fc37e420784fe)))) (q (q (q (w 0x90622884a08447 0x22da142c5330afd 0xcbc0f342b184ba 0x183c2c0857f04ba) (w 0x15dc2f28551147a 0x11ec38441e78a62 0xb2e2dc864910f6 0x13a425383490c69)) (q (w 0x1d0c06787830786 0x3d452b80c30596 0x1e34242817701f6 0x13fc29881930eee) (w 0x260c46981988597 0xb4c13984b70cf2 0x79c25e4199937a 0x1d0c2e084a70692))) (q (q (w 0x183c19a87090332 0x14c427f82cb0bca 0x66637480070aee 0x27fc1cc85350d01) (w 0x1b6c41c89df11ba 0x3ec01981f90e12 0x5dc25a8777000e 0x1ba40bb843709da)) (q (w 0x7fc3a140338122 0x272430685c90066 0xa2436081990f16 0x2ac14580c1017e) (w 0x75a019c75d0bb2 0xfac3748301008a 0x1e0c1e180af0ef6 0x1163bb86b507e6))))))))) (q (q (q (q (q (q (q (q (w 0x1b6a048c3c30a49 0x121c26140af8282 0x19ea0ccc4b50732 0x105c1da85a90552) (w 0x66418083ed07d6 0x1dec54a85410d32 0xaec3c1827d0d6a 0x270444b89ed156e)) (q (w 0x1724048878308b2 0x246022874304fa 0x2bc04885050ef5 0x272430680450e86) (w 0x1612022c4b50f16 0x14c415787090a9e 0xe6c2d984ff000e 0x15dc30785b90ef6))) (q (q (w 0xcd4384409184fa 0x2bc0488761055e 0x1140038531096a 0xc3410a84be8123) (w 0x152417c8a570b02 0x2b4059880f01f2 0x114c50c81770c0a 0xfd43c6848508a2)) (q (w 0x33c15d82d3059e 0x215c28a84b711a6 0xed42d483c30f06 0x13fc29887770d6a) (w 0x81c2d940af84e6 0x16120ccc78d054a 0x854094877b072a 0x128c457822b0566)))) (q (q (q (w 0x1664253819905a6 0xfac18084c3097a 0x1d0c13981bf015e 0x11429884ff0122) (w 0x1ad4003875d0066 0xce2ec85df0eee 0x1e1a022c5c903fd 0x1e0a019c0331302)) (q (w 0x2b841d840918b6e 0x1e341918090815f 0x81c2d981fd066e 0xf141f583010eba) (w 0xaa048c50b0736 0x12c14385b301fa 0x2aac5278709036e 0x102c20887830dd2))) (q (q (w 0xf143bd828f0122 0x684031402b90e6 0x15d43c6404b8b66 0x33c3ae804b054a) (w 0x1044374840b0f06 0x1e32031c40b0656 0xcac1f9804b054a 0x1224544404b8f06)) (q (w 0x18c025823f0086 0x17741a188730056 0x257c1e284b5113e 0x1e32015c53d0a8a) (w 0x1b2c14484e9008a 0x1e32022c3c50eba 0x1c22025c28f014e 0x1e0c5558a4f1552))))) (q (q (q (q (w 0x1ba42d9804b0b6e 0x11414580c10512 0x1dec294834307c6 0xf1401584b5113e) (w 0x178429e854512be 0xf5a015c4c70996 0x1dc2022c3b90872 0x12e2e482b303c2)) (q (w 0x8da031c40b04e1 0x1d42048c2a5005e 0x1062053c5b90b6e 0x14bc282830712b6) (w 0x86c17841298a6a 0x129c28284bd0982 0x6de118822c8333 0x1afa0ccc17d0331))) (q (q (w 0x1840ebc3f7029e 0x9d40808647077e 0xc8c26b822f0052 0x27d41df819483cf) (w 0x204c08c84490c2a 0x8bc490802903ce 0x112208cc32309ae 0x9d20b8c171030a)) (q (w 0x544163848f065e 0x7e620e848e830b 0x157a0ffca97073a 0x25ca103c6930c56) (w 0x107c19785a50336 0x614246848f0842 0x61628284a708ae 0x16944b9819b04e9)))) (q (q (q (w 0x1234247841f065e 0x139c2f585e90592 0xa41038645030a 0x14140ff8347094e) (w 0x6641ee82eb030b 0x81e22a8a2883ff 0x66e0cd89f50391 0x135a0fcc1f90921)) (q (w 0x17ac2354215865e 0x136419781ff091e 0x242c0cc8973112a 0x92c2a0868902fa) (w 0x141401488fb04b2 0x27c09c41ff894e 0xcbc26b81950136 0x464164846b091e))) (q (q (w 0x6ac10c81c9105e 0xc14311852f1152 0x7fc0cd85410d12 0x1914224817d1216) (w 0x23ec1258259075a 0xa40cc82f30616 0x85204fc4a70a0a 0x141425381f9030a)) (q (w 0x26c0ca861e8233 0x40409c86430132 0x2660d582190392 0x14bc30f869102c1) (w 0x25cc26b80991152 0x5440a4848f065e 0x46404f8a091416 0xc1417983dd094e)))))) (q (q (q (q (q (w 0x141448581990616 0x26647d824b02fa 0x27e0548a610e2d 0x5e204cc0991045) (w 0x102c37b41018a0a 0x298438a41198dea 0x291a0a8c7170dc2 0x16fc153827d11ae)) (q (w 0x54408e86f50dee 0x182c14b411d8576 0xf0c38085b708e6 0x1bdc08c86ff0592) (w 0x54615d86e50dea 0x1d6a0b0c2c906e1 0xa0a0bcc1610236 0x21141ff87e70b5a))) (q (q (w 0x61620785b708e6 0x1d440cac2bd0ed5 0x54415d8179030a 0x1c820bcc02d023a) (w 0x1c5c38281850592 0xb408e815102f2 0xb0c383411d8576 0x17340f741518e42)) (q (w 0x1d042df844b10b2 0x34a0bcc02d0816 0x5e43f3874f0c1a 0xdc404c84b50586) (w 0x34e12d815102c2 0x17e20a8c40b1089 0x5443f3860b0b9e 0xb406985b708e6)))) (q (q (q (w 0x34e15d825b0132 0x159456385430635 0x182c2ff85fd08de 0x5e40ca80a682f3) (w 0x29e15d80990b9e 0x29c3f982c30ed5 0x47406987f10fbe 0x242c17882eb04b6)) (q (w 0x2afc17840a78132 0x205c21440a7814e 0x34e253802907a2 0x13ac3f3860d00e9) (w 0x1d208ec099096a 0x4743f48609096a 0xe7c0f340758132 0x22a447485850356))) (q (q (w 0x2254282825b0a62 0x20b208ec4a70202 0xc6c2e885d300de 0x112c153819682f3) (w 0x2643ac871f1502 0x47428280d300ea 0x24c203ac0a71216 0x79c0c980750c1a)) (q (w 0x21e4294830105e6 0xc8c26b80991152 0x242c44a84a70202 0xbc412c8247014e) (w 0x23a40f340758a0a 0x96403a81ab0436 0x242c44a850505e2 0x1d625380a70202))))) (q (q (q (q (w 0x14d432981d7074d 0x135c25e833708fe 0xc8c25385050052 0x47429884bc823b) (w 0x135c11781ab0132 0x22541918505094e 0x130419185051162 0x129c08084a70a0a)) (q (w 0x18e1e18062823b 0x17fa0c2c839000d 0x12bc1c041938c06 0x6560e18847107a) (w 0x65e19189ef09e9 0x66625781bd14c5 0x66e13982d3115d 0x25020e4c45b1609))) (q (q (w 0x143ef41d7895a 0x1437d41ff8dee 0x4400782fc842b 0x1cdc532819c845b) (w 0x27e4241419d9562 0x117431884ad12da 0xe6c1d0839708b2 0x280a117c4f70aa2)) (q (w 0x19d426b861f0392 0x7042cc859b0b8a 0x8bc20985f30bda 0xe6c1d08397040e) (w 0x78a0e4c4f70aa2 0x11cc2d14207889e 0x8c60588374845f 0x8de2c282270afd)))) (q (q (q (w 0x9d60be86cd05d5 0x49621985df0249 0x15c432783c30655 0x7f413b81e68513) (w 0x1bbc37385e70586 0x6bc1e2819f0232 0x1bc00f81ab0602 0x150c45484bd000e)) (q (w 0x183418d85290a76 0x4cc22583d10dd6 0x1b9a0cfc4ed094e 0x67e0cf86ff135e) (w 0x1b942a481d500d5 0x102c19581fd0bde 0xb0c4a486e10346 0x1bc1e286e70b92))) (q (q (w 0xc6c29d8543000e 0x67c38986ff0c1a 0x67e099844b096a 0xcfa0f3c60d0361) (w 0x1bc426383c50a7a 0x1b9c405800683fb 0x67c37d81e70dfe 0x7f437281330896)) (q (w 0x1544099819f0df6 0x96c377850b0b02 0x79c37f8529000e 0x4cc225819f0df6) (w 0x67e0cf86fb098e 0x164c25082471581 0x1bfa0fec60d0756 0x112c00381fd0eda))))))) (q (q (q (q (q (q (w 0x15242f884510a2e 0x4cc16185c30bde 0x67c2ed819f0dce 0x1a603485ee8267) (w 0x67e29d854300dd 0x2baa0fec2750265 0x173c04842758a86 0x9dc29d827484ef)) (q (w 0x2baa13ac02f0d62 0x9d42b74277889a 0x2bac02d86f684eb 0x1c222844d023a) (w 0xc8c408429783c6 0x161c2508167014e 0x11bc22285fb0a92 0x14ec2a1800715d6))) (q (q (w 0x1ba42e782750b72 0x1bd41838296814f 0x173c37480a70636 0x26400340a784ea) (w 0x29e05382750dd2 0x180213ac44504ed 0xb9c23385490322 0x1ae425381190dde)) (q (w 0x173c2378367070a 0x14fc37d85e10c0e 0x150c57586f5078a 0x108c37741198a76) (w 0x1bec29486a10dd6 0x20fc37341918a7e 0x1c0437f81910232 0x91c092411983fa)))) (q (q (q (w 0x1834441412585e2 0x1b9405386ee8323 0x6c437d85770232 0x644374860d0b9e) (w 0x13e421486fa814f 0x24437b86ef098e 0x9d437a853b00b6 0x17942e780a70896)) (q (w 0x1ba202dc60d0d42 0x46638080a78266 0x11b424f413380b6 0x46630481188323) (w 0x1bfc00388090dd1 0xabc2d942758266 0x9f4053882d04ef 0xaec13a42978232))) (q (q (w 0x16e434386e48567 0xaf413a42cb84b6 0x23da167c6e90dce 0xa9c04a80030866) (w 0x59c337829f0c72 0x1bd445982f10186 0x1b9413e86f70d42 0x1b8419a86fa8007)) (q (w 0xc1e882970cfe 0x96c13a82c1057e 0x17e42ff846f08a2 0x1ba437382cb0566) (w 0x1c0409986ff000e 0x1b9413e80a7105a 0x2bd4001c119059e 0x14c44264095800e))))) (q (q (q (q (w 0x4ce0fe86e88233 0x1ba20fec6b3000d 0x8941c04095812a 0x3cc07880150522) (w 0xdc00b8a0481e7 0xa46016865684eb 0x1a14bc4f10f0d 0xace0e1883d035a)) (q (w 0x18542a0801512d5 0xc9215fc65f0cca 0x9d411282bf0566 0x9406780cb095e) (w 0x20f428f82b509ba 0x70c27d8ac31032 0x2a4c00d87e28567 0xc843f68297000a))) (q (q (w 0x13c426e80c3019e 0x13ec1478819107a 0x6e04a82b30386 0x20f426381ad0475) (w 0x70c27d87bf0f52 0x22211dc01b012a 0x183415a859f13c2 0x8ec30687370866)) (q (w 0x31211dc0950036 0x228c1ec81310872 0x184c35c4131816a 0x102c26381e508da) (w 0x112c1a181e70fe2 0x12d4147823b005a 0x153c01b423b8036 0x5bc3e042978386)))) (q (q (q (w 0xb43db86570816 0x25400d87a3052e 0x184134416f8476 0x236c00a863c8477) (w 0xb9446d407f80fe 0x6b403f80f30476 0x940e184fb080a 0x264a079c2250196)) (q (w 0x18542a08035002a 0x3cc192865f0cca 0x9413a82250196 0x65200ac4fb0386) (w 0x5403f8905003e 0x1014020801b096a 0x89415f8325035a 0xad4257881904ea))) (q (q (w 0x137456180250196 0x25428f875f02de 0x560e184fb107a 0x13c43c382bd0edd) (w 0x7f200dc4fb1032 0xd644f801f8a52 0xd43c0843d1255 0x167c27d84f10056)) (q (w 0x123a00dc01b056a 0x198c192403581ce 0x142403e803f006a 0x419989d8807f) (w 0x199401a80d7064a 0x1504341863b0c82 0x70c01f84ef00c2 0x5c31f81b48003)))))) (q (q (q (q (q (w 0x4172817103d2 0x2bd416282c90386 0x1374278801501de 0x70c41e814d004a) (w 0x6c15a84af0b42 0xeb2000c4fb1032 0x5c0f6882f00f2 0xb942158070802f)) (q (w 0xfc400b826104be 0xb14000803901a2 0x940a684af0036 0x147c15a84dd1032) (w 0x60e184fb107a 0x1fb200bc4fb1031 0x6e294853f030a 0x6c27884c70fd9))) (q (q (w 0x137419187ba8037 0xe60e184fb006b 0xc6c04483b71255 0x183439b8433105a) (w 0xc8c26e403f8002 0x13c401f803880e3 0x1c441c87ba8073 0x14fc29481c309f6)) (q (w 0x6e00d8039000e 0x1dea01ac0350fd9 0x22440b878300e2 0xd41a1853f0636) (w 0x430681c309f6 0x1dca00dc01b09e2 0x6c01ac78b0c2e 0xe613187d08037)))) (q (q (q (w 0x83201fc54f0035 0x160c19981370b8e 0x13ec01f84dd0072 0x400a80ef0386) (w 0x153c0f640398036 0x6c27d81c30072 0xe615e88988037 0x1c63ba803f802e)) (q (w 0x1c400b82c90eb9 0x103c4a94017807e 0x6c00b8473002a 0x3040f740018002) (w 0x5e12a84e6802b 0x6e2e788690635 0x22200bc257002d 0x17144b8403f8c12))) (q (q (w 0x1e62a8800080e3 0x1f63a180a90e11 0x28203fc2fb07d1 0x9ec09380ad077e) (w 0x2864ca828c812b 0x35e3c5899d0ee5 0xabc0a086fd1501 0x173c2dc827681cf)) (q (w 0x35e06b827d100e 0x1d62079c4d30fe1 0x1e2c3b980d70966 0x215c22583e681af) (w 0x1bfa09bc4110182 0x28206bc13701ae 0x1efc3ff80e50156 0xd741b587a3025e))))) (q (q (q (q (w 0x1e2c00286ff102e 0x3ca050c0d70fce 0x143f3844b03de 0xa9c14586ff0eb2) (w 0x1e2c3b980a1055a 0x1dcc0f888068143 0x39a06bc78b0142 0x1d62073c5b90b9e)) (q (w 0x1dcc06b80e7107e 0x4a06bc78b0142 0x5f4262875901ba 0x201c00286ff0682) (w 0x1dcc06b87e7102e 0x60a050c78b0142 0xec45040d7848a 0x1f9c002878a8077))) (q (q (w 0x14f415c82dc81bb 0xdac2dc84c703ca 0x57440b88fb100e 0x1e2c1a187e704fa) (w 0x39e050871f0ffe 0x1c7a079c5b709f9 0x39c3ac80a1006a 0x6bc08387be806b)) (q (w 0x28438f87e7000e 0x259c3984035806a 0xd4425487590f3a 0x24ec2fd81af08a2) (w 0xd64267852303ca 0x19c4152871f06ba 0x39e1db85290142 0x28438f86d90eb1)))) (q (q (q (w 0x5363c580070ee6 0x21944f2818d0025 0x12a20aec27d054a 0x151c0d783730482) (w 0x84c0ae87ff1276 0xaa42dd80670312 0x1fc4073814d04fa 0x1c7c1ae85e1045e)) (q (w 0x19c43b982a50c12 0x39e3c580a1000e 0x39c441800d0af5 0x205c403400d8c12) (w 0x1bfc3f3878b001a 0x23ea006c03501ba 0x1e2c00380358ce2 0xf9206ec0a1001a))) (q (q (w 0x26c2073c37706f2 0x8543c3414d889a 0x5be253819682bb 0x3c0b8c5550d8d) (w 0x5760ae87e28307 0x1d0c3a780050dc9 0xeec05883d8830b 0x656222895e831b)) (q (w 0x220a07ec0fd0ef5 0x60a0cbc545089a 0x28438f41838022 0x26e04d862e835b) (w 0x1ed2084c1090949 0x60a0dac6ef000a 0x7b62f28a59040e 0x12920fec0a90ea1)))))))) (q (q (q (q (q (q (w 0xd341d5805f143e 0x1e3202fc3e5063a 0xdc4390873f1216 0x32405680f4841b) (w 0x53e0a7846a842b 0x188a106c9070419 0x1841044225858e 0x2fc2aa8a3680c3)) (q (w 0x182418d42098182 0x8ee2a08688845f 0x277c0d482430399 0x14c40d7832913b6) (w 0x141c4548581039b 0x90612b8531035e 0x1c02121c53b1085 0xe44a4420d841a))) (q (q (w 0x1d6c39080070eea 0x8341b8878d011e 0x6462228190811f 0x7dc087836f0211) (w 0x426225831b02f2 0x6b2087c3f30e2d 0x1c3c280850b09ca 0x80c1ba8006841b)) (q (w 0x11405c80b10882 0xc1c472842307ae 0x2c61db86a50e16 0x1c3c195820d00ee) (w 0x23c4f4871507de 0x1c5c325840e80ef 0x1c5440b827d00ee 0x2ac58a407793d2)))) (q (q (q (w 0x80e09484228173 0x1c3a106c32b0419 0x205c047820d0162 0x1a3a058c3ef07a2) (w 0xe242ff80bb063e 0x1c1415d827d0b72 0x6b4338880b05d2 0x1b84058871b104e)) (q (w 0x18241ae83ef000a 0xf443848817011e 0x8c426040b18e0e 0xc1c21180e50202) (w 0x1c144fa82a0841b 0x20c2b783830e0e 0xd7c00e83890892 0x116c12c824b0ce2))) (q (q (w 0x124447a88f7031a 0x10f442a88fb101a 0x23c352870b02fa 0xf441db83ef102e) (w 0x1437080b10172 0x192200ec0070e12 0x208c3478553005a 0x38c15182bb0176)) (q (w 0x9f4154807714f6 0x7ec0a640778e2e 0x30c0b389c5093e 0x103c2398609035a) (w 0x20fc405829505d6 0x1dc3828273057a 0x205c04787170b6e 0x1c1c00286e107a2))))) (q (q (q (q (w 0x76384801d000e 0x111c09285651361 0x19c41c7853f040e 0x7438a817d11f6) (w 0x1de00381f1011e 0x23ec33888250ad1 0x1dc38d870f0132 0x1de0f8808f000e)) (q (w 0x6b2041c82b0dc1 0x221c12140b19016 0xfb4058860d0636 0x2c62258a0f03ee) (w 0x212c38b82910011 0x112c4ce88d3011e 0x30437082bd04e6 0x1c5403b80070162))) (q (q (w 0x10ec0d64009803a 0x1c5c26986e08163 0x1c54004840b0822 0x23a004c077003a) (w 0xbac4ce82bb0ad2 0x104405cc6e102ea 0x183439b871b00ea 0x1c3c004844b000e)) (q (w 0x1c5420886e102ea 0x1b840588077003a 0x1dc00e87150822 0x10ec04140b1800e) (w 0x1c00e8715035a 0x1d2041c0090e0a 0x1c38786e102ea 0x112c30687370e36)))) (q (q (q (w 0x1c5403b80090106 0xc0408e40bb803a 0x2ec060809f07da 0x1c6c003870f005a) (w 0x20c225860d0e6e 0x1dc00487050162 0x2e203bc01d0e2a 0x1c1404180771056)) (q (w 0x2600e87150012 0xfa400ec94b05f5 0x20e0d5882e80ef 0x2732004c0090e0d) (w 0x24384409f8646 0x94c2a7878a8013 0x1fb409488f28163 0x14ec44184c70866))) (q (q (w 0x1c1b380f30d92 0x2b1a05cc5cf0c1a 0x78a05dc445089a 0x2762e781b1013a) (w 0xd9c04e80b90175 0x27630685cf01e6 0x14ec30684950b19 0x163205cc53b03c6)) (q (w 0x2e456385430756 0x11bc30685cf01e6 0x4960ff878281c7 0x3cc3db80e30139) (w 0x1e1a04ec60d0b9e 0x159405c40e391c6 0x61400280fc8173 0x2742dc836700b6)))))) (q (q (q (q (q (w 0x8bc05c85fb0112 0x159430685cf0a76 0x2ac518811681fb 0x220c21984f911ee) (w 0xc8c1c882e102c6 0x72c02380fd103a 0x22404e85a70b72 0x14ec11786010bf6)) (q (w 0x183405c83670aca 0xc1c08e40478b9e 0x3f60da877a8173 0x220c0238497117d) (w 0x652023c60d0a76 0x173c30681e7032e 0x11344af4117808e 0x8343bd411d888a))) (q (q (w 0x213c4af80070836 0x13b408e84a10b7a 0x1ad408b8787094e 0x18341b380470eee) (w 0x17dc2ca41298b9e 0x183425085bd0cd2 0x794263414d8b9e 0x13e4069816395ce)) (q (w 0x534222844d0176 0x14001840f103a 0xd9c02385770252 0x62a069c5cf0c1a) (w 0x112c20884a102b2 0x34e30680d30112 0x208404483c50805 0x150c0c181298b9e)))) (q (q (q (w 0x536069860d008e 0x18340a681ed0111 0x42c250414d808e 0x18340a684110312) (w 0x58a085c0d3008e 0x13e441085b902de 0x1284096844d0176 0xc2078189103a)) (q (w 0x11c2bb810b000a 0x34c2e7860d06ce 0xb413286268217 0x220c43484150792) (w 0x47403285771042 0x173c3068367008e 0x4a400d414d87a2 0x12840c4814d0f02))) (q (q (w 0x15dc069810b023a 0x1dea069c60d008e 0x1e1c3c184a705ce 0x173c3068367022e) (w 0x119c095410b8a92 0x143138089022f 0x6c4427805b0306 0x16a402384990c66)) (q (w 0x17fc300810b0ada 0x173c06982830c1a 0x15c049405b80ca 0x60c00089b104da) (w 0x1284096844d1316 0x16e41b3804700b6 0x17fc300810b0a92 0x173c06982830c1a))))) (q (q (q (q (w 0x209c2538ae680af 0x113405d881d05ce 0xd9c02384a1025a 0x60a02dc5cf0c1a) (w 0x18cc0aa884f0862 0x15c039805b0932 0x16a42a4856d0216 0x34c14185ff0c02)) (q (w 0x15e02385cf0c1a 0x180402dc15f022d 0x8bc35c83c50b0e 0x125c0d8849b0ad6) (w 0x11c0c1860d0b9e 0x60c10580570756 0xb424b83ab008e 0x173c306836700ae))) (q (q (w 0xb9c105878280cb 0x1e1c4af877b094e 0xb41d5804700ca 0x15c24b81b106ce) (w 0x6a032c60d0b9e 0x16a402d84310306 0x3cc2fd86010ad6 0x11c2bb80650a92)) (q (w 0x125c0d883ab0936 0x6e30685cf00ae 0x220a02dc5b90325 0x2b9a032c6010b0e) (w 0xc0c33e40938172 0x3440e282050612 0xa5414980b7066e 0x24c20d86270242)))) (q (q (q (w 0x1e1c13984f90646 0x1d5436887a10ede 0x274294800711e6 0x11c2d485f71106) (w 0x18342e781b106ce 0x161c0f1409d8576 0x194044809d0bf6 0x16c00d8411103a)) (q (w 0xe441d583af092e 0x6e2e7860d00ae 0x15e00d849303c5 0x1194397809309c9) (w 0x2b1c0c182fd0822 0x1c4348011001e 0x124c0d880570a86 0x15dc00d847308de))) (q (q (w 0x6e02385cf0c1a 0x11bc008800f0289 0x11c2e7860d06ce 0x2742de40578a86) (w 0x1eec1c8805b80b6 0x127c02e80650fc6 0x11bc2228385093a 0x11c2e7860d15ce)) (w 0x2762a1853f0036 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,60480052191273),(1,10201333784),(2,5704785945),(3,44),(4,1376296),(5,990910679573102745),(6,131955623329888),(7,128657491853459),(8,128657491853475),(9,131952268165232),(10,990910129816936544),(11,2555858464787174035735602555764742),(12,97926090784102505085403161),(13,140203907555424),(14,1126035160867315858),(15,1067415241476603945),(16,454903697558937605),(17,2147688455),(20,57181517660167),(21,125908376092727),(22,1630311),(23,140203907735654),(24,135255903748198),(25,141301539045440),(26,1080956276055744557),(27,3800358068347996520473),(28,139642205069367),(29,3837125451857222901777),(31,140201960407124),(33,1126018118638256230),(34,6107603012),(35,140203907702880),(37,21103644556690362094476323665446223876),(43,1148550412036259936),(44,247617327481424532671255748614),(45,191585238078502287468631445273040558311405452578652233),(46,9445732885817342435424),(47,42540448193912651282021122508888621152),(48,311994441502579271313374969862),(49,7933059288241168408631),(50,77380661380303429805154494),(52,9076545751630419378238),(53,130855172620390),(55,128657491853439),(56,69826572542014),(57,11678236816),(58,31133566426178101128306720),(59,75566940496893220112990354),(60,572019281995685929),(61,34088820334614),(62,689098026283089960),(63,7969952822022749978770),(64,1053962173800874068),(65,982954919004710107711631572996),(67,7047484991408358826129),(68,17181605972),(71,2080894),(72,9445881521099398545510),(73,38884543805901938008940301516313993261),(74,391845604852154387),(76,3800484196077745479725),(77,14757800630218742456341),(78,1148550412036243552),(79,3837386685926860963862),(80,16107511920),(81,100066363891861),(82,9224371956933029175443),(83,83571407323160),(84,100616656592982),(87,77380144857966262898753633),(88,131944684036137),(93,1053963823201648726),(94,117108257218656),(98,2150158272886626212480041504374800),(102,1026937271796375576),(106,55617339782623201728323657),(107,1080995317913477223),(108,7010591510958326489190),(110,16107864176),(113,8412129675511417274388),(114,9445858921177175105556),(115,1067471873238515917),(116,2150158270166174178968100162125830),(117,74356833941526190629372056),(118,963870386419859607),(123,100616656568422),(126,14228324424),(127,64684320575430343671947328),(128,454917443333496837),(129,7119405576766486559378405677662274),(130,2555846082366163909011790016790548),(131,463926292661215268),(132,77379960291433688006336608),(134,792726454291079317),(135,7895963138110584709160),(136,455617247499249269109257068614),(138,1108016363505762406),(139,68916889244808478203297947),(140,4169432590550311477289),(141,100064081485887),(142,128657692295232),(143,69825498669118),(146,117661972496470),(151,12349284499),(152,32039670535600664717017113),(153,10201587736),(154,454911396825079841),(155,117110337642592),(160,12282306708),(161,571989590349651988),(163,7010587004609315913830),(165,1153058959399690336),(167,12913288357382577635351),(168,9076798001594171441248),(169,436884901674221599),(174,125358553890916),(176,1144007218447245367),(180,30238650343444),(181,499935296457424943),(183,42540468498610611526863063246237769801),(184,89070643593281),(188,1153051261274783840),(189,3837377684775188897837),(191,328785315336847385),(192,4169401032363879833612),(193,1053962173263577153),(195,88521357598816),(199,16577388646),(200,9445719372819370082400),(204,4685981958661636169763),(205,69822948237354),(206,140753663508709),(207,132507057733759),(208,12013854784),(209,1153046863631024341),(211,16949563708186773108130061673681698820),(212,486445941138989091),(214,16107044904),(218,116558433681473),(219,468430992672546863),(220,328780366661976081),(221,163424709428498568361369796612),(223,34155881024748771803996166),(227,255035597656455968619560566788),(228,314470925933356875981236019206),(230,2555863418060517845855463002185769),(232,92919941062758),(233,16107503721),(234,100616656707686),(235,508965588677648429),(236,100617059360870),(237,100067035119783),(238,140754267447501),(240,571991241496305699),(241,140203907711196),(247,990910129816895584),(251,1130524467246309524),(252,53332421509152),(254,963863239258193974),(257,30528771529025054149287942),(260,117108861214785),(262,348490684211529957497236590224595596189702),(264,16040419490),(266,47830903496723),(267,117108861190209),(272,3837377673228370419748),(273,1126018118436970659),(274,17614096549201299612075528565802795014),(276,172882219932034958511728348920457770172422),(277,69822948196399),(278,128657491853511),(279,1148555359772385376),(283,508966138500743215),(285,1580788759987879942),(287,16577650790),(288,4649088468861661323305),(294,71335036063469213077577868),(295,46734680629268),(296,62126769496111),(307,1026937271796539457),(312,7969961829219655180343),(315,9224480039473379688617),(322,4169459613797343404077),(324,1126017017113288806),(332,8707917164964172300388),(333,38387564223371075929284681),(338,17114783846),(341,95668317380752),(343,1126017018992451753),(344,4169450606599229251601),(347,9076370108494830329911),(358,990909027352518752),(369,906210194015879852349821845550),(374,5350015188124945465374),(379,25692736069540179337207812),(381,13221773458),(382,13355991186),(383,14161297554),(392,1071965574308061286),(393,11953868503918762827780),(395,11953940565911115702276),(396,1053968221517553861),(397,1153058959399755872),(403,463903200232415267),(405,1753287),(406,77380624486822979906961511),(410,4169419077002918731817),(413,360328107062009881),(416,11342651539),(417,2056421),(418,77379369991116979216572512),(421,117111747002517),(424,486444290798067748),(425,202679577162711057),(426,14698168466),(427,3984951630217771065385),(429,8634067138275356352716),(432,5192925798573748384256781867688032),(435,9445881521099398430822),(436,9224425999028509573298),(442,2211032737889233837254991509766148),(445,2190757759251249506933890869272582),(447,74357830065706170340933734),(448,163424709612943488351884935172),(450,5192928283521619296503718280339552),(451,314456719431473752424658894852),(452,12282175636),(454,17281708413190526589696146536373886992),(460,1026877344453230628),(465,12396644407632368042000),(468,9224480051020600803506),(469,132505178579040),(471,132505178087520),(472,114912656490593),(480,14647120165776485146642),(489,508960090381426720),(496,1783483732595408962),(505,69825498636343),(509,14967054535),(512,999917878962077846),(517,119311441764448),(519,119311441272928),(520,119311307055200),(523,119311374155873),(529,3984951630217771237382),(530,50033483800596),(531,1004424227301081185),(533,1751925545827958790),(534,277332120402588623616199491590),(538,8412706208291262996684),(539,69825498669088),(541,62126769414169),(545,121510733455456),(546,14832853088),(549,14832803936),(550,14832738400),(559,4990005140191114753832524116992032),(560,8032096675049588280127517135863814),(561,1085496168426414285),(562,128657491853384),(563,8412706206641659936915),(566,122610245099616),(567,140202699612256),(568,122610244640864),(569,140202699579488),(570,122609976205408),(571,141304291696737),(573,508963389520060457),(576,5192925804920682764767018081321056),(578,141295700672576),(580,137455464013971),(586,122610379268192),(587,121510599204960),(590,9445732885817342951520),(591,9445732885817342558304),(592,9445732885816805687392),(594,9445723876418527690848),(597,262472306053458114634186244126),(604,105010944286765),(610,35738087776288),(617,391848905669009433),(623,132507192090726),(624,140203773485158),(625,132507191599206),(647,887268507200036900),(650,101709120864280),(655,60480119693379),(656,36876296268389996135145517),(668,16175161573),(672,1841997538375368710),(685,77380476818273348853997604),(686,986381238335062118),(689,8781636576267134451814),(697,1144046262788374702),(698,69822948237334),(700,14610114067294798987270),(712,508942495980642345),(730,72844569857852184036704358),(768,1153061708313116862),(772,17249067104),(774,17248952416),(776,207996898847158477818741964804),(780,436895897394421785),(781,14794586003383372529668),(782,1806001730732261442),(783,1769972933713297474),(784,15089733908562725355524),(785,262470491963644309505084358662),(786,4362469401),(788,7932955736241568293014),(790,14610105065593773359110),(791,14757800630218742456338),(793,95668317397088),(795,3726571092053426774041),(806,15301681255),(808,69826370822199),(809,32039744327097051387052036),(812,3252549),(813,100616656592968),(816,262473817026188621641226010630),(819,855784546461098086),(820,12819243169),(821,1260133678297417650244413267080431723813584900),(822,4169432559761368489989),(826,314473947251642101741538902022),(827,55531042127949),(828,69825297080375),(830,262470491963644302907209203716),(832,262470492258837264976979705860),(839,92369849565224),(845,125355198398564),(846,824256599686299750),(849,1108016361559580774),(851,6752301057431114416230),(853,1080995318114664551),(854,105007722897449),(855,8412471961729494417453),(860,122060489269402),(862,116559105376340),(863,463922444504809545),(864,10872832064),(865,132503030800542),(869,990910679573217442),(871,64987621946024667106189460),(874,534855083523274103454310801556),(877,125355600379941),(879,120960709206169),(886,572004985391734809),(888,137453047832678),(892,128657692549216),(902,468400752277348360),(904,828762948562657382),(910,1085497268340342886),(917,990909029164671124),(923,140753663467740),(944,9224317893389086138404),(952,262466260354309245034119086084),(959,128657693253696),(968,1067470223769706644),(977,1876180),(985,137453383598263),(996,4169459613798752591917),(999,572010484829044758),(1028,62126769553453),(1029,508942495980642349),(1030,53332421566496),(1031,62128917159968),(1034,4169432591651031146543),(1038,9445881521099398430792),(1040,12819284113),(1041,6510092350),(1043,1974501),(1045,14295687321),(1047,14647012050793696116740),(1048,11745296521),(1050,53330676531225),(1051,3984965149814423920681),(1052,486445391383207977),(1061,2056318),(1063,1153057310467915981),(1064,35737148137497),(1067,14161477780),(1070,972894631594459205),(1075,101715093749800),(1076,130306758541376),(1077,7859114700806403817619),(1081,990912329042010260),(1084,56631627382820),(1093,122606352269456),(1105,22541666254865),(1108,59380540940324),(1109,1157541659983741012),(1113,51682885672982),(1116,4169450606599229415441),(1117,9076761955202013356184),(1122,120410819035284),(1125,3691397127),(1129,391847256133091353),(1130,328785314464317460),(1131,9076653869361651851427),(1134,436889298781020180),(1136,62126769414176),(1137,454914145604149268),(1138,454911396825079828),(1139,3837377677627759034388),(1140,59380608049219),(1142,752158315597078564),(1143,4169450604949156732964),(1145,486445391383535689),(1149,6510092336),(1151,15704924331),(1154,4169432588350818648072),(1157,35737148137504),(1158,67626139820052),(1161,62128917061677),(1165,18611443541021799205431631442608496683),(1183,423386199433338905),(1188,35738289020969),(1189,137455463973027),(1190,1067415241073754160),(1191,609123930057148783290159931400),(1198,4169419070954866581540),(1199,128657491853376),(1203,486413501519396881),(1206,2576128492272046993798200480104454),(1212,572024230469492798),(1218,572010484828979259),(1227,53332153114649),(1228,7583834129),(1230,69823350923289),(1234,53332421550100),(1235,508965588745101348),(1236,572024230469492830),(1243,5704802324),(1246,69826572148783),(1247,436884901003075609),(1248,69825498406943),(1252,141295700803648),(1256,328785314866995220),(1258,105784551419031454325391380),(1259,277332120402588647808542720049),(1263,481942341511651369),(1265,15301681193),(1266,137455464046739),(1279,22542136057861),(1287,990910679572963476),(1291,1026939476591968404),(1297,990910679573217433),(1299,4058752127208774099017),(1309,508960090515644448),(1312,990909030103941189),(1314,119687235224564391571881990),(1316,119988322720105807885680644),(1317,3800421139085892444185),(1324,1153051261677510782),(1327,69825498669136),(1331,486445941139071012),(1336,3837377671030823256069),(1337,15302287460),(1341,118210252169369),(1352,9076626847213796245663),(1354,53332622778385),(1360,454916894383218713),(1362,4169459613248057319446),(1367,855784540286173208),(1371,69827176415279),(1374,1153054011731583152),(1378,292766415063482393),(1379,1053962173935091798),(1382,16107995241),(1384,15772459204),(1389,55617339782617703767531593),(1393,1153054011731837073),(1395,1053967671761666148),(1401,6308945927),(1402,53330676391977),(1404,14361993223),(1420,117110270664857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x68c04488f31039 0x2de2e7860d08de 0x119410b88f30d79 0x11c05b8011001e) (w 0x150c29f85290036 0x19202bc057013a 0x1e043bd839100b6 0xe1424e849f00ba)) (q (w 0x15c08e895f08de 0x11c2e7860d0a86 0x11140f140578036 0x15c0f1405b80ae) (w 0x13e40b7829880bb 0x6c1ff80bb08ca 0x3c17e82fb05fe 0x15c11780810022))) (q (q (w 0x18341b3804700b6 0x24a007c05d0b9e 0x11940408007098e 0x17400785b70176) (w 0x8bc4af860d06ce 0x11c02d85cf00ae 0x18342fa858c801f 0x46007849500ae)) (q (w 0x13e40b784c715cd 0x8bc0408473158e 0x173c02b801108ca 0x11c02d800f0c1a) (w 0x173c02b860d0122 0x78a007c05703c6 0x3e02b800f089a 0x46225841106b5)))) (q (q (q (w 0x109200dc5af0bc5 0x6bc0834047816a 0x1e1c13387e280af 0x29c05a83de80b7) (w 0x125c02ec40101c2 0x1e0c23a85e30866 0x159c19b80730646 0xc1c2e8853b0c1a)) (q (w 0xebc1c8800f011e 0x1e0c191833680cb 0x10cc24b849500ba 0x163c36185e30722) (w 0x174429d860d00ca 0x176183800f011e 0x196319840f0da9 0x14540328a270f05))) (q (q (w 0x238c05580b50006 0x9ac2a485e30866 0x77c02e85970b1a 0x129c2e8853b0c1a) (w 0x1c2402b800680bb 0xb4133877b00ba 0xd3c0bc805b0c9a 0x3c047860d0a76)) (q (w 0xd3c29d81790112 0xeac19640578c1a 0x183402b806f0a86 0xdd202bc00f011e) (w 0x13b41cc84bd0366 0x17635a8777094e 0xcaa02bc82700ad 0x83c3518311047e))))) (q (q (q (q (w 0x163c571823304de 0x183402b84df0e3a 0x33c01c807a80cb 0x1ee33387430073) (w 0x120403d40818cd2 0x3c02b860d0102 0xadc3a1407b8f06 0x1b40ab826f0d3a)) (q (w 0x3bc02b808d0316 0x239a040c00f011e 0xd1403d40918db6 0x2442cb80810d86) (w 0x2d43bd8505060e 0x6c42783ab104e 0x18342f185c30eba 0x9b402a824c80f7))) (q (q (w 0xd8413740818756 0x138c2c640918c66 0xeac02b80810122 0x224133807b0006) (w 0x19403786f90c1a 0x3c047882700b6 0x19403783ab0b2e 0x196007808f0c1a)) (q (w 0x55c05181ef01d9 0x5e41d5859680f7 0x3c047819f00ca 0x15242f640818c1a) (w 0x1284228858d011e 0x170c22581790756 0x67c30680650636 0x62a048c00f011e)))) (q (q (q (w 0x24e046826f00da 0xa7414f81d90555 0x1b0c0ab8146813b 0x44c08440a38cd2) (w 0x15c04e80a30126 0x18340bc884f0036 0x23c0cf80650896 0x2440468669001e)) (q (w 0x3040fb409d8102 0x19418d844b0822 0x3c047819f0c1a 0x2de445849c8147) (w 0x1561f1805506f9 0x23fc13781d10349 0x1541f5886b05f6 0x6c0c5806d02aa))) (q (q (w 0x1ec05b808d069e 0x244046809d0146 0xc6c1d585ad0102 0x67c032844b02f2) (w 0x3c047860d00ae 0x2241ab877a8037 0x156208805b019a 0x1afc035405781de)) (q (w 0x1e0c1db832b0ef6 0x21ca032c0cd0112 0x114423680650182 0x8d40048057093a) (w 0x1cdc077863304d6 0x14a4003800f011e 0x11142f1858b0b12 0x15e00d85d30c1a)))))) (q (q (q (q (q (w 0xe43a182a7053d 0x224133875d0f06 0x1ae42d885a90792 0x5540ab815b0862) (w 0x15c05380930316 0x6c22287370ba6 0x19a4007808f0c1a 0x23b40354057811a)) (q (w 0x278c42886af0db6 0x1c123873707f6 0x2425285890a52 0x162c25084710d86) (w 0x11142e980570bc6 0x1dea032c60d0036 0x154001406b86a2 0x11c4361800900ca))) (q (q (w 0x14a42c584a50942 0x174c02b80070bc6 0x183400d84450e6e 0x1aa02ac00f011e) (w 0x178c29487370db6 0x6c2e9860d088a 0x196253820c80af 0x1414032855d03e9)) (q (w 0x15c156812f0ef6 0x33404487770d6a 0x23c39b841b00b6 0x11140038055001e) (w 0xc00d85d30c1a 0x104400a805e80af 0x3c0018057078a 0x183400d84450e6e)))) (q (q (q (w 0x7cc4188212802b 0xa9c1aa81cf034a 0x1d8413e83590db6 0x1d743c180390e86) (w 0xe607783c50ba6 0x1d8c13e80750ccd 0x26740b082bb0236 0xbc4129800905d6)) (q (w 0xe6047803902ea 0xe43c3899d0edd 0xd341e28467011e 0x1c02a800f0e6e) (w 0x11142e985e30a52 0xe600a860d0036 0x1dea02ac7610e85 0x2d402d805781ca))) (q (q (w 0x23c04482670ba6 0x6c2228737001e 0xe600a80390c1a 0x22413380b500ad) (w 0x55408b805780b6 0x644205805680bf 0xf24218834d00be 0xe4222846d0ba6)) (q (w 0x6c2228737002a 0x3e007808f0c1a 0x9ec13c8021105d 0x841df8082802b) (w 0x4200dc5a5097e 0x4618d85450a7a 0xe61e285d30de1 0x149a02bc0db0d35))))) (q (q (q (q (w 0x14bc290405f83b6 0x104422183e680cb 0x2bc2c6406b878a 0x1ffc2c8876e80db) (w 0x23a03dcaf5001e 0x2024003408188e6 0x20e04488ab0586 0x33404485e508ee)) (q (w 0x1da41618083106a 0x22630380888107 0x23c470817d007d 0x23a01fc7330106) (w 0xfc06e80830112 0x20e1a78462807f 0x4ec09f80510ee1 0x226021832a80a3))) (q (q (w 0x23a046c609011d 0x20bc2bc409188de 0x2762d48a228127 0x2a006c00f0019) (w 0xd2c3c8400b8822 0x29e01f87808147 0x199a057c267007d 0x14ec38e40b784fa)) (q (w 0x2ee2d682ae8173 0xdfa066c27d0c51 0xf1c23340d1854e 0x36e281811881a7) (w 0x241206ec2f30d01 0xd0c00840e18a16 0x1962e580648023 0x5a019c3d10065)))) (q (q (q (w 0x32404a4017844e 0x326288838c812b 0x19aa072c9b70209 0x2bcc0d340ed8b3e) (w 0x4162dc808e81e7 0x23a083c5b7011d 0x175c04741098baa 0x44e152808e8217)) (q (w 0x23a08bc607011d 0x1594047402f805e 0x47623c808e8233 0x23a090c2df011d) (w 0x1804047412989c2 0x4be2fe808e825b 0x23a09dc5ff011d 0x17942b9408f8bf6))) (q (q (w 0x51e29888f2828b 0x35e04780d70275 0x23a0a6c8ef0ef5 0x10d20aac54908a2) (w 0xa32073c3c301ce 0x24406b41578342 0x566221887281af 0x23120adc00f0f15)) (q (w 0x1b20afc4470ab6 0x67429f81dd09be 0x10b20b0c00f0686 0x58e2f68ab7152a) (w 0x10fc029830506d9 0x8b401840538a6a 0x59e089810b0212 0x257a0b7c2870b65))))))) (q (q (q (q (q (q (w 0x41c0a841798306 0x41c04741518102 0x1ec3c341838102 0x14d400c407b8eaa) (w 0x1dbc19a87728033 0x62648581ac830b 0x5d405080d5155d 0x1dbc04c8075001e)) (q (w 0xa9c13e80d90ec6 0xb0c16482bb000e 0x1d616182c90e82 0x242c0be800f0309) (w 0x2bc1e88707000e 0x6b203ac0750586 0x208c174800f04b6 0x1a0c2c00701b3))) (q (q (w 0x1d603a81851292 0x452073c40b01cd 0x44c094810900be 0x38602080e080bf) (w 0x4ba08ac02f025d 0x16ac1078211047a 0x149a0c2c27f0b5e 0x9fc0b8418b8232)) (q (w 0x14a077c0ef0502 0x29c40dd40538726 0x32c06781eb0192 0x21e2064c041018e) (w 0x123200cc8a90032 0xf4c3dd40cb82ee 0xaa4539828c82e3 0x242c003418d80f6)))) (q (q (q (w 0x464036419182fa 0x113c08b853b00db 0x64c0b887fe8327 0x2b9c03a817d0866) (w 0x1dba0b8c447089e 0x64e3aa817d098a 0x1ea0b8c1710895 0x656003871b1056)) (q (w 0x94c0ca86250df5 0x64a0cac0070e36 0x215c1f384111056 0x64e0b880c1055a) (w 0x3040c9818d0e35 0x212c2d9418d800e 0xf0c0c686fb01de 0x1ffa0c9c075020e))) (q (q (w 0x22ec3658417001e 0x1d40b880bb020a 0x5c60c98195031a 0x5c43aa84d30edd) (w 0x64c3f6818d0df6 0x1c0c686fb0876 0xa7c46b805682e3 0x1c0ef80d90576)) (q (w 0xaa402d810504fa 0x22ca02bc17102ba 0xa7c09d80c308a2 0x252447d82bb011a) (w 0x1c02b871b04a6 0x41413e884b007e 0x5c40ae82a900b6 0x29ec356871a807f))))) (q (q (q (q (w 0x1c01f87ed0152 0x36201fc17102ba 0xfc3aa807b057a 0x16201fc76f000e) (w 0x40174057932e 0x104450b40598a92 0xfc3c3405b8182 0x1ee1c48742807f)) (q (w 0x1c29881af0299 0x2a054c00f0f16 0x14c40d785070a1e 0x112c007878b000e) (w 0x11820a6c0a9014e 0x167c18980f30cb2 0x130c11081a90402 0x87c336883713be))) (q (q (w 0x1e0c357863712ce 0x6bc28387770d6a 0xc073803f0a62 0xc6c225875d029a) (w 0x1c05880a9014e 0x212c046800f0f16 0x212c09740a9807e 0x152408989490576)) (q (w 0x6bc29887c91152 0x3401f8507000e 0x130a006c08d0152 0x14a40038301035e) (w 0x234225831b0016 0xfc00685071096 0x1c42880028017 0x2e00480a90016)))) (q (q (q (w 0x1dea006c2030ef5 0x3c05085310846 0x1c9c01f87770d6a 0x2a054c0a70016) (w 0x16c05440f3855a 0x5cc042405b81e6 0xcc4197804d04ba 0x167c00d84bd0c5a)) (q (w 0x33c1fa83f90b36 0x2a94089401b84e6 0x1144096813b0a92 0x9cc46982bb0036) (w 0x39c3c1875d019e 0x1c9c3bb86b50ef6 0x112c3a1805b0dd2 0x212c054831b0a52))) (q (q (w 0x2c00780a109fe 0x3aa00dc08d007e 0xa9c13e814703aa 0x3c05081050ef6) (w 0x1c9c02d801b014e 0x1dea026c03f0016 0x1ba405a843301c6 0x1282042c05b014e)) (q (w 0x151c0ea8373010e 0x2142f185230d56 0x9140908073054e 0x13404081830276) (w 0x414005884b001e 0x34c360404d8036 0x112c05d88bb0146 0x212c225831b01ce)))))) (q (q (q (q (q (w 0x41402d800b009a 0xbaa00dc08d0036 0x4d4022852b044a 0xedc33b83070846) (w 0x1652026c2511332 0x15f419b405b805e 0x13417882f511d2 0x13627f8307026a)) (q (w 0x2394022867706f5 0x1d8a022c307076e 0x202c3b58af9009a 0x1d22026c00f0142) (w 0x1afc32d4045808a 0x114445980c301ee 0xedc0228105011e 0x7f457c87c90a92))) (q (q (w 0xc046884b009a 0x6c29880a7000a 0x28401f84ff000e 0x4ea002c00b001e) (w 0x1408380810972 0x23400780a1000e 0x1600d800b1096 0xa022c44b0599)) (q (w 0x28400380450876 0x2c00d8005001e 0x2e072893e800b 0x44c0848129025d) (w 0x29409584308037 0x42c22183c502b2 0x10406480f8808b 0x253c0bf404d8a0e)))) (q (q (q (w 0x25743bd40818082 0x1ad40064085837e 0x1c006c43d0eee 0x109a043c03f000a) (w 0x23c0c281650086 0x212c08980b90036 0x5c16882928037 0x6c00081c303d2)) (q (w 0x178c3ae877f04e6 0x1644ef815f10d2 0x1d0c0df878b1392 0x141c35a884b000a) (w 0x29c06086db007e 0x23c09084268003 0x178c3bf8119025e 0x57c120878b10d2))) (q (q (w 0x9f415486cf0066 0x304000828f020a 0x141c4258087014e 0x1437480070db6) (w 0x44c08a4001807e 0x5ac4d38060802f 0x299c0e688cb02a6 0x6bc45487c904a6)) (q (w 0x16628385311172 0x600281910001 0x1ad42c080850399 0x95c02c847b0a62) (w 0x14202cc1af0a0e 0x152028c177064e 0xaec08e878311a6 0x44c0178017011e))))) (q (q (q (q (w 0x21a441c8a67078a 0x6bc283884b0a52 0x186405389c90f16 0x4f410e863680ab) (w 0x2cc05687710c22 0x21e429a8051064e 0x144c08c801b1072 0x1542f184330efe)) (q (w 0x186405381770eba 0x1ad43bb878b1392 0x1644df81af1096 0x1401f8001000e) (w 0x5542bf40018012 0xbea00dc39b1476 0xda41f5405184fe 0x1d2202ac8c50e56))) (q (q (w 0x4842da40598cb6 0x25c0494061802e 0x4fc01488e90292 0x6ac0d98219027a) (w 0x129c0be82eb1152 0x52409c408589da 0x195402a842b0156 0xc4c18085430a76)) (q (w 0x10fc01484bd0bc6 0x92c12c80850866 0xbc417581b30432 0x5f425384ed1152) (w 0x1d8c26280588053 0x18441040598132 0x16c55e83b10092 0x5c04781650d86)))) (q (q (q (w 0x45c02c8113005e 0x5f400082ad1096 0x166002803f000e 0x2640da83d10051) (w 0x5c15d80d88053 0x45c425800703be 0x2912030c0010142 0x178c00c84330cb2)) (q (w 0xbac29483d10436 0x1aec0da86ef05e2 0x45c03080990052 0xfc003817d1096) (w 0x40508059000a 0x6600380051226 0x17840c54029810e 0xa341f581850efe))) (q (q (w 0x212c25384bd0602 0x215c2828059822e 0x1860ef88670182 0x178c227806d0efd) (w 0x29c030852900db 0xfc42581170052 0x28400280190ef6 0x1a9c41040298002)) (q (w 0x16c55e83b10092 0xbc04781650d86 0x45c01480170226 0x405080051096) (w 0x41c425816e8053 0x6dc0e340498786 0x3ec07a803d0702 0x9cc02480590156)))))))) (q (q (q (q (q (q (q (w 0xf0c3ae80210eee 0x141425388a90356 0xf43d98742807b 0x1ba41e180a11096) (w 0x194c22986be807b 0x22a425e81ab0cc2 0x129c3c1817b0d6a 0x178c3bf85130a0a)) (q (w 0x105c0d1809510d2 0x840bb803d0f06 0x1ba455080a70eba 0x405081171096) (w 0x1c3bd8029000a 0x1b2010c019007e 0x1ba455080a71096 0x45c01085290052))) (q (q (w 0x6401f80050ef6 0xb82010c0010142 0xec4045806701a2 0x594361805b157a) (w 0x212c08b8017011e 0x84050802f0226 0x7d200bc0050002 0x8615680c102ae)) (q (w 0x188c05681230271 0x1ba40bb81f90cc2 0x152c12382190042 0x15fc2c28237014e) (w 0x14c25e88f30562 0x1ad425388a90356 0xfc29885050eee 0xb8a010c77b0736)))) (q (q (q (w 0x122c34c84331482 0x23c0b684510a82 0x30442b80330036 0x8dc0538549055a) (w 0x212c21182b10afe 0x14c428287770d6a 0x6a014c1130736 0x44c29885050066)) (q (w 0x1ba455080a702ee 0x5c010884b0052 0x400380190ef6 0x117a000c005007e) (w 0x192002c0c301e2 0x147402540178aae 0x188c09383528033 0x169411583c10136))) (q (q (w 0xfc1f0861d002a 0x14c00b80010b92 0x3401f401595b6 0x3600083d1015e) (w 0xb4c0cd80190ca1 0x2b6c03e401784e6 0x129c08080170e86 0x402986b50eee)) (q (w 0x8ac48d4017807e 0x9cc0cd865108aa 0x2c643a140198cf2 0x1dec02980170032) (w 0xfc3bb81330eba 0x77c28a800d014e 0x217200bc00100ea 0x1e0c43c83c3081a))))) (q (q (q (q (w 0x6e000803f07e6 0x9f415486cf01fd 0x304000801b0e86 0x1034138875c8037) (w 0x41f987830786 0x1cc0b182ec8043 0x37c0ec89df0f9e 0xb5414f829d0186)) (q (w 0x11644c282bb05ae 0x1b3c3ae87830b92 0x1d0c13e82a9031e 0x304283801b0042) (w 0x1ad409986db0e12 0x403a803f014e 0x186a00bc017001a 0x18bc02e83e1061e))) (q (q (w 0x78406382050782 0xb4c2ba819b0b4a 0x43ae85c904e6 0xfc25386b50eee) (w 0x40bb843707e6 0x14c00c875c8037 0x5c01f801b0ef6 0x403a8777001a)) (q (w 0x10dc00a877a8033 0x401f84a71382 0xa9c35a877702ee 0x2a443618710802b) (w 0x1d7400a818f03aa 0x643a1827d054e 0x5c006800100ea 0x5dc026877a802b)))) (q (q (q (w 0x292200cc03f0eee 0x3740bf88dd037a 0x20e443c853507c2 0x17ca00dc50713be) (w 0x9244eb82bb12da 0x1dec31b80530102 0x1d0c13e801b031e 0xec4ef84370032)) (q (w 0x1b6c384850713fe 0x3401f87770d6a 0x5c0bb800100ea 0x1d43c5400d802a) (w 0x56a006c00d0002 0x36006800100ea 0x5600080750ef5 0x297c4e0896d0451))) (q (q (w 0x1ad43bb875d00a6 0x153411b82b100ea 0xe6c01f85310afe 0x42bb8acd002a) (w 0x4dc0534017801a 0x1ad43bb82ad0846 0x1ad43bb84228033 0x3400a80750a62)) (q (w 0xa6a00dc001007e 0x15dc566803f0a62 0x1e0a010c00d0002 0x1d0c3ae86ed00c6) (w 0xc00d80a70053 0x1c2400b85310032 0xfc006801500ea 0x170c03440178002)))))) (q (q (q (q (q (w 0x7540c782890576 0x29c0108017016e 0x403a87090036 0xe6c06d4017802a) (w 0x5c0d7895d066a 0x1c9c006803f002a 0x5610486c0801b 0x3200bc00f0f7d)) (q (w 0x12d4000c00100ea 0x662638000801b 0x6e1e289e50039 0x20c0b380890061) (w 0x14e4000401d805e 0x4089801c8043 0xd04028828c803b 0x406082ad0996))) (q (q (w 0xfe2448076807b 0xc4140827f05f9 0x76089802f003a 0x4266805f0631) (w 0xc629f8000805f 0x2024c4c90001 0x3418b404b8a8a 0x14e2658000809b)) (q (w 0x202cc53d0001 0xc64000405b904e 0x186568800080bb 0x2031c7a30001) (w 0xac00040658686 0x4600880008057 0x2006c00d00ad 0x2fc00a400182c2)))) (q (q (q (w 0x14440208338802b 0x19e015874280af 0x284003817711c2 0x122034c13300b6) (w 0x252c009406d929a 0x1fc411f83c30912 0x3a2009c05b00ca 0x31c01d8181009e)) (q (w 0x15d41c3811f00e2 0x1c3c336876305a6 0x252c347403b8d76 0x1c5c11f83c30912) (w 0xc04036404f80ca 0x1b61cd80e104ae 0xfcc009803b009e 0x1d62009c05b03a6))) (q (q (w 0x4c382874900da 0x1a402d81d3000e 0x2c456240138266 0xee0d6878b0ee6) (w 0x3c01d843b0051 0xa600980070006 0xa43ac843b0e85 0x4c001800f000e)) (q (w 0x16400d805c8027 0x44c032801900a6 0x1dda009c0130037 0xfcc3cd804301de) (w 0x4c375874500ca 0x1ea421d87768053 0x1bac0038029001e 0xea2009c01b0026))))) (q (q (q (q (w 0x12c02c827d0072 0x6e0c780650032 0xbcc17a80570f1d 0x4e00d80128053) (w 0xe602580590751 0xee0488443093d 0x432027c10f0e09 0x1fa034c1450472)) (q (w 0x10c060848904fe 0x4c206823f0786 0x46c411404380ca 0x19a000c0010066) (w 0x164037406d91f6 0x2c4036406f8096 0x10c01e804f0002 0x1b7a000c0070026))) (q (q (w 0x1a2021c0130896 0x5641aa856303a2 0x13e009841106b2 0x2f4027806f0031) (w 0x2522027c013001e 0x4401980090236 0xcac02780c100d6 0x1c00980010086)) (q (w 0xf0c060803e8003 0x44c0328013081a 0x16402f403f8002 0x27944a583548087) (w 0xba027c065078a 0x30403280550096 0x10c089804f00ba 0x1dfa017c013007a)))) (q (q (q (w 0xcac021802f006a 0x4c01f803d003a 0x11200ec001000e 0x4401d8091030e) (w 0x400e8411011a 0x19401c40018026 0x6c00040118032 0x12c0a5400180c6)) (q (w 0xc04030401380ca 0x2e1db800a8033 0x147c01181c90b05 0x4279855102ee) (w 0x7612782848037 0x6e2011c05d0091 0xb6411d402f82e6 0x15442f6897913aa))) (q (q (w 0x27c35d40358002 0x960008025004e 0x1c34310865d0099 0xe600781ac804f) (w 0x35a007c00f0fe1 0xf7a01dc00106b2 0x88c3c140198032 0x50405d80d5002a)) (q (w 0x1dec0328067054e 0x56000805b0f16 0x30c4bc82bb0199 0x3d44868743024a) (w 0x5dc21e800d132e 0x1e2c05a86b50eee 0x4cc00a80a700b6 0x205433a400d8002))))))) (q (q (q (q (q (w 0x292c01780350b32 0x1ad43bb816901fa 0x29c09980b5003a 0x154400384f3002a) (w 0x4006805b0f16 0x4441f880f4805f 0x26a406284ab02e6 0x11c4de814303ae)) (q (w 0x1d0c153875d0b92 0x743bb800d005e 0x540538133016a 0x1e2c2a8800709e6) (w 0xc6a006c00100b6 0x7c00ac0650066 0x7e00084f30aa2 0x19cc1ec84390c3d))) (q (q (w 0xbe00083a301da 0xdc17b81c10261 0x14b401788d513a2 0x19b42c18581003a) (w 0x29c05a81991146 0x2c403c801b003e 0x1544279800d0e12 0x4cc3bb86b50f16)) (q (w 0x36000800700b6 0x340ba88e10311 0x36099805b000e 0x9da00dc05b0f15) (w 0x194033810504fa 0x75c193867c803b 0x203410a875d0002 0x203c35a87770f06)))) (q (q (q (w 0x3e200fc17713fe 0x1dec46e8041000a 0x41400f83c3005a 0x74384800700ce) (w 0x1ba400d800d02ee 0x53c06540058002 0xf4c4d280f50206 0x2d44cb880f087a)) (q (w 0x3400280a702ee 0x6c27986e90eee 0xec0bc40058002 0x540338059020a) (w 0x4c032801b0aee 0x56002800d090a 0x1d0c09281690015 0x1d740eb8105020e))) (q (q (w 0x1c9c05a8005001a 0x6c3748015014e 0x10cc00c400b8002 0xec4af80590bc6) (w 0x19424280130016 0x1400a80a7016a 0x6c2bb86e9001a 0xc452c8022800b)) (q (w 0x244c0d68021022e 0x14006800715ea 0x27fc10a80268017 0x15c19d835f004a) (w 0xc8c02084fb0052 0x5c0a8800f0002 0x10ec01c8253005a 0x5d400583d1001a))))) (q (q (w 0x60008005000e 0x18c000800b0005 0xa3402880528003 0x240008341055a) (w 0x1ea001c0010182 0x1600080c10056 0x1c0028af50005 0x27450780108007)) (q (w 0x1044060806b0896 0x3180010006 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h14 h28 h44 h58 h59 h60 h64 h66 h82 h90 h94 h100 h113 h116 h122 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4157,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1025,Z2218,Z3261⟩,⟨(R u7 Z343 7),(R u121 (R u90 Z1271 90) 121),Z2434,Z3753⟩,⟨Z576,Z1712,Z2659,Z3959⟩,⟨Z776,(R u37 (R u7 Z1962 7) 37),(R (R Z2881 u64 64) u184 184),(R Z4070 u96 96)⟩⟩,⟨⟨(R Z61 u130 130),(R (R Z1102 u30 30) u150 150),(R u37 Z2284 37),Z3327⟩,⟨(R Z410 u137 137),Z1391,Z2485,Z3895⟩,⟨Z599,Z1765,(R Z2722 u181 181),Z3998⟩,⟨(R u65 Z851 65),Z2031,(R u57 Z2927 57),Z4091⟩⟩,⟨⟨Z161,(R u71 Z1172 71),(R u14 Z2347 14),Z3495⟩,⟨(R u90 Z482 90),Z1556,(R (R Z2565 u58 58) u178 178),Z3919⟩,⟨(R u7 Z710 7),(R u37 Z1876 37),Z2791,(R Z4034 u93 93)⟩,⟨Z924,Z2086,(R Z3050 u124 124),(R Z4113 u100 100)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1200,Z2395,Z3645⟩,⟨Z526,(R (R Z1600 u93 93) u96 96),(R (R Z2642 u113 113) u116 116),Z3940⟩,⟨(R u71 Z746 71),(R u37 Z1907 37),Z2832,(R Z4052 u93 93)⟩,⟨Z971,Z2148,(R u126 (R u94 Z3204 94) 126),Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1041,Z2222,(R u126 Z3293 126)⟩,⟨(R u71 Z366 71),(R u94 (R u90 Z1320 90) 94),Z2450,Z3757⟩,⟨Z584,Z1727,Z2663,(R Z3984 u96 96)⟩,⟨Z802,(R u101 (R u71 Z1988 71) 101),Z2889,(R Z4074 u96 96)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1141 7),(R u101 Z2307 101),Z3359⟩,⟨Z436,(R u90 Z1423 90),(R u57 Z2493 57),(R Z3901 u86 86)⟩,⟨(R u14 Z609 14),Z1791,Z2753,(R Z4003 u86 86)⟩,⟨Z868,Z2036,(R u121 Z2937 121),Z4095⟩⟩,⟨⟨Z184,Z1183,Z2366,Z3506⟩,⟨Z497,Z1560,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3923⟩,⟨(R u7 Z719 7),(R u37 (R Z1888 u5 5) 37),Z2806,(R Z4038 u100 100)⟩,⟨Z938,(R u121 Z2102 121),(R u57 Z3118 57),Z4117⟩⟩,⟨⟨(R u71 Z327 71),Z1206,Z2406,Z3663⟩,⟨Z540,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2646 u113 113),(R Z3945 u96 96)⟩,⟨(R u14 Z759 14),(R u37 Z1912 37),Z2837,(R Z4056 u93 93)⟩,⟨(R (R Z992 u28 28) u148 148),(R Z2167 u122 122),Z3226,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1072 u69 69) u86 86),Z2262,Z3317⟩,⟨(R u71 Z370 71),Z1358,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3820⟩,⟨Z589,Z1732,(R u60 Z2667 60),Z3988⟩,⟨(R (R Z810 u78 78) u96 96),Z2011,(R Z2908 u116 116),(R Z4080 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1149 7),Z2325,Z3386⟩,⟨(R u14 Z447 14),(R (R Z1469 u30 30) u157 157),(R u57 Z2506 57),(R Z3907 u93 93)⟩,⟨(R u14 Z656 14),Z1822,Z2766,(R Z4007 u86 86)⟩,⟨Z880,(R Z2059 u100 100),(R u121 Z2944 121),(R Z4103 u100 100)⟩⟩,⟨⟨(R u14 Z264 14),Z1191,Z2382,Z3550⟩,⟨Z509,Z1565,Z2606,Z3927⟩,⟨(R u7 Z725 7),(R u101 Z1895 101),Z2811,Z4042⟩,⟨Z947,Z2117,(R u126 (R u121 Z3136 121) 126),Z4121⟩⟩,⟨⟨(R u71 Z332 71),Z1235,Z2412,Z3689⟩,⟨Z547,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2651,Z3949⟩,⟨Z768,(R u101 Z1933 101),Z2855,(R Z4060 u93 93)⟩,⟨Z1001,Z2188,(R (R (R Z3234 u59 59) u64 64) u191 191),Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1088,(R (R Z2275 u100 100) u124 124),Z3322⟩,⟨(R u1 Z395 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2474,Z3825⟩,⟨Z595,Z1755,(R u37 Z2712 37),Z3992⟩,⟨(R u1 Z823 1),Z2026,(R u57 Z2923 57),Z4086⟩⟩,⟨⟨Z157,(R u71 Z1165 71),(R u14 Z2336 14),Z3425⟩,⟨(R u14 Z458 14),(R Z1473 u157 157),Z2551,Z3914⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),(R (R Z1842 u44 44) u164 164),Z2780,(R Z4011 u86 86)⟩,⟨Z918,(R u57 Z2070 57),(R u121 Z3038 121),(R Z4107 u100 100)⟩⟩,⟨⟨(R u7 Z305 7),Z1196,Z2388,Z3635⟩,⟨Z519,Z1571,(R (R Z2616 u59 59) u179 179),Z3931⟩,⟨(R u71 Z739 71),(R u101 Z1901 101),Z2821,Z4046⟩,⟨Z961,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u126 (R u94 Z3188 94) 126),Z4125⟩⟩,⟨⟨(R u7 Z339 7),(R u57 Z1253 57),Z2420,Z3701⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u37 (R u1 Z1678 1) 37),(R u60 Z2655 60),Z3953⟩,⟨(R u14 Z772 14),(R u101 Z1939 101),Z2862,(R Z4066 u96 96)⟩,⟨(R (R Z1020 u82 82) u116 116),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3257,Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4158,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1028,Z2219,Z3262⟩,⟨(R u7 Z344 7),(R u121 Z1276 121),Z2435,Z3754⟩,⟨Z578,Z1723,Z2660,(R Z3980 u86 86)⟩,⟨Z777,(R u37 (R u7 Z1971 7) 37),(R (R Z2884 u64 64) u184 184),(R Z4071 u96 96)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1135 7),(R u37 Z2291 37),Z3328⟩,⟨(R u65 Z415 65),Z1392,Z2486,Z3896⟩,⟨(R u14 Z600 14),Z1773,(R u101 Z2729 101),(R Z4000 u86 86)⟩,⟨(R u65 Z854 65),Z2033,(R u57 Z2928 57),Z4092⟩⟩,⟨⟨Z162,(R u71 Z1174 71),Z2356,Z3500⟩,⟨Z493,Z1557,(R (R Z2567 u58 58) u178 178),Z3920⟩,⟨(R u7 Z713 7),(R u37 Z1879 37),(R u126 Z2793 126),(R Z4035 u96 96)⟩,⟨Z926,(R u121 Z2093 121),Z3105,Z4114⟩⟩,⟨⟨(R u71 Z319 71),Z1201,Z2398,Z3647⟩,⟨Z529,(R (R Z1603 u93 93) u96 96),(R (R Z2643 u113 113) u116 116),(R Z3941 u86 86)⟩,⟨(R u71 Z748 71),(R u37 Z1908 37),Z2833,(R (R Z4053 u93 93) u100 100)⟩,⟨Z973,Z2158,(R u126 (R Z3205 u122 122) 126),Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1046 u5 5),Z2250,Z3298⟩,⟨(R u71 Z367 71),(R u94 (R u90 Z1326 90) 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3767⟩,⟨Z585,Z1728,(R u60 Z2664 60),Z3985⟩,⟨(R (R Z805 u78 78) u96 96),(R u101 (R u71 Z1997 71) 101),Z2901,(R Z4075 u96 96)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1145 7),(R u101 Z2313 101),Z3382⟩,⟨Z440,Z1428,(R u57 Z2497 57),(R Z3902 u86 86)⟩,⟨(R (R (R Z646 u69 69) u78 78) u93 93),(R Z1813 u100 100),Z2754,(R Z4004 u86 86)⟩,⟨Z871,Z2051,(R u121 Z2938 121),Z4096⟩⟩,⟨⟨(R (R Z189 u66 66) u100 100),Z1184,(R u126 Z2367 126),Z3519⟩,⟨Z499,Z1562,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3924⟩,⟨(R u7 Z720 7),(R u101 Z1890 101),Z2807,Z4039⟩,⟨Z940,(R u121 Z2106 121),(R u57 Z3123 57),Z4118⟩⟩,⟨⟨(R u71 Z328 71),Z1215,Z2408,Z3665⟩,⟨Z541,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2648,Z3946⟩,⟨(R u14 Z761 14),(R u37 Z1913 37),Z2839,(R Z4057 u93 93)⟩,⟨(R (R Z994 u28 28) u148 148),(R Z2168 u122 122),Z3231,Z4140⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R Z1073 u69 69) u86 86) u93 93),(R (R Z2270 u100 100) u124 124),Z3318⟩,⟨Z386,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2462,Z3821⟩,⟨Z591,Z1734,Z2700,Z3989⟩,⟨Z811,Z2022,Z2909,Z4083⟩⟩,⟨⟨Z141,(R u71 Z1158 71),Z2329,Z3388⟩,⟨(R u14 Z451 14),(R (R Z1470 u30 30) u157 157),Z2511,(R Z3908 u93 93)⟩,⟨(R u14 Z663 14),Z1825,Z2769,(R Z4008 u86 86)⟩,⟨Z883,(R Z2060 u100 100),(R (R u121 (R Z2945 u113 113) 121) u122 122),(R Z4104 u100 100)⟩⟩,⟨⟨(R u14 Z267 14),Z1193,Z2383,Z3613⟩,⟨Z512,Z1566,Z2607,Z3928⟩,⟨(R Z728 u143 143),(R u101 Z1896 101),Z2813,Z4043⟩,⟨Z948,Z2122,(R u126 (R u121 Z3137 121) 126),Z4122⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1248 57),Z2414,Z3690⟩,⟨Z548,(R u37 (R u1 Z1666 1) 37),(R u60 Z2652 60),Z3950⟩,⟨(R u14 Z769 14),(R u101 Z1934 101),Z2856,(R Z4061 u93 93)⟩,⟨(R Z1017 u82 82),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1089,Z2276,Z3323⟩,⟨(R u1 Z396 1),Z1388,Z2479,Z3854⟩,⟨Z596,(R (R Z1760 u66 66) u100 100),(R u37 Z2714 37),Z3993⟩,⟨(R u1 Z825 1),Z2028,(R u57 Z2924 57),Z4087⟩⟩,⟨⟨Z158,(R u71 Z1167 71),Z2340,Z3427⟩,⟨(R u90 Z469 90),Z1553,Z2560,(R Z3915 u100 100)⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),(R (R Z1843 u44 44) u164 164),(R u126 Z2781 126),(R Z4012 u86 86)⟩,⟨Z919,(R u57 Z2074 57),(R u121 Z3039 121),(R Z4108 u100 100)⟩⟩,⟨⟨(R u7 Z306 7),Z1197,Z2389,Z3639⟩,⟨Z522,Z1572,(R (R Z2618 u59 59) u179 179),Z3932⟩,⟨(R u71 Z740 71),(R u101 (R Z1904 u69 69) 101),Z2824,Z4049⟩,⟨Z964,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u126 (R u94 Z3193 94) 126),Z4130⟩⟩,⟨⟨(R u7 Z340 7),(R u57 Z1254 57),Z2427,Z3703⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u101 (R u65 Z1692 65) 101),(R u60 Z2656 60),Z3954⟩,⟨(R u14 Z773 14),(R u101 Z1940 101),Z2869,(R (R Z4067 u96 96) u100 100)⟩,⟨(R Z1021 u116 116),Z2201,Z3258,Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4161,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1032,Z2220,Z3263⟩,⟨(R Z360 u136 136),(R u121 Z1277 121),Z2437,Z3755⟩,⟨Z581,Z1724,(R u60 Z2661 60),Z3982⟩,⟨Z778,(R u37 (R u7 Z1973 7) 37),(R (R Z2885 u64 64) u184 184),(R Z4072 u96 96)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1137 7),(R Z2299 u173 173),Z3351⟩,⟨(R u65 Z418 65),Z1393,Z2487,Z3899⟩,⟨(R u14 Z602 14),Z1787,(R u101 Z2742 101),(R (R Z4001 u86 86) u93 93)⟩,⟨(R (R Z859 u82 82) u113 113),Z2034,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4093⟩⟩,⟨⟨Z163,(R u71 Z1175 71),(R u126 Z2358 126),Z3501⟩,⟨Z494,Z1558,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3921⟩,⟨(R u7 Z714 7),(R u37 Z1880 37),(R u126 Z2796 126),Z4036⟩,⟨Z932,(R u121 Z2096 121),(R u57 Z3116 57),Z4115⟩⟩,⟨⟨(R u71 Z320 71),Z1202,Z2401,Z3651⟩,⟨Z535,Z1614,(R (R Z2644 u113 113) u116 116),Z3943⟩,⟨(R u71 Z751 71),(R u37 Z1910 37),Z2834,(R Z4054 u93 93)⟩,⟨Z976,(R Z2164 u122 122),Z3211,Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1047 u5 5),Z2253,(R u126 Z3304 126)⟩,⟨(R u71 Z368 71),(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3769⟩,⟨Z586,Z1729,(R u60 Z2665 60),Z3986⟩,⟨(R (R Z807 u78 78) u96 96),(R u101 (R u71 Z1999 71) 101),(R Z2906 u116 116),(R Z4078 u96 96)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1146 7),(R u101 Z2316 101),Z3384⟩,⟨(R u14 Z441 14),(R u90 Z1434 90),(R u57 Z2499 57),Z3905⟩,⟨(R (R (R Z649 u69 69) u78 78) u93 93),(R Z1814 u100 100),Z2757,(R (R Z4005 u86 86) u100 100)⟩,⟨Z876,Z2052,(R u121 Z2940 121),Z4101⟩⟩,⟨⟨(R u14 Z261 14),Z1187,(R u126 Z2369 126),Z3524⟩,⟨Z500,Z1563,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3925⟩,⟨(R u7 Z722 7),(R u101 Z1891 101),Z2808,Z4040⟩,⟨Z943,(R u121 Z2109 121),(R u57 Z3124 57),Z4119⟩⟩,⟨⟨(R u71 Z330 71),Z1227,Z2409,Z3666⟩,⟨Z544,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u60 Z2649 60),Z3947⟩,⟨(R u14 Z762 14),(R Z1931 u166 166),Z2841,(R Z4058 u93 93)⟩,⟨(R (R Z995 u28 28) u148 148),(R Z2169 u122 122),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4141⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1077,(R (R Z2273 u100 100) u124 124),Z3319⟩,⟨(R u1 Z389 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2463,Z3823⟩,⟨Z593,Z1735,(R u37 Z2703 37),Z3990⟩,⟨(R u1 Z814 1),Z2023,(R Z2910 u116 116),Z4084⟩⟩,⟨⟨Z155,(R u71 Z1161 71),Z2330,Z3390⟩,⟨(R u14 Z453 14),(R (R Z1471 u30 30) u157 157),Z2541,(R Z3909 u96 96)⟩,⟨(R u14 Z665 14),Z1831,Z2772,(R Z4009 u86 86)⟩,⟨(R Z889 u26 26),Z2064,(R u121 Z3036 121),(R Z4105 u100 100)⟩⟩,⟨⟨(R (R (R (R Z294 u66 66) u69 69) u78 78) u86 86),Z1194,Z2385,Z3632⟩,⟨Z514,Z1568,Z2613,Z3929⟩,⟨(R u71 Z733 71),(R u101 Z1898 101),Z2815,Z4044⟩,⟨Z952,Z2126,(R u121 Z3142 121),Z4123⟩⟩,⟨⟨Z334,(R u57 Z1250 57),Z2415,Z3691⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u37 (R u1 Z1672 1) 37),Z2653,Z3951⟩,⟨(R u14 Z770 14),(R u101 Z1936 101),Z2858,(R Z4064 u93 93)⟩,⟨(R (R Z1018 u82 82) u116 116),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3254,Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1092,(R u37 Z2278 37),Z3324⟩,⟨(R u1 Z398 1),Z1389,Z2482,Z3866⟩,⟨Z597,(R (R Z1761 u66 66) u100 100),(R u37 Z2716 37),Z3994⟩,⟨(R Z833 u145 145),Z2029,(R u57 Z2925 57),Z4088⟩⟩,⟨⟨Z159,(R u71 Z1169 71),(R u14 Z2342 14),Z3488⟩,⟨Z470,Z1554,(R (R Z2562 u58 58) u178 178),(R Z3916 u100 100)⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),(R (R Z1844 u44 44) u164 164),(R u126 Z2784 126),(R Z4013 u86 86)⟩,⟨Z921,(R u57 Z2076 57),(R u121 Z3040 121),(R Z4109 u100 100)⟩⟩,⟨⟨(R u7 Z315 7),Z1198,Z2392,Z3641⟩,⟨Z523,Z1597,(R (R Z2619 u59 59) u179 179),Z3937⟩,⟨(R u71 Z742 71),Z1905,Z2829,(R (R Z4050 u93 93) u96 96)⟩,⟨Z966,(R (R Z2142 u58 58) u170 170),(R u126 (R u94 Z3199 94) 126),Z4131⟩⟩,⟨⟨(R u7 Z341 7),(R u121 (R u90 Z1265 90) 121),Z2430,Z3750⟩,⟨Z573,(R u101 (R u65 Z1698 65) 101),Z2657,Z3955⟩,⟨(R u14 Z774 14),Z1957,Z2875,(R Z4068 u96 96)⟩,⟨(R (R Z1022 u82 82) u116 116),Z2207,Z3259,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4164,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1034,Z2221,(R u126 Z3292 126)⟩,⟨(R u71 Z365 71),(R u94 (R u90 Z1315 90) 94),Z2444,Z3756⟩,⟨Z583,Z1726,(R u60 Z2662 60),(R Z3983 u93 93)⟩,⟨Z791,(R u37 (R u7 Z1974 7) 37),Z2888,(R Z4073 u96 96)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1139 7),(R u101 Z2304 101),Z3353⟩,⟨(R u65 Z424 65),(R u90 Z1422 90),(R u57 Z2490 57),Z3900⟩,⟨(R u14 Z605 14),Z1788,(R Z2748 u113 113),(R (R Z4002 u86 86) u96 96)⟩,⟨Z865,Z2035,(R u121 Z2935 121),Z4094⟩⟩,⟨⟨Z164,Z1182,(R u126 Z2361 126),Z3505⟩,⟨Z496,Z1559,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3922⟩,⟨(R u7 Z716 7),(R u37 Z1885 37),(R Z2802 u86 86),Z4037⟩,⟨Z935,(R u121 Z2100 121),(R u57 Z3117 57),Z4116⟩⟩,⟨⟨(R u71 Z321 71),Z1205,Z2404,Z3661⟩,⟨Z538,(R (R (R Z1627 u28 28) u30 30) u160 160),(R Z2645 u116 116),(R Z3944 u93 93)⟩,⟨Z758,(R u37 Z1911 37),Z2836,(R Z4055 u93 93)⟩,⟨Z982,(R Z2166 u122 122),Z3225,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1070 u69 69) u86 86) u93 93),Z2256,(R (R Z3315 u96 96) u124 124)⟩,⟨(R u71 Z369 71),Z1341,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3811⟩,⟨Z588,Z1731,Z2666,(R Z3987 u100 100)⟩,⟨(R (R Z808 u78 78) u96 96),(R u101 (R u71 Z2000 71) 101),(R Z2907 u116 116),(R Z4079 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1148 7),(R u101 Z2317 101),Z3385⟩,⟨Z444,(R (R Z1468 u30 30) u157 157),(R u57 Z2503 57),Z3906⟩,⟨(R u14 Z653 14),Z1819,Z2760,(R Z4006 u86 86)⟩,⟨Z877,Z2057,(R u121 Z2941 121),Z4102⟩⟩,⟨⟨Z263,Z1189,(R u126 Z2372 126),Z3545⟩,⟨Z503,Z1564,Z2594,Z3926⟩,⟨(R u7 Z723 7),(R u101 Z1892 101),Z2810,Z4041⟩,⟨Z945,Z2112,(R u126 (R u121 Z3132 121) 126),Z4120⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1229 u86 86) u96 96),Z2411,Z3670⟩,⟨Z546,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2650,(R Z3948 u100 100)⟩,⟨Z765,(R u101 Z1932 101),Z2843,(R Z4059 u93 93)⟩,⟨(R (R Z996 u28 28) u148 148),Z2170,(R (R (R Z3233 u59 59) u64 64) u191 191),Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1080,(R (R Z2274 u100 100) u124 124),Z3321⟩,⟨(R u1 Z392 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2472,Z3824⟩,⟨Z594,Z1737,(R u37 Z2706 37),Z3991⟩,⟨(R u1 Z821 1),Z2025,(R Z2911 u116 116),Z4085⟩⟩,⟨⟨Z156,(R u71 Z1163 71),(R u14 Z2333 14),Z3424⟩,⟨Z455,(R (R Z1472 u30 30) u157 157),Z2547,(R Z3910 u96 96)⟩,⟨(R u14 Z667 14),(R (R Z1839 u44 44) u164 164),(R Z2778 u62 62),(R Z4010 u86 86)⟩,⟨Z917,(R u57 Z2067 57),(R u121 Z3037 121),(R Z4106 u100 100)⟩⟩,⟨⟨(R (R (R (R Z298 u66 66) u69 69) u78 78) u86 86),Z1195,Z2386,Z3633⟩,⟨Z515,Z1569,(R (R Z2615 u59 59) u179 179),Z3930⟩,⟨(R u71 Z736 71),(R u101 Z1899 101),Z2817,Z4045⟩,⟨Z958,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3143 121),Z4124⟩⟩,⟨⟨(R u7 Z335 7),(R u57 Z1251 57),Z2418,Z3696⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u37 (R u1 Z1677 1) 37),Z2654,Z3952⟩,⟨(R u14 Z771 14),(R u101 Z1937 101),Z2859,(R Z4065 u96 96)⟩,⟨(R (R Z1019 u82 82) u116 116),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3255,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1098 u30 30) u150 150),(R u37 Z2281 37),Z3325⟩,⟨(R u1 Z405 1),Z1390,Z2484,Z3868⟩,⟨Z598,(R (R Z1762 u66 66) u100 100),(R u37 Z2719 37),Z3995⟩,⟨(R u65 Z849 65),Z2030,(R u57 Z2926 57),Z4090⟩⟩,⟨⟨Z160,(R u71 Z1171 71),(R u14 Z2344 14),Z3489⟩,⟨(R u90 Z476 90),Z1555,(R (R Z2563 u58 58) u178 178),Z3918⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),(R u37 Z1873 37),(R u126 Z2790 126),(R Z4016 u86 86)⟩,⟨Z922,(R u57 Z2080 57),(R u121 Z3041 121),(R Z4110 u100 100)⟩⟩,⟨⟨(R u7 Z316 7),Z1199,Z2394,Z3644⟩,⟨Z525,Z1598,(R (R Z2641 u113 113) u116 116),Z3938⟩,⟨(R u71 Z745 71),(R u37 Z1906 37),Z2830,(R Z4051 u93 93)⟩,⟨Z970,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u126 (R u94 Z3200 94) 126),Z4132⟩⟩,⟨⟨(R u7 Z342 7),(R u121 (R u90 Z1270 90) 121),Z2432,Z3752⟩,⟨Z574,(R u101 (R u65 Z1703 65) 101),(R u60 Z2658 60),Z3956⟩,⟨Z775,Z1958,(R (R Z2880 u64 64) u184 184),(R Z4069 u96 96)⟩,⟨Z1023,Z2217,Z3260,Z4154⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
